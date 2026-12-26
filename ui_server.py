"""ESHU CODEX — Crash-Free High-Performance VPS & Termux Server.

Zero-dependency Python 3 server wrapping app.py, protocol.py, and constants.py.
Optimized for 1,000+ accounts with O(1) log status matching and revision-based polling.
Also manages the live proxy pool (proxies.txt) with automatic dead-proxy pruning.
"""

import argparse
import asyncio
from collections import deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import io
import json
import os
import re
import secrets
import signal
import socket
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser

import requests

try:
    import urllib3
    urllib3.disable_warnings()
except Exception:
    pass

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
if BASE_DIR not in sys.path:
    sys.path.insert(0, BASE_DIR)

import app as bulk_app
import constants
import protocol as game_protocol

try:
    import uvloop  # type: ignore
    HAS_UVLOOP = True
except Exception:
    HAS_UVLOOP = False

AUTH_USER = os.environ.get("CRAFTLAND_USER", "admin")
AUTH_PASS = os.environ.get("CRAFTLAND_PASS", "craftland123")
ACTIVE_TOKENS: set[str] = set()
UID_TOKEN_RE = re.compile(r"\b(\d{6,14})\b|\[([A-Za-z0-9]{4,12})(?:#|\])")


def detect_environment() -> str:
    if os.environ.get("RAILWAY_ENVIRONMENT") or os.environ.get("RAILWAY_PROJECT_ID") or os.environ.get("RAILWAY_SERVICE_ID"):
        return "Railway"
    if os.environ.get("TERMUX_VERSION") or os.path.exists("/data/data/com.termux"):
        return "Termux"
    if sys.platform.startswith("win"):
        return "Windows"
    if sys.platform == "darwin":
        return "macOS"
    if os.environ.get("SSH_CONNECTION") or os.environ.get("SSH_TTY") or not os.environ.get("DISPLAY"):
        return "Linux VPS"
    return "Linux Desktop"


def get_local_ip() -> str:
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except Exception:
        return "127.0.0.1"


def _norm_account_entry(x):
    if isinstance(x, (list, tuple)):
        if len(x) >= 2:
            uid, pwd = str(x[0]).strip(), str(x[1]).strip()
            return {"uid": uid, "password": pwd} if uid and pwd else None
        return None
    if isinstance(x, str):
        s = x.strip()
        m = re.match(r"^([^\s:|,;]+)\s*[:|,;\t]\s*(.+)$", s) or re.match(r"^([^\s]+)\s+(.+)$", s)
        if not m:
            return None
        uid, pwd = m.group(1).strip(), m.group(2).strip()
        return {"uid": uid, "password": pwd} if uid and pwd else None
    if not isinstance(x, dict):
        return None
    lc = {re.sub(r"[^a-z0-9]", "", str(k).lower()): v for k, v in x.items()}

    def pick(*keys):
        for kk in keys:
            v = lc.get(kk)
            if v is not None and str(v).strip() != "":
                return str(v).strip()
        return ""

    uid = pick("uid", "userid", "user", "loginuid", "gameuid", "id", "username", "login", "accountid")
    pwd = pick("password", "pass", "pwd", "passwd", "pin")
    if not uid or not pwd:
        return None
    out = dict(x)
    out["uid"] = uid
    out["password"] = pwd
    return out


def normalize_account_entries(body):
    if isinstance(body, list):
        arr = body
    elif isinstance(body, dict):
        wrap = None
        for k, v in body.items():
            if str(k).lower() in ("accounts", "data", "users", "items", "list", "records", "results", "fleet", "ids") and isinstance(v, list):
                wrap = v
                break
        if wrap is not None:
            arr = wrap
        elif _norm_account_entry(body):
            arr = [body]
        else:
            vals = list(body.values())
            if vals and all(isinstance(v, str) for v in vals):
                arr = [{"uid": str(k), "password": v} for k, v in body.items()]
            elif vals and all(isinstance(v, dict) for v in vals):
                arr = [dict({"uid": str(k)}, **v) for k, v in body.items()]
            else:
                arr = [body]
    else:
        return body
    out = []
    for x in arr or []:
        e = _norm_account_entry(x)
        if e:
            out.append(e)
    return out


PROXY_HEADER_LINES = [
    "# ESHU CODEX proxy pool — http://user:pass@host:port",
    "# raw host:port:user:pass lines are also accepted (auto-normalized)",
    "# managed live by the web UI: add proxies there and dead ones are pruned automatically",
]
PROXY_CHECK_URLS = ("https://api.ipify.org?format=json", "http://api.ipify.org")


def _mask_proxy(norm: str) -> str:
    try:
        u = urllib.parse.urlsplit(norm)
        auth = ""
        if u.username:
            auth = u.username + (":***" if u.password else "") + "@"
        host = u.hostname or ""
        port = f":{u.port}" if u.port else ""
        return f"{u.scheme}://{auth}{host}{port}"
    except Exception:
        return norm


def _split_proxy(norm: str):
    try:
        u = urllib.parse.urlsplit(norm)
        return u.username or "", u.hostname or "", u.port or 0
    except Exception:
        return "", "", 0


class ProxyManager:
    """Live proxy pool backed by proxies.txt.

    - add(): normalizes pasted proxies and appends them to proxies.txt immediately
    - background monitor probes every entry and forcefully removes entries that
      fail `strikes` consecutive health checks (default 2) from proxies.txt
    - status_payload(): live per-proxy state for the UI table
    """

    def __init__(self, controller):
        self.controller = controller
        self.path = os.path.join(BASE_DIR, "proxies.txt")
        self.lock = threading.RLock()
        self.interval = max(10.0, float(os.environ.get("CRAFTLAND_PROXY_CHECK_INTERVAL", "45") or 45))
        self.strikes = max(1, int(os.environ.get("CRAFTLAND_PROXY_DEAD_STRIKES", "2") or 2))
        self.entries = {}
        self.comments = []
        self.mtime = None
        self.checking = False
        self.last_sweep = 0.0
        self._pending_full = False
        self._pending_only = set()
        self._stop = threading.Event()
        self._monitor = threading.Thread(target=self._monitor_loop, name="proxy-health-monitor", daemon=True)
        self._load_from_disk()

    # ------------------------------------------------------------------ io

    def _log(self, msg: str):
        ctrl = self.controller
        if ctrl is not None:
            try:
                ctrl.push_log(msg)
                return
            except Exception:
                pass
        print(msg)

    def _read_disk(self):
        comments = []
        rows = []
        try:
            with open(self.path, encoding="utf-8", errors="ignore") as f:
                for raw in f:
                    s = raw.strip()
                    if not s:
                        continue
                    if s.startswith("#"):
                        comments.append(re.sub(r"(?i)craftland", "ESHU CODEX", s))
                        continue
                    norm = game_protocol._normalize_proxy(s)
                    if norm:
                        rows.append((norm, s))
            mtime = os.path.getmtime(self.path)
        except OSError:
            mtime = None
        return comments, rows, mtime

    def _load_from_disk(self):
        comments, rows, mtime = self._read_disk()
        with self.lock:
            fresh = {}
            for norm, line in rows:
                rec = self.entries.get(norm)
                if rec is None:
                    rec = {
                        "line": line, "status": "unknown", "latency_ms": None,
                        "exit_ip": "", "last_checked": 0.0, "fails": 0, "last_error": "",
                    }
                else:
                    rec = dict(rec)
                    rec["line"] = line
                fresh[norm] = rec
            self.entries = fresh
            self.comments = comments or list(PROXY_HEADER_LINES)
            self.mtime = mtime

    def _sync_from_disk(self):
        """Pick up manual edits to proxies.txt without dropping health state."""
        try:
            cur = os.path.getmtime(self.path)
        except OSError:
            cur = None
        with self.lock:
            if cur != self.mtime:
                self._load_from_disk()

    def _save_locked(self):
        tmp = self.path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            header = [c for c in self.comments if c.strip()] or list(PROXY_HEADER_LINES)
            for c in header:
                f.write(c + "\n")
            for rec in self.entries.values():
                f.write(str(rec["line"]).strip() + "\n")
        os.replace(tmp, self.path)
        try:
            self.mtime = os.path.getmtime(self.path)
        except OSError:
            self.mtime = None

    def _refresh_protocol(self):
        try:
            game_protocol.refresh_proxy_pool()
        except Exception:
            pass

    # -------------------------------------------------------------- health

    def _probe(self, proxy: str):
        """Probe one proxy end to end. Returns (ok, latency_ms, exit_ip, error)."""
        last_err = ""
        started = time.time()
        for idx, url in enumerate(PROXY_CHECK_URLS):
            try:
                t0 = time.time()
                r = requests.get(
                    url,
                    proxies={"http": proxy, "https": proxy},
                    timeout=(3, 5) if idx == 0 else (3, 4),
                    verify=False,
                    headers={"User-Agent": "Mozilla/5.0"},
                )
                ms = int((time.time() - t0) * 1000)
                if r.status_code == 200:
                    body = (r.text or "").strip()
                    exit_ip = body
                    try:
                        parsed = json.loads(body)
                        if isinstance(parsed, dict):
                            exit_ip = str(parsed.get("ip") or parsed.get("origin") or body)
                    except Exception:
                        pass
                    exit_ip = exit_ip.split(",")[0].strip()[:64]
                    return True, ms, exit_ip, ""
                last_err = f"HTTP {r.status_code}"
                if r.status_code in (401, 403, 407):
                    break
            except Exception as exc:
                last_err = str(exc)[:160]
        return False, int((time.time() - started) * 1000), "", last_err

    def _host_online(self) -> bool:
        for url in PROXY_CHECK_URLS:
            try:
                r = requests.get(url, timeout=5, verify=False, headers={"User-Agent": "Mozilla/5.0"})
                if r.status_code == 200:
                    return True
            except Exception:
                continue
        return False

    def run_sweep(self, only=None):
        """Kick off a background health sweep. `only` limits it to given proxies."""
        self._sync_from_disk()
        with self.lock:
            if self.checking:
                # Queue behind the running sweep so freshly added proxies and
                # periodic full checks are never dropped.
                if only is None:
                    self._pending_full = True
                else:
                    self._pending_only.update(only)
                return False, "Health check already running"
            names = set(only) if only is not None else None
            targets = [n for n in self.entries if names is None or n in names]
            if not targets:
                return False, "No proxies in pool"
            self.checking = True
            snapshot = [(n, self.entries[n]["line"]) for n in targets]
        threading.Thread(
            target=self._sweep_worker, args=(snapshot,), name="proxy-health-sweep", daemon=True
        ).start()
        return True, f"Checking {len(snapshot)} prox{'y' if len(snapshot) == 1 else 'ies'}"

    def _sweep_worker(self, targets):
        removed = []
        dead_events = []
        alive_events = []
        try:
            if not self._host_online():
                self._log("[!] Proxy health check skipped — host has no internet connection")
                return
            results = {}
            workers = min(32, max(4, len(targets)))
            with ThreadPoolExecutor(max_workers=workers) as ex:
                futs = {ex.submit(self._probe, norm): norm for norm, _ in targets}
                for fut in as_completed(futs):
                    norm = futs[fut]
                    try:
                        results[norm] = fut.result()
                    except Exception as exc:
                        results[norm] = (False, 0, "", str(exc)[:160])
            now = time.time()
            with self.lock:
                for norm, _line in targets:
                    rec = self.entries.get(norm)
                    if rec is None:
                        continue
                    ok, ms, ip, err = results.get(norm, (False, 0, "", "no result"))
                    prev = rec.get("status")
                    rec["last_checked"] = now
                    if ok:
                        rec.update(status="alive", fails=0, latency_ms=ms, exit_ip=ip, last_error="")
                        if prev == "dead":
                            alive_events.append((norm, ms))
                    else:
                        rec["fails"] = int(rec.get("fails") or 0) + 1
                        rec.update(status="dead", latency_ms=None, last_error=err[:160])
                        if rec["fails"] >= self.strikes:
                            removed.append(norm)
                        elif prev != "dead":
                            dead_events.append((norm, rec["fails"], err))
                if removed:
                    for norm in removed:
                        self.entries.pop(norm, None)
                    self._save_locked()
                self.last_sweep = now
            if removed:
                self._refresh_protocol()
        except Exception as exc:
            self._log(f"[!] Proxy health check error: {str(exc)[:140]}")
        finally:
            with self.lock:
                self.checking = False
                pending_full = self._pending_full
                pending_only = set(self._pending_only)
                self._pending_full = False
                self._pending_only.clear()
        for norm, fails, err in dead_events:
            self._log(f"[!] Proxy dead: {_mask_proxy(norm)} (fail {fails}/{self.strikes}) {err[:80]}".rstrip())
        for norm in removed:
            self._log(f"[!] Dead proxy auto-removed from proxies.txt: {_mask_proxy(norm)} ({self.strikes} failed checks)")
        for norm, ms in alive_events:
            self._log(f"[+] Proxy alive again: {_mask_proxy(norm)} ({ms} ms)")
        try:
            if pending_full:
                self.run_sweep()
            elif pending_only:
                self.run_sweep(only=pending_only)
        except Exception:
            pass

    def _monitor_loop(self):
        if self._stop.wait(1.5):
            return
        while not self._stop.is_set():
            try:
                self.run_sweep()
            except Exception:
                pass
            if self._stop.wait(self.interval):
                break

    def start_monitor(self):
        if not self._monitor.is_alive():
            self._stop.clear()
            self._monitor = threading.Thread(target=self._monitor_loop, name="proxy-health-monitor", daemon=True)
            self._monitor.start()

    def stop_monitor(self):
        self._stop.set()

    # ----------------------------------------------------------- operations

    def add(self, payload):
        """Normalize and append proxies from a raw string or list of strings."""
        chunks = []
        if isinstance(payload, str):
            chunks = [payload]
        elif isinstance(payload, (list, tuple)):
            for x in payload:
                if isinstance(x, str):
                    chunks.append(x)
                elif isinstance(x, dict):
                    raw = x.get("proxy") or x.get("raw") or ""
                    if raw:
                        chunks.append(str(raw))
        elif isinstance(payload, dict):
            for k in ("proxy", "raw", "proxies", "text"):
                if payload.get(k):
                    return self.add(payload[k])
        lines = []
        for c in chunks:
            lines.extend(str(c).replace("\r", "\n").split("\n"))
        added, skipped, invalid, new_norms = 0, 0, [], []
        with self.lock:
            self._sync_from_disk_locked()
            for raw in lines:
                s = raw.strip()
                if not s or s.startswith("#"):
                    continue
                norm = game_protocol._normalize_proxy(s)
                if not norm:
                    if len(invalid) < 20:
                        invalid.append(s[:80])
                    continue
                if norm in self.entries:
                    skipped += 1
                    continue
                self.entries[norm] = {
                    "line": norm, "status": "unknown", "latency_ms": None,
                    "exit_ip": "", "last_checked": 0.0, "fails": 0, "last_error": "",
                }
                added += 1
                new_norms.append(norm)
            if added:
                self._save_locked()
        if added:
            self._refresh_protocol()
            self._log(f"[+] Proxy pool: added {added} prox{'y' if added == 1 else 'ies'} to proxies.txt (total {len(self.entries)})")
        if added:
            self.run_sweep(only=set(new_norms))
        return {"added": added, "skipped": skipped, "invalid": len(invalid), "invalid_samples": invalid,
                "total": len(self.entries)}

    def _sync_from_disk_locked(self):
        # Caller already holds the RLock; check mtime before reloading.
        try:
            cur = os.path.getmtime(self.path)
        except OSError:
            cur = None
        if cur != self.mtime:
            self._load_from_disk()

    def remove(self, payload):
        raws = []
        if isinstance(payload, str):
            raws = payload.replace("\r", "\n").split("\n")
        elif isinstance(payload, (list, tuple)):
            for x in payload:
                if isinstance(x, str):
                    raws.extend(x.split("\n"))
                elif isinstance(x, dict) and x.get("proxy"):
                    raws.append(str(x["proxy"]))
        removed = 0
        with self.lock:
            self._sync_from_disk_locked()
            for raw in raws:
                norm = game_protocol._normalize_proxy(raw.strip())
                if norm and norm in self.entries:
                    self.entries.pop(norm, None)
                    removed += 1
            if removed:
                self._save_locked()
        if removed:
            self._refresh_protocol()
            self._log(f"[i] Proxy pool: removed {removed} prox{'y' if removed == 1 else 'ies'} from proxies.txt")
        return removed

    def status_payload(self):
        self._sync_from_disk()
        try:
            cooldowns = game_protocol.proxy_cooldowns()
        except Exception:
            cooldowns = {}
        now = time.time()
        with self.lock:
            rows = []
            counts = {"alive": 0, "dead": 0, "unknown": 0}
            for norm, rec in self.entries.items():
                st = rec.get("status") or "unknown"
                if st not in counts:
                    st = "unknown"
                counts[st] += 1
                user, host, port = _split_proxy(norm)
                rows.append({
                    "proxy": norm,
                    "display": _mask_proxy(norm),
                    "host": host,
                    "port": port,
                    "user": user,
                    "status": st,
                    "latency_ms": rec.get("latency_ms"),
                    "exit_ip": rec.get("exit_ip") or "",
                    "last_checked": rec.get("last_checked") or 0,
                    "fails": rec.get("fails") or 0,
                    "last_error": rec.get("last_error") or "",
                    "cooldown_s": int(round(cooldowns.get(norm, 0))),
                })
            total = len(rows)
            return {
                "ok": True,
                "file": "proxies.txt",
                "total": total,
                "alive": counts["alive"],
                "dead": counts["dead"],
                "unknown": counts["unknown"],
                "checking": bool(self.checking),
                "interval": self.interval,
                "strikes": self.strikes,
                "auto_remove": True,
                "last_sweep": self.last_sweep,
                "proxies": rows,
            }


class ReusableThreadingHTTPServer(ThreadingHTTPServer):
    allow_reuse_address = True
    daemon_threads = True


class LogCapture(io.TextIOBase):
    def __init__(self, orig_stream, controller):
        self.orig = orig_stream
        self.controller = controller
        self._buf = ""
        self._lock = threading.Lock()

    def write(self, s):
        if self.orig:
            try:
                self.orig.write(s)
            except Exception:
                pass
        with self._lock:
            self._buf += s
            while "\n" in self._buf:
                line, self._buf = self._buf.split("\n", 1)
                line = line.rstrip("\r")
                if line.strip():
                    self.controller.push_log(line)
        return len(s)

    def flush(self):
        if self.orig:
            try:
                self.orig.flush()
            except Exception:
                pass


class LauncherController:
    def __init__(self):
        self.lock = threading.RLock()
        self.logs = deque(maxlen=1500)
        self.log_seq = 0
        self.accounts_rev = 1
        self.running = False
        self.started_at = None
        self.map_code = "#FREEFIRE58AE288D9791AED7096EEF7F8F714C8FQ905"
        self.rejoin_delay = 3.0
        self.max_matches = 600
        self.lifetime = float(constants.MATCH_LIFETIME)
        self.accounts = []
        self.uid_index = {}
        self.tail_index = {}
        self.major_login_fails = {}
        self.blacklist_scan = {"running": False, "checked": 0, "total": 0, "found": 0, "deleted": 0, "done": False, "error": None, "threads": 10, "errors": 0}
        self.account_tasks = {}
        self.accounts_path = os.path.join(BASE_DIR, "accounts.json")
        self.banned_path = os.path.join(BASE_DIR, "banned_uids.json")
        self.banned_uids = self._load_banned_uids()
        self.state = None
        self.loop = None
        self.task = None
        self.thread = None
        self.raw_match_start = None
        self.extra_tasks = set()
        self.last_error = None
        self.env_name = detect_environment()
        self._load_default_accounts()
        self.proxy_manager = ProxyManager(self)

    def _load_banned_uids(self):
        try:
            if os.path.exists(self.banned_path):
                with open(self.banned_path, encoding="utf-8") as f:
                    data = json.load(f)
                if isinstance(data, dict):
                    data = data.get("banned_guest_uids", [])
                return set(str(x) for x in data)
        except Exception:
            pass
        return set()

    def _save_banned_uids(self):
        try:
            tmp = self.banned_path + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(sorted(self.banned_uids), f, indent=2)
            os.replace(tmp, self.banned_path)
        except Exception:
            pass

    def _mark_banned(self, uids):
        new = [u for u in uids if u not in self.banned_uids]
        if new:
            self.banned_uids.update(new)
            self._save_banned_uids()
        return new

    def _rebuild_indices(self):
        self.uid_index = {}
        self.tail_index = {}
        for acc in self.accounts:
            uid = acc["uid"]
            self.uid_index[uid] = acc
            if len(uid) >= 4:
                self.tail_index[uid[-4:]] = acc
        self.accounts_rev += 1

    def _load_default_accounts(self):
        if os.path.exists(self.accounts_path):
            try:
                loaded = bulk_app.load_accounts(self.accounts_path)
                self.accounts = [
                    {
                        "uid": a["uid"],
                        "password": a["password"],
                        "ingame_name": a.get("ingame_name", ""),
                        "ingame_uid": a.get("ingame_uid", ""),
                        "honour_score": a.get("honour_score"),
                        "region": a.get("region", ""),
                        "game_uid": a.get("game_uid", ""),
                        "account_id": a.get("account_id", ""),
                        "nickname": a.get("nickname", ""),
                        "status": "available",
                        "joined": 0,
                    }
                    for a in loaded
                ]
                self._rebuild_indices()
            except Exception:
                self.accounts = []

    def push_log(self, raw_line: str):
        level = "info"
        if "[+]" in raw_line:
            level = "ok"
        elif "[!]" in raw_line:
            level = "warn"
        elif "[-]" in raw_line:
            level = "err"
        elif raw_line.startswith("====") or "PHASE" in raw_line:
            level = "hdr"

        lower = raw_line.lower()
        pending_persist = False
        with self.lock:
            self.log_seq += 1
            self.logs.append({"id": self.log_seq, "ts": time.strftime("%H:%M:%S"), "level": level, "text": raw_line})
            matched_acc = None
            matched_exact = False
            for m in UID_TOKEN_RE.finditer(raw_line):
                tok = m.group(1) or m.group(2)
                if tok in self.uid_index:
                    matched_acc = self.uid_index[tok]
                    matched_exact = True
                    break
                if len(tok) >= 4 and tok[-4:] in self.tail_index:
                    matched_acc = self.tail_index[tok[-4:]]
                    break

            if matched_acc is not None:
                deleted = False
                if matched_exact and "MAJOR_LOGIN_FAILED" in raw_line:
                    uid = matched_acc["uid"]
                    self.major_login_fails[uid] = self.major_login_fails.get(uid, 0) + 1
                    if self.major_login_fails[uid] >= 3:
                        if self.state is not None:
                            try:
                                self.state.dead_uids.add(uid)
                            except Exception:
                                pass
                        self.accounts = [a for a in self.accounts if a["uid"] != uid]
                        self._rebuild_indices()
                        pending_persist = True
                        self.major_login_fails.pop(uid, None)
                        self._mark_banned([uid])
                        deleted = True
                        matched_acc = None
                if not deleted and matched_acc is not None:
                    prev_status = matched_acc["status"]
                    if any(k in lower for k in ("banned", "suspended", "account blocked", "blocked account")):
                        matched_acc["status"] = "banned"
                    elif "not joined" in lower or "session ends" in lower:
                        if matched_acc["status"] != "banned":
                            matched_acc["status"] = "off"
                    elif "joined" in lower or "udp" in lower or "ping" in lower:
                        if "JOINED" in raw_line:
                            matched_acc["joined"] += 1
                            self.major_login_fails.pop(matched_acc["uid"], None)
                        matched_acc["status"] = "in_match"
                    elif any(k in lower for k in ("disconnect", "stopped", "timeout", "failed", "match finished")):
                        if matched_acc["status"] != "banned":
                            matched_acc["status"] = "off"
                    if matched_acc["status"] != prev_status:
                        self.accounts_rev += 1

        if pending_persist:
            try:
                with self.lock:
                    snapshot = [dict(a) for a in self.accounts]
                remaining = []
                for a in snapshot:
                    row = {"uid": a["uid"], "password": a["password"]}
                    for k in ("ingame_name", "ingame_uid", "region", "game_uid", "account_id", "nickname"):
                        if a.get(k):
                            row[k] = a[k]
                    if a.get("honour_score") is not None:
                        row["honour_score"] = a["honour_score"]
                    remaining.append(row)
                tmp = self.accounts_path + ".tmp"
                with open(tmp, "w", encoding="utf-8") as f:
                    json.dump(remaining, f, indent=2)
                os.replace(tmp, self.accounts_path)
            except Exception:
                pass

    def purge_banned_accounts(self):
        with self.lock:
            banned_now = {str(a["uid"]) for a in self.accounts if a.get("status") == "banned"}
            in_list = banned_now | set(self.banned_uids)
            removed = [a for a in self.accounts if str(a["uid"]) in in_list]
            if not removed:
                return 0
            self.accounts = [a for a in self.accounts if str(a["uid"]) not in in_list]
            self._rebuild_indices()
            try:
                remaining = []
                for a in self.accounts:
                    row = {"uid": a["uid"], "password": a["password"]}
                    for k in ("ingame_name", "ingame_uid", "region", "game_uid", "account_id", "nickname"):
                        if a.get(k):
                            row[k] = a[k]
                    if a.get("honour_score") is not None:
                        row["honour_score"] = a["honour_score"]
                    remaining.append(row)
                tmp = self.accounts_path + ".tmp"
                with open(tmp, "w", encoding="utf-8") as f:
                    json.dump(remaining, f, indent=2)
                os.replace(tmp, self.accounts_path)
            except Exception:
                pass
            self._mark_banned([str(a["uid"]) for a in removed])
            if self.state is not None:
                try:
                    self.state.dead_uids.update(str(a["uid"]) for a in removed)
                except Exception:
                    pass
        self.push_log(f"[i] Banned purge: {len(removed)} IDs removed")
        return len(removed)

    def get_logs(self, since: int = 0):
        with self.lock:
            items = [x for x in self.logs if x["id"] > since]
            if len(items) > 150:
                items = items[-150:]
            return {"logs": items, "next": self.log_seq}

    def set_accounts(self, entries: list[dict]):
        with self.lock:
            existing = [dict(a) for a in self.accounts]
        seen_uids = set()
        merged = []
        for a in existing:
            uid = str(a.get("uid") or "").strip()
            if not uid or uid in seen_uids or not a.get("password"):
                continue
            seen_uids.add(uid)
            row = {"uid": uid, "password": a["password"]}
            for k in ("ingame_name", "ingame_uid", "region", "game_uid", "account_id", "nickname"):
                if a.get(k):
                    row[k] = a[k]
            if a.get("honour_score") is not None:
                row["honour_score"] = a["honour_score"]
            merged.append(row)

        added = skipped = skipped_banned = 0
        added_uids = []
        for entry in entries:
            if not isinstance(entry, dict):
                continue
            uid = str(entry.get("uid") or entry.get("user") or entry.get("login_uid") or entry.get("game_uid") or "").strip()
            pwd = str(entry.get("password") or entry.get("pass") or "").strip()
            if not uid or not pwd:
                continue
            if uid in seen_uids:
                skipped += 1
                continue
            if uid in self.banned_uids:
                skipped_banned += 1
                continue
            seen_uids.add(uid)
            row = {"uid": uid, "password": pwd}
            for k in ("ingame_name", "ingame_uid", "region", "game_uid", "account_id", "nickname"):
                if entry.get(k):
                    row[k] = str(entry[k]).strip()
            if entry.get("honour_score") is not None:
                try:
                    row["honour_score"] = int(entry["honour_score"])
                except Exception:
                    pass
            if not row.get("ingame_uid"):
                row["ingame_uid"] = row.get("game_uid") or row.get("account_id") or ""
            if not row.get("ingame_name") and row.get("nickname"):
                row["ingame_name"] = row["nickname"]
            merged.append(row)
            added += 1
            added_uids.append(uid)

        tmp = self.accounts_path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(merged, f, indent=2)
        os.replace(tmp, self.accounts_path)

        old_by_uid = {a["uid"]: a for a in existing}
        with self.lock:
            self.accounts = [
                {
                    "uid": a["uid"],
                    "password": a["password"],
                    "ingame_name": a.get("ingame_name", ""),
                    "ingame_uid": a.get("ingame_uid", ""),
                    "honour_score": a.get("honour_score"),
                    "region": a.get("region", ""),
                    "game_uid": a.get("game_uid", ""),
                    "account_id": a.get("account_id", ""),
                    "nickname": a.get("nickname", ""),
                    "status": old_by_uid[a["uid"]]["status"] if a["uid"] in old_by_uid else ("in_match" if self.running else "available"),
                    "joined": old_by_uid[a["uid"]]["joined"] if a["uid"] in old_by_uid else 0,
                }
                for a in merged
            ]
            self._rebuild_indices()

        for u in added_uids:
            self.major_login_fails.pop(u, None)

        if added_uids and self.running and self.loop is not None and self.raw_match_start is not None and self.state is not None:
            pos = {a["uid"]: i for i, a in enumerate(self.accounts, 1)}
            spawn_list = [(pos[u], len(self.accounts), {"uid": u, "password": self.uid_index[u]["password"]}) for u in added_uids if u in self.uid_index]
            if spawn_list:
                self.state.max += len(spawn_list)
                loop, raw, st, dly, lf = self.loop, self.raw_match_start, self.state, self.rejoin_delay, self.lifetime

                def _spawn():
                    for idx, tot, acc in spawn_list:
                        t = asyncio.create_task(
                            bulk_app.run_account(idx=idx, total=tot, uid=acc["uid"], pwd=acc["password"], raw_match_start=raw, rejoin_delay=dly, state=st, lifetime=lf)
                        )
                        self.extra_tasks.add(t)
                        self.account_tasks[acc["uid"]] = t
                        t.add_done_callback(lambda done, u=acc["uid"]: (self.extra_tasks.discard(done), self.account_tasks.pop(u, None)))

                try:
                    loop.call_soon_threadsafe(_spawn)
                except Exception:
                    pass

        if added_uids:
            threading.Thread(target=self._jwt_validate_background, args=(list(added_uids),), daemon=True).start()
        return {"added": added, "skipped": skipped, "skipped_banned": skipped_banned, "total": len(merged)}

    JWT_API_URL = "https://ff-jwt-api.lovable.app/api/public/token"

    def _jwt_api_ok(self, uid, pwd):
        url = self.JWT_API_URL + "?" + urllib.parse.urlencode({"uid": str(uid), "password": str(pwd)})
        for attempt in range(3):
            try:
                req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
                with urllib.request.urlopen(req, timeout=25) as r:
                    body = r.read().decode("utf-8", errors="ignore")
                    if r.status != 200:
                        return None
                    try:
                        j = json.loads(body)
                    except Exception:
                        return "eyJ" in body
                    if isinstance(j, dict):
                        if j.get("success") is False or j.get("error"):
                            return False
                        for k in ("token", "jwt", "access_token", "accessToken"):
                            if j.get(k):
                                return True
                        return bool(j.get("success")) or ("eyJ" in body)
                    return True
            except urllib.error.HTTPError as e:
                body = ""
                try:
                    body = e.read().decode("utf-8", errors="ignore")
                except Exception:
                    pass
                err = ""
                try:
                    err = str(json.loads(body).get("error") or "")
                except Exception:
                    pass
                if e.code == 400 or err in ("NO_TOKEN_IN_RESPONSE", "TOKEN_GRANT_FAILED"):
                    return False
                if e.code in (429, 500, 502, 503, 504):
                    time.sleep(min(2 * (2 ** attempt), 10))
                    continue
                return None
            except Exception:
                time.sleep(min(2 * (2 ** attempt), 10))
        return None

    def _delete_bad_uids(self, uids):
        bad = [str(u) for u in (uids or []) if u]
        if not bad:
            return 0
        with self.lock:
            if self.state is not None:
                try:
                    self.state.dead_uids.update(bad)
                except Exception:
                    pass
            self._mark_banned(bad)
        return self.purge_banned_accounts()

    def _jwt_validate_background(self, uids):
        try:
            with self.lock:
                todo = [(u, self.uid_index[u]["password"]) for u in uids if u in self.uid_index]
            if not todo:
                return
            bad = []
            with ThreadPoolExecutor(max_workers=5) as ex:
                futs = {ex.submit(self._jwt_api_ok, u, p): u for u, p in todo}
                for fut in as_completed(futs):
                    try:
                        r = fut.result()
                    except Exception:
                        r = None
                    if r is False:
                        bad.append(futs[fut])
            if bad:
                deleted = self._delete_bad_uids(bad)
                self.push_log(f"[!] JWT auto-check removed {deleted} accounts")
        except Exception:
            pass

    def start_blacklist_scan(self, threads=10):
        threads = max(1, min(50, int(threads or 10)))
        with self.lock:
            if self.blacklist_scan.get("running"):
                return False, "JWT check already running"
            targets = [(a["uid"], a["password"]) for a in self.accounts if a.get("uid") and a.get("password")]
            self.blacklist_scan = {"running": True, "checked": 0, "total": len(targets), "found": 0, "deleted": 0, "done": False, "error": None, "threads": threads, "errors": 0}
        if not targets:
            with self.lock:
                self.blacklist_scan.update({"running": False, "done": True})
            return False, "No accounts in pool"
        threading.Thread(target=self._blacklist_scan_worker, args=(targets, threads), daemon=True).start()
        return True, f"JWT check started ({len(targets)} accounts)"

    def _blacklist_scan_worker(self, targets, threads=10):
        found_uids = []
        try:
            with ThreadPoolExecutor(max_workers=threads) as ex:
                futs = {ex.submit(self._jwt_api_ok, u, p): u for u, p in targets}
                for fut in as_completed(futs):
                    u = futs[fut]
                    try:
                        r = fut.result()
                    except Exception:
                        r = None
                    if r is False:
                        found_uids.append(u)
                        with self.lock:
                            self.blacklist_scan["found"] = len(found_uids)
                    elif r is None:
                        with self.lock:
                            self.blacklist_scan["errors"] = self.blacklist_scan.get("errors", 0) + 1
                    with self.lock:
                        self.blacklist_scan["checked"] += 1
        except Exception as exc:
            with self.lock:
                self.blacklist_scan["error"] = str(exc)[:120]
        deleted = self._delete_bad_uids(found_uids) if found_uids else 0
        with self.lock:
            self.blacklist_scan.update({"running": False, "done": True, "deleted": deleted, "found": len(found_uids)})

    def start_account(self, uid, cfg=None):
        uid = str(uid or "").strip()
        with self.lock:
            acc = self.uid_index.get(uid)
            if acc is None:
                return False, "Account not found"
            if acc.get("status") == "banned":
                return False, "Account is banned"
            existing = self.account_tasks.get(uid)
            if existing is not None and not existing.done():
                return False, "Account already active"
            running, loop, raw, state = self.running, self.loop, self.raw_match_start, self.state
            pwd = acc["password"]
            idx = next((i for i, a in enumerate(self.accounts, 1) if a["uid"] == uid), len(self.accounts))
            tot = len(self.accounts)
        if not running:
            cfg2 = dict(cfg or {})
            cfg2["selected_uids"] = [uid]
            return self.start(cfg2)
        if loop is None or raw is None or state is None:
            return False, "Start launcher first"
        state.max += 1
        with self.lock:
            self.uid_index[uid]["status"] = "in_match"
            self.accounts_rev += 1

        def _spawn_one():
            t = asyncio.create_task(bulk_app.run_account(idx=idx, total=tot, uid=uid, pwd=pwd, raw_match_start=raw, rejoin_delay=self.rejoin_delay, state=state, lifetime=self.lifetime))
            self.account_tasks[uid] = t
            t.add_done_callback(lambda done: self.account_tasks.pop(uid, None))

        loop.call_soon_threadsafe(_spawn_one)
        return True, f"{uid} starting"

    def stop_account(self, uid):
        uid = str(uid or "").strip()
        with self.lock:
            task = self.account_tasks.get(uid)
            loop = self.loop
        if task is None or task.done() or loop is None or loop.is_closed():
            return False, "Account not running"
        loop.call_soon_threadsafe(task.cancel)
        with self.lock:
            if uid in self.uid_index:
                self.uid_index[uid]["status"] = "available"
                self.accounts_rev += 1
        return True, f"{uid} stopping"

    def clear_all_accounts(self):
        with self.lock:
            uids = [a["uid"] for a in self.accounts]
            self.accounts = []
            self._rebuild_indices()
            with open(self.accounts_path, "w", encoding="utf-8") as f:
                json.dump([], f)
        if self.state is not None:
            try:
                self.state.dead_uids.update(uids)
            except Exception:
                pass
        return len(uids)

    def maps_payload(self):
        prog = {}
        prog_path = os.path.join(BASE_DIR, "maps_progress.json")
        try:
            if os.path.exists(prog_path):
                with open(prog_path, encoding="utf-8-sig") as f:
                    prog = json.load(f)
        except Exception:
            pass
        maps = prog.get("maps") or list(MAPS_FALLBACK)
        per_uid = prog.get("per_uid_success") or {}
        with self.lock:
            accs = [dict(a) for a in self.accounts]
        acc_map = {a["uid"]: a for a in accs}
        bots = []
        for uid in set(per_uid.keys()) | set(acc_map.keys()):
            arr = per_uid.get(uid) or []
            a = acc_map.get(uid) or {}
            bots.append({
                "uid": uid,
                "name": a.get("ingame_name") or a.get("nickname") or "",
                "game_uid": a.get("ingame_uid") or a.get("game_uid") or a.get("account_id") or "",
                "success": sum(1 for x in arr if x),
                "total_maps": len(maps),
                "results": list(arr),
                "qualified": bool(maps) and len(arr) >= len(maps) and all(arr[:len(maps)]),
            })
        bots.sort(key=lambda b: (not b["qualified"], -b["success"], b["name"] or b["uid"]))
        per_map = [sum(1 for arr in per_uid.values() if i < len(arr) and arr[i]) for i in range(len(maps))]
        st = self.get_status()
        return {
            "maps": maps,
            "completed_maps": int(prog.get("completed_maps") or 0),
            "total_bots": len(bots),
            "qualified_count": sum(1 for b in bots if b["qualified"]),
            "per_map": per_map,
            "bots": bots,
            "main_status": {"running": st["running"], "joined": st["joined"], "pending": st["pending"], "total": st["account_count"], "map_code": st["map_code"], "counts": st["id_counts"]},
            "runner_running": len(find_runner_pids()) > 0,
        }

    def qualified_entries(self):
        p = os.path.join(BASE_DIR, "20MATCHES_IDS.json")
        try:
            if os.path.exists(p):
                with open(p, encoding="utf-8-sig") as f:
                    data = json.load(f)
                if isinstance(data, list):
                    return data
        except Exception:
            pass
        return []

    def start_maps_runner(self):
        pids = find_runner_pids()
        if pids:
            return False, f"Maps runner already running (PID {pids[0]})"
        runner_path = os.path.join(BASE_DIR, "runner.py")
        if not os.path.exists(runner_path):
            return False, "runner.py not found"
        log_fh = open(os.path.join(BASE_DIR, "maps_run.log"), "a", encoding="utf-8")
        kwargs = {"cwd": BASE_DIR, "stdout": log_fh, "stderr": subprocess.STDOUT, "start_new_session": os.name != "nt"}
        if os.name == "nt":
            kwargs["creationflags"] = getattr(subprocess, "CREATE_NEW_PROCESS_GROUP", 0)
        proc = subprocess.Popen([sys.executable, runner_path], **kwargs)
        with open(os.path.join(BASE_DIR, "maps_runner.pid"), "w", encoding="utf-8") as f:
            f.write(str(proc.pid))
        _runner_pid_cache["at"] = 0.0
        return True, f"Maps runner started (PID {proc.pid})"

    def stop_maps_runner(self):
        killed = []
        for pid in find_runner_pids():
            try:
                if os.name == "nt":
                    subprocess.run(["taskkill", "/PID", str(pid), "/F"], capture_output=True, timeout=15)
                else:
                    os.kill(pid, signal.SIGTERM)
                killed.append(pid)
            except Exception:
                pass
        _runner_pid_cache["at"] = 0.0
        return killed

    def get_accounts_safe(self):
        with self.lock:
            return {
                "rev": self.accounts_rev,
                "accounts": [
                    {"uid": a["uid"], "status": a["status"], "joined": a["joined"], "ingame_name": a.get("ingame_name", ""), "ingame_uid": a.get("ingame_uid", ""), "honour_score": a.get("honour_score"), "region": a.get("region", "")}
                    for a in self.accounts
                ],
            }

    def get_status(self):
        with self.lock:
            joined = self.state.joined if self.state else 0
            pending = self.state.pending if self.state else 0
            attempts = self.state.attempts if self.state else 0
            max_m = self.state.max if self.state else self.max_matches
            elapsed = (time.time() - self.started_at) if (self.running and self.started_at) else 0.0
            counts = {"available": 0, "in_match": 0, "off": 0, "banned": 0}
            low_honour = 0
            for a in self.accounts:
                st = a.get("status", "available")
                counts[st] = counts.get(st, 0) + 1
                if isinstance(a.get("honour_score"), int) and a["honour_score"] < 90:
                    low_honour += 1
            return {
                "running": self.running, "env": self.env_name, "uvloop": HAS_UVLOOP, "accounts_rev": self.accounts_rev,
                "joined": joined, "pending": pending, "attempts": attempts, "max_matches": max_m,
                "total_joined": (self.state.total_joined if self.state else 0),
                "rejoin_delay": self.rejoin_delay, "lifetime": self.lifetime, "map_code": self.map_code,
                "elapsed": round(elapsed, 1), "account_count": len(self.accounts), "low_honour_count": low_honour,
                "likes_ok": int(getattr(bulk_app, "LIKE_STATS", {}).get("ok", 0)),
                "likes_fail": int(getattr(bulk_app, "LIKE_STATS", {}).get("fail", 0)),
                "blacklist_scan": dict(self.blacklist_scan), "id_counts": counts, "last_error": self.last_error,
            }

    def start(self, cfg: dict):
        with self.lock:
            if self.running:
                return False, "Launcher is already running."
            map_code = str(cfg.get("map_code", "") or "").strip().lstrip("#")
            rejoin_delay = float(cfg.get("rejoin_delay", 3.0) or 3.0)
            max_matches = int(cfg.get("max_matches", 600) or 600)
            lifetime = float(cfg.get("lifetime", constants.MATCH_LIFETIME) or constants.MATCH_LIFETIME)
            selected_uids = set(cfg.get("selected_uids") or [])
            if not self.accounts:
                return False, "No accounts loaded."
            accounts_copy = [dict(a) for a in self.accounts if a["status"] != "banned" and (not selected_uids or a["uid"] in selected_uids)]
            if not accounts_copy:
                return False, "No eligible accounts."
            max_matches = max(max_matches, len(accounts_copy))
            active_uids = {x["uid"] for x in accounts_copy}
            for a in self.accounts:
                a["status"] = "in_match" if a["uid"] in active_uids else ("off" if a["status"] == "available" else a["status"])
            self.accounts_rev += 1
            self.map_code = map_code or "FREEFIRE58AE288D9791AED7096EEF7F8F714C8FQ905"
            self.rejoin_delay = max(0.5, rejoin_delay)
            self.max_matches = max(1, max_matches)
            self.lifetime = max(10.0, lifetime)
            self.last_error = None
            self.running = True
            self.started_at = time.time()
            self.state = bulk_app.GlobalState(self.max_matches)
            self.extra_tasks = set()
            self.account_tasks = {}

        def runner():
            loop = uvloop.new_event_loop() if HAS_UVLOOP else asyncio.new_event_loop()
            asyncio.set_event_loop(loop)
            with self.lock:
                self.loop = loop

            async def run_wrapped():
                try:
                    raw = bulk_app.phase1_build_match_start(self.map_code)
                    self.raw_match_start = raw
                    tasks = []
                    for i, acc in enumerate(accounts_copy, 1):
                        t = asyncio.create_task(bulk_app.run_account(idx=i, total=len(accounts_copy), uid=acc["uid"], pwd=acc["password"], raw_match_start=raw, rejoin_delay=self.rejoin_delay, state=self.state, lifetime=self.lifetime))
                        self.account_tasks[acc["uid"]] = t
                        t.add_done_callback(lambda done, u=acc["uid"]: self.account_tasks.pop(u, None))
                        tasks.append(t)
                    with self.lock:
                        self.task = asyncio.gather(*tasks, return_exceptions=True)
                    await self.task
                except asyncio.CancelledError:
                    self.push_log("[i] Launcher stopped.")
                except Exception as exc:
                    with self.lock:
                        self.last_error = str(exc)
                    self.push_log(f"[-] Launcher error: {exc}")
                finally:
                    with self.lock:
                        self.running = False
                        self.task = None
                        self.loop = None
                        self.raw_match_start = None
                        for a in self.accounts:
                            if a["status"] in ("in_match", "off"):
                                a["status"] = "available"
                        self.accounts_rev += 1

            try:
                loop.run_until_complete(run_wrapped())
            finally:
                loop.close()

        self.thread = threading.Thread(target=runner, daemon=True)
        self.thread.start()
        return True, f"Started {len(accounts_copy)} ID(s)"

    def stop(self):
        with self.lock:
            if not self.running:
                return False, "Not running."
            loop, task, state = self.loop, self.task, self.state
        if state and loop and not loop.is_closed():
            loop.call_soon_threadsafe(state.stop.set)
        if task and loop and not loop.is_closed():
            loop.call_soon_threadsafe(task.cancel)
        for t in list(self.extra_tasks):
            if loop and not loop.is_closed():
                loop.call_soon_threadsafe(t.cancel)
        return True, "Stopping"


MAPS_FALLBACK = ["#V28H3O", "#Q34J04", "#Q41H52", "#PEAKRA", "#LASTBR"]
_runner_pid_cache = {"at": 0.0, "pids": []}


def find_runner_pids():
    now = time.time()
    if now - _runner_pid_cache["at"] < 5:
        return list(_runner_pid_cache["pids"])
    pids = []
    if os.name == "nt":
        try:
            cmd = "Get-CimInstance Win32_Process -Filter \"Name='python.exe'\" | Where-Object { $_.CommandLine -like '*runner.py*' } | Select-Object -ExpandProperty ProcessId"
            out = subprocess.run(["powershell", "-NoProfile", "-Command", cmd], capture_output=True, text=True, timeout=20)
            pids = [int(x.strip()) for x in (out.stdout or "").splitlines() if x.strip().isdigit()]
        except Exception:
            pass
    elif os.path.isdir("/proc"):
        my_pid = os.getpid()
        for entry in os.listdir("/proc"):
            if not entry.isdigit():
                continue
            pid = int(entry)
            if pid == my_pid:
                continue
            try:
                with open(f"/proc/{pid}/cmdline", "rb") as f:
                    cmd = f.read().replace(b"\x00", b" ").decode("utf-8", errors="ignore")
                if "runner.py" in cmd:
                    pids.append(pid)
            except Exception:
                pass
    _runner_pid_cache["at"] = now
    _runner_pid_cache["pids"] = pids
    return pids


CONTROLLER = LauncherController()


def _snapshot_cfg_for_restart():
    """Auto-restart se pehle current launcher config save karo (app.py ka
    RESTART_HOOK isse call karta hai). Restart ke baad main() isi file se
    wahi map_code / cap / lifetime / selected accounts se launcher dobara
    start karta hai — taaki console restart ke baad accounts automatically
    wapas join hon, user ko dobara select na karna pade."""
    with CONTROLLER.lock:
        active = [a["uid"] for a in CONTROLLER.accounts
                  if a.get("status") in ("in_match", "off")]
        cfg = {
            "map_code": CONTROLLER.map_code,
            "rejoin_delay": CONTROLLER.rejoin_delay,
            "max_matches": CONTROLLER.max_matches,
            "lifetime": CONTROLLER.lifetime,
            "selected_uids": active or [a["uid"] for a in CONTROLLER.accounts
                                        if a.get("status") != "banned"],
        }
    _p = os.path.join(BASE_DIR, "auto_restart_cfg.json")
    with open(_p + ".tmp", "w", encoding="utf-8") as f:
        json.dump(cfg, f)
    os.replace(_p + ".tmp", _p)


bulk_app.RESTART_HOOK = _snapshot_cfg_for_restart


class UIHandler(BaseHTTPRequestHandler):
    def log_message(self, format, *args):
        return

    def _send_json(self, code: int, data: dict):
        body = json.dumps(data).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _read_json(self):
        length = int(self.headers.get("Content-Length", "0") or "0")
        raw = self.rfile.read(length) if length > 0 else b"{}"
        return json.loads(raw.decode("utf-8"))

    def _is_authed(self) -> bool:
        return self.headers.get("X-Auth-Token", "") in ACTIVE_TOKENS

    def do_GET(self):
        parsed = urllib.parse.urlparse(self.path)
        for route, fname in (("/", "index.html"), ("/index.html", "index.html"), ("/maps", "maps.html")):
            if parsed.path == route:
                fp = os.path.join(BASE_DIR, fname)
                if not os.path.exists(fp):
                    self.send_error(404, f"{fname} not found")
                    return
                with open(fp, "rb") as f:
                    content = f.read()
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(content)))
                self.end_headers()
                self.wfile.write(content)
                return
        if not self._is_authed():
            self._send_json(401, {"ok": False, "error": "Unauthorized"})
            return
        if parsed.path == "/api/status":
            self._send_json(200, CONTROLLER.get_status())
        elif parsed.path == "/api/accounts":
            self._send_json(200, CONTROLLER.get_accounts_safe())
        elif parsed.path == "/api/logs":
            since = int((urllib.parse.parse_qs(parsed.query).get("since") or ["0"])[0])
            self._send_json(200, CONTROLLER.get_logs(since))
        elif parsed.path == "/api/progress":
            self._send_json(200, CONTROLLER.maps_payload())
        elif parsed.path == "/api/qualified":
            self._send_json(200, {"entries": CONTROLLER.qualified_entries()})
        elif parsed.path == "/api/proxies":
            self._send_json(200, CONTROLLER.proxy_manager.status_payload())
        else:
            self.send_error(404, "Not found")

    def do_POST(self):
        parsed = urllib.parse.urlparse(self.path)
        try:
            body = self._read_json()
        except Exception as e:
            self._send_json(400, {"ok": False, "error": f"Invalid JSON: {e}"})
            return
        if parsed.path == "/api/login":
            u, p = str(body.get("username", "")).strip(), str(body.get("password", "")).strip()
            if u == AUTH_USER and p == AUTH_PASS:
                tok = secrets.token_hex(24)
                ACTIVE_TOKENS.add(tok)
                self._send_json(200, {"ok": True, "token": tok, "username": u})
            else:
                self._send_json(401, {"ok": False, "error": "Invalid credentials"})
            return
        if parsed.path == "/api/logout":
            ACTIVE_TOKENS.discard(self.headers.get("X-Auth-Token", ""))
            self._send_json(200, {"ok": True})
            return
        if not self._is_authed():
            self._send_json(401, {"ok": False, "error": "Unauthorized"})
            return
        if parsed.path in ("/api/accounts", "/api/upload-accounts"):
            entries = normalize_account_entries(body)
            if not isinstance(entries, list):
                self._send_json(400, {"ok": False, "error": "Expected list"})
                return
            r = CONTROLLER.set_accounts(entries)
            self._send_json(200, {"ok": True, "added": r["added"], "skipped_duplicates": r["skipped"], "skipped_banned": r["skipped_banned"], "count": r["total"]})
        elif parsed.path == "/api/start":
            ok, msg = CONTROLLER.start(body)
            self._send_json(200 if ok else 409, {"ok": ok, "message": msg})
        elif parsed.path == "/api/stop":
            ok, msg = CONTROLLER.stop()
            self._send_json(200 if ok else 409, {"ok": ok, "message": msg})
        elif parsed.path == "/api/control/start":
            ok, msg = CONTROLLER.start_maps_runner()
            self._send_json(200 if ok else 409, {"ok": ok, "message": msg})
        elif parsed.path == "/api/control/stop":
            killed = CONTROLLER.stop_maps_runner()
            self._send_json(200, {"ok": True, "message": f"Stopped {killed}"})
        elif parsed.path == "/api/blacklist-scan":
            ok, msg = CONTROLLER.start_blacklist_scan(body.get("threads", 10))
            self._send_json(200 if ok else 409, {"ok": ok, "message": msg})
        elif parsed.path == "/api/purge-banned":
            cnt = CONTROLLER.purge_banned_accounts()
            self._send_json(200, {"ok": True, "count": cnt})
        elif parsed.path == "/api/delete-all":
            if CONTROLLER.running:
                CONTROLLER.stop()
            cnt = CONTROLLER.clear_all_accounts()
            self._send_json(200, {"ok": True, "count": cnt})
        elif parsed.path == "/api/account/start":
            ok, msg = CONTROLLER.start_account(body.get("uid", ""), body)
            self._send_json(200 if ok else 409, {"ok": ok, "message": msg})
        elif parsed.path == "/api/account/stop":
            ok, msg = CONTROLLER.stop_account(body.get("uid", ""))
            self._send_json(200 if ok else 409, {"ok": ok, "message": msg})
        elif parsed.path == "/api/workshop-like":
            code = str(body.get("map_code") or body.get("code") or "").strip()
            limit = max(1, min(200, int(body.get("limit") or body.get("count") or 20)))
            targets = [dict(a) for a in CONTROLLER.accounts][:limit]
            threading.Thread(target=lambda: [game_protocol.send_workshop_like(game_protocol.login(a["uid"], a["password"])["jwt"], code) for a in targets], daemon=True).start()
            self._send_json(200, {"ok": True, "count": len(targets)})
        elif parsed.path == "/api/proxies/add":
            payload = body.get("proxies")
            if payload is None:
                payload = body.get("proxy")
            if payload is None:
                payload = body.get("raw")
            if payload is None:
                payload = body.get("text")
            if payload is None:
                self._send_json(400, {"ok": False, "error": "Paste at least one proxy line"})
                return
            r = CONTROLLER.proxy_manager.add(payload)
            self._send_json(200, {"ok": True, **r})
        elif parsed.path == "/api/proxies/check":
            ok, msg = CONTROLLER.proxy_manager.run_sweep()
            self._send_json(200 if ok else 409, {"ok": ok, "message": msg})
        elif parsed.path == "/api/proxies/remove":
            payload = body.get("proxy")
            if payload is None:
                payload = body.get("proxies")
            if not payload:
                self._send_json(400, {"ok": False, "error": "Missing proxy"})
                return
            removed = CONTROLLER.proxy_manager.remove(payload)
            self._send_json(200, {"ok": True, "removed": removed, "total": len(CONTROLLER.proxy_manager.entries)})
        else:
            self._send_json(404, {"ok": False, "error": "Unknown endpoint"})


def _autostart_cfg():
    """Auto-restart se pehle wahi config se launcher start karo jo restart
    se pehle chal raha tha (app.py ka watchdog RESTART_HOOK se config
    save karata hai). Warna fresh manual --autostart par defaults use ho."""
    if os.environ.get("ESHU_AUTO_RESTART"):
        p = os.path.join(BASE_DIR, "auto_restart_cfg.json")
        try:
            if os.path.exists(p):
                with open(p, encoding="utf-8") as f:
                    cfg = json.load(f)
                if isinstance(cfg, dict) and cfg:
                    return cfg
        except Exception:
            pass
    return {
        "map_code": CONTROLLER.map_code,
        "rejoin_delay": CONTROLLER.rejoin_delay,
        "max_matches": CONTROLLER.max_matches,
        "lifetime": CONTROLLER.lifetime,
    }


def main():
    env = detect_environment()
    parser = argparse.ArgumentParser(description="ESHU CODEX Web UI")
    parser.add_argument("--host", default=os.environ.get("HOST") or ("0.0.0.0" if env == "Railway" else "127.0.0.1"))
    parser.add_argument("--port", type=int, default=int(os.environ.get("PORT") or "8765"))
    parser.add_argument("--autostart", action="store_true")
    parser.add_argument("--no-browser", action="store_true")
    args = parser.parse_args()

    sys.stdout = LogCapture(sys.stdout, CONTROLLER)
    sys.stderr = LogCapture(sys.stderr, CONTROLLER)
    CONTROLLER.proxy_manager.start_monitor()

    if os.environ.get("ESHU_AUTO_RESTART"):
        CONTROLLER.push_log(
            "[i] Console AUTO-RESTART hua ('no UDP server received' 3+ baar) "
            "— accounts.json se accounts wapas load ho rahe hain…")

    if (args.autostart or os.environ.get("ESHU_AUTO_RESTART")) and CONTROLLER.accounts:
        CONTROLLER.start(_autostart_cfg())

    server = ReusableThreadingHTTPServer((args.host, args.port), UIHandler)
    print(f"[+] Environment: {env} | uvloop: {'ON' if HAS_UVLOOP else 'OFF'}")
    print(f"[+] Local URL: http://127.0.0.1:{args.port} (bind={args.host}:{args.port})")
    print(f"[+] Remote access via SSH tunnel: ssh -L {args.port}:127.0.0.1:{args.port} user@your-vps-ip")

    if not args.no_browser and env in ("Windows", "macOS", "Linux Desktop"):
        threading.Timer(0.6, lambda: webbrowser.open(f"http://127.0.0.1:{args.port}")).start()

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        CONTROLLER.stop()
        server.shutdown()


if __name__ == "__main__":
    main()
