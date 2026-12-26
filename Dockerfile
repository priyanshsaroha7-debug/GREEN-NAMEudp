FROM python:3.12-slim

WORKDIR /app
COPY . .

RUN [ -f requirements.txt ] && pip install --no-cache-dir -r requirements.txt || true

ENV PORT=8765
ENV CRAFTLAND_USER=admin
ENV CRAFTLAND_PASS=craftland123

EXPOSE 8765
CMD ["sh", "-c", "python3 -u ui_server.py --host 0.0.0.0 --port ${PORT:-8765}"]
