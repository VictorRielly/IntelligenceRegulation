"""Synchronous bounded calls to an owned child; no automatic restart/replay."""
import json
import os
from pathlib import Path
import queue
import select
import subprocess
import threading
import time
import uuid

B = Path(__file__).resolve().parent


class WriterFailed(RuntimeError):
    pass


class Client:
    def __init__(self, python, root, log, *, timeout=600, export=None):
        self.lock = threading.Lock()
        self.buffer = b''
        self.closed = False
        self.log = open(log, 'xb')
        os.chmod(log, 0o600)
        argv = [python, '-B', str(B / 'pipe_worker.py'), '--root', str(root)]
        if export is not None:
            argv.extend(['--export', str(export)])
        self.process = subprocess.Popen(argv,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self.log, close_fds=True)
        try:
            self.ready = self._read(timeout)
            if self.ready.get('event') != 'ready':
                raise WriterFailed('resident writer did not become ready')
        except BaseException:
            self.close()
            raise

    def _read(self, timeout):
        deadline = time.monotonic() + timeout
        while b'\n' not in self.buffer:
            if len(self.buffer) > 8192:
                raise WriterFailed('resident writer reply exceeds limit')
            left = deadline - time.monotonic()
            if left <= 0 or not select.select([self.process.stdout], [], [], left)[0]:
                raise WriterFailed('resident writer timed out')
            raw = os.read(self.process.stdout.fileno(), 8193)
            if not raw:
                raise WriterFailed('resident writer ended')
            self.buffer += raw
        line, self.buffer = self.buffer.split(b'\n', 1)
        if len(line) > 8192:
            raise WriterFailed('resident writer reply exceeds limit')
        try:
            value = json.loads(line)
        except ValueError as exc:
            raise WriterFailed('invalid resident writer reply') from exc
        if not isinstance(value, dict):
            raise WriterFailed('invalid resident writer reply')
        return value

    def call(self, op, source, output, timeout=600):
        with self.lock:
            if self.closed or self.process.poll() is not None:
                raise WriterFailed('resident writer is unavailable')
            request_id = uuid.uuid4().hex
            raw = (json.dumps({'id': request_id, 'op': op, 'input': str(source), 'output': str(output)}) + '\n').encode()
            if len(raw) > 8192:
                raise WriterFailed('resident writer request exceeds limit')
            try:
                self.process.stdin.write(raw)
                self.process.stdin.flush()
                reply = self._read(timeout)
                if reply.get('event') != 'served' or reply.get('id') != request_id:
                    raise WriterFailed('resident writer reply does not match request')
            except (OSError, WriterFailed):
                self.close()
                raise WriterFailed('resident writer request failed; no retry') from None
            if reply.get('ok') is not True:
                raise WriterFailed('resident writer refused request')
            return reply

    def close(self):
        if self.closed:
            return
        self.closed = True
        try:
            self.process.stdin.close()
            self.process.wait(timeout=20)
        except (OSError, subprocess.TimeoutExpired):
            # Only this Client's directly owned child, never a resource guard.
            self.process.terminate()
            try:
                self.process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait(timeout=5)
        finally:
            self.process.stdout.close()
            self.log.close()


class Pool:
    def __init__(self, python, root, logs, count=2, *, export=None):
        self.clients = []
        self.available = queue.Queue(maxsize=count)
        try:
            for index in range(count):
                client = Client(python, root, logs / f'writer-{index}.stderr', export=export)
                self.clients.append(client)
                self.available.put(client)
        except BaseException:
            self.close()
            raise

    def write(self, source, output, timeout=600):
        started = time.monotonic()
        try:
            client = self.available.get(timeout=timeout)
        except queue.Empty:
            raise WriterFailed('resident writer queue timed out') from None
        queued = time.monotonic() - started
        try:
            result = client.call('write', source, output, timeout=max(0.001, timeout-queued))
            return result, queued
        finally:
            self.available.put(client)

    def close(self):
        for client in self.clients:
            client.close()
