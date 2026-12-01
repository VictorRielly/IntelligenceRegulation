"""Standard BLAKE3 only; protocol/field/schedule replay remains in Python."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import threading

HERE = Path(__file__).resolve().parent


class Blake3Primitive:
    def __init__(self, *, prepared_binary=None):
        # A preparation probe can select its freshly built local binary.
        # Normal gate use verifies the completed probe's pinned fixed path.
        binary = HERE / "d78-blake3-probe183/worker"
        if prepared_binary is None:
            report = json.loads((HERE / "D78_BLAKE3_PRIMITIVE_183.json").read_text())
            if report["status"] != "STANDARD_BLAKE3_KNOWN_ANSWERS_AND_STREAMING_PASS":
                raise ValueError("BLAKE3 primitive is not qualified")
            if hashlib.sha256(binary.read_bytes()).hexdigest() != report["binary_sha256"]:
                raise ValueError("BLAKE3 primitive binary digest")
        else:
            if Path(prepared_binary).absolute() != binary:
                raise ValueError("preparation binary must have the fixed local path")
        self.process = subprocess.Popen([str(binary)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,bufsize=0)
        self.lock = threading.Lock()

    def close(self):
        if self.process is not None:
            child, self.process = self.process, None
            child.stdin.close()
            try:
                child.wait(timeout=3)
            except subprocess.TimeoutExpired:
                child.kill()
                child.wait(timeout=3)
            child.stdout.close()
            child.stderr.close()

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()

    def hash(self, data, *, key=None, context=None, length=32):
        return self.hash_chunks([data],len(data),key=key,context=context,length=length)

    def hash_chunks(self, chunks, total, *, key=None, context=None, length=32):
        if type(total) is not int or not 0 <= total <= 128 << 20:
            raise ValueError("BLAKE3 input length")
        if type(length) is not int or not 1 <= length <= 1024:
            raise ValueError("BLAKE3 output length")
        if key is not None and context is not None:
            raise ValueError("BLAKE3 modes are exclusive")
        mode, parameter = 0, b""
        if key is not None:
            if type(key) is not bytes or len(key) != 32:
                raise ValueError("BLAKE3 key")
            mode, parameter = 1, key
        if context is not None:
            if type(context) is not str:
                raise ValueError("BLAKE3 context")
            mode, parameter = 2, context.encode("utf-8")
            if not 1 <= len(parameter) <= 256:
                raise ValueError("BLAKE3 context length")
        with self.lock:
            if self.process is None:
                raise ValueError("BLAKE3 primitive is closed")
            try:
                self._write(struct.pack("<BHQH",mode,len(parameter),total,length)+parameter)
                sent = 0
                for chunk in chunks:
                    if not isinstance(chunk,(bytes,bytearray,memoryview)):
                        raise ValueError("BLAKE3 byte chunk")
                    sent += len(chunk)
                    if sent > total:
                        raise ValueError("BLAKE3 excess byte chunks")
                    self._write(chunk)
                if sent != total:
                    raise ValueError("BLAKE3 missing byte chunks")
                result = bytearray()
                while len(result) < length:
                    chunk = self.process.stdout.read(length-len(result))
                    if not chunk:
                        raise ValueError("BLAKE3 primitive stopped")
                    result.extend(chunk)
                return bytes(result)
            except BaseException:
                self.close()
                raise

    def _write(self, data):
        # Unbuffered pipe writes may be short for a large public receipt.
        view = memoryview(data)
        while view:
            written = self.process.stdin.write(view)
            if not written:
                raise ValueError("BLAKE3 primitive input pipe stopped")
            view = view[written:]
