"""Separate256MiB-bounded worker; the live qualified183/184remain unchanged."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import threading

from d78_blake3_primitive184 import Blake3Primitive
from d78_public_transcript186 import require

HERE = Path(__file__).resolve().parent
OUT = HERE / "d78-large-identity359"
BINARY = HERE / "d78-blake3-356/worker"


class LargeBlake3Primitive(Blake3Primitive):
    def __init__(self, *, preparing=False):
        require(type(preparing) is bool, "fixed worker preparation flag")
        metadata = json.loads((BINARY.parent / "binary.json").read_text())
        require(BINARY.is_file() and not BINARY.is_symlink() and hashlib.sha256(BINARY.read_bytes()).hexdigest() == metadata["sha256"], "larger worker binary pin")
        build = json.loads((OUT / "build.guard.json").read_text())
        require(build["exit"] == build["child_rc"] == 0 and not build["guard_killed"], "larger worker actual guarded build required")
        require(metadata["source_sha256"] == hashlib.sha256((HERE / "d78_blake3_worker356.rs").read_bytes()).hexdigest(), "larger worker source pin")
        if not preparing:
            qualification = json.loads((OUT / "primitive.qualification.json").read_text())
            require(qualification["status"] == "SAME_BLAKE3_PRIMITIVE_256MIB_BOUND_KNOWN_ANSWERS_AND_STREAMING_PASS" and qualification["binary_sha256"] == metadata["sha256"], "larger primitive qualification required")
        self.process = subprocess.Popen([str(BINARY)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0)
        self.lock = threading.Lock()

    def hash_chunks(self, chunks, total, *, key=None, context=None, length=32):
        require(type(total) is int and 0 <= total <= 256 << 20, "larger BLAKE3 input length")
        require(type(length) is int and 1 <= length <= 1024, "larger BLAKE3 output length")
        require(key is None or context is None, "larger BLAKE3 modes are exclusive")
        mode, parameter = 0, b""
        if key is not None:
            require(type(key) is bytes and len(key) == 32, "larger BLAKE3 key")
            mode, parameter = 1, key
        if context is not None:
            require(type(context) is str, "larger BLAKE3 context")
            mode, parameter = 2, context.encode("utf-8")
            require(1 <= len(parameter) <= 256, "larger BLAKE3 context length")
        with self.lock:
            require(self.process is not None, "larger BLAKE3 primitive is closed")
            try:
                self._write(struct.pack("<BHQH", mode, len(parameter), total, length) + parameter)
                sent = 0
                for chunk in chunks:
                    require(isinstance(chunk, (bytes, bytearray, memoryview)), "larger BLAKE3 byte chunk")
                    sent += len(chunk)
                    require(sent <= total, "larger BLAKE3 excess chunks")
                    self._write(chunk)
                require(sent == total, "larger BLAKE3 missing chunks")
                answer = bytearray()
                while len(answer) < length:
                    chunk = self.process.stdout.read(length - len(answer))
                    require(bool(chunk), "larger BLAKE3 primitive stopped")
                    answer.extend(chunk)
                return bytes(answer)
            except BaseException:
                self.close()
                raise
