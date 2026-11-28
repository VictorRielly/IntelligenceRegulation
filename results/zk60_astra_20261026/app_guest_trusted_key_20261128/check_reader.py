"""Rebuild the guest archive and verify an actual pilot using a separately supplied key."""
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / "app_composed_native_20261122"
sys.path.insert(0, str(PRIOR))
from package_reader import package, source_files

ARCHIVE = HERE / "w16r2-guest-source-keyfile.tar.gz"
EXPECTED_SHA = "559809b36d2555f852ad3dc7ac4670335bef04520e02092780b39b34260c3e1b"
OLD_SHA = "df6f1ceead22165be82c2cbff456e6459ff9eb943539e7760d1d8377faac9d57"
SAMPLE = PRIOR / "qualification-20261125T070919.014403Z"


def unpack(raw, destination=None):
    names = {p.as_posix() for p in source_files()}
    digests = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as archive:
        for member in archive:
            assert member.isfile() and member.name in names and member.name not in digests
            data = archive.extractfile(member).read()
            digests[member.name] = hashlib.sha256(data).hexdigest()
            if destination:
                path = destination / member.name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
    assert digests.keys() == names
    return digests


def check():
    raw = ARCHIVE.read_bytes()
    rebuilt, report = package()
    assert raw == rebuilt and hashlib.sha256(raw).hexdigest() == EXPECTED_SHA == report["sha256"]
    old = (PRIOR / "w16r2-guest-source-12g.tar.gz").read_bytes()
    assert hashlib.sha256(old).hexdigest() == OLD_SHA
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        previous, current = unpack(old), unpack(raw, root)
        changed = sorted(k for k in current if previous[k] != current[k])
        assert changed == ["apps/proven-media/tools/verify_manifest.py"]
        absent = root / "absent"
        env = dict(os.environ, PM_REPO_ROOT=str(root), PM_PRIVATE_DIR=str(absent), PM_PUBLIC_DIR=str(absent))
        app = root / "apps/proven-media"
        key = SAMPLE / "publisher_public_key.json"
        manifest = SAMPLE / "manifest.json"
        public = json.loads((SAMPLE / "RESULT.json").read_bytes())["public_scratch"]
        hex_key = json.loads(key.read_bytes())["public_key"]
        command = [sys.executable, "-IB", str(app/"tools/verify_manifest.py"), str(manifest)]

        def invoke(flags, expected=0):
            run = subprocess.run([*command, *flags], cwd=app, env=env, capture_output=True, text=True, timeout=180)
            assert run.returncode == expected, run.stderr or run.stdout
            return json.loads(run.stdout)

        checks = {}
        for name, flags in [("signature", ["--signature-only"]), ("ledger", ["--public-dir", public, "--rehash"])]:
            from_file = invoke([*flags, "--public-key-file", str(key)])
            explicit = invoke([*flags, "--public-key", hex_key])
            assert from_file == explicit and from_file["accepted"] and all(from_file["checks"].values())
            assert not from_file.get("pending_anchor")
            checks[name] = len(from_file["checks"])
        wrong = PRIOR / "qualification-20261124T082610.220713Z/publisher_public_key.json"
        refused = invoke(["--signature-only", "--public-key-file", str(wrong)], 1)
        assert not refused["accepted"] and not refused["checks"]["issuer_key"] and not absent.exists()
    return {**report, "previous_archive_sha256":OLD_SHA, "changed_members":changed, "rebuild_byte_identical":True,
            "signature_and_ledger_results_match_hex":True, "checks":checks, "different_publisher_refused":True,
            "source_pilot":SAMPLE.name, "new_native_verifier_runs":0}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(check(), indent=2))
