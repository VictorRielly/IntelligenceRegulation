#!/usr/bin/env python3
"""Write adapter.json for N lanes (env CLAUDE_8B_LANES), as qualify_stage2_8b.py does, from the rebuilt binaries.

usage: make_adapter.py PATCHED_GPU_METAL_DIR PROVER_BIN GUEST_BIN PROVER_EXPORT GUEST_EXPORT PROFILE_JSON OUT
max_receipt_bytes is the 36-segment size measured by the two-lane qualification (823958512)."""
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import d86_8b_workload as w

src, pbin, gbin, pexp, gexp, prof, out = map(Path, sys.argv[1:8])

def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for c in iter(lambda: f.read(4 << 20), b''):
            h.update(c)
    return h.hexdigest()

h = hashlib.sha256()
for rel in sorted(p.relative_to(src).as_posix() for p in src.rglob('*.rs')):
    h.update(f"{rel}:{sha(src / rel)}\n".encode())
pr = json.loads(prof.read_text())
adapter = {
    "block_profile": w.BLOCK, "run_profile": pr["run_profile"], "protocol": "D55",
    "receipt_label": "benchmark-only, verifier not reviewed",
    "schedule": w.SCHEDULE, "endpoint": w.ENDPOINT, "source_export_sha256": w.PROFILE_SHA,
    "endpoint_sha256": w.admission()["endpoint_sha256"],
    "trained_statement_identity": pr["trained_statement_identity"],
    "token_profile_digest": pr["token_profile_digest"],
    "native_source_sha256": h.hexdigest(), "max_receipt_bytes": 823958512,
    "segment_names": [f"segment-{i:03d}.bin" for i in range(36)],
    "prover": {"path": str(pbin.resolve()), "sha256": sha(pbin), "export": str(pexp.resolve())},
    "guest": {"path": str(gbin.resolve()), "sha256": sha(gbin), "export": str(gexp.resolve())},
}
out.write_text(json.dumps(adapter, indent=2) + "\n")
print(sha(out))
