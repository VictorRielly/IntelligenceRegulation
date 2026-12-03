"""Attach a prior admitted baseline after matching the complete native and fixed-control sources."""
import argparse
import hashlib
import json
from pathlib import Path

def read(p):
    return json.loads(p.read_bytes())

def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def reuse(old, new):
    before, after = [read(p / "source-manifest.json") for p in (old, new)]
    for key in ("native_sha256", "resident_sha256"):
        assert before[key] == after[key]
    assert before["reference"]["source_sha256"] == after["reference"]["source_sha256"]
    opts = [read(p / "fixed-coin-source-manifest.json")["controls"] for p in (old, new)]
    assert opts[0] == opts[1]
    assert read(old / "refusal-source-manifest.json") == read(new / "refusal-source-manifest.json")
    controls = (old / "positive-controls").resolve(strict=True)
    records = read(controls / "ordered-frames.json")
    guards = {}
    for op in ("build", "compute"):
        g = read(controls / (op + ".guard.json"))
        assert g["exit"] == 0 and not any(g.get(k) for k in ("guard_killed","refused","guard_error","gpu_telemetry_lost","gpu_drain_failed","stragglers_killed","hard_killed"))
        guards[op] = g["run_id"]
    for n in (3, 8):
        b=read(controls / f"bin-{n}.json")
        assert sha(Path(b["path"])) == b["sha256"]
    for k, tag in (("W16R2","legacy"),("/1","v1"),("/2","v2"),("J","joint"),("J31","j31")):
        data=records[k]
        assert data["honest_verified"] and len(data["frames"]) == (34 if k=="J31" else 28) and len(data["refusals"]) == 3
        assert sum(sha(x) == data["native_log_sha256"] for x in controls.glob(tag + "-*/native.log")) == 1
    (new / "positive-controls").symlink_to(controls)
    (new / "reuse.json").write_text(json.dumps(dict(previous_revision=before["revision"],requested_revision=after["revision"],
        native_sha256=after["native_sha256"],guards=guards,ordered_sha256=sha(controls/"ordered-frames.json")),indent=2)+"\n")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("old",type=Path)
    parser.add_argument("new",type=Path)
    args=parser.parse_args()
    reuse(args.old, args.new)
