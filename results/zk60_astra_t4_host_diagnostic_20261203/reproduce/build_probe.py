"""Guarded build of one observed trained Metal example in an isolated Cargo target."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from stage_probe import inventory, NATIVE

def read(path):
    return json.loads(path.read_bytes())

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def build(original, staged, output, arm):
    if not os.environ.get("ZK60_GUARD_RUN_ID"):
        raise RuntimeError("Expected shared build guard")
    source = staged / arm
    source_record = read(staged / "sources.json")[arm]
    assert inventory(source) == source_record["after"]
    spec = importlib.util.spec_from_file_location("t4_example", original / arm / "build.py")
    builder = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(builder)
    draft = output / "stage"
    draft.mkdir()
    (draft/"instrumented").symlink_to(source, target_is_directory=True)
    (draft/"reference").symlink_to(original / arm / "reference", target_is_directory=True)
    example = output / "example"
    example.mkdir()
    evidence = builder.example_sources(draft, "instrumented", example)
    crate = example / NATIVE / "hashline"
    target = output / "target"
    env = {k: v for k,v in os.environ.items() if not k.startswith(("HL_", "RUSTFLAGS", "DYLD_"))}
    env.update(CARGO_NET_OFFLINE="true", CARGO_INCREMENTAL="0")
    args = ["cargo", "build", "--manifest-path", str(crate/"Cargo.toml"), "--release", "--offline",
            "--locked", "--no-default-features", "--target-dir", str(target), "-j", "3",
            "--features", "gpu-metal", "--example", "zk60_classify"]
    subprocess.run(args, cwd=crate, env=env, check=True)
    binary = target / "release/examples/zk60_classify"
    compiler = subprocess.check_output(["rustc","--version","--verbose"], text=True)
    evidence.update(arm=arm,guard=os.environ["ZK60_GUARD_RUN_ID"],revision=source_record["revision"],
                    before=source_record["before"],after=source_record["after"],binary_sha256=sha(binary),
                    bytes=binary.stat().st_size,compiler=compiler)
    (output/"build.json").write_text(json.dumps(evidence, indent=2)+"\n")

def main():
    par = argparse.ArgumentParser(description=__doc__)
    par.add_argument("original", type=Path)
    par.add_argument("stage", type=Path)
    par.add_argument("out", type=Path)
    par.add_argument("arm", choices=("parent","candidate"))
    par.add_argument("--leaf", action="store_true")
    a = par.parse_args()
    original,stage,out = (p.resolve() for p in (a.original,a.stage,a.out))
    if a.leaf:
        build(original,stage,out,a.arm)
        return
    out.mkdir(mode=0o700,parents=True,exist_ok=False)
    repo = Path.cwd()
    env = dict(os.environ,D100_REPO=str(repo),ZK60_GUARD_HISTORY=str(out/"history.jsonl"))
    cmd = [sys.executable,"-B",str(Path(__file__).resolve()),str(original),str(stage),str(out),a.arm,"--leaf"]
    subprocess.run([sys.executable,repo/"scripts/zk60_resource_guard.py","run","--class","build",
                    "--label","t4-host-probe-"+a.arm,"--need-gib","12","--cap-gib","32",
                    "--wait-secs","300","--max-secs","3600","--result-json",out/"guard.json",
                    "--log",out/"build.log","--",*cmd],env=env,check=True)

if __name__=="__main__":
    main()
