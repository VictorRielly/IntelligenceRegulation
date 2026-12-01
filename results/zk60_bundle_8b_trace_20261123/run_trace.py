#!/usr/bin/env python3
"""One traced pass of the W16R2_8B stream (serve8+lanes2+ba1+frs1+sf1+of1+r81) on 408731023 with HL_A27_GPU_TRACE on."""
import hashlib
import lzma
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
RAW = HERE / "raw"
TRACES = RAW / "traces"
ROOT = Path("/Users/victorrielly/IntelligenceRegulation")
WT = ROOT / ".agy-worktrees/bundle-of1-r81"
GUARD = str(ROOT / "scripts/zk60_resource_guard.py")
BIN = WT / "ops/zkp-mvp/gpu-metal/hashline/target/release/deps/hashline-3d9865ecb39520d2"
BIN_SHA = "ef8aea26eb0b1d850c6305702abee4bf7bf8b95c17778fa4ce1ec5601ef5ff53"
TEST = "private_block::run::fork::tests::a22::a22_stream_ab"
ARM = "serve8+lanes2+ba1+frs1+sf1+of1+r81"
ENV = {
    "HL_GPU": "1",
    "HL_GPU_REQUIRED": "1",
    "HL_PB_ORACLE": "0",
    "HL_METAL_TIMING": "0",
    "HL_D55_PROFILE": "W16R2_8B_T128_H24",
    "HL_D55_L": "32",
    "HL_D55_WORKERS": "6",
    "HL_A19_BUDGET_GIB": "32",
    "HL_D55_AB_ALTERNATE": "0",
    "HL_A22_AB": ARM,
    "HL_A22_AB_PASSES": "1",
}
STRIP = (
    "ZK60_GUARD_POLL_SECS",
    "HL_D55_AHEAD",
    "HL_A27_GPU_TRACE",
    "HL_A35_BOUNDS_AHEAD",
    "HL_METAL_FUSED_RS",
    "HL_METAL_SPARSE_FOLD",
    "HL_METAL_SPARSE_FOLD_REG8",
    "HL_METAL_OPEN_FAST",
    "HL_METAL_OPEN_SKIP_TABLES",
    "HL_METAL_OPEN_HOST_GATHER",
    "HL_METAL_BATCH_TAIL_US",
    "HL_METAL_TAIL_BUDGET_US",
    "HL_METAL_QUEUES",
    "HL_METAL_SPIN_US",
    "HL_A36_CORE_AHEAD",
)


def sha(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for c in iter(lambda: f.read(1 << 20), b""):
            h.update(c)
    return h.hexdigest()


def out(cmd):
    return subprocess.run(cmd, capture_output=True, text=True).stdout


def main() -> int:
    label = "trace_of1r81"
    RAW.mkdir(parents=True, exist_ok=True)
    TRACES.mkdir(parents=True, exist_ok=True)
    if Path("/tmp/HOLD").exists():
        print("ABORT: /tmp/HOLD exists")
        return 99
    if subprocess.run(["pgrep", "-f", "[d]s4-bench"], capture_output=True).returncode == 0:
        print("ABORT: ds4-bench is running")
        return 97
    got = sha(BIN)
    if got != BIN_SHA:
        print(f"ABORT: binary SHA mismatch: {got}")
        return 98
    for old in TRACES.glob(f"{label}.*.tsv*"):
        old.unlink()
    env = os.environ.copy()
    for k in STRIP:
        env.pop(k, None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env.update(ENV)
    trace_prefix = str(TRACES / label)
    env["HL_A27_GPU_TRACE"] = trace_prefix
    pre = RAW / f"{label}.status_pre.txt"
    pre.write_text(
        f"{time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}\nbinary {BIN} sha256 {got}\n"
        f"arm {ARM}\npasses 1\ntrace_prefix {trace_prefix}\nenv {ENV}\n"
        f"--- guard status ---\n{out([sys.executable, '-B', GUARD, 'status'])}"
        f"--- sysctl -n vm.loadavg ---\n{out(['sysctl', '-n', 'vm.loadavg'])}"
        f"--- pgrep -fl ds4-bench ---\n{out(['pgrep', '-fl', 'ds4-bench']) or '(none)'}\n"
    )
    log, gj, done = RAW / f"{label}.log", RAW / f"{label}.guard.json", RAW / f"{label}.done"
    for p in (log, gj, done):
        p.unlink(missing_ok=True)
    cmd = [
        sys.executable, "-B", GUARD, "run",
        "--class", "gpu", "--label", f"agy-bundle-8b-{label}",
        "--need-gib", "80", "--cap-gib", "110",
        "--max-secs", "600", "--wait-secs", "3600",
        "--log", str(log), "--done", str(done), "--result-json", str(gj),
        "--", str(BIN), "--ignored", "--exact", "--nocapture", TEST,
    ]
    print(f"[{time.strftime('%H:%M:%S')}] launching 1-pass traced 8B run: {ARM}", flush=True)
    cp = subprocess.run(cmd, env=env, stdin=subprocess.DEVNULL)
    with pre.open("a") as f:
        f.write(
            f"--- after the run, {time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())} ---\n"
            f"loadavg {out(['sysctl', '-n', 'vm.loadavg'])}"
            f"ds4-bench {out(['pgrep', '-fl', 'ds4-bench']) or '(none)'}\n"
        )
    print(f"[{time.strftime('%H:%M:%S')}] guard exit {cp.returncode}", flush=True)
    if cp.returncode != 0:
        return cp.returncode
    # xz-compress trace TSV(s) with round-trip check
    for tsv in sorted(TRACES.glob(f"{label}.*.tsv")):
        data = tsv.read_bytes()
        xz = tsv.with_name(tsv.name + ".xz")
        xz.write_bytes(lzma.compress(data, preset=6))
        assert lzma.decompress(xz.read_bytes()) == data, f"xz roundtrip failed for {tsv}"
        tsv.unlink()
        print(f"TRACE {xz.name}: {len(data)} -> {xz.stat().st_size} B, lines={data.count(chr(10).encode())}, sha256={sha(xz)}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
