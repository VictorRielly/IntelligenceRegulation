#!/usr/bin/env python3
"""6-pass alternating 8B stream A/B for the composed bundle (`of1+r81` vs `of0+r80`) on `agy/bundle-of1-r81` (`408731023`)."""
import hashlib
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
RAW = HERE / "raw"
ROOT = Path("/Users/victorrielly/IntelligenceRegulation")
WT = ROOT / ".agy-worktrees/bundle-of1-r81"
GUARD = str(ROOT / "scripts/zk60_resource_guard.py")
BIN = WT / "ops/zkp-mvp/gpu-metal/hashline/target/release/deps/hashline-3d9865ecb39520d2"
BIN_SHA = "ef8aea26eb0b1d850c6305702abee4bf7bf8b95c17778fa4ce1ec5601ef5ff53"
TEST = "private_block::run::fork::tests::a22::a22_stream_ab"
ENV = {
    "HL_GPU": "1",
    "HL_GPU_REQUIRED": "1",
    "HL_PB_ORACLE": "0",
    "HL_METAL_TIMING": "0",
    "HL_D55_PROFILE": "W16R2_8B_T128_H24",
    "HL_D55_L": "32",
    "HL_D55_WORKERS": "6",
    "HL_A19_BUDGET_GIB": "32",
    "HL_D55_AB_ALTERNATE": "1",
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
NEED_GIB, CAP_GIB = "80", "110"


def sha(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for c in iter(lambda: f.read(1 << 20), b""):
            h.update(c)
    return h.hexdigest()


def out(cmd):
    return subprocess.run(cmd, capture_output=True, text=True).stdout


def main() -> int:
    label = sys.argv[1] if len(sys.argv) > 1 else "of1r81_vs_base"
    arms = sys.argv[2] if len(sys.argv) > 2 else "serve8+lanes2+ba1+frs1+sf1+of0+r80,serve8+lanes2+ba1+frs1+sf1+of1+r81"
    passes = sys.argv[3] if len(sys.argv) > 3 else "6"
    max_secs = sys.argv[4] if len(sys.argv) > 4 else "1800"
    RAW.mkdir(parents=True, exist_ok=True)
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
    env = os.environ.copy()
    for k in STRIP:
        env.pop(k, None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env.update(ENV)
    env["HL_A22_AB"] = arms
    env["HL_A22_AB_PASSES"] = passes
    pre = RAW / f"{label}.status_pre.txt"
    pre.write_text(
        f"{time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}\nbinary {BIN} sha256 {got}\narms {arms}\npasses {passes}\n"
        f"env {ENV}\n--- guard status ---\n{out([sys.executable, '-B', GUARD, 'status'])}"
        f"--- sysctl -n vm.loadavg ---\n{out(['sysctl', '-n', 'vm.loadavg'])}"
        f"--- pgrep -fl ds4-bench ---\n{out(['pgrep', '-fl', 'ds4-bench']) or '(none)'}\n"
    )
    log, gj, done = RAW / f"{label}.log", RAW / f"{label}.guard.json", RAW / f"{label}.done"
    for p in (log, gj, done):
        p.unlink(missing_ok=True)
    cmd = [
        sys.executable, "-B", GUARD, "run",
        "--class", "gpu", "--label", f"agy-bundle-8b-{label}",
        "--need-gib", NEED_GIB, "--cap-gib", CAP_GIB,
        "--max-secs", max_secs, "--wait-secs", "3600",
        "--log", str(log), "--done", str(done), "--result-json", str(gj),
        "--", str(BIN), "--ignored", "--exact", "--nocapture", TEST,
    ]
    print(f"[{time.strftime('%H:%M:%S')}] launching {label}: {arms} ({passes} passes)", flush=True)
    cp = subprocess.run(cmd, env=env, stdin=subprocess.DEVNULL)
    with pre.open("a") as f:
        f.write(
            f"--- after the run, {time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())} ---\n"
            f"loadavg {out(['sysctl', '-n', 'vm.loadavg'])}"
            f"ds4-bench {out(['pgrep', '-fl', 'ds4-bench']) or '(none)'}\n"
        )
    print(f"[{time.strftime('%H:%M:%S')}] {label} guard exit {cp.returncode}", flush=True)
    return cp.returncode


if __name__ == "__main__":
    sys.exit(main())
