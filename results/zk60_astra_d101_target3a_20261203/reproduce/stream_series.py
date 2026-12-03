"""Compare the selected production stream schedule on both T3a observer trees."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from read_hosts import stream_observers


def read(p):
    return json.loads(p.read_bytes())


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def sha(p):
    with p.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def driver_for(root, tools, repo):
    fixture = root / "instrumented/ops/zkp-mvp/gpu-metal/hashline/src/private_block/d101_j31_stream.rs"
    exe = Path((root / "instrumented-test-bin").read_text().strip()).resolve(strict=True)
    dst = root / "stream-driver"
    if fixture.exists():
        if not dst.exists():
            subprocess.run([sys.executable, "-B", tools / "stage_stream_driver.py", exe, dst], check=True)
        info = read(dst / "driver.json")
        driver = dst / "j31.py"
        assert sha(exe) == info["binary_sha256"] and sha(driver) == info["adapted_driver_sha256"]
        return driver, True, info
    original = repo / "results/zk60_astra_d100_20261202/reproduce/runners/j31.py"
    assert sha(root / "j31.py") == sha(original)
    return root / "j31.py", False, dict(binary_sha256=sha(exe), driver_sha256=sha(original))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for field in ("parent", "candidate", "tools", "out"):
        p.add_argument(field, type=Path)
    p.add_argument("--schedule", choices=("off", "a", "ab"), required=True)
    args = p.parse_args()
    tools = args.tools.resolve()
    sys.path.insert(0, str(tools))
    from stream_result import stream_result
    from schedule_trace import schedule_trace
    repo = Path(os.environ.get("D100_REPO", Path.cwd())).resolve()
    out = args.out.resolve()
    out.mkdir(mode=0o700, parents=True, exist_ok=True)
    release, slots = {"off": (0, 0), "a": (1, 0), "ab": (1, 8)}[args.schedule]
    env = dict(os.environ, D100_REPO=str(repo), ASTRA_RELEASE_BEFORE_JOIN=str(release), ASTRA_FORK_SLOTS=str(slots))
    rows = []
    adapters = set()
    for i, variant in enumerate(("parent", "candidate", "candidate", "parent"), 1):
        root = getattr(args, variant).resolve()
        driver, switched, info = driver_for(root, tools, repo)
        adapters.add(switched)
        assert switched or not (release or slots)
        key = f"t3a-stream-{i}-{variant}"
        rejected = []
        for attempt in range(1, 4):
            trial = out / (key + f"-{attempt}")
            if not trial.exists():
                subprocess.run([sys.executable, "-B", tools / "quiet_command.py", "--out", trial, "--label", key,
                                "--", sys.executable, "-B", driver, "stream", trial], env=env)
            g = read(trial / "guard.json")
            if g["exit"] != 0:
                if attempt == 3 or "outside contention" not in (trial / "run.log").read_text(errors="replace").lower():
                    raise RuntimeError(f"Guard failed in {trial.name}: {g['run_id']}")
                rejected.append(dict(guard_id=g["run_id"], reason="outside contention"))
                continue
            row = stream_result(trial, repo)
            assert row["peak_rss_gib"] <= 64 and row["peak_gpu_gib"] <= 32
            if switched:
                row["schedule"] = schedule_trace(read(trial / "stream.events.json"), release, slots)
            row.update(setting=variant, order=i, rejected=rejected, revision=read(root / "source-manifest.json")["revision"],
                       schedule_setting=args.schedule, driver=info, host_outputs=stream_observers(trial, variant))
            save(out / (key + ".json"), row)
            rows.append(row)
            print(key, g["run_id"], row["windows"]["queue_to_last_proof"]["positions_per_second"], flush=True)
            break
    ids = [v for row in rows for v in row["receipt_ids"]]
    assert len(adapters) == 1 and len(ids) == len(set(ids)) == 32
    save(out / "stream-results.json", rows)


if __name__ == "__main__":
    main()
