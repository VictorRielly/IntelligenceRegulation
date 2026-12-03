"""Run paired serial measurements, preserving admission and all completed native windows."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

from read_serial import summarize


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def read(path):
    return json.loads(path.read_bytes())


def run_window(root, profile, record, helper, env):
    if record.exists():
        old = read(record)
        if old["profile"] != profile or old["revision"] != read(root / "source-manifest.json")["revision"]:
            raise ValueError("Existing run describes another revision or profile")
        return old
    study = root / "study"
    attempts = []
    for trial in range(3):
        before = set(study.glob(profile + "-*"))
        proc = subprocess.run([sys.executable, "-B", helper, root, profile], env=env)
        output, = set(study.glob(profile + "-*")) - before
        if proc.returncode:
            if "outside contention" not in (output / "run.log").read_text(errors="replace").lower() or trial == 2:
                proc.check_returncode()
            guard = read(output / "guard.json")
            attempts.append(dict(guard=guard["run_id"], run=output.name, reason="outside contention"))
            continue
        result = dict(profile=profile, revision=read(root / "source-manifest.json")["revision"], run=output.name,
                      guard=read(output / "guard.json")["run_id"], excluded=attempts)
        save(record, result)
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parent", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("profile", choices=("J", "J31", "W16R2"))
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    repo = Path(os.environ.get("D100_REPO", Path.cwd())).resolve()
    helper = repo / "results/zk60_astra_d101_20261202/reproduce/measure_window.py"
    env = dict(os.environ, D100_REPO=str(repo), ZK60_GUARD_VRAM_CAP_MIB="32768")
    out = args.out.resolve()
    out.mkdir(parents=True, mode=0o700, exist_ok=True)
    rows = []
    for i, variant in enumerate(("parent", "candidate", "candidate", "parent"), 1):
        root = getattr(args, variant).resolve()
        stem = f"{args.profile}-{i}-{variant}"
        record = run_window(root, args.profile, out / (stem + "-native.json"), helper, env)
        row = summarize(root / "study" / record["run"], args.profile, variant)
        assert row["admission"]["guard"]["run_id"] == record["guard"]
        row.update(revision=record["revision"], order=i, excluded=record["excluded"])
        save(out / (stem + ".json"), row)
        rows.append(row)
        print(stem, record["guard"], row["sides"]["prove"]["medians"], flush=True)
    assert len({x["admission"]["guard"]["run_id"] for x in rows}) == 4
    save(out / (args.profile + "-results.json"), rows)


if __name__ == "__main__":
    main()
