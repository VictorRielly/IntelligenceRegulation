"""Score the 56 selected posts with all three installed integer policies under A29's CPU guard."""
import argparse
from collections import Counter, defaultdict
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LANE = HERE.parent
A29 = ROOT / "results/zk60_a29_uniform_calibration_20261110"
EXPORT = Path.home() / "zk60-artifacts/a29-uniform-calibration/export_u1"
WORK = Path.home() / "zk60-owner-private/astra-window-quality-20261128"
GUARD = ROOT / "scripts/zk60_resource_guard.py"
PROFILE = "9464388091d8095f8491f2990fde54e3b1f2b06f2a5c6ad1e72eff09cd4ce20a"
STAGES = ["input", *(f"layer_{i:02d}" for i in range(26)), "score"]
sys.path.insert(0, str(HERE))


def read(path):
    return json.loads(path.read_bytes())


def save(path, value):
    tmp = path.with_suffix(".writing")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def pin():
    return hashlib.sha256((sha(Path(__file__)) + sha(HERE / "inputs.py")).encode()).hexdigest()


def exact_model():
    sys.path[:0] = [str(A29), str(ROOT / "apps/proven-media")]
    import eval_stage
    from proven_media.w16r2_export import public_files

    files = dict(public_files(EXPORT, PROFILE))
    assert sha(Path(eval_stage.A.__file__)) == "cccd11846d0c1286b7b4a26fc9f3994a0c5a1ae00455fcb619a729d35d6afb3d"
    assert sha(Path(eval_stage.original.__file__)) == "63cde42ce44cd8cffd1d80f042de650994a4a60ac8a788928a85628dc6ee008d"
    return eval_stage, files


def verify_stage(directory, expected_rows):
    ready = read(directory / "ready.json")
    assert ready["items"] == expected_rows
    assert sha(directory / "residual.bin") == ready["residual_sha256"]
    assert sha(directory / "journal.jsonl") == ready["journal_sha256"]


def score(rows, record):
    grouped = defaultdict(list)
    controls = Counter()
    refused_windows = 0
    for row in rows:
        if row.get("control"):
            assert not row["stack_refused"]
            for name, expected in row["expected_margin"].items():
                head = row["heads"][name]
                assert not head["head_refused"] and head["margin_int"] == expected and head["flagged"] == (expected > 0)
            controls[row["category"]] += 1
            continue
        head = row["heads"]["refusal_free"]
        refused = row["stack_refused"] or head["head_refused"]
        refused_windows += refused
        assert head["flagged"] == (head["margin_int"] > 0)
        grouped[row["post"], row["category"]].append((row["chunk"], row["truth"], refused, head["flagged"]))
    assert dict(controls) == record["exact_reference_controls"] and len(grouped) == 56 * 3
    metrics = defaultdict(lambda: defaultdict(Counter))
    for (_, category), chunks in grouped.items():
        ordered = sorted(chunks)
        assert [c[0] for c in ordered] == list(range(len(ordered))) and len({c[1] for c in ordered}) == 1
        truth = {True: "positive", False: "negative", None: "unknown"}[ordered[0][1]]
        group = metrics[category][truth]
        group["posts"] += 1
        if any(c[2] for c in ordered):
            group["incomplete"] += 1
        else:
            flags = [c[3] for c in ordered]
            group["flagged" if any(flags) else "clear"] += 1
            group["flagged_first_chunk"] += int(flags[0])
            group["flagged_later_only"] += int(any(flags[1:]) and not flags[0])
            group["only_final_chunk_flagged"] += int(flags[-1] and not any(flags[:-1]) and len(flags) > 1)
    for category, expected in record["positive_posts_by_policy"].items():
        assert metrics[category]["positive"]["posts"] == expected
    return {"profile_sha256": PROFILE, "classifier_head": "refusal_free", "threshold": 0,
            "controls_matching_both_integer_margins": dict(controls), "refused_study_windows": refused_windows,
            "study_posts": 56, "study_policy_windows": 855, "numeric_decisions": metrics, "native_proofs": 0}


def leaf(stage):
    import numpy as np
    if not os.environ.get("ZK60_GUARD_JOB"):
        raise RuntimeError("A CPU stage must be launched through the resource guard")
    ev, files = exact_model()
    plan = read(WORK / "plan.json")
    assert plan["source_pin"] == pin() and plan["inputs"] == read(HERE / "PREFLIGHT.json")
    data = read(WORK / "rows.json")
    ids = np.load(WORK / "ids.npy", allow_pickle=False)
    assert hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest() == plan["inputs"]["rows_sha256"]
    assert hashlib.sha256(ids.tobytes()).hexdigest() == plan["inputs"]["all_prompt_ids_sha256"]
    assert ids.shape == (len(data), 128) and ids.dtype == np.dtype("<i8")
    offsets = np.arange(len(data) + 1, dtype=np.int64) * 128
    directory = WORK / stage
    index = STAGES.index(stage)
    previous = WORK / STAGES[index-1] if index else None
    if previous:
        verify_stage(previous, len(data))
    tables = EXPORT / "token_io"
    if stage == "score":
        for name in ("classifier.json", "margin_int16.bin"):
            assert sha(tables / name) == files[Path("token_io") / name]
        for name in STAGES[1:-1]:
            assert sha(WORK / name / "journal.jsonl") == read(WORK / name / "ready.json")["journal_sha256"]
        verdicts = ev.original.score_final(WORK, data, offsets, tables)
        save(WORK / "scores.json", score(verdicts, plan["inputs"]))
        return
    model = None
    if index:
        model = ev.A.load_model(EXPORT, index-1, verify=True, cache=True)
    else:
        assert sha(tables / "embedding_int16.bin") == files[Path("token_io/embedding_int16.bin")]
    done = ev.original.execute_layer(directory, previous / "residual.bin" if previous else None,
                                     data, offsets, ids.ravel(), model, tables / "embedding_int16.bin" if not index else None,
                                     time.time() + 1800)
    if not done:
        raise SystemExit(3)
    verify_stage(directory, len(data))


def launch():
    import numpy as np
    from inputs import inputs

    assert sha(GUARD) == "ed8b5b38660c88f723be8c0293f48b6a38f54099d143f37ea2fcf9be4b410f17"
    assert WORK.parent.is_dir() and not WORK.is_symlink()
    WORK.mkdir(mode=0o700, exist_ok=True)
    with (WORK / "controller.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        rows, ids, record = inputs()
        assert record == read(HERE / "PREFLIGHT.json")
        plan = {"source_pin": pin(), "inputs": record}
        if (WORK / "plan.json").exists():
            assert read(WORK / "plan.json") == plan
        else:
            save(WORK / "rows.json", rows)
            np.save(WORK / "ids.npy", ids, allow_pickle=False)
            save(WORK / "plan.json", plan)
        guards = {}
        for index, stage in enumerate(STAGES):
            guard_path = WORK / (stage + ".guard.json")
            existing = read(guard_path) if guard_path.exists() else {}
            if existing.get("exit") != 0:
                command = [sys.executable, "-IB", str(GUARD), "run", "--class", "cpu", "--need-gib", "5", "--cap-gib", "8",
                           "--wait-secs", "3600", "--max-secs", "2400", "--label", "a29-astra-window-" + stage,
                           "--result-json", str(guard_path), "--", sys.executable, "-IB", str(Path(__file__).resolve()),
                           "leaf", pin(), stage]
                env = dict(os.environ, VECLIB_MAXIMUM_THREADS="8", OPENBLAS_NUM_THREADS="8", OMP_NUM_THREADS="8",
                           PYTHONDONTWRITEBYTECODE="1", ZK60_GUARD_DISK_FLOOR_GIB="55", ZK60_GUARD_DISK_KILL_GIB="55")
                print("Starting", stage, flush=True)
                for attempt in range(3):
                    with (WORK / (stage + ".log")).open("ab") as output:
                        result = subprocess.run(command, env=env, stdin=subprocess.DEVNULL, stdout=output, stderr=output)
                    if result.returncode != 3:
                        break
                assert result.returncode == 0, (stage, result.returncode, str(guard_path))
            g = read(guard_path)
            assert g["child_rc"] == g["exit"] == 0 and g["guard_killed"] is None and g["guard_error"] is None
            guards[stage] = {"run_id": g["run_id"], "seconds": round(g["child_wall_seconds"], 3),
                             "peak_rss_gib": g["peak_rss_gib"]}
            # A successful successor has hashed the prior residual. Keep the
            # small journals and release only this study's superseded tensor.
            if index and stage != "score":
                (WORK / STAGES[index-1] / "residual.bin").unlink(missing_ok=True)
        result = read(WORK / "scores.json")
        save(HERE / "RESULT.json", {**result, "guarded_stages": guards,
                                    "verdicts_sha256": sha(WORK / "verdicts.json")})
        print("Completed all 28 CPU stages and scored the study.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("launch", "leaf"))
    parser.add_argument("source_sha256")
    parser.add_argument("stage", nargs="?", choices=STAGES)
    args = parser.parse_args()
    if args.source_sha256 != pin():
        raise RuntimeError("Study source differs from the launch digest")
    if args.action == "launch" and args.stage is None:
        launch()
    elif args.action == "leaf" and args.stage in STAGES:
        leaf(args.stage)
    else:
        parser.error("Specify a stage only for a guarded leaf")
