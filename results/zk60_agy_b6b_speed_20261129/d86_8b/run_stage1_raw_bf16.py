#!/usr/bin/env python3
"""Stage 1(a) isolated raw BF16 measurement on the frozen T128 Llama 3 8B workload.

Adapted from results/zk60_astra_20261026/app_small_receipt_20261129/d86_8b_matched.py
(prepare, raw, raw_worker). Recorded difference from d86_8b_matched.py:
  1. Omits pins_for(root, adapter_sha256) so Stage 1(a) runs before Stage 2 builds
     the benchmark-only native W16R2 8B adapter and adapter.json.
  2. Accepts guard label 'agy-b6b-d86-8b-stage1-raw' (as well as 'astra-b6b-d86-8b-raw')
     in arm_slot('raw').
All workload admission, token IDs (sequence_sha256 76ab6e45...), MLX BF16 execution
(9 waves of 6 x T128, full untied 128,256 lm_head argmax at row 127), Activity sampling,
and post-run shard SHA-256 checks are unchanged.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
ASTRA_APP = REPO / "results/zk60_astra_20261026/app_small_receipt_20261129"
sys.path.insert(0, str(ASTRA_APP))

import d86_8b_workload as w
from d86_inference import file_id, save, shared_clock
from d86_8b_workload import digest, need, read

ALLOWED_RAW_LABELS = ("agy-b6b-d86-8b-stage1-raw", "astra-b6b-d86-8b-raw")


def arm_slot_raw():
    jobs = json.loads(
        subprocess.check_output(
            [sys.executable, str(w.REPO / "scripts/zk60_resource_guard.py"), "status", "--json"]
        )
    )
    heavy = [j for j in jobs["live_guarded_jobs"] if j["class"] in ("cpu", "gpu", "build")]
    run_id = os.environ.get("ZK60_GUARD_RUN_ID")
    need(
        run_id
        and not jobs["heavy_lock_free"]
        and len(heavy) == 1
        and heavy[0]["run_id"] == run_id
        and heavy[0]["class"] == "gpu"
        and heavy[0]["label"] in ALLOWED_RAW_LABELS,
        "actual exclusive resource guard",
    )
    names = subprocess.check_output(["/bin/ps", "-axo", "comm="], text=True).splitlines()
    need(
        not any(
            Path(s.strip()).name.startswith(
                ("zk60_classify", "zk60_token_io", "d84_first_block_fixture", "hashline-")
            )
            for s in names
        ),
        "raw inference runs alone",
    )
    return run_id


def checked_work(root: Path):
    plan = read(root / "workload.json")
    need(
        plan == w.workload()
        and plan["sequence_sha256"]
        == "76ab6e457e5b43450619e54dbb1adbadf6f99ad90825fe8c1f44a8813668bfff",
        "frozen ordered T128 IDs",
    )
    return plan


def raw_worker(root: Path):
    from importlib.metadata import version
    import mlx.core as mx
    from mlx_lm.utils import load_model

    arm_slot_raw()
    plan = read(root / "workload.json")
    need(mx.metal.is_available(), "Metal for original BF16")
    mx.set_default_device(mx.gpu)
    mx.reset_peak_memory()
    ready_before_load = shared_clock()
    model, cfg = load_model(w.CHECKPOINT, lazy=False, strict=True)
    ready_after_load = shared_clock()
    need(
        len(model.model.layers) == 32
        and cfg["model_type"] == "llama"
        and not cfg["tie_word_embeddings"]
        and all(
            t.dtype == mx.bfloat16
            for t in (
                model.model.embed_tokens.weight,
                model.lm_head.weight,
                model.model.layers[0].mlp.up_proj.weight,
            )
        )
        and tuple(model.lm_head.weight.shape) == (128256, 4096),
        "complete BF16 model and trained untied head",
    )
    clock = []
    tokens = []
    for offset in range(0, 54, 6):
        begin = shared_clock()
        group = [plan["prompts"][i] for i in plan["request_order"][offset : offset + 6]]
        hidden = model.model(mx.array(group, dtype=mx.int32))
        need(hidden.shape == (6, 128, 4096), "32 layers over all T128 positions")
        logits = model.lm_head(hidden[:, -1, :])
        need(logits.shape == (6, 128256), "full-vocabulary output at row 127")
        values = mx.argmax(logits, axis=-1).tolist()
        clock.append(dict(first=offset, start=begin, end=shared_clock()))
        tokens.extend(values)
    save(
        root / "raw-output.json",
        dict(
            sequence_sha256=plan["sequence_sha256"],
            load_start=ready_before_load,
            load_end=ready_after_load,
            batches=clock,
            next_tokens=tokens,
            peak_mlx_mib=mx.get_peak_memory() / 2**20,
            mlx=version("mlx"),
            mlx_lm=version("mlx-lm"),
        ),
    )


def activities(root: Path, role: str, samples, ranges: dict):
    save(root / (role + "-samples.json"), samples.rows)
    result = {}
    for name, (begin, end, count) in ranges.items():
        item = samples.window(begin, end)
        item.update(
            start=begin,
            end=end,
            positions=count * 128,
            positions_per_s=count * 128 / (end - begin),
        )
        result[name] = item
    return result


def raw(root: Path):
    from d65_stream import Activity

    plan = checked_work(root)
    guard = arm_slot_raw()
    files = sorted(w.CHECKPOINT.glob("model-*-of-*.safetensors"))
    states = [file_id(f) for f in files]
    with Activity(clock=shared_clock) as trace:
        start = shared_clock()
        env = dict(os.environ, HF_HUB_OFFLINE="1", TRANSFORMERS_OFFLINE="1")
        subprocess.run(
            [str(w.MLX_PY), "-IB", str(Path(__file__).resolve()), "raw-worker", str(root)],
            check=True,
            env=env,
        )
    need(arm_slot_raw() == guard and states == [file_id(f) for f in files], "same isolated BF16 weights")
    source = read(w.RECOVERY / "evidence/source.json")["files"]
    need(
        all(digest(f) == source[f.name]["sha256"] for f in files)
        and states == [file_id(f) for f in files],
        "original shard bytes checked after timing",
    )
    r = read(root / "raw-output.json")
    b = r["batches"]
    need(
        [p["first"] for p in b] == list(range(0, 54, 6))
        and all(p["start"] < p["end"] for p in b)
        and all(i["end"] <= j["start"] for i, j in zip(b, b[1:]))
        and r["sequence_sha256"] == plan["sequence_sha256"],
        "actual nonoverlapping raw waves",
    )
    windows = activities(
        root,
        "raw",
        trace,
        dict(amortized=(start, b[-1]["end"], 54), steady=(b[1]["start"], b[-1]["end"], 48)),
    )
    wave_durations = [p["end"] - p["start"] for p in b]
    save(
        root / "raw.json",
        dict(
            guard_id=guard,
            windows=windows,
            sequence_sha256=plan["sequence_sha256"],
            next_tokens=r["next_tokens"],
            unique_prompt_next_tokens=r["next_tokens"][:8],
            peak_mlx_mib=r["peak_mlx_mib"],
            mlx=r["mlx"],
            mlx_lm=r["mlx_lm"],
            model_load_seconds=r["load_end"] - r["load_start"],
            wave_seconds=wave_durations,
            steady_wave_seconds=wave_durations[1:],
            samples_sha256=digest(root / "raw-samples.json"),
            raw_output_sha256=digest(root / "raw-output.json"),
        ),
    )


def cli():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "raw", "raw-worker"))
    parser.add_argument("work", type=Path)
    a = parser.parse_args()
    os.umask(0o077)
    root = a.work.resolve(strict=True)
    need(
        root.is_dir() and not root.is_relative_to(w.REPO) and root.stat().st_mode & 0o077 == 0,
        "owner-only work directory",
    )
    if a.stage == "prepare":
        need(not (root / "workload.json").exists(), "fresh benchmark workload")
        save(root / "inputs.json", w.admission())
        save(root / "workload.json", w.workload())
        print("Prepared Stage 1(a) matched public T128 inputs.")
    elif a.stage == "raw-worker":
        raw_worker(root)
    else:
        raw(root)


if __name__ == "__main__":
    cli()
