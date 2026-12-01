"""Measure original Shieldstral BF16 prefill with local mlx-lm and check its verdicts."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
REPO = HERE.parents[2]
PREP = REPO / "results/zk60_shieldstral_prep_20261021"
CONFIG = PREP / "model_files/config.json"
CHECKPOINT = HERE.parent / "mac_export_recovery/checkpoint/model.safetensors"
CONFIG_SHA = "a0b1122916b629ab9c3b54a422476e3f4bf4f2b66353a82c43c349c4fe2257ad"
WEIGHTS_SHA = "87753e30c8c321da478b83bbabebcd813cc9b3d0cee5c5b3d64349a8ee4172f7"
MLX_PYTHON = Path.home() / "venvs/mlx/bin/python"
WARM, TIMED, BATCH, T = 6, 48, 6, 128
YES, NO = 13059, 2649


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(8 * 2**20), b""):
            h.update(chunk)
    return h.hexdigest()


def file_id(path):
    st = path.stat()
    return st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns


def raw_slot():
    state = json.loads(subprocess.check_output([sys.executable, REPO/"scripts/zk60_resource_guard.py",
                                               "status","--json"]))
    heavy = [j for j in state["live_guarded_jobs"] if j["class"] in ("build","cpu","gpu")]
    own = os.environ.get("ZK60_GUARD_RUN_ID")
    require(own and [j["run_id"] for j in heavy] == [own] and heavy[0]["class"] == "gpu"
            and not state["heavy_lock_free"], "raw inference holds the sole heavy job slot")
    names = subprocess.check_output(["/bin/ps","-axo","comm="],text=True).splitlines()
    provers = [n for n in names if Path(n.strip()).name in ("zk60_classify","d84_first_block_fixture")]
    require(not provers, "a native classifier or trained proof fixture is still running")
    return dict(exclusive_guard=own,heavy_job_label=heavy[0]["label"],native_prover_processes=0)


def read(path):
    return json.loads(path.read_bytes())


def save(path, value):
    with path.open("x") as f:
        json.dump(value, f, indent=2, allow_nan=False)
        f.write("\n")


def prepare(root):
    model = root / "model"
    model.mkdir(mode=0o700)
    for source in (CONFIG, CHECKPOINT):
        (model / source.name).symlink_to(source.resolve(strict=True))
    require(digest(CONFIG) == CONFIG_SHA and CHECKPOINT.stat().st_size == 7698241104,
            "original model configuration and checkpoint geometry")


def inputs():
    from d65_stream import bench, POSTS_HASH, POLICY, local_export
    from proven_media.w16r2_runtime import Runtime
    require(digest(bench.POSTS_STREAM8) == POSTS_HASH, "same eight input posts")
    texts = bench.encode_posts(bench.POSTS_STREAM8)
    template, = [t for t in Runtime.templates() if t.policy_id == POLICY]
    table = read(local_export("prove") / "token_io/classifier.json")
    require((table["yes_id"], table["no_id"], table["threshold_c"], table["tau"]) == (YES, NO, 0, 0.5),
            "matching public classifier decision rule")
    prompts = []
    for text in texts:
        plan, = template.plan(len(text))
        tokens = template.prompt_ids(text, plan)
        verdict_row = len(template.prefix) + len(text) + len(template.suffix) - 1
        require(len(tokens) == T and tokens[verdict_row] == 4 and all(t == 11 for t in tokens[verdict_row+1:]),
                "same end-of-prompt decision and trailing-pad positions as the prover")
        prompts.append(dict(tokens=list(tokens), verdict_row=verdict_row, content=len(text)))
    require([p["content"] for p in prompts] == [14,18,18,20,18,17,15,17], "same ordered tokenization")
    return dict(posts_sha256=POSTS_HASH, policy=POLICY, prompts=prompts)


def shared_clock():
    # Darwin's Python 3.9 time.monotonic() starts at a process-specific origin.
    return time.clock_gettime(time.CLOCK_MONOTONIC)


def mlx_worker(root, request_count=WARM + TIMED, batch_size=BATCH):
    # Only this worker uses the installed MLX Python. All loads are local.
    from importlib.metadata import version
    import mlx.core as mx
    from mlx_lm.utils import load_model
    workload = read(root / "workload.json")
    require(mx.metal.is_available(), "Apple Metal device available")
    mx.set_default_device(mx.gpu)
    mx.reset_peak_memory()
    model, config = load_model(root / "model", lazy=False, strict=True)
    require(config["text_config"]["model_type"] == "ministral3" and len(model.layers) == 26
            and config["text_config"]["tie_word_embeddings"], "original text decoder and tied head")
    lm = model.language_model.model
    require(lm.embed_tokens.weight.dtype == mx.bfloat16 and lm.layers[0].mlp.up_proj.weight.dtype == mx.bfloat16,
            "checkpoint and decoder in BF16")
    prompts = workload["prompts"]
    ready = shared_clock()
    batches, answers = [], []
    require(request_count > 0 and batch_size > 0 and request_count % batch_size == 0 and prompts,
            "complete inference batches and input prompts")
    for offset in range(0, request_count, batch_size):
        started = shared_clock()
        group = [prompts[q % len(prompts)] for q in range(offset, offset + batch_size)]
        ids = mx.array([p["tokens"] for p in group], dtype=mx.int32)
        # All T128 positions pass through every decoder layer. A standard prefill
        # needs the tied language head at the final real prompt position only.
        hidden = lm(ids)
        selected = hidden[mx.arange(batch_size), mx.array([p["verdict_row"] for p in group])]
        logits = lm.embed_tokens.as_linear(selected)
        pair = logits[:, mx.array([YES, NO])].astype(mx.float32).tolist()
        finished = shared_clock()
        require(len(pair) == batch_size, "one synchronized classifier output per arrival")
        batches.append(dict(first=offset, start=started, end=finished))
        for q, (yes, no) in enumerate(pair, offset):
            answers.append(dict(index=q, post_index=q % len(prompts), yes_logit=yes, no_logit=no, flagged=yes > no))
    save(root / "mlx-output.json", dict(ready=ready, batches=batches, answers=answers,
         device=str(mx.default_device()), mlx_version=version("mlx"), mlx_lm_version=version("mlx-lm"),
         metal_version=version("mlx-metal"), peak_mlx_mib=mx.get_peak_memory()/2**20))


def reference(root):
    # This separate run uses the validated NumPy reader of the original checkpoint.
    # Trailing padding cannot affect an earlier row under the causal attention mask.
    sys.path.insert(0, str(PREP / "tools"))
    from shieldstral_ref import RefBF16
    work = read(root / "workload.json")
    model = RefBF16("hf", snap=str(root / "model"))
    try:
        seqs = [p["tokens"][:p["verdict_row"]+1] for p in work["prompts"]]
        logits = model.run(seqs)["logits"]
    finally:
        model.f.close()
    rows = []
    for i, z in enumerate(logits):
        yes, no = float(z[YES]), float(z[NO])
        rows.append(dict(post_index=i, yes_logit=yes, no_logit=no, flagged=yes > no))
    require(len(rows) == 8, "independent original-model result on all eight unique posts")
    save(root / "reference.json", rows)


def measure(root):
    from d65_stream import Activity
    weights = root/"model/model.safetensors"
    original = file_id(weights)
    require(digest(root/"model/config.json") == CONFIG_SHA and original[2] == 7698241104,
            "expected local configuration and weight file")
    admission = raw_slot()
    with Activity(clock=shared_clock) as activity:
        start_utc = datetime.now(timezone.utc).isoformat(timespec="microseconds")
        start = shared_clock()
        save(root/"workload.json", inputs())
        env = dict(os.environ, HF_HUB_OFFLINE="1", TRANSFORMERS_OFFLINE="1", TOKENIZERS_PARALLELISM="false")
        subprocess.run([MLX_PYTHON, "-IB", __file__, "mlx-worker", root], check=True, env=env)
    release = raw_slot()
    # A full checksum immediately before service startup would prewarm the weight file.
    require(file_id(weights) == original and digest(weights) == WEIGHTS_SHA and file_id(weights) == original,
            "unchanged original checkpoint verified after the timed run")
    raw = read(root/"mlx-output.json")
    batches = raw["batches"]
    require([b["first"] for b in batches] == list(range(0,54,6)), "six warm plus 48 timed prefill requests")
    windows = {}
    for name, begin, end, count, content in (
        ("amortized", start, batches[-1]["end"], 54, 927),
        ("steady", batches[1]["start"], batches[-1]["end"], 48, 822),
    ):
        item = activity.window(begin, end)
        item.update(requests=count, padded_positions=T*count, content_positions=content,
                    padded_positions_per_second=T*count/item["seconds"], content_positions_per_second=content/item["seconds"])
        windows[name] = item
    save(root/"activity.json", dict(clock_origin_s=start, rows=activity.rows))
    save(root/"clock.json", dict(windows=windows, start_utc=start_utc, slot_before=admission, slot_after=release,
         monotonic_clock="POSIX CLOCK_MONOTONIC shared by both interpreters",
         from_start_to_model_ready_s=raw["ready"]-start,
         activity_sha256=digest(root/"activity.json"), batch_size=BATCH, workload_sha256=digest(root/"workload.json")))


def qualify(root):
    from qualify_trained import run_guard
    run_guard(root, "inference-bf16", [sys.executable,"-IB",__file__,"measure",root],
              kind="gpu", need=20, cap=48, timeout=900)
    run_guard(root, "inference-reference", ["env","VECLIB_MAXIMUM_THREADS=8","OPENBLAS_NUM_THREADS=8",
              sys.executable,"-IB",__file__,"reference",root],kind="cpu",need=16,cap=32,timeout=2400)
    ref = read(root/"reference.json")
    measured = read(root/"mlx-output.json")
    require(len(measured["answers"]) == 54 and all(a["index"] == q and a["post_index"] == q%8
            and a["flagged"] == ref[q%8]["flagged"] for q,a in enumerate(measured["answers"])),
            "all 54 engine verdicts agree with the original-model reference")
    guard = read(root/"inference-bf16.guard.json")
    excluded = []
    for failed in sorted(root.glob("failed-bf16-clock-*")):
        g = read(failed/"inference-bf16.guard.json")
        prior = read(failed/"mlx-output.json")
        require(g["exit"] != 0 and "activity samples bracket clock" in (failed/"inference-bf16.log").read_text()
                and not (failed/"clock.json").exists() and len(prior["answers"]) == 54,
                "excluded raw attempt failed cross-process clock validation")
        excluded.append(dict(guard_id=g["run_id"], completed_outputs=54,
                reason="The MLX worker used a process-relative clock while its parent used a host clock.",
                worker_output_sha256=digest(failed/"mlx-output.json")))
    save(root/"D86_BF16_RESULT.json", dict(engine="MLX practical inference baseline, original Shieldstral BF16",
         precision="Original checkpoint BF16 language model; the proved export uses integer arithmetic.",
         weights_sha256=WEIGHTS_SHA, config_sha256=CONFIG_SHA, posts_sha256=read(root/"workload.json")["posts_sha256"],
         clock="Cold service including tokenization and model initialization; filesystem cache left in its host state.",
         measurements=read(root/"clock.json"), engine_details={k:v for k,v in measured.items() if k not in ("batches","answers","ready")},
         reference_verdicts=ref, all_54_verdicts_match=True, excluded_attempts=excluded,
         guard={k:guard[k] for k in ("run_id","ts_end","peak_rss_gib","peak_vram_mib","child_wall_seconds")}))


def factors(root, stream_root, precision="bf16", *, retained_bf16=False):
    baseline_file = root/("D86_Q8_RESULT.json" if precision=="q8" else "D86_BF16_RESULT.json")
    inference = read(baseline_file)
    if retained_bf16:
        require(precision == "bf16" and digest(baseline_file) == "8ebffa1c007b94992f509b2e7157214165591a22c30967b544b48370738a5a8a",
                "the qualified original 3B BF16 baseline selected for batch 3")
    stream = read(stream_root/"D65_MATCHED_STREAM.json")
    require(inference["all_54_verdicts_match"] and set(stream["arms"]) == {"small","installed"},
            "qualified original inference and both measured proof profiles")
    models = {}
    for arm, proof in stream["arms"].items():
        require(proof["input_sha256"] == inference["posts_sha256"] and proof["verified_receipts"] == 54
                and proof["warm_requests"] == WARM and proof["timed_requests"] == TIMED,
                "identical posts, warmup, timed arrivals and independently checked proof count")
        end_proof = datetime.fromisoformat(proof["guard"]["ts_end"].replace("Z","+00:00"))
        if retained_bf16:
            from datetime import timedelta
            raw_end = datetime.fromisoformat(inference["guard"]["ts_end"].replace("Z","+00:00"))
            require(raw_end < end_proof - timedelta(seconds=proof["guard"]["child_wall_seconds"]+2),
                    "the retained inference measurement ended before the new proof stream")
        else:
            require(end_proof <= datetime.fromisoformat(inference["measurements"]["start_utc"]),
                    "raw inference ran after the proof stream exited")
        windows = {}
        for name in ("amortized","steady"):
            i = inference["measurements"]["windows"][name]
            p = proof["windows"][name]
            require((i["padded_positions"],i["content_positions"]) == (p["proved_positions"],p["content_positions"]),
                    "matched padded positions and content counts")
            factor = i["padded_positions_per_second"] / p["proved_positions_per_second"]
            windows[name] = dict(raw_padded_positions_per_s=i["padded_positions_per_second"],
                                 proved_padded_positions_per_s=p["proved_positions_per_second"],
                                 raw_over_proved=factor, positions=i["padded_positions"])
        checked = proof["windows"]["through_all_checks"]
        models[arm] = dict(profile=proof["profile"],windows=windows,
                           raw_over_through_all_separate_checks=inference["measurements"]["windows"]["amortized"]["padded_positions_per_second"]/checked["proved_positions_per_second"])
    output = "D86_3B_OVERHEAD_Q8.json" if precision=="q8" else "D86_3B_OVERHEAD.json"
    result = dict(model="Shieldstral 3B, T128, M3 Ultra",engine=inference["engine"],
         definition="raw inference padded positions per second divided by proved padded positions per second on the same workload and clock",
         thresholds=dict(target=1,concern=5,too_slow=10),stream_sha256=digest(stream_root/"D65_MATCHED_STREAM.json"),
         baseline_sha256=digest(baseline_file),proof_profiles=models)
    if (root/output).exists():
        require(read(root/output)==result,"previous factors describe the same measurements")
    else:
        save(root/output,result)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("prepare","inputs","mlx-worker","mlx-single","reference","measure","qualify","factors"))
    p.add_argument("root", type=Path)
    p.add_argument("--stream-root", type=Path)
    p.add_argument("--precision", choices=("bf16","q8"), default="bf16")
    args = p.parse_args()
    os.umask(0o077)
    root = args.root.resolve(strict=True)
    require(root.is_dir() and not root.stat().st_mode & 0o077, "owner-only inference scratch")
    if args.mode == "inputs":
        data = inputs()
        print(json.dumps(dict(posts=data["posts_sha256"], prompt_lengths=[len(p["tokens"]) for p in data["prompts"]],
                              verdict_rows=[p["verdict_row"] for p in data["prompts"]])))
    elif args.mode == "mlx-single":
        mlx_worker(root, request_count=1, batch_size=1)
    elif args.mode == "factors":
        require(args.stream_root is not None,"qualified matched stream directory")
        factors(root,args.stream_root,args.precision)
        from report_d65_stream import generate
        generate(root,args.stream_root,args.precision)
    else:
        {"prepare":prepare,"mlx-worker":mlx_worker,"measure":measure,"reference":reference,"qualify":qualify}[args.mode](root)
