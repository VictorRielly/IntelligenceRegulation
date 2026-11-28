"""Reconstruct complete registered app prompts and exact-length A29 comparison rows."""
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
LANE = HERE.parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(LANE / "app_benchmark_label_coverage_20261128"))
from check import CATEGORIES, Runtime, ShieldstralTextEncoder, check_hash, historical_ids, known_truth, post_text

A29 = ROOT / "results/zk60_a29_uniform_calibration_20261110"
OLD_INPUT = ROOT / "results/zk60_shieldstral_export_20261026/evaluation_inputs"
OLD_RUN = Path.home() / "zk60-artifacts/a29-uniform-calibration/eval_u1"


def read(path):
    return json.loads(path.read_bytes())


def comparison_rows():
    run = read(OLD_RUN / "run.json")
    check_hash(OLD_INPUT / "input.json", run["input_sha256"])
    data = read(OLD_INPUT / "input.json")
    for name in ("ids", "offsets"):
        check_hash(OLD_INPUT / (name + ".npy"), data[name + "_sha256"])
    historical = read(A29 / "eval_uniform_fidelity.json")["integer_source_sha256"]
    check_hash(OLD_RUN / "verdicts.json", historical)
    scores = read(OLD_RUN / "verdicts.json")["rows"]
    ids = np.load(OLD_INPUT / "ids.npy", allow_pickle=False)
    offsets = np.load(OLD_INPUT / "offsets.npy", allow_pickle=False)
    controls = []
    assert len(data["rows"]) == len(scores) == len(offsets) - 1 == 4872 and int(offsets[-1]) == len(ids)
    for index, (row, score) in enumerate(zip(data["rows"], scores)):
        assert all(row[k] == score[k] for k in ("dataset", "template", "id", "T"))
        if row["dataset"] == "openai_mod" and row["template"].startswith("mod_") and row["T"] == 128:
            assert not score["stack_refused"] and not any(h["head_refused"] for h in score["heads"].values())
            controls.append((int(row["id"]), row["template"][4:], tuple(ids[offsets[index]:offsets[index+1]].tolist()),
                             {k: v["margin_int"] for k, v in score["heads"].items()}))
    assert len(controls) == 13
    return controls


def inputs():
    source = LANE / "mac_evaluation/downloads/samples-1680.jsonl.gz"
    check_hash(source, "ef3f7de86ee394fe337b0a566ba4b9c7db058f3caa8d6a4a0006138b663ab9a8")
    with gzip.open(source, "rt", encoding="utf-8") as stream:
        posts = [json.loads(line) for line in stream]
    seen = historical_ids(posts)
    templates = {t.category: t for t in Runtime.templates()}
    encoder = ShieldstralTextEncoder(LANE / "app_decision_refresh_20261104/tokenizers/tekken.json")
    rows, prompts = [], []
    for index, post in enumerate(posts):
        if index in seen:
            continue
        labels = {"cats": [k for k in post if k != "prompt" and post[k] == 1],
                  "known": set(post) - {"prompt"}}
        truth = {c: known_truth(labels, keys) for c, keys in CATEGORIES.items()}
        text, error = post_text(post["prompt"])
        if error or True not in truth.values():
            continue
        content = encoder.content_ids(text)
        if len(content) > 336:
            continue
        for category, template in templates.items():
            for chunk in template.plan(len(content)):
                assert chunk["end"] - chunk["start"] == template.chunk_size
                prompt = template.prompt_ids(content, chunk)
                assert len(prompt) == 128 and prompt[-1] == template.suffix[-1]
                prompts.append(prompt)
                rows.append({"post": index, "category": category, "chunk": chunk["index"],
                             "start": chunk["start"], "end": chunk["end"], "truth": truth[category]})
    assert len({r["post"] for r in rows}) == 56 and len(rows) == 855
    for index, category, reference, margins in comparison_rows():
        template = templates[category]
        text, error = post_text(posts[index]["prompt"])
        assert not error
        content = encoder.content_ids(text)
        plan = template.plan(len(content))
        # Some raw historical messages carry surrounding whitespace. Only exact
        # token matches between the current author route and A29 qualify.
        if len(plan) == 1 and template.prompt_ids(content, plan[0]) == reference:
            rows.append({"control": True, "category": category, "expected_margin": margins})
            prompts.append(reference)
    controls = [r for r in rows if r.get("control")]
    assert {r["category"] for r in controls} == set(templates)
    assert {r["expected_margin"]["refusal_free"] > 0 for r in controls} == {False, True}
    arr = np.asarray(prompts, dtype="<i8")
    target = rows[:855]
    record = {"posts": len({r["post"] for r in target}), "policy_windows": len(target),
              "positive_policy_windows": sum(r["truth"] is True for r in target),
              "positive_posts_by_policy": {c: len({r["post"] for r in target if r["category"] == c and r["truth"] is True}) for c in templates},
              "exact_reference_controls": dict(Counter(r["category"] for r in controls)),
              "context_tokens": 128, "all_windows_full": True, "all_prompt_ids_sha256": hashlib.sha256(arr.tobytes()).hexdigest(),
              "rows_sha256": hashlib.sha256(json.dumps(rows, sort_keys=True).encode()).hexdigest()}
    assert record["positive_policy_windows"] == 303
    return rows, arr, record


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(inputs()[2], indent=2))
