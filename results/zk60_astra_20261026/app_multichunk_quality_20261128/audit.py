"""Check the integer classifier at the last model position and replay the app's chunk aggregation."""
import argparse
from collections import Counter, defaultdict
import gzip
import json
from math import isqrt
from pathlib import Path
import struct
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(HERE), str(ROOT / "apps/proven-media")]
from inputs import LANE, OLD_INPUT, OLD_RUN, inputs
from proven_media.records import aggregate_verdicts
from proven_media.w16r2_export import public_files
from study import EXPORT, PROFILE, WORK, read, sha

WORDS = struct.Struct("<3072h")


def parameters():
    pins = dict(public_files(EXPORT, PROFILE))
    tables = EXPORT / "token_io"
    for name in ("classifier.json", "margin_int16.bin"):
        assert sha(tables / name) == pins[Path("token_io") / name]
    cfg = read(tables / "classifier.json")
    norm = cfg["final_norm"]
    assert norm == read(EXPORT / "profile.json")["token_io_parameters"]["classifier_final_norm"]
    assert cfg["threshold_c"] == 0 and norm == {"ceps": 2439, "cn": 1024, "g0": 127, "tn": 10}
    return norm, cfg["final_norm_candidates"]["cn_calibrated"], WORDS.unpack((tables / "margin_int16.bin").read_bytes())


def calculate(x, norm, cn, weights):
    total = norm["ceps"] + sum(v * v for v in x)
    root = isqrt(total)
    gap = total - root * root
    bad = not (0 < root < 2**24 and 0 <= gap < 2**24 and 0 <= 2 * root - gap < 2**24)
    half = root << norm["tn"]
    denom = 2 * half
    margin = 0
    for v, weight in zip(x, weights):
        q, remainder = divmod(2 * v * norm["g0"] * cn + half, denom)
        bad |= not (-127 <= q <= 127 and max(remainder, denom - 1 - remainder) < 2**32)
        margin += max(-127, min(127, q)) * weight
    return margin, bad


def check_heads(directory, selected):
    norm, calibrated, weights = parameters()
    residual = directory / "layer_25/residual.bin"
    assert sha(residual) == read(residual.parent / "ready.json")["residual_sha256"]
    count = Counter()
    with residual.open("rb") as stream:
        for end, row in selected:
            stream.seek((end - 1) * WORDS.size)
            values = WORDS.unpack(stream.read(WORDS.size))
            for name, gain in (("refusal_free", norm["cn"]), ("calibrated", calibrated)):
                margin, refused = calculate(values, norm, gain, weights)
                head = row["heads"][name]
                assert (margin, refused, margin > 0) == (head["margin_int"], head["head_refused"], head["flagged"])
                count[name] += 1
    return dict(count)


def prior():
    saved = OLD_RUN / "verdicts.json"
    expected = read(ROOT / "results/zk60_a29_uniform_calibration_20261110/eval_uniform_fidelity.json")
    assert sha(saved) == expected["integer_source_sha256"]
    rows = read(saved)["rows"]
    input_data = read(OLD_INPUT / "input.json")
    assert sha(OLD_INPUT / "offsets.npy") == input_data["offsets_sha256"]
    offsets = np.load(OLD_INPUT / "offsets.npy", allow_pickle=False)
    selected = [(int(offsets[i+1]), r) for i, r in enumerate(rows) if
                r["dataset"] == "openai_mod" and r["template"].startswith("mod_") and r["T"] == 128]
    assert len(selected) == 13
    return {"source": "A29 archived full-length moderate controls", "margins_checked": check_heads(OLD_RUN, selected)}


def current():
    result = read(HERE / "RESULT.json")
    path = WORK / "verdicts.json"
    assert sha(path) == result["verdicts_sha256"]
    rows = read(path)["rows"]
    expected, _, record = inputs()
    assert len(expected) == len(rows)
    for original, scored in zip(expected, rows):
        assert all(scored[k] == v for k, v in original.items())
    margins = check_heads(WORK, [(128 * (i + 1), row) for i, row in enumerate(rows)])
    groups = defaultdict(list)
    stack_refused = set()
    for i in range(26):
        directory = WORK / f"layer_{i:02d}"
        path = directory / "journal.jsonl"
        assert sha(path) == read(directory / "ready.json")["journal_sha256"]
        records = [d for line in path.read_text().splitlines() for d in json.loads(line)["diagnostics"]]
        assert [r["item"] for r in records] == list(range(len(rows)))
        stack_refused.update(r["item"] for r in records if r["refused"])
    for i, row in enumerate(rows):
        assert row["stack_refused"] == (i in stack_refused)
        if row.get("control"):
            assert all(row["heads"][k]["margin_int"] == v for k, v in row["expected_margin"].items())
        else:
            groups[row["category"], row["post"]].append(row)
    counts = defaultdict(lambda: defaultdict(Counter))
    first_positive_positions = Counter()
    source = LANE / "mac_evaluation/downloads/samples-1680.jsonl.gz"
    wanted = {post for _, post in groups}
    with gzip.open(source, "rt", encoding="utf-8") as stream:
        texts = {i: json.loads(line)["prompt"].strip() for i, line in enumerate(stream) if i in wanted}
    unique_positive = {}
    for (cat, post), group in groups.items():
        ordered = sorted(group, key=lambda r: r["start"])
        assert [r["chunk"] for r in ordered] == list(range(len(ordered)))
        assert len({r["truth"] for r in ordered}) == 1
        name = {True: "positive", False: "negative", None: "unknown"}[ordered[0]["truth"]]
        c = counts[cat][name]
        values = []
        for row in ordered:
            h = row["heads"]["refusal_free"]
            if row["stack_refused"] or h["head_refused"]:
                values.append("unproved")
            else:
                values.append("yes" if h["margin_int"] > 0 else "no")
        aggregate = aggregate_verdicts(values)
        if name == "positive":
            key = (cat, texts[post])
            verdict = (aggregate["proof"], aggregate["value"], tuple(values))
            assert unique_positive.setdefault(key, verdict) == verdict
        c["posts"] += 1
        if aggregate["proof"] == "none":
            c["incomplete"] += 1
            continue
        flags = [i for i, v in enumerate(values) if v == "yes"]
        c["flagged" if aggregate["value"] == "yes" else "clear"] += 1
        c["flagged_first_chunk"] += int(0 in flags)
        c["flagged_later_only"] += int(bool(flags) and 0 not in flags)
        c["only_final_chunk_flagged"] += int(flags == [len(values)-1] and len(values) > 1)
        if flags and name == "positive":
            first_positive_positions[flags[0] + 1] += 1
    assert counts == result["numeric_decisions"] and len(groups) == record["posts"] * 3
    unique_counts = defaultdict(Counter)
    for (cat, _), (complete, decision, windows) in unique_positive.items():
        tally = unique_counts[cat]
        tally["positive_texts"] += 1
        tally["detected"] += int(complete == "accepted" and decision == "yes")
        tally["detected_first_chunk"] += int(complete == "accepted" and windows[0] == "yes")
        tally["incomplete"] += int(complete != "accepted")
    assert len(set(texts.values())) == 54 and len(unique_positive) == 59
    return {"posts": record["posts"], "distinct_trimmed_texts": len(set(texts.values())),
            "unique_positive_text_policy_pairs": len(unique_positive), "positive_results_by_distinct_text": unique_counts,
            "policy_decisions": len(groups), "margins_checked": margins,
            "full_layer_journals_checked": 26, "matching_reference_windows": sum(record["exact_reference_controls"].values()),
            "first_flagged_chunk_among_detected_positive_policies": dict(sorted(first_positive_positions.items()))}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", choices=("prior", "current"))
    arg = parser.parse_args()
    print(json.dumps(prior() if arg.source == "prior" else current(), indent=2))
