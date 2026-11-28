"""Count what occupies the W16R2 proof windows for the two A33 text workloads."""
import csv
import gzip
import hashlib
import json
import statistics
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LANE = HERE.parent
sys.path.insert(0, str(ROOT / "apps/proven-media"))

from proven_media.app import post_text
from proven_media.proof_plans import category_work_plan
from proven_media.shieldstral_text import ShieldstralTextEncoder
from proven_media.w16r2_runtime import Runtime


def positions(length, templates):
    work = category_work_plan(length, templates)
    tally = Counter(unique_text_positions=length, other_policy_copies=(len(templates) - 1) * length,
                    requests=len(work), padded_positions=sum(job["context_tokens"] for job in work))
    for template in templates:
        ranges = [(job["start"], job["end"]) for job in work if job["category"] == template.category]
        visits = Counter(position for start, end in ranges for position in range(start, end))
        assert set(visits) == set(range(length))
        overlaps = [left[1] - right[0] for left, right in zip(ranges, ranges[1:])]
        assert all(value == template.overlap for value in overlaps[:-1])
        if overlaps:
            assert template.overlap <= overlaps[-1] < template.chunk_size
        repeated = sum(visits.values()) - len(visits)
        assert repeated == sum(overlaps)
        fixed = len(template.prefix) + len(template.suffix)
        pads = [template.context_tokens - fixed - (end - start) for start, end in ranges]
        assert all(pad >= 0 for pad in pads)
        tally.update(intra_policy_repeats=repeated, fixed_template_positions=fixed * len(ranges),
                     padding=sum(pads), multi_chunk_policy_plans=int(bool(overlaps)),
                     tails_above_minimum=int(bool(overlaps) and overlaps[-1] > template.overlap))
    parts = ("unique_text_positions", "other_policy_copies", "intra_policy_repeats",
             "fixed_template_positions", "padding")
    assert sum(tally[name] for name in parts) == tally["padded_positions"]
    return tally


def measured_rate():
    raw = ROOT / "results/zk60_lane_threads_20261122/raw"
    rates = []
    for group in ("lt_set2", "lt_set2b", "lt_set3"):
        for leg in json.loads((raw / group / "t2_results.json").read_bytes())["legs"]:
            if (leg["lanes"], leg["threads"]) == (6, 8):
                assert (leg["N"], leg["timed"]) == (6, 48) and leg["verified_by_B0"]
                completions = leg["completions"]
                assert len(completions) == 54
                rates.append(48 * 128 / (completions[-1]["t_abs"] - completions[5]["t_abs"]))
    assert len(rates) == 6
    return statistics.mean(rates)


def count(rows, encoder, by_length, rate):
    totals = Counter()
    for raw in rows:
        totals["received"] += 1
        text, error = post_text(raw)
        if error:
            continue
        length = len(encoder.content_ids(text))
        if length in by_length:
            totals.update(by_length[length])
            totals["eligible"] += 1
    share = totals["unique_text_positions"] / totals["padded_positions"]
    return {**totals, "unique_text_share": share, "projected_unique_text_positions_per_second": share * rate}


def check():
    templates = Runtime.templates()
    limit = min(t.chunk_size + (t.max_chunks - 1) * (t.chunk_size - t.overlap) for t in templates)
    assert limit == 336 and len(templates) == 3
    by_length = {length: positions(length, templates) for length in range(1, limit + 1)}
    retained = json.loads((LANE / "app_text_capacity_20261126/RESULT.json").read_bytes())
    length = retained["public_fixture"]["content_tokens"]
    sample = by_length[length]
    statements = retained["native_statements"].values()
    assert length == 14 and sample["padding"] == sum(s["pad_positions"] for s in statements)
    assert sample["fixed_template_positions"] == sum(s["prefix_tokens"] + len(s["suffix_ids"]) for s in statements)

    encoder = ShieldstralTextEncoder(LANE / "app_decision_refresh_20261104/tokenizers/tekken.json")
    cache = LANE / "mac_evaluation/downloads"
    moderation = cache / "samples-1680.jsonl.gz"
    chat = cache / "toxic-chat_annotation_test.csv"
    assert hashlib.sha256(moderation.read_bytes()).hexdigest() == "ef3f7de86ee394fe337b0a566ba4b9c7db058f3caa8d6a4a0006138b663ab9a8"
    assert hashlib.sha256(chat.read_bytes()).hexdigest() == "3c2e49889626f7738dca0a29bface0ba0a0595b2ffdd17f0e02f19df7c3c4c9b"
    rate = measured_rate()
    with gzip.open(moderation, "rt", encoding="utf-8") as stream:
        first = count((json.loads(line)["prompt"] for line in stream), encoder, by_length, rate)
    with chat.open(encoding="utf-8", newline="") as stream:
        second = count((row["user_input"] for row in csv.DictReader(stream)), encoder, by_length, rate)
    assert [(r["received"], r["eligible"], r["requests"]) for r in (first, second)] == [
        (1680, 1348, 8919), (5083, 4888, 18251)]
    return {"observed_padded_positions_per_second": rate, "openai_moderation": first, "toxicchat": second,
            "public_pilot_14_tokens": dict(sample), "planned_52_tokens": dict(by_length[52])}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(check(), indent=2))
