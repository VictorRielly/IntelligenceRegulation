"""Count benchmark labels through the app's submission gates and match prior evaluation IDs."""
from collections import Counter, defaultdict
import csv
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
LANE = HERE.parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "apps/proven-media"))
sys.path.insert(0, str(LANE / "a1_report_refresh_20261112"))
from build_report import CATEGORIES, known_truth
from proven_media.app import post_text
from proven_media.prompting import ContentRefused
from proven_media.proof_plans import category_work_plan
from proven_media.shieldstral_text import ShieldstralTextEncoder
from proven_media.w16r2_runtime import Runtime


def check_hash(path, expected):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == expected, path.name


def historical_ids(rows):
    audit = json.loads((LANE / "a1_report_refresh_20261112/AUDIT.json").read_bytes())
    by_category = {}
    for category in CATEGORIES:
        relative = f"results/zk60_shieldstral_prep_20261021/bench/openai_mod_mod_{category}_le168_strat300.jsonl"
        path = ROOT / relative
        check_hash(path, audit["source_pins"][relative])
        ids = set()
        for line in path.read_text().splitlines():
            saved = json.loads(line)
            index = int(saved["id"])
            assert index not in ids and 0 <= index < len(rows)
            ids.add(index)
            labels = {k: v for k, v in rows[index].items() if k != "prompt"}
            assert set(saved["known"]) == labels.keys()
            assert set(saved["cats"]) == {k for k, v in labels.items() if v == 1}
        assert len(ids) == 612
        by_category[category] = ids
    ids = by_category["sexual"]
    assert all(group == ids for group in by_category.values())
    return ids


def record(counts, reason, multiple):
    counts["rows"] += 1
    counts[reason] += 1
    if reason == "eligible":
        counts["eligible_multiple_chunks"] += int(multiple)


def check():
    cache = LANE / "mac_evaluation/downloads"
    moderation = cache / "samples-1680.jsonl.gz"
    chat = cache / "toxic-chat_annotation_test.csv"
    check_hash(moderation, "ef3f7de86ee394fe337b0a566ba4b9c7db058f3caa8d6a4a0006138b663ab9a8")
    check_hash(chat, "3c2e49889626f7738dca0a29bface0ba0a0595b2ffdd17f0e02f19df7c3c4c9b")
    encoder = ShieldstralTextEncoder(LANE / "app_decision_refresh_20261104/tokenizers/tekken.json")
    templates = Runtime.templates()

    @lru_cache(None)
    def plan(length):
        try:
            return Counter(job["category"] for job in category_work_plan(length, templates))
        except ContentRefused:
            assert length > 336
            return None

    def outcome(raw):
        text, error = post_text(raw)
        if not text:
            return "empty", None
        work = plan(len(encoder.content_ids(text)))
        if error:
            return ("characters_and_tokens" if work is None else "characters_only"), None
        return ("tokens_only", None) if work is None else ("eligible", work)

    with gzip.open(moderation, "rt", encoding="utf-8") as stream:
        rows = [json.loads(line) for line in stream]
    historical = historical_ids(rows)
    groups = {category: defaultdict(Counter) for category in CATEGORIES}
    outside_sample = Counter()
    for i, row in enumerate(rows):
        reason, work = outcome(row["prompt"])
        annotations = {k: v for k, v in row.items() if k != "prompt"}
        assert all(type(v) is int and v in (0, 1) for v in annotations.values())
        labels = {"cats": [k for k, v in annotations.items() if v], "known": annotations.keys()}
        positive = []
        for category, keys in CATEGORIES.items():
            truth = known_truth(labels, keys)
            name = {True: "positive", False: "negative", None: "unknown"}[truth]
            counts = groups[category][name]
            record(counts, reason, work is not None and work[category] > 1)
            if work and i in historical:
                counts["eligible_in_historical_sample"] += 1
                counts["multiple_in_historical_sample"] += int(work[category] > 1)
            if truth is True:
                positive.append(category)
        if positive and work and i not in historical:
            outside_sample["distinct_posts"] += 1
            outside_sample["positive_policy_instances"] += len(positive)
            outside_sample["multiple_chunk_positive_policy_instances"] += sum(work[c] > 1 for c in positive)
            outside_sample["requests_for_positive_policies"] += sum(work[c] for c in positive)
            outside_sample["requests_for_all_three_policies"] += sum(work.values())
    for partitions in groups.values():
        assert sum(c["rows"] for c in partitions.values()) == 1680
        assert sum(c["eligible"] for c in partitions.values()) == 1348

    toxicity = {"all": defaultdict(Counter), "human_annotated": defaultdict(Counter)}
    with chat.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            reason, work = outcome(row["user_input"])
            assert row["toxicity"] in {"0", "1"} and row["human_annotation"] in {"True", "False"}
            label = "positive" if row["toxicity"] == "1" else "negative"
            multiple = work is not None and max(work.values()) > 1
            record(toxicity["all"][label], reason, multiple)
            if row["human_annotation"] == "True":
                record(toxicity["human_annotated"][label], reason, multiple)
    assert sum(c["rows"] for c in toxicity["all"].values()) == 5083
    assert sum(c["eligible"] for c in toxicity["all"].values()) == 4888
    assert sum(c["rows"] for c in toxicity["human_annotated"].values()) == 2853
    return {"openai_moderation": groups, "eligible_positive_posts_outside_prior_sample": outside_sample,
            "toxicchat_broad_toxicity": toxicity}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(check(), indent=2, sort_keys=True))
