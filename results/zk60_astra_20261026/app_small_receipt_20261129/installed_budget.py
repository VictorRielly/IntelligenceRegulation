"""Account for the sequential classifier with a canonical Merkle frontier per tree."""

import json
from pathlib import Path
from math import log2
from dataclasses import replace
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from census import geometry


def max_frontier(q, depth):
    # For u distinct selected leaves, the number of missing siblings telescopes
    # to 2-u plus the number of occupied internal nodes excluding the root.
    # Enumerating u also covers repeated indices and trees smaller than q.
    return max(2-u + sum(min(u, 1 << level) for level in range(1, depth))
               for u in range(1, min(q, 1 << depth) + 1))


def opening_max(op):
    full = op.native_size
    return full - 32 * (op.samples*op.depth - max_frontier(op.samples, op.depth))


def budget():
    old = json.loads((HERE / "CENSUS.json").read_bytes())["bytes_per_stage"]
    tower_path = HERE.parents[1] / "zk60_effplan_20261105/b6/model_output.json"
    tower = json.loads(tower_path.read_bytes())["receipt_B6"]["variants"]["B6b_ell20"]
    components = {}
    for stage in range(28):
        name = "input" if stage == 0 else "output" if stage == 27 else "block"
        slots, ops = geometry(stage)
        # Preserve the complete legacy envelope, all four length words and the
        # compact magic even for the two replaced A/H lists in a block.
        fixed = slots + old[name]["framing_and_roots"] + 24
        components["native_framing_slots_and_envelopes"] = components.get("native_framing_slots_and_envelopes", 0) + fixed
        for op in ops:
            if name == "block" and op.label in ("A", "H"):
                continue
            if op.label == "boundary":
                op = replace(op, vector_words=3*(4096+280), rows=134)
            label = op.label if name == "block" or op.label == "boundary" else name + "_" + op.label
            components[label] = components.get(label, 0) + opening_max(op)
    q, depth, rows = 275, 21, 76
    first = q*(8 + rows*8 + 2*32) + 2*32*max_frontier(q, depth)
    components["model_first_columns"] = 26 * first
    components["model_first_fold_messages"] = 26 * 240
    components["model_later_tower_with_full_paths"] = 26 * tower["tower_bytes"]
    subtotal = sum(components.values())
    baseline = -280 * log2(1-(((32768-16384-280)//2)+1)/32768)
    return dict(target_exclusive=50_000_000, native_boundary=dict(rows=134, width=4096, checks=280,
                depth=15, term_bits_general=-280*log2((2*32768+4096+280)/(3*32768)),
                term_bits_unique=-280*log2(1-(((32768-4096-280)//2)+1)/32768),
                prior_unique_bits=baseline), components=components, model_subtotal_bytes=subtotal,
                available_for_unpriced_items_bytes=49_999_999-subtotal,
                qualifications=["First A/H column count uses Sol's 76-row two-root plan.",
                    "Later tower uses the design model's full paths and BASE accounting.",
                    "Fresh first-fold mask commitment, its openings, and candidate-specific framing still need physical counts.",
                    "No change to the 27-commitment sequential boundary schedule."])


if __name__ == "__main__":
    print(json.dumps(budget(), indent=2))
