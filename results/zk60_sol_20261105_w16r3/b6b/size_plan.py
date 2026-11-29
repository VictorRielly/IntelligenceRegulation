"""Byte model using the audited 3B census and exact proposed carry shapes."""

import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parents[1] / "zk60_astra_20261026/app_small_receipt_20261129/CENSUS.json"
TARGET = 50_000_000
BLOCKS = 26


def shape(width, code_log, q, carried_words, *, fold):
    rows = (carried_words + width - 1) // width
    k = (rows - 1).bit_length()
    t = q
    n = 1 << code_log
    e = (n - width - q) // 2
    if e <= 0:
        raise ValueError("zero unique-decoding radius")
    column_bits = -t * math.log2(1 - (e + 1) / n)
    if column_bits < 113.93:
        raise ValueError("below the comparison column term")
    return {
        "data_rows": rows, "message_width": width, "code_log": code_log, "pads": q,
        "samples": t, "fold_variables": k if fold else 0,
        "mask_coefficients": 2*k + 1 if fold else 0,
        "column_term_bits": round(column_bits, 4),
        "fold_bytes": 16 * (2*k + 1) if fold else 0,
    }


def reshaped_words(old):
    # Every old pad is carried as data. Fresh pads are not counted here.
    return old["message_width"] + old["pads"] + old["mask_coefficients"] + old["pads"]


def opening(stage, lanes, trees):
    return stage["samples"] * (8 + 8 * lanes + trees * (32 + 32 * stage["code_log"]))


def repeated_siblings_min(samples, depth):
    # At sibling level i there are at most 2^(depth-i) possible siblings.
    return 32 * sum(max(0, samples - (1 << (depth - i))) for i in range(depth))


def model():
    census = json.loads(CENSUS.read_bytes())
    stage = census["bytes_per_stage"]
    baseline = census["receipts"][0]["native_bytes"]
    assert baseline == sum(stage["input"].values()) + BLOCKS * sum(stage["block"].values()) + sum(stage["output"].values())
    old_ah = BLOCKS * (stage["block"]["A"] + stage["block"]["H"])
    old_boundary = BLOCKS * stage["block"]["boundary"] + stage["output"]["boundary"]
    fixed = baseline - old_ah - old_boundary

    w1 = shape(1 << 20, 21, 275, 76 << 20, fold=True)
    w2 = shape(1 << 15, 20, 120, reshaped_words(w1), fold=True)
    w3 = shape(1 << 10, 15, 120, reshaped_words(w2), fold=True)
    w4 = shape(1 << 11, 16, 120, reshaped_words(w3), fold=False)
    assert [w["data_rows"] for w in (w1, w2, w3, w4)] == [76, 33, 33, 1]
    first_columns = opening(w1, w1["data_rows"] + 2, 2)
    first = first_columns + w1["fold_bytes"] + 32  # W2 root before W1 samples.
    middle = sum(opening(w, 2 * (w["data_rows"] + 1), 1) + w["fold_bytes"] + 32 for w in (w2, w3))
    base_response = 16 * w4["data_rows"] * (w4["message_width"] + w4["pads"]) + 16
    # The regular W4 root was counted before W3's samples. Using only one
    # co-commitment for W4 and M* does not incur an additional root here.
    base_shared = opening(w4, 4 * w4["data_rows"], 1) + base_response
    base_separate = opening(w4, 4 * w4["data_rows"], 2) + base_response + 32
    fixed_with_first = fixed + BLOCKS * first

    independent_boundary = (BLOCKS + 1) * 655_808
    guaranteed_path_savings = (
        BLOCKS * 2 * repeated_siblings_min(w1["samples"], w1["code_log"])
        + (BLOCKS + 1) * repeated_siblings_min(280, 15)
    )
    assert guaranteed_path_savings == 4_306_880
    frontier = json.loads(CENSUS.with_name("INSTALLED_BUDGET.json").read_bytes())
    frontier_components = frontier["components"]
    assert frontier["target_exclusive"] == TARGET and sum(frontier_components.values()) == frontier["model_subtotal_bytes"]
    assert frontier_components["model_first_fold_messages"] == BLOCKS * w1["fold_bytes"]
    joint_boundary_model = 1_000_000
    variants = {}
    for label, base in (("shared_terminal_tree", base_shared), ("separate_terminal_trees", base_separate)):
        later = middle + base
        ordinary = fixed_with_first + later * BLOCKS + independent_boundary
        frontier_subtotal = (
            frontier["model_subtotal_bytes"]
            - frontier_components["model_later_tower_with_full_paths"]
            + BLOCKS * (16 * w1["samples"] + 32 + later)
        )
        variants[label] = {
            "tower_after_first_rung_bytes_per_block": later,
            "w16b1_full_paths_subtotal_bytes": ordinary,
            "w16b1_after_guaranteed_path_savings_subtotal_bytes": ordinary - guaranteed_path_savings,
            "w16b1_with_astra_frontier_subtotal_bytes": frontier_subtotal,
            "remaining_after_w16b1_with_astra_frontier_bytes": TARGET - 1 - frontier_subtotal,
            "joint_boundary_full_paths_subtotal_bytes": fixed_with_first + later * BLOCKS + joint_boundary_model,
        }
    return {
        "status": "model only, excludes final framing adjustments and whole-run verification",
        "exclusive_target_bytes": TARGET,
        "installed_native_bytes_per_receipt": baseline,
        "first_old_columns_bytes_per_block": first_columns,
        "first_rung_bytes_per_block": first,
        "retained_bytes_with_first_rung_before_later_tower_and_boundaries": fixed_with_first,
        "remaining_bytes_under_strict_limit": TARGET - 1 - fixed_with_first,
        "shapes": [w1, w2, w3, w4],
        "variants": variants,
    }


if __name__ == "__main__":
    print(json.dumps(model(), indent=2))
