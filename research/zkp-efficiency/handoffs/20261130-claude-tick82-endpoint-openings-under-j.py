"""Tick 82 (queue item 123): price the two endpoint openings that J leaves behind at the 8B D55 join.

Run:  python3 -I research/zkp-efficiency/handoffs/20261130-claude-tick82-endpoint-openings-under-j.py
Standard library only. It loads the 2026-11-29 counting script (`joint_boundary_count.py`, rules copied from the B6
design's model) by path and re-uses its `opening_len`, `tower`, `t_for`, `joint` and `dedup`.
Labels: COUNTED (file:line in the handoff), MODEL (the B6 design's rules), DERIVED (arithmetic here), ASSUMED.
"""
import importlib.util
import json
import os

ROOT = "/Users/victorrielly/IntelligenceRegulation"
spec = importlib.util.spec_from_file_location("jbc", os.path.join(ROOT, "results/zk60_claude_size_20261129/joint_boundary_count.py"))
jbc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(jbc)

OUT = {}
N_MSG, Q, PATH = 1 << 14, 280, 15
VEC = N_MSG + Q                      # one clear vector, Fp2 (16 B): 16,664 entries
RECEIPT_8B = 818_728_480


def best_tower_a(m0, rows0, c0=3):
    """the B6a search of model.py:173-186 (m0 = 14, rows0 Fp2 rows of 2^14), over jbc.tower (same rules)"""
    best = None
    for k2 in range(2, 7):
        for c2 in (2, 3, 4, 5):
            for k3 in range(0, 6):
                for c3 in (3, 4, 5, 6, 7):
                    plan = [(k2, c2), (0, c3)] if k3 == 0 else [(k2, c2), (k3, c3), (0, c3)]
                    if m0 - sum(k for k, _ in plan) < 4:
                        continue
                    tb, det = jbc.tower(m0, rows0, c0, plan)
                    if tb is not None and (best is None or tb < best[0]):
                        best = (tb, plan)
    return best


def cols(rows):
    """column part of one opening at Q 280: indices, salts, 8 B a row, paths (no vectors)"""
    return Q * (8 + 8 * rows + 32 + PATH * 32)


# ---- 0. today's tail and the checks (the build plan's COUNTED formulas)
E_OPEN = jbc.opening_len(1, 37, N_MSG, Q, PATH)
assert E_OPEN == 761_728
OUT["today"] = dict(endpoint_opening=E_OPEN, two=2 * E_OPEN, vectors_each=2, vector_bytes_each=2 * VEC * 16,
                    column_part_each=cols(37), check=2 * VEC * 16 + cols(37) == E_OPEN)
assert 2 * VEC * 16 + cols(37) == E_OPEN

# the plan's W_join check: 97 vectors + 1 pad row = 98 Fp2 rows; the plan quotes 505,616 B
tb98, plan98 = best_tower_a(14, 98)
tb48, plan48 = best_tower_a(14, 48)
OUT["plan_checks"] = dict(w_join_98_rows=tb98 + 32, plan_quotes=505_616, per_block_48_rows=tb48 + 32, plan_quotes_block=395_184,
                          plan98=plan98, plan48=plan48)
slope = (tb98 - tb48) / (98 - 48)
OUT["slope_bytes_per_extra_w_row_between_48_and_98"] = round(slope, 1)

# ---- 1. J as the 8B tail leaves it (tick 80): 31 boundaries in J, endpoints apart
jbc.NB = 31
j31, j31d = jbc.joint(19)["total"], jbc.joint(19, True)["total"]
OUT["J31"] = dict(full=j31, shared_siblings=j31d)
BASE_FULL, BASE_SHARED = j31 + 2 * E_OPEN, j31d + 2 * E_OPEN
OUT["join_today_under_J"] = dict(full=BASE_FULL, shared=BASE_SHARED, endpoint_share_full=round(2 * E_OPEN / BASE_FULL, 3),
                                 endpoint_share_shared=round(2 * E_OPEN / BASE_SHARED, 3))

routes = {}

# ---- R1a: ONE joint endpoint commitment, the same Ligero opening (input = rows 0..31, output = rows 32..63, then masks)
# rows: 64 data + 5 masks (low) to 64 + 4 + 3 (two terminal pairs, three proximity rows) = 71 (high); groups: two claims at
# two different points (block 0's slot 21 and block L-1's slot 22) = 2 groups = 3 vectors.
for rows in (69, 70, 71):
    routes[f"R1a_joint_plain_rows{rows}"] = jbc.opening_len(2, rows, N_MSG, Q, PATH)
routes["R1a_joint_plain_shared_siblings_rows69"] = jbc.dedup(jbc.opening_len(2, 69, N_MSG, Q, PATH), Q, PATH)

# ---- R1b: the endpoints as the two plane rows of a J-style tower commitment (rows of 2^19, N 2^20), built with jbc.joint at
# NB = 2 planes. jbc counts 2 sites a plane (4 sites; the endpoints need 2), which only enlarges the mask cells of one row.
jbc.NB = 2
je, jed = jbc.joint(19), jbc.joint(19, True)
routes["R1b_joint_J_tower_full"] = je["total"]
routes["R1b_joint_J_tower_shared"] = jed["total"]
OUT["R1b_detail"] = dict(committed_rows=je["committed_rows"], fold_rows=je["fold_rows"], fold_rounds=je["fold_rounds"],
                         t1=je["t1"], stage1=je["stage1_bytes"], fold_msgs=je["fold_msg_bytes"], tower=je["tower_bytes"],
                         err_log2_added=je["err_log2"]["added"])

# ---- R2: SWITCHED endpoint openings (the plan's WP7 reading): stage-1 columns as today, the 4 clear vectors go into a W
# (4 vector rows + one row holding their 4 x 280 pad entries = 5 Fp2 rows of 2^14), proved by a B6a tower.
tb5, plan5 = best_tower_a(14, 5)
routes["R2_switched_separate_tower"] = 2 * cols(37) + tb5 + 32
OUT["R2_detail"] = dict(columns_two=2 * cols(37), mini_tower_5_rows=tb5 + 32, plan=plan5)
# the same four vectors as 4 more rows in a tower that already exists (slope between 48 and 98 rows): a FLOOR, not a design
routes["R2s_switched_into_existing_tower_floor"] = int(2 * cols(37) + 4 * slope)

# ---- R3: joint commitment AND switched opening: columns once (rows 69..71), the 3 vectors + a pad row (3 x 280 <= 2^14)
tb4, plan4 = best_tower_a(14, 4)
for rows in (69, 71):
    routes[f"R3_joint_and_switched_rows{rows}"] = cols(rows) + tb4 + 32
OUT["R3_detail"] = dict(mini_tower_4_rows=tb4 + 32, plan=plan4)

OUT["routes_bytes"] = routes
tab = {}
for name, b in routes.items():
    new_full = j31 + b
    tab[name] = dict(bytes=b, vs_today_two_openings=b - 2 * E_OPEN, join_with_J_full=new_full,
                     join_share_of_receipt=round(new_full / RECEIPT_8B, 5), endpoint_share_of_join=round(b / new_full, 3))
OUT["table"] = tab

# ---- 4. the verifier: one thread, endpoint checks today (tick 78: 3.5 to 4.6 ms for two vectors' 4 encodes, DERIVED)
# joint plain: 3 vectors = 6 encodes of 360,448 butterflies, against 2 x 4 = 8 encodes today.
OUT["verifier_encodes"] = dict(today_two_endpoints=2 * 4, joint_plain=6, switched=0, butterflies_per_encode=360_448,
                               today_butterflies=8 * 360_448, joint_plain_butterflies=6 * 360_448)

# ---- 5. the owner's side: commit work (NTT points a commitment, rate 1/2, n = 2^14 so N = 2^15 per row)
OUT["owner_commit_ntt_points"] = dict(today_two_37_row=2 * 37 * (1 << 15), joint_69_row=69 * (1 << 15),
                                      joint_71_row=71 * (1 << 15), J_tower_5_rows_2e20=5 * (1 << 20))

if __name__ == "__main__":
    print(json.dumps(OUT, indent=1))
