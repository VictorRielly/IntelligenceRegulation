"""Tick 80 (queue item 121): bytes of the 8B D55 join (31 internal boundaries and 2 endpoints) if the 31
boundary planes sit in ONE joint commitment J (the design of ZK60_SIZE_JOINT_BOUNDARY_20261129.md).

Run:  python3 -I research/zkp-efficiency/handoffs/20261130-claude-tick80-d55-join-joint-j.py
Standard library only. It loads the 2026-11-29 counting script by path (its rules are copied from the B6 design's
model) and re-runs its `joint` function with the plane count set to 31 (and 27, as a check, and 33, as a bracket).
Labels: COUNTED (file:line in the tick's handoff), MODEL (that script's rules), DERIVED (arithmetic here).
"""
import importlib.util
import json
import math
import os

ROOT = "/Users/victorrielly/IntelligenceRegulation"
SRC = os.path.join(ROOT, "results/zk60_claude_size_20261129/joint_boundary_count.py")
spec = importlib.util.spec_from_file_location("jbc", SRC)
jbc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(jbc)

OUT = {}

# ---- check: the module reproduces the classifier's 602,328 and 431,237 at 27 planes
jbc.NB = 27
c27, c27d = jbc.joint(19), jbc.joint(19, True)
assert c27["total"] == 602_328 and c27d["total"] == 431_237

# ---- today's 8B tail (COUNTED formula, tick 78): 31 boundary openings and 2 endpoint openings
B_OPEN = jbc.opening_len(2, 38, 1 << 14, 280, 15)       # 38 rows, 2 groups, Q 280, path 15
E_OPEN = jbc.opening_len(1, 37, 1 << 14, 280, 15)       # 37 rows, 1 group
assert B_OPEN == 1_030_592 and E_OPEN == 761_728
TAIL_TODAY = 31 * B_OPEN + 2 * E_OPEN
assert TAIL_TODAY == 33_471_808
RECEIPT_8B = 818_728_480                                # tick 78's figure for the 8B D55 receipt
OUT["today"] = dict(boundary=B_OPEN, endpoint=E_OPEN, boundaries_31=31 * B_OPEN, endpoints_2=2 * E_OPEN,
                    tail=TAIL_TODAY, share_of_receipt=round(TAIL_TODAY / RECEIPT_8B, 4))

# ---- J at 8B: 31 planes in rows of 2^19 (one row a boundary), one mask row, two U rows
jbc.NB = 31
j, jd = jbc.joint(19), jbc.joint(19, True)
for name, v in (("J31_full_paths", j), ("J31_shared_siblings", jd)):
    OUT[name] = dict(committed_rows=v["committed_rows"], fold_rows=v["fold_rows"], fold_rounds=v["fold_rounds"],
                     sites=v["sites"], mask_cells=2 * v["sites"], N_log=v["N_log"], t1=v["t1"],
                     stage1=v["stage1_bytes"], fold_msgs=v["fold_msg_bytes"], tower=v["tower_bytes"], total=v["total"],
                     fits_ntt_log_max_20=v["fits_ntt_log_max_20"], err_log2=v["err_log2"],
                     rest_row_cells_needed=v["aux_cells_needed"], rest_row_cells=v["rest_row_cells"])
    OUT[name]["with_2_endpoints_apart"] = v["total"] + 2 * E_OPEN
    OUT[name]["saving_vs_today"] = TAIL_TODAY - (v["total"] + 2 * E_OPEN)
    OUT[name]["tail_share_of_receipt"] = round((v["total"] + 2 * E_OPEN) / RECEIPT_8B, 4)

# ---- bracket: if the two endpoint planes were rows of J as well (NOT available: the statement names the endpoint
#      roots, committed by their owner before proving; see the handoff section 3)
jbc.NB = 33
j33 = jbc.joint(19)
OUT["J33_hypothetical"] = dict(committed_rows=j33["committed_rows"], fold_rows=j33["fold_rows"],
                               fold_rounds=j33["fold_rounds"], sites=j33["sites"], total=j33["total"],
                               err_log2=j33["err_log2"])

# ---- fallback: W16B1 at rate 1/8 with the delta/2 t (the joint note's table), 31 boundaries, endpoints apart
t_b1 = jbc.t_for(1 << 15, 1 << 12)
W_T = jbc.opening_len(2, 134, 1 << 12, t_b1, 15)
OUT["W16B1_t139_31"] = dict(t=t_b1, each=W_T, total=31 * W_T, with_2_endpoints_apart=31 * W_T + 2 * E_OPEN,
                            shared=31 * jbc.dedup(W_T, t_b1, 15) + 2 * E_OPEN)

# ---- error terms: removed 31 boundary openings' terms (run.rs:108 field 2^-113, column 2^-113.93 each)
e_today = 31 * (2.0 ** -113 + 2.0 ** -113.93)
e_add = 2.0 ** j["err_log2"]["added"]
OUT["err"] = dict(removed_log2=round(math.log2(e_today), 2), added_log2=j["err_log2"]["added"],
                  net_log2=round(math.log2(e_add - e_today), 2),
                  change_of_97_bit_figure=round(-math.log2(2.0 ** -97 + e_add - e_today) - 97, 4))

# ---- prover work and memory (MODEL, same rules as the 2026-11-29 note)
rows = j["committed_rows"]
OUT["prover"] = dict(
    today_ntt_points=31 * 38 * (1 << 15), j_ntt_points=rows * (1 << 20),
    today_leaf_bytes=31 * (1 << 15) * (38 * 8 + 32), j_leaf_bytes=(1 << 20) * (rows * 8 + 32),
    j_resident=dict(data=rows * ((1 << 19) + j["t1"]) * 8, encoded=rows * (1 << 20) * 8, merkle=(1 << 21) * 32),
    planes_i16_bytes=31 * (1 << 19) * 2)
OUT["prover"]["j_resident_total"] = sum(OUT["prover"]["j_resident"].values())

# ---- the head frame: 31 roots of 32 B become one
OUT["head_frame"] = dict(roots_today=31 * 32, root_j=32)

if __name__ == "__main__":
    print(json.dumps(OUT, indent=1))
