"""Byte and error count for ONE joint commitment of the 27 classifier boundaries (proposal of 2026-11-29).

Run:  python3 -I results/zk60_claude_size_20261129/joint_boundary_count.py > results/zk60_claude_size_20261129/joint_boundary_count.out.txt

Standard library only; no file is read. Labels:
  CODE      a count or formula read off the built prover (file:line in the comments);
  MEASURED  quoted from Astra's census (results/zk60_astra_20261026/app_small_receipt_20261129/CENSUS.json);
  MODEL     derived by a stated rule.
The opening, t, Merkle and tower rules are copied from the B6 design's model
(results/zk60_effplan_20261105/b6/model.py: opening_len 52-53, column_term_bits 109-114, t_for 117-122,
merkle_auth_nodes 128-133, stage_bytes 136-142, tower 145-170, the b6b tower search 218-227), so that the
figures are comparable with the design's tables.
"""
import json
import math

OUT = {}
L = 26                       # CODE: installed Shieldstral run, 26 blocks
NB = L + 1                   # 27 boundaries B_0 .. B_26 (classify.rs:1686-1691, j = 0 ..= l)
PLANE = 128 * 4096           # CODE: t_pad x d_pad = 2^19 words per boundary plane
P_GOLD = (1 << 64) - (1 << 32) + 1
LOG_P2 = 2 * math.log2(P_GOLD)
PARITY_BITS = 113.93         # today's per-list column target (D59, delta/2)


# ---------------------------------------------------------------- rules copied from the B6 model
def opening_len(groups, rows, n, q, path):
    """CODE (wire.rs opening_len, as model.py:52-53): (groups+1)(n+q)16 + q(8 + 8 rows + 32 + 32 path)."""
    return (groups + 1) * (n + q) * 16 + q * (8 + rows * 8 + 32 + path * 32)


def column_term_bits(N, K, t):
    e = (N - K) // 2
    if e < 0:
        return 0.0
    return -t * math.log2(1 - (e + 1) / N)


def t_for(N, msg, bits=PARITY_BITS):
    for t in range(1, N):
        if column_term_bits(N, msg + t, t) >= bits:
            return t
    return None


def merkle_auth_nodes(t, depth):
    """expected sibling digests of a deduplicated opening of t uniform leaves of 2^depth"""
    def distinct(level):
        width = 1 << (depth - level)
        return width * (1 - (1 - 1 / width) ** t)
    return sum(2 * distinct(i + 1) - distinct(i) for i in range(depth))


def stage_bytes(t, log_n, entry_bytes, trees=1, multiproof=False):
    paths = trees * merkle_auth_nodes(t, log_n) * 32 if multiproof else t * trees * log_n * 32
    return int(t * (8 + trees * 32 + entry_bytes) + paths)


def tower(m0, rows0_fp2, c0, plan, multiproof=False, base_rows=2):
    out, total = [], 0
    stages, m = [(m0, rows0_fp2, c0)], m0
    for k_next, c_next in plan:
        m -= k_next
        stages.append((m, (1 << k_next) + (1 if k_next else 0), c_next))
    for idx, (m, rows, c) in enumerate(stages):
        n_code = m + c
        t = t_for(1 << n_code, 1 << m)
        if t is None:
            return None, None
        b = stage_bytes(t, n_code, (rows + 2) * 16, multiproof=multiproof)
        k_fold = math.ceil(math.log2(rows)) if rows > 1 else 0
        fold_msgs = (2 * k_fold + 1) * 16
        out.append(dict(rows_fp2=rows, log_msg=m, log_N=n_code, t=t, opened_bytes=b, fold_rounds=k_fold,
                        column_term_bits=round(column_term_bits(1 << n_code, (1 << m) + t, t), 2)))
        total += b + fold_msgs + 32
        if idx == len(stages) - 1:
            base = base_rows * ((1 << m) + t) * 16 + 16
            out.append(dict(base_sent_bytes=base))
            total += base
    return total, out


def best_tower_after_fold(ell, multiproof=False):
    """the b6b search (model.py:218-227): switch the folded row into 2^k2 rows (+ a rest row) at rate 2^-c2, ..."""
    best = None
    for k2 in range(3, 9):
        for c2 in (2, 3, 4, 5):
            for k3 in range(0, 7):
                for c3 in (3, 4, 5, 6, 7):
                    rest = [(0, c3)] if k3 == 0 else [(k3, c3), (0, c3)]
                    if ell - k2 - sum(k for k, _ in rest) < 4:
                        continue
                    tb, det = tower(ell - k2, (1 << k2) + 1, c2, rest, multiproof)
                    if tb is not None and (best is None or tb < best[0]):
                        best = (tb, [(k2, c2)] + rest, det)
    return best


# ---------------------------------------------------------------- 1. today and Astra's W16B1
TODAY_EACH = opening_len(2, 38, 1 << 14, 280, 15)      # CODE: 38 rows (boundary.rs:186), log_n 14, Q 280, rate 1/2
assert TODAY_EACH == 1_030_592                         # MEASURED: CENSUS.json block.boundary
W16B1_EACH = opening_len(2, 134, 1 << 12, 280, 15)     # Astra: 128 data rows of 2^12 + 4 + 2, rate 1/8, N 2^15
assert W16B1_EACH == 655_808
t_b1 = t_for(1 << 15, 1 << 12)                          # delta/2 at rate 1/8 with q_pad = t
W16B1_T = opening_len(2, 134, 1 << 12, t_b1, 15)


def dedup(each_full, t, depth):
    """the same opening with each tree's repeated siblings sent once"""
    return int(each_full - t * depth * 32 + merkle_auth_nodes(t, depth) * 32)


OUT["boundaries_today"] = dict(each=TODAY_EACH, total=NB * TODAY_EACH,
                               total_dedup=NB * dedup(TODAY_EACH, 280, 15))
OUT["W16B1_Q280"] = dict(each=W16B1_EACH, total=NB * W16B1_EACH, total_dedup=NB * dedup(W16B1_EACH, 280, 15),
                         column_bits=round(column_term_bits(1 << 15, (1 << 12) + 280, 280), 2))
OUT["W16B1_delta_half_t"] = dict(t=t_b1, each=W16B1_T, total=NB * W16B1_T, total_dedup=NB * dedup(W16B1_T, t_b1, 15),
                                 column_bits=round(column_term_bits(1 << 15, (1 << 12) + t_b1, t_b1), 2))


# ---------------------------------------------------------------- 2. the joint commitment J
def joint(ell, multiproof=False):
    per_row = 1 << ell
    data_rows = NB * PLANE / per_row                      # 27 at 2^19, 13.5 at 2^20
    sites = 2 * NB                                        # 54 claim sites, one compact pair (2 Fp cells) each
    mask_cells = 2 * sites
    if ell == 19:
        fold_rows = NB + 1                                # 27 plane rows + 1 row: 108 mask cells, the rest uniform fill
    else:
        fold_rows = math.ceil(data_rows)                  # the last half row holds B_26; the other half the mask cells
        assert (fold_rows - data_rows) * per_row >= mask_cells
    u_rows = 2                                            # U (Fp2 coefficients) as two Fp rows outside the fold domain
    committed = fold_rows + u_rows
    k = math.ceil(math.log2(fold_rows))
    N = 1 << (ell + 1)
    t1 = t_for(N, per_row)
    s1 = stage_bytes(t1, ell + 1, committed * 8, multiproof=multiproof)
    fold_msgs = (2 * k + 1) * 16
    tb, plan, det = best_tower_after_fold(ell, multiproof)
    k2 = plan[0][0]
    aux_need = t1 + (2 * k + 1) + t1                      # folded old pads + U's words + U's pads (Fp2 cells)
    rest_row = 1 << (ell - k2)
    assert aux_need <= rest_row, "W2's rest row cannot carry the pads and U"
    total = s1 + fold_msgs + tb + 32                      # + J's root
    # soundness terms (B6 design 4.1 per-round formulas)
    p2 = 2.0 ** LOG_P2
    e_fold = k * (N / p2 + 2 / p2)                        # mca_rsCode line N/p^2 + sumcheck round 2/p^2
    e_col = 2.0 ** -column_term_bits(N, per_row + t1, t1)
    e_u = e_col                                           # U rows' generator check at the same t1 positions
    e_bat = 3 / p2                                        # BAT, epsilon, BASE lambda
    e_tower = 0.0
    for st in det:
        if "log_N" in st:
            e_tower += st["fold_rounds"] * (2.0 ** st["log_N"] / p2 + 2 / p2) + 2.0 ** -st["column_term_bits"] + 3 / p2
    e_add = e_fold + e_col + e_u + e_bat + e_tower
    return dict(ell=ell, committed_rows=committed, fold_rows=fold_rows, fold_rounds=k, sites=sites, N_log=ell + 1,
                t1=t1, column_bits=round(column_term_bits(N, per_row + t1, t1), 2), stage1_bytes=s1,
                fold_msg_bytes=fold_msgs, tower_bytes=tb, tower_plan=plan, tower=det, rest_row_cells=rest_row,
                aux_cells_needed=aux_need, total=total,
                fits_ntt_log_max_20=(ell + 1) <= 20,
                err_log2=dict(fold=round(math.log2(e_fold), 2), column=round(math.log2(e_col), 2),
                              tower=round(math.log2(e_tower), 2), added=round(math.log2(e_add), 2)))


for ell in (19, 20):
    OUT[f"joint_ell{ell}"] = joint(ell)
    OUT[f"joint_ell{ell}_dedup"] = joint(ell, multiproof=True)

# today's 27 openings' terms (run.rs:108 field 2^-113 per opening; column 2^-113.93 each)
e_today = NB * (2.0 ** -113 + 2.0 ** -113.93)
OUT["err_removed_log2"] = round(math.log2(e_today), 2)
e_added = 2.0 ** OUT["joint_ell19"]["err_log2"]["added"]
OUT["err_net_log2_ell19"] = round(math.log2(e_added - e_today), 2)
# effect on a whole-run figure of about 2^-97 (the installed receipts' reported floor; MEASURED in the pilot report)
OUT["floor_change_bits_at_97"] = round(-math.log2(2.0 ** -97 + e_added - e_today) - 97, 4)

# ---------------------------------------------------------------- 3. the request budget (Astra's census, Sol's model)
LIMIT = 50_000_000 - 1                                  # strict "under 50,000,000"
RECEIPT = 669_561_472                                   # MEASURED
BLOCK_AH = 26 * (15_619_648 + 8_649_280)                # MEASURED: 630,992,128
RETAINED = RECEIPT - BLOCK_AH - NB * TODAY_EACH         # 10,743,360
assert RETAINED == 10_743_360
SOL_FIRST = 14_471_600                                  # MODEL (Sol's adapter, 26 blocks, full paths)
TOWERS = 26 * (383_712 + 240)                           # MODEL (Astra's later tower + Sol's fold messages)
FRAME_DELTA = -NB * 32                                  # 27 boundary roots leave the segments (J's root is in J's total)
left = LIMIT - RETAINED - SOL_FIRST - TOWERS
OUT["budget"] = dict(retained=RETAINED, sol_first_opening=SOL_FIRST, block_towers=TOWERS,
                     left_for_boundaries=left)
rows = []
for name, b, fd in (("today's 27 openings", NB * TODAY_EACH, 0),
                    ("W16B1, Q 280 (Astra)", NB * W16B1_EACH, 0),
                    (f"W16B1, rate 1/8, t {t_b1}", NB * W16B1_T, 0),
                    (f"W16B1, rate 1/8, t {t_b1}, shared siblings", NB * dedup(W16B1_T, t_b1, 15), 0),
                    ("joint J, rows 2^19", OUT["joint_ell19"]["total"], FRAME_DELTA),
                    ("joint J, rows 2^19, shared siblings", OUT["joint_ell19_dedup"]["total"], FRAME_DELTA),
                    ("joint J, rows 2^20", OUT["joint_ell20"]["total"], FRAME_DELTA),
                    ("joint J, rows 2^20, shared siblings", OUT["joint_ell20_dedup"]["total"], FRAME_DELTA)):
    req = RETAINED + SOL_FIRST + TOWERS + b + fd
    rows.append(dict(option=name, boundary_bytes=b, request_bytes=req, headroom=LIMIT - req))
OUT["request_table"] = rows

# ---------------------------------------------------------------- 4. prover work and memory (MODEL)
j = OUT["joint_ell19"]
OUT["prover"] = dict(
    today_ntt_points=NB * 38 * (1 << 15), joint_ntt_points=j["committed_rows"] * (1 << 20),
    today_leaf_bytes=NB * (1 << 15) * (38 * 8 + 32), joint_leaf_bytes=(1 << 20) * (j["committed_rows"] * 8 + 32),
    joint_resident_bytes=dict(data=j["committed_rows"] * ((1 << 19) + j["t1"]) * 8,
                              encoded=j["committed_rows"] * (1 << 20) * 8, merkle=(1 << 21) * 32),
    planes_i16_bytes=NB * PLANE * 2)
OUT["prover"]["joint_resident_total"] = sum(OUT["prover"]["joint_resident_bytes"].values())

if __name__ == "__main__":
    print("joint boundary count (MODEL unless marked)")
    print(f"today: {NB} x {TODAY_EACH:,} = {NB * TODAY_EACH:,} B (CODE formula = MEASURED census)")
    print(f"W16B1 Q280: {NB} x {W16B1_EACH:,} = {NB * W16B1_EACH:,} B; column bits {OUT['W16B1_Q280']['column_bits']}")
    print(f"W16B1 delta/2 at rate 1/8: t = {t_b1}, {NB} x {W16B1_T:,} = {NB * W16B1_T:,} B; "
          f"column bits {OUT['W16B1_delta_half_t']['column_bits']}; shared siblings {OUT['W16B1_delta_half_t']['total_dedup']:,} B")
    for key in ("joint_ell19", "joint_ell19_dedup", "joint_ell20", "joint_ell20_dedup"):
        v = OUT[key]
        print(f"{key}: rows {v['committed_rows']} (fold {v['fold_rows']}, {v['fold_rounds']} rounds), N 2^{v['N_log']}, "
              f"t1 {v['t1']} ({v['column_bits']} bits), stage1 {v['stage1_bytes']:,}, fold msgs {v['fold_msg_bytes']}, "
              f"tower {v['tower_bytes']:,} plan {v['tower_plan']}, total {v['total']:,} B; "
              f"fits NTT 2^20: {v['fits_ntt_log_max_20']}; errors log2 {v['err_log2']}")
    print(f"today's 27 openings' terms removed: 2^{OUT['err_removed_log2']}; net added at rows 2^19: "
          f"2^{OUT['err_net_log2_ell19']}; change of a 97-bit whole-run figure: {OUT['floor_change_bits_at_97']} bits")
    print(f"budget left for boundaries (strict < 50,000,000): {left:,} B")
    for r in rows:
        print(f"  {r['option']:<45} boundaries {r['boundary_bytes']:>12,}  request {r['request_bytes']:>12,}  headroom {r['headroom']:>12,}")
    print("prover:", json.dumps(OUT["prover"]))
    print(json.dumps(OUT, indent=1))
