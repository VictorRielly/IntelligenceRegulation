"""J100 receipt-size delta against profile J (w16b6j-dev-v1), by formula from the wire layouts.

Read-only arithmetic. Every input is a constant from the code or the measured J receipt; the
sources are named in README.md. Run: python3 -I j100_cost.py
"""

J_PROOF = 31_275_588          # measured J proof bytes (JOINT_TRAINED_QUALIFICATION.json)
J_COMP = dict(framing=6048, slots=721728, joint_root=32, M=4556688, A=1801512, H=1099672,
              token_input=56308, block_AH_tower=22385200, joint_opening=648400)
BLOCKS = 26
LIMIT = 50_000_000            # D83: one classifier request < 50 MB

# ---- block H layout (layout.rs for_shape; block_compact.rs schedules; wide_claim.rs Layout::new)
LOG_COLS = 14                 # 2^14 columns per flat row
H_DATA_ROWS = 2516            # h_mask_base: sum over H planes of 2*rows_of(dom) (re, im)
A_WIDE_ROWS = 36
H_SITES = 44                  # (2606 - 2 - 2516) / 2
WIDE_LOG = 20


def wide_rows(data_rows, words_per_site):
    words = data_rows * (1 << LOG_COLS) + words_per_site * H_SITES
    return -(-words // (1 << WIDE_LOG))


H_WIDE_FP2 = wide_rows(H_DATA_ROWS, 2)          # 40 (asserted in block_compact.rs)
H_WIDE_FP4 = wide_rows(2 * H_DATA_ROWS, 4)      # Fp4 helper = 4 base limbs
assert H_WIDE_FP2 == 40
U_LANES_FP2, U_LANES_FP4 = 2, 4                 # native.rs physical_rows: Role::H rows + 2 (U, extension)

# ---- slot schedule at Shieldstral (recount_q280 8B list, +1 degree on SS, SSM, DZC), checked below
SLOTS = [(19, 1, 4), (19, 1, 4), (7, 1, 3), (14, 1, 4), (19, 1, 3), (12, 1, 2), (12, 1, 2), (12, 1, 2),
         (10, 2, 3), (10, 2, 3), (12, 1, 2), (12, 1, 2), (12, 1, 2), (14, 1, 2), (19, 1, 5), (19, 1, 4),
         (17, 1, 4), (19, 1, 4), (21, 1, 5), (14, 1, 3), (14, 1, 2), (19, 1, 2), (19, 1, 2)]
A_SITES = (2504 - 2 - 2280) // 2                # 111
TERMS = A_SITES + H_SITES + 2                   # + IO_IN, IO_OUT
slot_words = sum(1 + (m + e) * (d + 1) for m, e, d in SLOTS) + TERMS
assert slot_words * 16 == 27344, slot_words      # census.py geometry: 27,344 B per block
LOGUP = [3, 14, 15, 16, 17, 18, 19, 20]         # LZC, DZC, QZC, KVZC, SZC, FZC, TAB, ZS
ZC6 = [3, 14, 15, 16, 17, 18]                   # the six helper zero-checks

# ---- mask M (zk.rs MASK_Q, shape.rs m_rows = 2*23 + 4, ExecBlockWire mask column 8 + 8 mRows + 32 + 32*12)
def mask_col(m_rows):
    return 8 + 8 * m_rows + 32 + 32 * 12


# ---- tower rungs (trained_receipt.py tower_tail_bytes / tower_limit; joint_receipt_census.py RUNGS)
def later(q, lanes, rounds, depth, ext):           # ext = bytes per extension element (16 Fp2, 32 Fp4)
    return 32 + ext + 2 * ext * rounds + q * (8 + 32 + 8 * lanes + 32 * depth)


def base(lanes, ext, depth=16):
    return 32 + ext + ext * (2048 + 120) + 120 * (8 + 2 * (32 + 8 * lanes + 32 * depth))


def first_fixed(lanes_per_q, rounds, ext, q=275):  # frontier term (64 * dedup siblings) is unchanged
    return 8 + 32 + ext + 2 * ext * rounds + 8 * q + q * (8 * lanes_per_q + 64)


def block_tower(h_lanes, ext):
    # W2 (138 checks, depth 18), W3 (120, depth 15): physical (rows+1)*limbs, rows 33; BASE rows 1
    limbs = ext // 8
    return dict(first=first_fixed(A_WIDE_ROWS + h_lanes, 7, ext),
                w2=later(138, 34 * limbs, 6, 18, ext),
                w3=later(120, 34 * limbs, 6, 15, ext),
                base=base(1 * limbs, ext))


def joint_tower(ext):
    limbs = ext // 8
    out =dict(source=275 * 8 * (28 + limbs) + ext + 2 * ext * 5,
               w2=later(120, 34 * limbs, 6, 18, ext),
               w3=later(120, 18 * limbs, 5, 14, ext),
               base=base(1 * limbs, ext, depth=15))
    return out


def pct(x):
    return 100.0 * x / J_PROOF


def show(title, rows):
    print(f"\n== {title}")
    tot_b = tot_r = 0
    for name, per_block, per_run in rows:
        tot_b += per_block
        tot_r += per_run
        print(f"  {name:58s} {per_block:>10,} B/block {per_run:>12,} B/run {pct(per_run):7.3f}%")
    print(f"  {'TOTAL':58s} {tot_b:>10,} B/block {tot_r:>12,} B/run {pct(tot_r):7.3f}%")
    print(f"  J100 receipt {J_PROOF + tot_r:,} B = {(J_PROOF + tot_r) / 1e6:.3f} MB; under 50 MB: {J_PROOF + tot_r < LIMIT}")
    return tot_r


print(f"H wide rows: Fp2 {H_WIDE_FP2}, Fp4 {H_WIDE_FP4}; union A+H rows {A_WIDE_ROWS + H_WIDE_FP2} -> "
      f"{A_WIDE_ROWS + H_WIDE_FP4} (first-rung fold rounds stay 7 while <= 128)")
print(f"first-rung words per query: {A_WIDE_ROWS + H_WIDE_FP2 + U_LANES_FP2} -> {A_WIDE_ROWS + H_WIDE_FP4 + U_LANES_FP4}")
print(f"slot words per block {slot_words} (27,344 B), LogUp slots' words "
      f"{sum(1 + (SLOTS[s][0] + SLOTS[s][1]) * (SLOTS[s][2] + 1) for s in LOGUP)}")

# ---- (a) LogUp helpers in Fp4 (direct: options i, ii, iii have these bytes)
dq = 8 * ((H_WIDE_FP4 + U_LANES_FP4) - (H_WIDE_FP2 + U_LANES_FP2)) * 275
lk_slot_words = sum(1 + (SLOTS[s][0] + SLOTS[s][1]) * (SLOTS[s][2] + 1) for s in LOGUP) + H_SITES
lk_slots = 16 * lk_slot_words
m_rows_new = 50 + 2 * len(LOGUP)
m_rows_delta = 8 * (m_rows_new - 50) * 261
bt2, bt4 = block_tower(H_WIDE_FP2 + U_LANES_FP2, 16), block_tower(H_WIDE_FP4 + U_LANES_FP4, 32)
fold_first = (bt4["first"] - bt2["first"]) - dq
jt2, jt4 = joint_tower(16), joint_tower(32)
rows = [
    ("(a1) H columns in the first rung (+U lanes), 275 queries", dq, BLOCKS * dq),
    ("(a2) LogUp slots' messages and H terminals in Fp4", lk_slots, BLOCKS * lk_slots),
    ("(a3) M: +16 mask rows (8 LogUp slots x 2) x 261 columns", m_rows_delta, BLOCKS * m_rows_delta),
    ("(b1) first-rung fold messages + mask sum in Fp4", fold_first, BLOCKS * fold_first),
    ("(b2) W2 lanes 68 -> 136, fold messages", bt4["w2"] - bt2["w2"], BLOCKS * (bt4["w2"] - bt2["w2"])),
    ("(b3) W3 lanes 68 -> 136, fold messages", bt4["w3"] - bt2["w3"], BLOCKS * (bt4["w3"] - bt2["w3"])),
    ("(b4) BASE response and lanes in Fp4", bt4["base"] - bt2["base"], BLOCKS * (bt4["base"] - bt2["base"])),
    ("(b5) joint tower (stage 27, once)", 0, sum(jt4.values()) - sum(jt2.values())),
    ("(c)  mask checks 256 -> 261 (5 x 824 B)", 5 * mask_col(50), BLOCKS * 5 * mask_col(50)),
]
direct = show("Direct translation (Fp4 helpers as 4 base limbs; tower geometry unchanged)", rows)
print("  joint parts:", {k: jt4[k] - jt2[k] for k in jt4})

# ---- (ii)/(iii): split each Fp4 constraint into its two Fp2 coordinates C0, C1 (or two Fp2
#   repetitions) and batch them into the slot's existing Fp2 random combination: the slot stays an
#   Fp2 sumcheck (messages and masks unchanged); only the H terminals double (+44 words) and the
#   value-0 sum claim gains its second coordinate (+1 word).
ii_slots = 16 * (H_SITES + 1)
rows_ii = [rows[0], ("(a2) H terminals +44 words, second sum coordinate +1", ii_slots, BLOCKS * ii_slots),
           ("(a3) M rows unchanged", 0, 0)] + rows[3:]
split = show("Option (ii)/(iii): coordinates batched into the Fp2 slots; tower as direct", rows_ii)

# ---- (iv) norm form: helper h' = 1/N(alpha - a) in Fp2, Fp4 helper = conj(alpha - a) * h'
#   H unchanged except the U fold-mask lanes; zero-check degree +2 (upper, pair helpers), two
#   coordinate sum claims and masked per-domain partial sums (estimate: 2 words x 7 domains + 6).
dq_iv = 8 * (U_LANES_FP4 - U_LANES_FP2) * 275
deg_words = 2 * sum(SLOTS[s][0] + SLOTS[s][1] for s in ZC6)
sum_words = 2 * 7 + 6
iv_slots = 16 * (deg_words + sum_words)
rows_iv = [
    ("(a1) H: only the U fold-mask lanes 2 -> 4", dq_iv, BLOCKS * dq_iv),
    ("(a2) zero-check degree +2 (upper) and sum words [ESTIMATE]", iv_slots, BLOCKS * iv_slots),
    ("(a3) M rows unchanged", 0, 0),
] + rows[3:]
norm = show("Option (iv): LogUp at alpha in Fp4 with Fp2 norm helpers; tower as direct", rows_iv)

# ---- tower re-geometry (ESTIMATE): W2 width 2^16 code 2^19 (17 rows, 72 lanes, 5 rounds);
#   W3 width 2^12 code 2^17 (17 rows, 72 lanes, 5 rounds); BASE 3 rows x 2048 in Fp4.
w2r = later(138, 72, 5, 19, 32) - bt2["w2"]
w3r = later(120, 72, 5, 17, 32) - bt2["w3"]
bsr = (bt4["base"] - bt2["base"]) + 120 * 2 * 8 * 8
direct_later = sum(bt4[k] - bt2[k] for k in ("w2", "w3", "base"))
print(f"\n== Tower re-geometry [ESTIMATE]: W2 {w2r:,}, W3 {w3r:,}, BASE {bsr:,} B/block = {w2r + w3r + bsr:,} "
      f"vs direct {direct_later:,}; saves {BLOCKS * (direct_later - (w2r + w3r + bsr)):,} B/run")
best = norm - BLOCKS * (direct_later - (w2r + w3r + bsr))
best_ii = split - BLOCKS * (direct_later - (w2r + w3r + bsr))
print(f"   (ii) + re-geometry: +{best_ii:,} B/run ({pct(best_ii):.2f}%), receipt {(J_PROOF + best_ii) / 1e6:.3f} MB")
print(f"   (iv) + re-geometry: +{best:,} B/run ({pct(best):.2f}%), receipt {(J_PROOF + best) / 1e6:.3f} MB")

# ---- endpoint stage LogUp (not in the J100 plan; RECORD 1(a) keeps stage windows in Fp2)
ep = 256 * 8 * ((76 - 2) + (38 - 2))
print(f"\nIf the stage-in/out LogUp also moved to Fp4 helpers (upper estimate): +{ep:,} B/run")

# ---- prover-time estimates from the measured J phase profile (37.962 s wall, 166.405 CPU-s)
H = dict(pack=(0.975, 0.975), alloc=(0.828, 0.828), prepare=(0.370, 2.718), ntt=(0.619, 1.650),
         hash=(2.753, 20.441))
f = (H_WIDE_FP4 + U_LANES_FP4) / (H_WIDE_FP2 + U_LANES_FP2) - 1
h_w = f * sum(w for w, _ in H.values())
h_c = f * sum(c for _, c in H.values())
est = [("source_H word-proportional steps x%.3f" % (1 + f), h_w, h_c),
       ("LogUp helper arithmetic (<= x3 of other_block_marks 0.814/3.800)", 2 * 0.814, 2 * 3.800),
       ("first_fold: rows 76->115 and Fp4 x base (x3.03 of 2.936/8.599)", 2.03 * 2.936, 2.03 * 8.599),
       ("w2_add_terms x2 (4.246/33.464)", 4.246, 33.464),
       ("w2_commit hash x2 (0.944/5.699 of 1.336/6.767)", 0.944, 5.699),
       ("second (W3) x2 (2.031/4.457)", 2.031, 4.457),
       ("third + base x2 (0.533/1.263)", 0.533, 1.263),
       ("LogUp slots in Fp4 (~43% of slot work x2; 3.644/4.177)", 0.43 * 3.644, 0.43 * 4.177)]
print("\n== Prover time, direct translation [ESTIMATE by scaling measured phases]")
tw = tc = 0
for n, w, c in est:
    tw += w
    tc += c
    print(f"  {n:66s} +{w:6.2f} s wall +{c:7.2f} CPU-s")
print(f"  TOTAL +{tw:.1f} s wall (+{100 * tw / 37.962:.0f}%), +{tc:.1f} CPU-s (+{100 * tc / 166.405:.0f}%)")
iv_w = tw - h_w - 2 * 0.814 - 2.03 * 2.936 + 1.0 * 2.936 + 0.5 * 0.814
iv_c = tc - h_c - 2 * 3.800 - 2.03 * 8.599 + 1.0 * 8.599 + 0.5 * 3.800
print(f"  option (iv): +{iv_w:.1f} s wall (+{100 * iv_w / 37.962:.0f}%), +{iv_c:.1f} CPU-s "
      f"(+{100 * iv_c / 166.405:.0f}%) [first fold x2 at 76 rows, helper norms ~+50%]")
