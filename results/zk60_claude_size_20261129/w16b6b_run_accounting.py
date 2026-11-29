"""W16B6B whole-run soundness accounting (installed Shieldstral T128 classifier, 26 blocks).

Standard library only; run with python3 -I. Every term below is built from the stated constants.
Three figures:
  today      the installed W16R2 classifier, as token_io/classify.rs::whole_run_of_classifier computes it;
  priced     the W16B6B candidate as built (Sol's overlay: the old A/H allowances kept, boundaries at the
             W16B1 geometry, plus L x block_compact::tower_error() in the omitted bound);
  true       the W16B6B candidate counted by what it opens: no old A/H openings, the itemised tower.
Each figure is given twice: in the native f64 order (what the transcript's floor comes from) and exactly
(Fractions; the irrational sumcheck constant 2^-117.2 is added as a float at the end).
"""

from fractions import Fraction as Q
from math import floor, log2

P = 2**64 - 2**32 + 1
E = P * P                      # |F_p^2|
L = 26                         # blocks
STAGES = L + 2                 # sumcheck stages counted by the native code (blocks + IN-C + OUT-C)
PCS_FIELD = -113.0             # run.rs PCS_FIELD_PER_OPENING_LOG2
SUMCHECK = -117.2              # run.rs SUMCHECK_PER_STAGE_LOG2
PCS_CEIL = 4096                # token_io.rs regular_opening_field_log2 carried ceiling

# classifier tier R1_MVP (token_io.rs:190): Q 256, stage rows 2^12 rate 1/4, token endpoint 2^8 rate 1/8
TIER_Q, STAGE_LOG, STAGE_RATE, EP_LOG, EP_RATE = 256, 12, 4, 8, 8
# mask commitment M (zk.rs:690-692, token_io.rs:1352-1353): RS(1024, 4096), 256 columns
MASK_VEC, MASK_DOM, MASK_Q = 1024, 4096, 256
# block regular openings (W16R2, D59 unique decoding): rows 2^14, rate 1/2, Q = pads = 280
CORE = (14, 2, 280)
EDGE_TODAY = (14, 2, 280)      # W16R2 boundaries
EDGE_B1 = (12, 8, 280)         # W16B1 boundaries (overlay.py:61-70; parameter line log_n12-rate8-pad280)

# LogUp numerator (derived convention), Sol's census of the installed T128 export
# (CLASSIFIER_FLOOR_ARITHMETIC.json; structure of run.rs::r13_block_logup_numerator and classify.rs:1396-1409)
EXTENTS = dict(L=16384, D=524288, F=2097152, Q=524288, Kv=131072, S=524288)
QUERIES = dict(L=2, D=19, F=7, Q=6, Kv=6, S=7)
T_D = 256 + 256 + 4096 * 4     # byte + exp + ACT3 at R13_MAX_SILU_GROUPS = 4
BLOCK_NUM = sum(EXTENTS[k] * QUERIES[k] for k in EXTENTS) + EXTENTS["S"] + EXTENTS["F"] + 4 * T_D - 1
IN_NUM = 4096 + 131072 * (3 + 12) + 128 * 12
OUT_NUM = 4096 * (1 + 4 + 2 * 4) + 3 * 256 - 1
LOGUP_NUM = L * BLOCK_NUM + IN_NUM + OUT_NUM

# tower shapes (block_compact.rs:34-38; row_fold/native.rs:261-276, switch.rs:46-50; tower.rs:477-513)
A_ROWS, H_ROWS = 36, 40
SRC = dict(width=2**20, pads=275, checks=275, code_log=21)
W2 = dict(width=2**15, pads=120, checks=120, code_log=20)
W3 = dict(width=1024, pads=120, checks=120, code_log=15)
W4 = dict(width=2048, pads=120, checks=120, code_log=16)
SRC_CLAIM_WEIGHTS = 111 + 44 + 1     # A claims, H site claims, H balance (row_fold/native/source.rs)


def row_vars(rows):
    return (rows - 1).bit_length()


def switch_rows(src_width, carried_pads, aux, next_width):
    return -(-(src_width + carried_pads + aux) // next_width)


# derived fold rounds and switch rows, as the code derives them
K1 = (A_ROWS + H_ROWS - 1).bit_length()                         # 76 rows -> 128 -> 7
W2_ROWS = switch_rows(SRC["width"], SRC["pads"], 2 * K1 + 1 + SRC["pads"], W2["width"])
K2 = row_vars(W2_ROWS)
W3_ROWS = switch_rows(W2["width"], W2["pads"], 1 + 2 * K2 + W2["pads"], W3["width"])
K3 = row_vars(W3_ROWS)
W4_ROWS = switch_rows(W3["width"], W3["pads"], 1 + 2 * K3 + W3["pads"], W4["width"])
assert (K1, W2_ROWS, K2, W3_ROWS, K3, W4_ROWS) == (7, 33, 6, 33, 6, 1)


def miss_ud(k, n, q):
    """delta/2 rule, exact: (1 - (e+1)/N)^q with e = floor((N-K)/2); needs 2e + K <= N (Half.lean:136, K there = degree)."""
    e = (n - k) // 2
    assert 2 * e + k <= n
    return Q(n - e - 1, n) ** q


def miss_gen(k, n, q):
    """D15 delta/3 rule, exact: ((2N + K)/(3N))^q."""
    return Q(2 * n + k, 3 * n) ** q


def ud_field(log_n, rate):
    nn = (1 << log_n) * rate
    return max(Q(nn + PCS_CEIL, E), Q(1, 2**113))


def b(x):
    return -log2(float(x))


# ---------------- the tower, per block ----------------
def stage(sh, rounds, lists):
    n, k, t = 2 ** sh["code_log"], sh["width"] + sh["pads"], sh["checks"]
    return dict(N=n, K=k, t=t, e=(n - k) // 2, rounds=rounds, lists=lists,
                col=miss_ud(k, n, t), lines=rounds * n)


TOWER = dict(first=stage(SRC, K1, 2), W2=stage(W2, K2, 2), W3=stage(W3, K3, 2), BASE=stage(W4, 0, 1))
TOWER["BASE"]["lines"] = 2 ** W4["code_log"]             # one line in lambda over (W4, mask)
T_COL = sum(s["lists"] * s["col"] for s in TOWER.values())
T_LINES = sum(s["lines"] for s in TOWER.values())
SMALL = (SRC_CLAIM_WEIGHTS                               # source claim batching, one count per weight
         + sum(1 + 2 * s["t"] for s in (TOWER["first"], TOWER["W2"], TOWER["W3"]))   # BAT weights
         + 2 * (K1 + K2 + K3)                            # fold sumchecks, degree 2
         + 3 + 1 + 1)                                    # three epsilons, lambda, BASE target
TOWER_TRUE = T_COL + Q(T_LINES + SMALL, E)
TOWER_NATIVE = T_COL + Q(T_LINES + PCS_CEIL, E)          # block_compact.rs:108-118


def tower_error_f64():
    """block_compact.rs::tower_error, transcribed operation for operation."""
    field = float(P) ** 2
    def miss(w, n, q):
        e = (n - w - q) // 2
        return (1.0 - (e + 1) / n) ** q
    fold_lines = ((7 << 21) + (6 << 20) + (6 << 15)) / field
    columns = 2.0 * (miss(1 << 20, 1 << 21, 275) + miss(1 << 15, 1 << 20, 120) + miss(1024, 1 << 15, 120)) \
        + miss(2048, 1 << 16, 120)
    return fold_lines + columns + ((1 << 16) + 4096) / field


# ---------------- whole run ----------------
def opening_list(edge, ah):
    """(log2 column terms in native push order, number at unique decoding, their field sum)."""
    def gen(log_n, rate, q):
        n = 1 << log_n
        return miss_gen(n + q, n * rate, q)
    col = []
    for _ in range(2):
        col += [gen(STAGE_LOG, STAGE_RATE, TIER_Q)] * 2 + [miss_gen(MASK_VEC, MASK_DOM, MASK_Q)]
    col.append(gen(EP_LOG, EP_RATE, TIER_Q))
    core = miss_ud((1 << CORE[0]) + CORE[2], (1 << CORE[0]) * CORE[1], CORE[2])
    e_term = miss_ud((1 << edge[0]) + edge[2], (1 << edge[0]) * edge[1], edge[2])
    for _ in range(L):
        col += ([core, core] if ah else []) + [miss_gen(MASK_VEC, MASK_DOM, MASK_Q)]
    col += [e_term] * (L + 1)
    special = (2 * L if ah else 0) + L + 1
    field = (2 * L if ah else 0) * ud_field(CORE[0], CORE[1]) + (L + 1) * ud_field(edge[0], edge[1])
    return col, special, field


def native_float(col, special, field, extra):
    """classify.rs:1381-1413 in f64 order: column, logup, omitted (+ overlay extra)."""
    column = sum(2.0 ** log2(float(x)) for x in col)
    logup = float(LOGUP_NUM) * 2.0 ** (-(2.0 * log2(float(P))))
    omitted = (len(col) - special) * 2.0 ** PCS_FIELD + float(field) + STAGES * 2.0 ** SUMCHECK + extra
    return -log2(column + logup + omitted)


def figure(name, edge, ah, tower_exact, tower_f64):
    col, special, field = opening_list(edge, ah)
    column = sum(col, Q(0))
    logup = Q(LOGUP_NUM, E)
    pcs = (len(col) - special) * Q(1, 2**113) + field
    towers = L * tower_exact if tower_exact else Q(0)
    sumcheck = STAGES * 2.0 ** SUMCHECK
    total = float(column + logup + pcs + towers) + sumcheck
    nat = native_float(col, special, field, L * tower_f64)
    print(f"\n[{name}] openings {len(col)} (unique-decoding {special}); towers {L if tower_exact else 0}")
    print(f"  column {b(column):8.3f}   logup {b(logup):8.3f}   pcs field {b(pcs):8.3f}   "
          f"sumcheck {-log2(sumcheck):8.3f}   towers {b(towers) if tower_exact else float('inf'):8.3f}")
    print(f"  whole run, exact {-log2(total):.4f} bits; native f64 order {nat:.4f} bits; floor {floor(nat)}")
    return -log2(total), nat, len(col), special


def main():
    print("W16B6B whole-run accounting, 2026-11-29 (p = 2^64 - 2^32 + 1, |E| = p^2 = 2^%.6f)" % log2(E))
    print(f"LogUp numerator: block {BLOCK_NUM:,}  in {IN_NUM:,}  out {OUT_NUM:,}  total {LOGUP_NUM:,}"
          f"  -> 2^-{b(Q(LOGUP_NUM, E)):.3f}")
    print("\nPer-opening terms (log2 of the column miss; field term separately):")
    for label, (lg, r, q) in (("old A/H, 2^14 rate 1/2 Q 280", CORE), ("W16R2 boundary", EDGE_TODAY),
                              ("W16B1 boundary, 2^12 rate 1/8 Q 280", EDGE_B1)):
        n = 1 << lg
        print(f"  {label:36s} K {n + q:>7,} N {n * r:>7,} e {(n * r - n - q) // 2:>7,}  column 2^-{b(miss_ud(n + q, n * r, q)):.2f}"
              f"  field 2^-{b(ud_field(lg, r)):.2f}")
    print(f"  stage A/H (tier, delta/3)            column 2^-{b(miss_gen(4096 + 256, 16384, 256)):.2f}  field 2^-113.00")
    print(f"  M (delta/3)                          column 2^-{b(miss_gen(MASK_VEC, MASK_DOM, MASK_Q)):.2f}  field 2^-113.00")
    print(f"  token endpoint in (tier, delta/3)    column 2^-{b(miss_gen(256 + 256, 2048, 256)):.2f}  field 2^-113.00")

    print("\nTower, per block (derived shapes: k1 %d, W2 rows %d, k2 %d, W3 rows %d, k3 %d, W4 rows %d):"
          % (K1, W2_ROWS, K2, W3_ROWS, K3, W4_ROWS))
    for name, s in TOWER.items():
        print(f"  {name:5s} N 2^{s['N'].bit_length() - 1:<2d} K {s['K']:>9,} e {s['e']:>9,} t {s['t']:3d} lists {s['lists']}"
              f"  column/list 2^-{b(s['col']):.2f}  line rounds {s['rounds'] if name != 'BASE' else 1}"
              f"  lines 2^-{b(Q(s['lines'], E)):.2f}")
    print(f"  columns 2^-{b(T_COL):.3f}; lines numerator {T_LINES:,} -> 2^-{b(Q(T_LINES, E)):.3f};"
          f" small-field count {SMALL} (native allowance {PCS_CEIL})")
    print(f"  per block: itemised 2^-{b(TOWER_TRUE):.4f}; native allowance exact 2^-{b(TOWER_NATIVE):.4f};"
          f" native f64 2^-{-log2(tower_error_f64()):.4f}")
    assert abs(-log2(tower_error_f64()) - b(TOWER_NATIVE)) < 1e-9
    print(f"  26 blocks: itemised 2^-{b(L * TOWER_TRUE):.4f}; native 2^-{b(L * TOWER_NATIVE):.4f}")

    today = figure("today: installed W16R2", EDGE_TODAY, True, None, 0.0)
    priced = figure("candidate as priced: old A/H allowances + W16B1 boundaries + towers", EDGE_B1, True,
                    TOWER_NATIVE, tower_error_f64())
    true_ = figure("candidate, true: no old A/H, W16B1 boundaries, itemised towers", EDGE_B1, False,
                   TOWER_TRUE, float(TOWER_TRUE))
    nat = figure("candidate, proposed native (part B): no old A/H, native tower allowance", EDGE_B1, False,
                 TOWER_NATIVE, tower_error_f64())
    excess = 2 * L * (miss_ud(2**14 + 280, 2**15, 280) + ud_field(14, 2))
    print(f"\nPricing excess of the old A/H allowances: 52 x (column + field) = 2^-{b(excess):.3f}")
    print(f"Conservative check: priced >= true  <=>  {priced[0]:.4f} <= {true_[0]:.4f}: {priced[0] <= true_[0]}")
    print(f"Floors: today {floor(today[1])}, priced {floor(priced[1])}, true {floor(true_[0])}, "
          f"proposed {floor(nat[1])}; D27 classifier minimum 95 (classify_tied.rs:554-560)")
    print(f"Parameter-line counts: priced {priced[2]} openings / {priced[3]} at unique decoding;"
          f" part B {nat[2]} / {nat[3]}")


if __name__ == "__main__":
    main()
