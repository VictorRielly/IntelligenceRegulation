# Tick 78 (queue item 101): the boundary and endpoint openings under B6a, counted and priced.
# Standard library only. Every constant is labelled with its source.
# COUNTED shape (shape.rs:1096-1123, run.rs:50 and :798, boundary.rs:186-196, protocol.rs:348-401, pcs.rs:1235-1336):
N_LOG, NN_LOG, Q, PATH = 14, 15, 280, 15          # W16R2: log_cols 14, rate 1/2, Q 280, tree depth 15
n, nn = 1 << N_LOG, 1 << NN_LOG
data_rows = (128 * 4096) >> N_LOG                  # t_pad 128 x d_pad 4096 = 2^19 words (8B and Shieldstral alike)
SITES = 2                                          # run.rs:50 BOUNDARY_SITES
b_rows = data_rows + 2 * SITES + 2                 # boundary.rs:186-188 -> 38
e_rows = data_rows + 5                             # endpoint_g::MASK_ROWS = 5 -> 37 (shape.rs:703)
b_groups, e_groups = SITES, 1                      # want_groups = 2 (run_fork.rs:2937 check_opening), endpoint one claim (protocol.rs:390)
print("data rows", data_rows, "| boundary rows", b_rows, "groups", b_groups, "vectors", b_groups + 1,
      "| endpoint rows", e_rows, "groups", e_groups, "vectors", e_groups + 1)

def opening_bytes(groups, rows):                   # wire.rs:106-108 as quoted in the build plan
    return (groups + 1) * (n + Q) * 16 + Q * (8 + 8 * rows + 32 + 32 * PATH)
b_bytes, e_bytes = opening_bytes(b_groups, b_rows), opening_bytes(e_groups, e_rows)
print("boundary opening bytes", b_bytes, "(plan table: 1,030,592)")
print("endpoint opening bytes", e_bytes)
assert b_bytes == 1_030_592
assert 31 * (b_groups + 1) + 2 * (e_groups + 1) == 97     # the plan's 'W_join of 97 vectors'

# per request
L8 = 32
tail8 = (L8 - 1) * b_bytes + 2 * e_bytes
print("8B D55 tail bytes: 31 boundaries + 2 endpoints =", tail8, "=", round(100 * tail8 / 818_728_480, 2), "% of 818,728,480")
cls = 27 * b_bytes
print("classifier 27 boundaries =", cls, "=", round(100 * cls / 669_561_472, 2), "% of 669,561,472")

# DERIVED time of one opening on one thread: butterflies x tick 56/57 rates + multiplications
bf_per_encode = 14 * (n // 2) + 15 * (nn // 2)     # tick 60: 114,688 + 245,760 = 360,448
assert bf_per_encode == 360_448
def derive(vectors):
    enc = 2 * vectors                              # re and im parts encoded separately (pcs.rs:1292-1303)
    bf = enc * bf_per_encode
    mults = enc * (n + (n + Q))                    # 1/n scale + coset powers (tick 60: 3.11 M for 94 encodes)
    lo = bf * 2.11e-9 + mults * 1.12e-9
    hi = bf * 2.67e-9 + mults * 1.12e-9
    return enc, bf, lo * 1e3, hi * 1e3
for name, v in (("boundary", 3), ("endpoint", 2)):
    enc, bf, lo, hi = derive(v)
    print(f"{name}: {enc} encodes, {bf/1e6:.3f} M butterflies, one thread {lo:.2f} to {hi:.2f} ms (encodes only)")

# MEASURED (results/zk60_verify_1t_installed_20261127/reading_t1a.txt): boundary row 5.2 ms median, 5.2 to 6.9, one thread, 26 tables
M_MED, M_MAX = 5.2, 6.9
e_med = M_MED * (2 * 2) / (2 * 3)                  # scale by encodes (4 of 6); the other work is smaller than the encodes
e_max = M_MAX * (2 * 2) / (2 * 3)
print(f"endpoint scaled from the measured row: {e_med:.2f} (median) to {e_max:.2f} ms (max)")
one_lo = 31 * M_MED + 2 * e_med
one_hi = 31 * M_MAX + 2 * e_max
print(f"8B tail, one thread: {one_lo:.0f} to {one_hi:.0f} ms")
cls_lo = 26 * M_MED
print(f"classifier, 26 table rows at one thread: {cls_lo:.0f} ms (to {26*M_MAX:.0f}); the 27th is inside OUT-C's 21 ms row")

# default pool: the encodes run under par_iter over the vectors (pcs.rs:1292-1294); each NTT is serial (pcs.rs:674-693)
# so wall time of the encode part is at best one vector's 2 encodes = 1/3 (boundary) or 1/2 (endpoint) of the serial figure
b_dp_lo, b_dp_hi = M_MED / 3, M_MED
e_dp_lo, e_dp_hi = e_med / 2, e_med
dp_lo = 31 * b_dp_lo + 2 * e_dp_lo
dp_hi = 31 * b_dp_hi + 2 * e_dp_hi
print(f"8B tail, default pool (ASSUMED perfect overlap to none): {dp_lo:.0f} to {dp_hi:.0f} ms")

# against the records
print("one-thread 8B request, diagonal weights: 8.815 s (set1, t1 mean of 9.04 and 8.59)")
print(f"  tail share one thread: {100*one_lo/8815:.1f} to {100*one_hi/8815:.1f} %")
print("default-pool serial line 3.34 to 3.77 s; six-worker line 1.25 to 1.71 s (set1)")
print(f"  tail share of the serial line: {100*dp_lo/3770:.1f} to {100*dp_hi/3340:.1f} %")
print(f"  tail share of the six-worker line: {100*dp_lo/1710:.1f} to {100*dp_hi/1250:.1f} %")
print(f"  against tick 58's 1.88 s: {100*dp_lo/1880:.1f} to {100*dp_hi/1880:.1f} % (that figure is withdrawn; see handoff)")
print(f"  classifier: 26 x 5.2 ms = {26*5.2:.0f} ms of 9,620 ms of block-proof checks = {100*26*5.2/9620:.1f} %")
# what the B6a switch would save in time if it did reach these openings: the re-encodes of the same vectors
print(f"  at most the re-encodes: boundary {M_MED} ms a block out of 338.9 ms = {100*M_MED/338.9:.1f} %")
print("bytes the switch would remove (plan 333.4 vs 354.0 MB, classifier):", round((354.0-333.4),1), "MB")
