"""Tick 77 (queue item 114): which public tables of a verifier block have a cheap MLE at the slots' end points.

Standard library only. Run as `python3 -I <this file>`; under a second. Reads the retained verifier export of the
installed profile (public data) only to look at the structure of `silu_group_ids`; everything else is arithmetic.

Part 1: each closed form or reduced sum is checked against the brute-force multilinear extension over the prime
        field 2^61-1 (the algebra is the same over any field, so the check carries to Fp2), small shapes, many
        random points. These checks are about the formulas, not about the prover.
Part 2: counts per class at the 8B profile and at the installed profile, entries removed, products left.
Part 3: the measured one-thread slot rows of the installed profile (results/zk60_verify_1t_installed_20261127)
        against the counts.
"""
import os
import random
import struct
from collections import Counter

P = (1 << 61) - 1
rng = random.Random(77)
failed = []


def check(name, ok):
    print(("ok   " if ok else "FAIL ") + name)
    if not ok:
        failed.append(name)


def rnd():
    return rng.randrange(1, P)


def eq_table(r):
    t = [1]
    for ri in r:  # MSB first: the first coordinate is the top bit of the index
        t = [x * f % P for x in t for f in ((1 - ri) % P, ri)]
    return t


def mle(v, r):
    assert len(v) == 1 << len(r)
    return sum(a * e for a, e in zip(v, eq_table(r))) % P


def bits_msb(x, n):
    return [(x >> (n - 1 - i)) & 1 for i in range(n)]


# ---------------------------------------------------------------- part 1
print("== part 1: formulas against the brute-force MLE (prime 2^61-1) ==")

# (a) causal mask: cube (h, t, j) MSB first, value [j <= t] (argument.rs:2828-2831), head axis free
def mask_closed(rt, rj):
    # compare from the least significant pair up: g = [j <= t on the bits seen so far]
    g = 1
    for a, b in zip(reversed(rt), reversed(rj)):  # a: t coordinate, b: j coordinate
        ab = a * b % P
        lt = (a - ab) % P                      # j bit 0, t bit 1: j < t whatever the lower bits
        eqb = (1 - a - b + 2 * ab) % P          # equal bits: the lower bits decide
        g = (lt + eqb * g) % P                  # (j bit 1, t bit 0: 0)
    return g


def products_mask(m):
    return 2 * m  # one for a*b and one for eqb*g per bit pair (the first pair needs one fewer)


for (hb, m) in ((2, 3), (1, 4), (3, 2)):
    T = 1 << m
    v = [1 if (x % T) <= ((x // T) % T) else 0 for x in range(1 << (hb + 2 * m))]
    ok = True
    for _ in range(20):
        r = [rnd() for _ in range(hb + 2 * m)]
        rt, rj = r[hb:hb + m], r[hb + m:]
        ok &= mle(v, r) == mask_closed(rt, rj)
    check(f"causal mask closed form, {hb} head bits, {m} position bits", ok)

# (b) threshold [j < lim] on n bits, general recursion; and the repo's BitForm special cases (pad.rs:114-147)
def thr_closed(lim, r):
    n = len(r)
    g = 0
    for k in range(n):  # bit k from the least significant
        rk = r[n - 1 - k]
        if (lim >> k) & 1:
            g = ((1 - rk) + rk * g) % P
        else:
            g = (1 - rk) * g % P
    return g


for n, lim in ((6, 24), (6, 40), (6, 36), (5, 20), (4, 12), (4, 8), (7, 100)):
    v = [1 if j < lim else 0 for j in range(1 << n)]
    ok = all(mle(v, r) == thr_closed(lim, r) for r in ([rnd() for _ in range(n)] for _ in range(20)))
    check(f"threshold [j < {lim}] on {n} bits, one product a bit", ok)

# BitForm::NotAllOne for pad - lim a power of two: 1 - prod of the top bits that exceed the gap
n, pad, lim = 6, 64, 48
v = [1 if j < lim else 0 for j in range(pad)]
ok = True
for _ in range(20):
    r = [rnd() for _ in range(n)]
    ok &= mle(v, r) == (1 - r[0] * r[1] % P) % P
check("BitForm::NotAllOne, lim = 48 of 64: 1 - x5*x4 (one product)", ok)
# the 8B supp(F): 14,336 of 16,384 -> 1 - x13 x12 x11 (two products); the installed 9,216 of 16,384 is neither form
print("     8B  supp(F): lim 14336, pad 16384, pad-lim =", 16384 - 14336, "(power of two:", (16384 - 14336) & (16384 - 14336 - 1) == 0, ")")
print("     inst supp(F): lim 9216, pad 16384, pad-lim =", 16384 - 9216, "(power of two:", (16384 - 9216) & (16384 - 9216 - 1) == 0,
      "); lim power of two:", 9216 & (9216 - 1) == 0)
print("     inst supp(D): lim 3072, pad 4096, pad-lim =", 4096 - 3072, "(power of two:", (4096 - 3072) & (4096 - 3072 - 1) == 0, ")")
# the two-term form of 9216 = 8192 + 1024 on 14 bits
n = 14
r = [rnd() for _ in range(n)]
two_term = ((1 - r[0]) + r[0] * (1 - r[1]) % P * (1 - r[2]) % P * (1 - r[3]) % P) % P
check("installed supp(F): [j < 9216] = (1-x13) + x13 (1-x12)(1-x11)(1-x10), equals the recursion", two_term == thr_closed(9216, r))
# and against the brute table (2^14 entries, once)
v = [1 if j < 9216 else 0 for j in range(1 << 14)]
check("installed supp(F) against the 2^14 brute table", mle(v, r) == two_term)

# (c) periodic table (repeat_vals): value vals[x % Pn], Pn a power of two (argument.rs:2453-2461)
for (lead, m) in ((3, 4), (4, 3)):
    vals = [rnd() for _ in range(1 << m)]
    v = [vals[x % (1 << m)] for x in range(1 << (lead + m))]
    ok = True
    for _ in range(10):
        r = [rnd() for _ in range(lead + m)]
        ok &= mle(v, r) == mle(vals, r[lead:])
    check(f"periodic table: MLE = MLE of the {1 << m} source words at the last {m} coordinates", ok)

# (d) rope cos and sin (argument.rs:2857-2875): x = (t, slot, i), value w[t*half + i % half], sin negated for i < half
tb, hb, ib = 2, 1, 3  # t_pad 4, heads 2, head_dim 8
half = (1 << ib) // 2
tokens = 1 << tb
w_cos = [rnd() for _ in range(tokens * half)]
w_sin = [rnd() for _ in range(tokens * half)]
cube = 1 << (tb + hb + ib)
vc, vs = [0] * cube, [0] * cube
for x in range(cube):
    i, slot, t = x % (1 << ib), (x >> ib) % (1 << hb), x >> (ib + hb)
    at = t * half + i % half
    vc[x] = w_cos[at]
    vs[x] = (-w_sin[at]) % P if i < half else w_sin[at]
ok_c = ok_s = True
for _ in range(15):
    r = [rnd() for _ in range(tb + hb + ib)]
    rt, ri = r[:tb], r[tb + hb:]
    src = rt + ri[1:]  # t bits, then the low ib-1 bits of i
    mc = mle(w_cos, src)
    ms = mle(w_sin, src) * ((2 * ri[0] - 1) % P) % P
    ok_c &= mle(vc, r) == mc
    ok_s &= mle(vs, r) == ms
check("rope cos: MLE = MLE of the tokens*half source words at (t bits, low i bits); head axis and top i bit drop out", ok_c)
check("rope sin: the same sum times (2*r_top_i - 1)", ok_s)

# (e) group column (accuracy_act.rs:33-41): rows all live, columns j < hidden live, value ids[j]
rb, cb, hidden = 2, 3, 5
ids = [rng.randrange(0, 4) for _ in range(hidden)]
v = [0] * (1 << (rb + cb))
for t in range(1 << rb):
    for j in range(hidden):
        v[t * (1 << cb) + j] = ids[j]
ok = True
for _ in range(15):
    r = [rnd() for _ in range(rb + cb)]
    ok &= mle(v, r) == mle(ids + [0] * ((1 << cb) - hidden), r[rb:])
check("group column: MLE = sum of ids[j] against the column coordinates (rows all live)", ok)

# (f) range-family table column (range16.rs:229-236): value s*2^n + i % 2^min(width, n), plus g
n = 6
for width in (3, 6, 9):
    for s in (0, 2):
        g = rnd()
        sup = min(1 << width, 1 << n)
        v = [(s * (1 << n) + i % sup + g) % P for i in range(1 << n)]
        ok = True
        for _ in range(10):
            r = [rnd() for _ in range(n)]
            low = min(width, n)
            lin = sum((1 << b) * r[n - 1 - b] for b in range(low)) % P
            ok &= mle(v, r) == (lin + s * (1 << n) + g) % P
        check(f"range column width {width}, sub-plane {s}: linear form, no extension product", ok)

# (g) the byte table of slot 19, (i % 256) + g, is the width-8 case of (f): the same linear form
print()

# ---------------------------------------------------------------- part 2
print("== part 2: counts per class (Fp2 products; a product is what A26's SplitEq.eval_ext does per entry) ==")


def lg(x):
    return x.bit_length() - 1


t_pad, d_pad, f_pad, dh = 128, 4096, 16384, 128
cube = {"D": t_pad * d_pad, "Q": t_pad * 32 * dh, "KV": t_pad * 8 * dh, "S": 32 * t_pad * t_pad, "F": t_pad * f_pad, "Tab": 1 << 14}
check("cube sizes: D 2^19, Q 2^19, Kv 2^17, S 2^19, F 2^21, Tab 2^14 (tick 70 section 3)",
      (cube["D"], cube["Q"], cube["KV"], cube["S"], cube["F"], cube["Tab"]) == (1 << 19, 1 << 19, 1 << 17, 1 << 19, 1 << 21, 1 << 14))

half = dh // 2
src_rope = t_pad * half
check("rope source words tokens*half = 8,192 (the retained export's rope_cos.bin is 65,536 B = 8,192 int64)", src_rope == 8192)

classes = {}
#            name            entries today (8B)                 products after (8B)        form
classes["causal mask, slots 4 and 17"] = (2 * cube["S"], 2 * products_mask(lg(t_pad)), "closed form")
classes["gamma_a, gamma_m, slot 14"] = (2 * cube["D"], 2 * d_pad, "sum over d_pad source words")
classes["rope cos+sin, slot 15 (Q)"] = (2 * cube["Q"], 2 * src_rope, "sum over tokens*half source words, twice")
classes["rope cos+sin, slot 16 (Kv)"] = (2 * cube["KV"], 2 * src_rope, "sum over tokens*half source words, twice")
classes["group_col, slot 18 (8B hidden 14,336)"] = (cube["F"], 14336, "sum over hidden source words")
classes["supp(F), slot 18 (8B: BitForm, two products)"] = (cube["F"], 2, "closed form")
slot19_lo = 256 + 12288 + 6 * 8 + 1
slot19_hi = 256 + 32768 + 6 * 8 + 1
classes["slot 19, 25 tables (low)"] = (25 * cube["Tab"], slot19_lo, "exp 256 words + act 12,288 words + supports; byte and 13 range columns linear")
classes["folded public weights, slots 5-7, 10-13"] = (6 * (1 << 12) + (1 << 14), 6 * (1 << 12) + (1 << 14), "data: stays a table")
tot_entries = sum(c[0] for c in classes.values())
tot_after = sum(c[1] for c in classes.values())
for k, (e, p, f) in classes.items():
    print(f"   {k:48s} entries {e:>10,}  products after {p:>8,}  ({f})")
check("8B entries a block total 8,052,736 (tick 70)", tot_entries == 8_052_736)
tot_after_hi = tot_after - slot19_lo + slot19_hi
print(f"   8B total: {tot_entries:,} entries -> {tot_after:,} to {tot_after_hi:,} products (x{tot_entries / tot_after_hi:.0f} to x{tot_entries / tot_after:.0f} fewer)")

# installed profile: D support is a table at slots 0, 1, 14 (tick 71), hidden 9,216, supp(F) not BitForm
inst = dict(classes)
del inst["supp(F), slot 18 (8B: BitForm, two products)"]
del inst["group_col, slot 18 (8B hidden 14,336)"]
inst["group_col, slot 18 (installed hidden 9,216)"] = (cube["F"], 9216, "sum over hidden source words")
inst["supp(F), slot 18 (installed: threshold form, 4 products)"] = (cube["F"], 4, "closed form, not a BitForm today")
inst["supp(D), slots 0, 1, 14 (installed: BitForm, 1 product each)"] = (3 * cube["D"], 3, "closed form")
i_entries = sum(c[0] for c in inst.values())
i_after = sum(c[1] for c in inst.values())
check("installed entries a block total 9,625,600 (tick 71)", i_entries == 9_625_600)
i_after_hi = i_after - slot19_lo + slot19_hi
print(f"   installed total: {i_entries:,} entries -> {i_after:,} to {i_after_hi:,} products (x{i_entries / i_after_hi:.0f} to x{i_entries / i_after:.0f} fewer)")

# which classes are a closed form and which a reduced sum, as shares of the removed entries
print()
print("   installed entries by form:")
removed = {"closed form (mask, supp D, supp F)": 2 * cube["S"] + 3 * cube["D"] + cube["F"],
           "reduced sum (gamma, rope, group_col)": 2 * cube["D"] + 2 * cube["Q"] + 2 * cube["KV"] + cube["F"],
           "slot 19 (mixed)": 25 * cube["Tab"],
           "stays a table (folded weights)": 6 * (1 << 12) + (1 << 14)}
for k, e in removed.items():
    print(f"     {k:42s} {e:>10,}  {100 * e / i_entries:5.1f}%")
check("installed form shares sum to the total", sum(removed.values()) == i_entries)

# ---------------------------------------------------------------- group id structure (retained public export, installed profile)
print()
print("== the structure of silu_group_ids in the installed profile's retained verifier export ==")
base = "/Users/victorrielly/zk60-artifacts/astra-merged-w16r2-slget05j/verifier-export-w16r2-94643880"
runs_all = []
if os.path.isdir(base):
    for L in range(26):
        b = open(f"{base}/layer_{L:02d}/silu_group_ids.bin", "rb").read()
        ids = struct.unpack("<%dq" % (len(b) // 8), b)
        runs = 1 + sum(1 for i in range(1, len(ids)) if ids[i] != ids[i - 1])
        runs_all.append((L, len(ids), len(set(ids)), runs))
    check("26 layers of 9,216 ids", len(runs_all) == 26 and all(r[1] == 9216 for r in runs_all))
    print("   distinct ids per layer:", Counter(r[2] for r in runs_all))
    print("   runs per layer: min", min(r[3] for r in runs_all), "max", max(r[3] for r in runs_all))
    check("every layer has at least 1,000 runs (interleaved: no run-length closed form)", all(r[3] >= 1000 for r in runs_all))
else:
    print("   export not present on this machine; group-id structure not read")

# ---------------------------------------------------------------- part 3
print()
print("== part 3: the measured rows against the counts (one thread, installed profile, results/zk60_verify_1t_installed_20261127) ==")
rows = {0: 3.43, 1: 3.41, 4: 2.92, 14: 8.40, 15: 6.11, 16: 1.66, 17: 2.97, 18: 21.36, 19: 2.55}  # MEASURED medians, ms
s_pub = 52.5
print(f"   sum of the nine medians {sum(rows.values()):.2f} ms (the record's own S_pub median {s_pub} ms; medians do not add exactly)")
ent = {0: cube["D"], 1: cube["D"], 4: cube["S"], 14: 3 * cube["D"], 15: 2 * cube["Q"], 16: 2 * cube["KV"], 17: cube["S"],
       18: 2 * cube["F"], 19: 25 * cube["Tab"]}
for s, ms in rows.items():
    print(f"   slot {s:2d}: {ms:6.2f} ms over {ent[s]:>9,} public entries = {1e6 * ms / ent[s]:5.2f} ns an entry (the row holds more than the tables)")
other7 = 1.6 / 7
nontable = 9 * other7
rate_hi = 5.5  # ns, the record's upper bound per entry; used for the leftover products
left_ms = (i_after_hi * rate_hi * 1e-6, i_after * rate_hi * 1e-6)
print(f"   proxy for the table-free part of a slot row: the seven slots with no public table take 1.6 ms, {other7:.2f} ms each")
print(f"   nine rows' table-free part, proxy {nontable:.2f} ms; at three times the proxy {3 * nontable:.2f} ms")
print(f"   leftover products {i_after:,} to {i_after_hi:,} at <= 5.5 ns: {left_ms[1]:.2f} to {left_ms[0]:.2f} ms")
save_hi = s_pub - nontable - left_ms[1]
save_lo = s_pub - 3 * nontable - left_ms[0]
print(f"   saving a block, one thread: {save_lo:.1f} to {save_hi:.1f} ms (DERIVED; ceiling 52.5 ms)")
T, wall, blocks, cmd = 338.9, 740.0, 26, 73.8
print(f"   share of a block's proof checking (338.9 ms): {100 * save_lo / T:.1f}% to {100 * save_hi / T:.1f}%")
print(f"   share of a table's wall (740.0 ms): {100 * save_lo / wall:.1f}% to {100 * save_hi / wall:.1f}%")
print(f"   26 blocks: {blocks * save_lo / 1000:.2f} to {blocks * save_hi / 1000:.2f} s of the 9.62 s of proof checks; "
      f"{100 * blocks * save_lo / 1000 / cmd:.1f}% to {100 * blocks * save_hi / 1000 / cmd:.1f}% of the 73.8 s command")
print(f"   memory: {i_entries * 16 / 1e6:.1f} MB of Fp2 tables a block at 16 B (installed) -> {i_after_hi * 16 / 1e6:.2f} MB of source words at most")
check("saving range is positive and under the 52.5 ms ceiling", 0 < save_lo < save_hi < s_pub)

print()
print("FAILED:" if failed else "all checks passed", failed if failed else "")
