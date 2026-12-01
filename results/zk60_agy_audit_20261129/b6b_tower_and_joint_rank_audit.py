#!/usr/bin/env python3
"""Exact GF(p) Joint-View Rank Audit v2:
Part A: Sol's exact 4-stage Tower (W1[A,H+U1] -> W2[+U2] -> W3[+U3] -> W4[1 row] -> BASE[BaseMask])
        matching results/zk60_sol_20261105_w16r3/b6b/row_fold/{native.rs,native/tower.rs,native/bat.rs}.
Part B: Claude's 3-place Joint Boundary (A0/H0 + J + A1/H1) with shared interior plane B1 in all 3
        commitments + SC_IO_OUT/SC_IO_IN masked terminals + all 3 towers opened jointly in one view.

Criterion: over exact F_p (p = 65537, Fp2 = F_p[u]/(u^2 - 3)), view is independent of witness W iff
           rank([R | W]) - rank(R) == 0.
"""
import random
import sys
import time

P = 65537
HALF = pow(2, P - 2, P)
NR = 3  # primitive root & quadratic non-residue mod 65537
assert pow(NR, (P - 1) // 2, P) == P - 1
ONE, ZERO, UU = (1, 0), (0, 0), (0, 1)


def cadd(x, y):
    return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)


def csub(x, y):
    return ((x[0] - y[0]) % P, (x[1] - y[1]) % P)


def cmul(x, y):
    return ((x[0] * y[0] + NR * x[1] * y[1]) % P, (x[0] * y[1] + x[1] * y[0]) % P)


def cb(a):
    return (a % P, 0)


FZ = ({}, {})


def Fcomb(terms):
    re, im = {}, {}
    for c, X in terms:
        a, b = c
        if not (a or b):
            continue
        for k, v in X[0].items():
            re[k] = (re.get(k, 0) + a * v) % P
            im[k] = (im.get(k, 0) + b * v) % P
        for k, v in X[1].items():
            re[k] = (re.get(k, 0) + NR * b * v) % P
            im[k] = (im.get(k, 0) + a * v) % P
    return ({k: v for k, v in re.items() if v}, {k: v for k, v in im.items() if v})


def Fadd(*xs):
    return Fcomb([(ONE, x) for x in xs])


def Fsub(x, y):
    return Fcomb([(ONE, x), ((P - 1, 0), y)])


def Fmul(x, c):
    return Fcomb([(c, x)])


def is_zero(X):
    return not X[0] and not X[1]


class Vars:
    def __init__(self):
        self.kind = []

    def base(self, count, kind):
        out = []
        for _ in range(count):
            self.kind.append(kind)
            out.append(({len(self.kind) - 1: 1}, {}))
        return out

    def ext(self, count, kind):
        out = []
        for _ in range(count):
            self.kind += [kind, kind]
            out.append(({len(self.kind) - 2: 1}, {len(self.kind) - 1: 1}))
        return out


def ranks(view, kinds):
    order = sorted(range(len(kinds)), key=lambda i: (kinds[i] != "r", i))
    pos = {c: j for j, c in enumerate(order)}
    n_r = sum(1 for k in kinds if k == "r")
    rows = []
    for X in view:
        for part in X:
            if part:
                rows.append({pos[k]: v for k, v in part.items()})
    rank_r = rank_all = 0
    for col in range(len(order)):
        best = None
        for i, r in enumerate(rows):
            if col in r and (best is None or len(r) < len(rows[best])):
                best = i
        if best is None:
            continue
        prow = rows.pop(best)
        inv = pow(prow[col], P - 2, P)
        nxt = []
        for r in rows:
            if col in r:
                f = r[col] * inv % P
                for k, v in prow.items():
                    s = (r.get(k, 0) - f * v) % P
                    if s:
                        r[k] = s
                    else:
                        r.pop(k, None)
            if r:
                nxt.append(r)
        rows = nxt
        rank_all += 1
        rank_r += col < n_r
    return rank_r, rank_all


def coset_point(N, x):
    return NR * pow(pow(NR, (P - 1) // N, P), x, P) % P


def gen_weights(n, q, N, x):
    z = coset_point(N, x)
    zn1 = (pow(z, n, P) - 1) % P
    return [pow(z, j, P) for j in range(n)] + [zn1 * pow(z, j, P) % P for j in range(q)]


def enc(msg, pads, N, x):
    g = gen_weights(len(msg), len(pads), N, x)
    return Fcomb([(cb(gj), v) for gj, v in zip(g, list(msg) + list(pads))])


def eqv(point, idx):
    L, acc = len(point), ONE
    for i, x in enumerate(point):
        acc = cmul(acc, x if (idx >> (L - i - 1)) & 1 else csub(ONE, x))
    return acc


def ext_draw(rng):
    while True:
        c = (rng.randrange(P), rng.randrange(P))
        if c != ZERO:
            return c


def u_eval(Uw, point):
    terms = [(ONE, Uw[0])]
    for i, x in enumerate(point):
        terms += [(x, Uw[1 + 2 * i]), (cmul(x, x), Uw[2 + 2 * i])]
    return Fcomb(terms)


def u_weights(point):
    return [ONE] + [v for x in point for v in (x, cmul(x, x))]


def masked_fold(ctab, mrows, prows, Uw, k, eps, T, rng, view, checks, tag):
    """Exact replica of row_fold::prove & tower::Transition::prove."""
    extent, width = 1 << k, len(ctab[0])
    pk = cb(pow(2, k, P))
    tail_all = Fcomb([(ONE, w) for w in Uw[1:]])
    mask_sum = Fcomb([(pk, Uw[0]), (cmul(pk, cb(HALF)), tail_all)])
    view.append(mask_sum)
    target = Fadd(mask_sum, Fmul(T, eps))
    point = []
    cur_c = [list(r) for r in ctab]
    cur_m = [list(r) for r in mrows]
    cur_p = [list(r) for r in prows]
    for r in range(k):
        half = len(cur_c) // 2
        p0 = p1 = p2 = FZ
        for i in range(half):
            for j in range(width):
                c0, c1 = cur_c[i][j], cur_c[i + half][j]
                v0, v1 = cur_m[i][j], cur_m[i + half][j]
                dc = csub(c1, c0)
                dv = Fsub(v1, v0)
                p0 = Fadd(p0, Fmul(v0, c0))
                p1 = Fadd(p1, Fmul(v0, dc), Fmul(dv, c0))
                p2 = Fadd(p2, Fmul(dv, dc))
        rest = k - r - 1
        scale = cb(pow(2, rest, P))
        pre = u_eval(Uw[:1 + 2 * r], point)
        tail = Fcomb([(ONE, w) for w in Uw[1 + 2 * (r + 1):]])
        u0 = Fcomb([(scale, pre), (cmul(scale, cb(HALF)), tail)])
        u1 = Fmul(Uw[1 + 2 * r], scale)
        u2 = Fmul(Uw[2 + 2 * r], scale)
        c = Fadd(Fmul(p0, eps), u0)
        l = Fadd(Fmul(p1, eps), u1)
        q = Fadd(Fmul(p2, eps), u2)
        checks.append((f"{tag} r{r} sum", Fsub(Fcomb([(cb(2), c), (ONE, l), (ONE, q)]), target)))
        view += [c, q]
        lin = Fcomb([(ONE, target), (cb(P - 2), c), (cb(P - 1), q)])
        checks.append((f"{tag} r{r} lin", Fsub(lin, l)))
        x = ext_draw(rng)
        target = Fcomb([(ONE, c), (x, lin), (cmul(x, x), q)])
        cur_c = [[cadd(cmul(csub(ONE, x), cur_c[i][j]), cmul(x, cur_c[i + half][j])) for j in range(width)] for i in range(half)]
        cur_m = [[Fcomb([(csub(ONE, x), cur_m[i][j]), (x, cur_m[i + half][j])]) for j in range(width)] for i in range(half)]
        cur_p = [[Fcomb([(csub(ONE, x), cur_p[i][j]), (x, cur_p[i + half][j])]) for j in range(len(cur_p[0]))] for i in range(half)]
        point.append(x)
    carry = Fadd(Fcomb([(cmul(eps, cur_c[0][j]), cur_m[0][j]) for j in range(width)]), u_eval(Uw, point))
    checks.append((f"{tag} carry", Fsub(carry, target)))
    return point, target, cur_m[0], cur_p[0], cur_c[0]


def switch_stage(tag, src_rows, src_pads, src_u_coeffs, src_u_pads, src_N, src_t,
                 point, target, eps, folded_c, fmsg, fpads,
                 next_width, next_q, fill_uniform, V, rng, view, checks,
                 reveal_u=False, zero_u_tail=True):
    """Exact replica of Transition::prove + replay (2-lane Fp2 U row, packed Fp2 aux in next)."""
    src_n = len(fmsg)
    src_q = len(fpads)
    m_u = len(src_u_coeffs)
    if reveal_u:
        view.append(u_eval(src_u_coeffs, point))
    u_full_msg = list(src_u_coeffs) + ([FZ] * (src_n - m_u) if zero_u_tail else V.ext(src_n - m_u, "r"))
    pos = rng.sample(range(src_N), src_t)
    gen_targets = []
    for at in pos:
        col_syms = [enc(src_rows[r], src_pads[r], src_N, at) for r in range(len(src_rows))]
        u_sym = enc(u_full_msg, src_u_pads, src_N, at)
        view += col_syms + [u_sym]
        fcol = Fcomb([(eqv(point, r), col_syms[r]) for r in range(len(src_rows))])
        checks.append((f"{tag} fcol@{at}", Fsub(fcol, enc(fmsg, fpads, src_N, at))))
        gen_targets.append((at, fcol, u_sym))
    aux = list(src_u_coeffs) + list(src_u_pads)
    meaningful = src_n + src_q + len(aux)
    next_rows = -(-meaningful // next_width)
    fill_n = next_rows * next_width - meaningful
    fill = V.ext(fill_n, "r") if fill_uniform else [FZ] * fill_n
    flat = list(fmsg) + list(fpads) + aux + fill
    next_m = [flat[r * next_width:(r + 1) * next_width] for r in range(next_rows)]
    next_p = [V.ext(next_q, "r") for _ in range(next_rows)]
    # BAT on next (exact replica of bat::draws + bat::generator_weights + add_mask_target)
    s_w = ext_draw(rng)
    next_T = Fmul(target, s_w)
    weights = [ZERO] * len(flat)
    scale = cmul(s_w, eps)
    for j in range(src_n):
        weights[j] = cmul(scale, folded_c[j])
    u_base = src_n + src_q
    for j, uw in enumerate(u_weights(point)):
        weights[u_base + j] = cadd(weights[u_base + j], cmul(s_w, uw))
    for at, fcol, u_sym in gen_targets:
        a_w = ext_draw(rng)
        u_w = ext_draw(rng)
        next_T = Fadd(next_T, Fmul(fcol, a_w), Fmul(u_sym, u_w))
        g_src = gen_weights(src_n, src_q, src_N, at)
        for j, gj in enumerate(g_src):
            weights[j] = cadd(weights[j], cmul(a_w, cb(gj)))
        z = coset_point(src_N, at)
        div = (pow(z, src_n, P) - 1) % P
        for j in range(m_u):
            weights[u_base + j] = cadd(weights[u_base + j], cmul(u_w, cb(pow(z, j, P))))
        for j in range(src_q):
            weights[u_base + m_u + j] = cadd(weights[u_base + m_u + j], cmul(u_w, cb(div * pow(z, j, P) % P)))
    checks.append((f"{tag} next_bat", Fsub(Fcomb(list(zip(weights, flat))), next_T)))
    next_ctab = [weights[r * next_width:(r + 1) * next_width] for r in range(next_rows)]
    return next_m, next_p, next_ctab, next_T


def run_base(tag, w4_msg, w4_pads, w4_weights, w4_target, w4_N, w4_t, use_mask, V, rng, view, checks):
    """Exact replica of tower::prove_base & verify_base (single-row W4 + independent BaseMask)."""
    n4, q4 = len(w4_msg), len(w4_pads)
    dm = V.ext(n4, "r") if use_mask else [FZ] * n4
    dp = V.ext(q4, "r") if use_mask else [FZ] * q4
    mask_target = Fcomb(list(zip(w4_weights, dm)))
    view.append(mask_target)
    lam = ext_draw(rng)
    msg_resp = [Fadd(dm[j], Fmul(w4_msg[j], lam)) for j in range(n4)]
    pad_resp = [Fadd(dp[j], Fmul(w4_pads[j], lam)) for j in range(q4)]
    view += msg_resp + pad_resp
    checks.append((f"{tag} dot", Fsub(Fcomb(list(zip(w4_weights, msg_resp))), Fadd(mask_target, Fmul(w4_target, lam)))))
    pos = rng.sample(range(w4_N), w4_t)
    for at in pos:
        d_sym = enc(w4_msg, w4_pads, w4_N, at)
        m_sym = enc(dm, dp, w4_N, at)
        view += [d_sym, m_sym]
        rhs = enc(msg_resp, pad_resp, w4_N, at)
        checks.append((f"{tag} col@{at}", Fsub(Fadd(Fmul(d_sym, lam), m_sym), rhs)))


def run_sol_4stage_tower(cfg, rng):
    """Part A: Sol's exact 4-stage Tower (W1 -> W2 -> W3 -> W4 -> BASE)."""
    V = Vars()
    view, checks = [], []
    # Full-row A (2 rows x 32) and H (2 rows x 32), zero unused cells in A/H!
    # Larger width n1=32 ensures W2 (3 rows x 16) and W3 (2 rows x 16) have witness columns
    # strictly free of random tail-fill, so EVERY individual stage mask (U1, U2, U3, BaseMask,
    # q1, q2, q3, q4) is individually exposed by negative controls!
    n1, q1, N1 = 32, 2, 64
    t1 = q1 + cfg.get("dt1", 0)
    ra, rh = 2, 2
    sa, sh = [(0, 4), (32, 4)], [(0, 4)]
    wa = V.base(ra * n1 - 2 * len(sa), "w")
    wh_free = V.base(rh * n1 - 2 * len(sh) - 1, "w")
    bal = Fcomb([((P - 1, 0), wh_free[32 + i]) for i in range(15)])
    wh = wh_free[:47] + [bal] + wh_free[47:]
    pa = V.base(2 * len(sa), "r")
    ph = V.base(2 * len(sh), "r")
    Aflat, Hflat = wa + pa, wh + ph
    A = [Aflat[i * n1:(i + 1) * n1] for i in range(ra)]
    H = [Hflat[i * n1:(i + 1) * n1] for i in range(rh)]
    padsA = [V.base(q1, "r") for _ in range(ra)]
    padsH = [V.base(q1, "r") for _ in range(rh)]
    k1 = 2
    rows1 = A + H
    pads1 = padsA + padsH
    ctab1 = [[ZERO] * n1 for _ in range(1 << k1)]
    T1 = FZ
    for tree, (start, L), si in [("A", sa[0], 0), ("A", sa[1], 1), ("H", sh[0], 0)]:
        flat = Aflat if tree == "A" else Hflat
        base_r = 0 if tree == "A" else ra
        pc = (len(wa) if tree == "A" else len(wh)) + 2 * si
        pt = [ext_draw(rng) for _ in range(L)]
        cm, w = ext_draw(rng), ext_draw(rng)
        val = Fcomb([(eqv(pt, i), flat[start + i]) for i in range(1 << L)])
        terms = [(start + i, eqv(pt, i)) for i in range(1 << L)]
        if cfg.get("site_mask", True):
            val = Fadd(val, Fmul(flat[pc], cm), Fmul(flat[pc + 1], cmul(cm, UU)))
            terms += [(pc, cm), (pc + 1, cmul(cm, UU))]
        for cell, coef in terms:
            ctab1[base_r + cell // n1][cell % n1] = cadd(ctab1[base_r + cell // n1][cell % n1], cmul(w, coef))
        view.append(val)
        T1 = Fadd(T1, Fmul(val, w))
    wb = ext_draw(rng)
    for i in range(16):
        ctab1[ra + 1][i] = cadd(ctab1[ra + 1][i], wb)
    checks.append(("W1 bat", Fsub(Fcomb([(ctab1[r][j], rows1[r][j]) for r in range(ra + rh) for j in range(n1)]), T1)))
    # U1: 2 base rows in H = 1 Fp2 row (exactly as native.rs!)
    m1 = 2 * k1 + 1
    U1 = V.ext(m1, "r") if cfg.get("useU1", True) else [FZ] * m1
    U1_pads = V.ext(q1, "r") if cfg.get("useU1_pads", True) else [FZ] * q1
    eps1 = ext_draw(rng)
    p1, target1, fmsg1, fpads1, fc1 = masked_fold(ctab1, rows1, pads1, U1, k1, eps1, T1, rng, view, checks, "W1")
    # Switch W1 -> W2 (width=16, 32+2+5+2 = 41 words -> 3 rows of 16, pad to 4, k2=2, q2=2, N2=32)
    # Note: to test late-stage masks (U2, U3, q3, q4) individually without small-toy fill blinding,
    # also support fill_all=False (no extra tail fill on W2/W3/W4, testing pure witness-bearing rows
    # matching rows 0..31 of the real 33-row W2/W3!).
    n2, q2, N2 = 16, 2, 32
    t2 = q2 + cfg.get("dt2", 0)
    fill_all = cfg.get("fill_all", True)
    W2_m, W2_p, W2_c, T2 = switch_stage(
        "W1->W2", rows1, pads1, U1, U1_pads, N1, t1,
        p1, target1, eps1, fc1, fmsg1, fpads1,
        n2, q2, cfg.get("fill2", fill_all), V, rng, view, checks,
        reveal_u=cfg.get("revealU1", False),
    )
    assert len(W2_m) == 3
    k2 = 2
    m2 = 2 * k2 + 1
    W2_m_pad = W2_m + [[FZ] * n2]
    W2_p_pad = W2_p + [[FZ] * q2]
    W2_c_pad = W2_c + [[ZERO] * n2]
    U2 = V.ext(m2, "r") if cfg.get("useU2", True) else [FZ] * m2
    U2_pads = V.ext(q2, "r") if cfg.get("useU2_pads", True) else [FZ] * q2
    eps2 = ext_draw(rng)
    p2, target2, fmsg2, fpads2, fc2 = masked_fold(W2_c_pad, W2_m_pad, W2_p_pad, U2, k2, eps2, T2, rng, view, checks, "W2")
    # Switch W2 -> W3 (width=8, 16+2+5+2 = 25 words -> 4 rows of 8, k3=2, q3=2, N3=16 -> rows 0..2 pure!)
    n3, q3, N3 = 8, 2, 16
    t3 = q3 + cfg.get("dt3", 0)
    W3_m, W3_p, W3_c, T3 = switch_stage(
        "W2->W3", W2_m, W2_p, U2, U2_pads, N2, t2,
        p2, target2, eps2, fc2, fmsg2, fpads2,
        n3, q3, cfg.get("fill3", fill_all), V, rng, view, checks,
        reveal_u=cfg.get("revealU2", False),
    )
    assert len(W3_m) == 4
    k3 = 2
    m3 = 2 * k3 + 1
    U3 = V.ext(m3, "r") if cfg.get("useU3", True) else [FZ] * m3
    U3_pads = V.ext(q3, "r") if cfg.get("useU3_pads", True) else [FZ] * q3
    eps3 = ext_draw(rng)
    p3, target3, fmsg3, fpads3, fc3 = masked_fold(W3_c, W3_m, W3_p, U3, k3, eps3, T3, rng, view, checks, "W3")
    # Switch W3 -> W4 (1 row of width=32! 8+2+5+2 = 17 <= 32, q4=2, N4=64)
    n4, q4, N4 = 32, 2, 64
    t4 = q4 + cfg.get("dt4", 0)
    W4_m, W4_p, W4_c, T4 = switch_stage(
        "W3->W4", W3_m, W3_p, U3, U3_pads, N3, t3,
        p3, target3, eps3, fc3, fmsg3, fpads3,
        n4, q4, cfg.get("fill4", fill_all), V, rng, view, checks,
        reveal_u=cfg.get("revealU3", False),
    )
    assert len(W4_m) == 1
    # BASE on single-row W4
    run_base("W4-BASE", W4_m[0], W4_p[0], W4_c[0], T4, N4, t4, cfg.get("base_mask", True), V, rng, view, checks)
    rr, ra = ranks(view, V.kind)
    failed = [name for name, f in checks if not is_zero(f)]
    return ra - rr, failed, len(checks)


def open_single_tree_tower(tag, rows_m, rows_p, ctab, T, N1, q1, t1, n2, q2, N2, t2,
                           use_u1, use_u1_pads, use_base_mask, reveal_u1, V, rng, view, checks):
    """Helper for Part B: fold (W1 -> W2[1 row] -> BASE) for one tree (A0, A1, or J)."""
    n1 = len(rows_m[0])
    k1 = max(1, (len(rows_m) - 1).bit_length())
    ext1 = 1 << k1
    pad_r = ext1 - len(rows_m)
    m_pad = list(rows_m) + [[FZ] * n1] * pad_r
    p_pad = list(rows_p) + [[FZ] * q1] * pad_r
    c_pad = list(ctab) + [[ZERO] * n1] * pad_r
    m1 = 2 * k1 + 1
    U1 = V.ext(m1, "r") if use_u1 else [FZ] * m1
    U1_pads = V.ext(q1, "r") if use_u1_pads else [FZ] * q1
    eps1 = ext_draw(rng)
    p1, target1, fmsg1, fpads1, fc1 = masked_fold(c_pad, m_pad, p_pad, U1, k1, eps1, T, rng, view, checks, f"{tag}-W1")
    W2_m, W2_p, W2_c, T2 = switch_stage(
        f"{tag}-W1->W2", rows_m, rows_p, U1, U1_pads, N1, t1,
        p1, target1, eps1, fc1, fmsg1, fpads1,
        n2, q2, True, V, rng, view, checks, reveal_u=reveal_u1,
    )
    assert len(W2_m) == 1
    run_base(f"{tag}-BASE", W2_m[0], W2_p[0], W2_c[0], T2, N2, t2, use_base_mask, V, rng, view, checks)


def run_joint_boundary_3place(cfg, rng):
    """Part B: 3-place joint-view rank test (A0 + J + A1 sharing interior plane B1).
    B0 (8 cells): IN-C -> A0.
    B1 (8 cells): A0 output == J row 1 == A1 input (ALL 3 commitments hold the EXACT SAME witness cells!).
    B2 (8 cells): A1 -> OUT-C.
    J has 4 rows of width 8: [B0, B1, B2, 6 compact mask pairs (12 cells? -> use width 16!)]
    Use width=16 for J (B0=16, B1=16, B2=16, row3=6 pairs=12 cells + 4 fill -> 4 rows of 16, N=32).
    A0 has 2 rows of 16: [B0 (16), B1 (16)]? Add 1 more row of 16 for masks & private cells!
    Better: full-row with ZERO unused witness cells in A0, A1:
      - Plane width = 8 cells (cube log=3).
      - J: row 0 = B0(8) + fill/unused? No, make B0, B1, B2 each 16 cells (cube log=4),
        row 3 of J = 6 compact pairs (12 cells) + 4 random fill cells -> 4 rows of 16.
      - A0: row 0 = B0 (16), row 1 = B1 (16), row 2 = internal_w0 (12) + 2 compact pairs (4: in_A0, out_A0) -> 3 rows of 16.
      - A1: row 0 = B1 (16), row 1 = B2 (16), row 2 = internal_w1 (12) + 2 compact pairs (4: in_A1, out_A1) -> 3 rows of 16.
    """
    V = Vars()
    view, checks = [], []
    n = 16
    q = 2
    N = 32
    t_a = q
    t_j = q + cfg.get("dt_j", 0)
    # Shared secret witness planes
    B0 = V.base(n, "w")
    B1 = V.base(n, "w")  # INTERIOR PLANE held in A0, J, AND A1!
    B2 = V.base(n, "w")
    W0 = V.base(n - 4, "w")
    W1 = V.base(n - 4, "w")
    # Compact mask pairs (2 base cells each)
    mA0_in = V.base(2, "r")
    mA0_out = V.base(2, "r")
    mA1_in = V.base(2, "r")
    mA1_out = V.base(2, "r")
    # J has 6 sites: (B0,0=IN-C), (B0,1=A0_in), (B1,0=A0_out), (B1,1=A1_in), (B2,0=A1_out), (B2,1=OUT-C)
    mJ = [V.base(2, "r") for _ in range(6)]
    if cfg.get("share_b1_sites", False):
        mJ[3] = mJ[2]  # BUG control: site 0 and site 1 of B1 share one compact pair in J!
    if cfg.get("share_a0_j", False):
        mJ[2] = mA0_out  # BUG control: A0 and J reuse the same compact pair!
    J_row3 = [c for pair in mJ for c in pair] + ([FZ] * (n - 12) if cfg.get("zero_j_fill", False) else V.base(n - 12, "r"))
    J_rows = [B0, B1, B2, J_row3]
    A0_rows = [B0, B1, W0 + mA0_in + mA0_out]
    A1_rows = [B1, B2, W1 + mA1_in + mA1_out]
    J_pads = [V.base(q, "r") for _ in range(4)]
    A0_pads = [V.base(q, "r") for _ in range(3)]
    A1_pads = [V.base(q, "r") for _ in range(3)]

    ctab_J = [[ZERO] * n for _ in range(4)]
    ctab_A0 = [[ZERO] * n for _ in range(3)]
    ctab_A1 = [[ZERO] * n for _ in range(3)]
    T_J = T_A0 = T_A1 = FZ

    def add_claim(ctab, rows, data_row, pair_row, pair_col, pt, cd, cm, w, use_mask=True):
        val = Fcomb([(cmul(cd, eqv(pt, i)), rows[data_row][i]) for i in range(n)])
        for i in range(n):
            ctab[data_row][i] = cadd(ctab[data_row][i], cmul(w, cmul(cd, eqv(pt, i))))
        if use_mask:
            val = Fadd(val, Fmul(rows[pair_row][pair_col], cm), Fmul(rows[pair_row][pair_col + 1], cmul(cm, UU)))
            ctab[pair_row][pair_col] = cadd(ctab[pair_row][pair_col], cmul(w, cm))
            ctab[pair_row][pair_col + 1] = cadd(ctab[pair_row][pair_col + 1], cmul(w, cmul(cm, UU)))
        view.append(val)
        return Fmul(val, w)

    # 1. IN-C claims B0 site 0 on J
    e_inc = ext_draw(rng)
    pt_inc = [ext_draw(rng) for _ in range(4)]
    T_J = Fadd(T_J, add_claim(ctab_J, J_rows, 0, 3, 0, pt_inc, csub(ONE, e_inc), e_inc, ext_draw(rng)))

    # 2. Block 0 SC_IO_IN: B0 in A0 vs J site (0,1) at SAME rho and SAME e (exact argument.rs!)
    e_0in = ext_draw(rng)
    pt_0in = [ext_draw(rng) for _ in range(4)]
    T_A0 = Fadd(T_A0, add_claim(ctab_A0, A0_rows, 0, 2, 12, pt_0in, csub(ONE, e_0in), e_0in, ext_draw(rng)))
    T_J = Fadd(T_J, add_claim(ctab_J, J_rows, 0, 3, 2, pt_0in, csub(ONE, e_0in), e_0in, ext_draw(rng)))

    # 3. Block 0 SC_IO_OUT: B1 in A0 vs J site (1,0) at SAME rho and SAME e!
    e_0out = ZERO if cfg.get("zero_e", False) else ext_draw(rng)
    pt_0out = [ext_draw(rng) for _ in range(4)]
    T_A0 = Fadd(T_A0, add_claim(ctab_A0, A0_rows, 1, 2, 14, pt_0out, csub(ONE, e_0out), e_0out, ext_draw(rng),
                                use_mask=cfg.get("mask_b1", True)))
    T_J = Fadd(T_J, add_claim(ctab_J, J_rows, 1, 3, 4, pt_0out, csub(ONE, e_0out), e_0out, ext_draw(rng),
                              use_mask=cfg.get("mask_b1", True)))

    # 4. Block 1 SC_IO_IN: B1 in A1 vs J site (1,1) at SAME rho and SAME e!
    e_1in = ext_draw(rng)
    pt_1in = [ext_draw(rng) for _ in range(4)]
    T_A1 = Fadd(T_A1, add_claim(ctab_A1, A1_rows, 0, 2, 12, pt_1in, csub(ONE, e_1in), e_1in, ext_draw(rng)))
    T_J = Fadd(T_J, add_claim(ctab_J, J_rows, 1, 3, 6, pt_1in, csub(ONE, e_1in), e_1in, ext_draw(rng)))

    # 5. Block 1 SC_IO_OUT: B2 in A1 vs J site (2,0)
    e_1out = ext_draw(rng)
    pt_1out = [ext_draw(rng) for _ in range(4)]
    T_A1 = Fadd(T_A1, add_claim(ctab_A1, A1_rows, 1, 2, 14, pt_1out, csub(ONE, e_1out), e_1out, ext_draw(rng)))
    T_J = Fadd(T_J, add_claim(ctab_J, J_rows, 2, 3, 8, pt_1out, csub(ONE, e_1out), e_1out, ext_draw(rng)))

    # 6. OUT-C claims B2 site 1 on J
    e_outc = ext_draw(rng)
    pt_outc = [ext_draw(rng) for _ in range(4)]
    T_J = Fadd(T_J, add_claim(ctab_J, J_rows, 2, 3, 10, pt_outc, csub(ONE, e_outc), e_outc, ext_draw(rng)))

    # Verify all 3 batched source claims
    for name, ctab, rows, T in [("A0", ctab_A0, A0_rows, T_A0), ("A1", ctab_A1, A1_rows, T_A1), ("J", ctab_J, J_rows, T_J)]:
        checks.append((f"{name} bat", Fsub(Fcomb([(ctab[r][j], rows[r][j]) for r in range(len(rows)) for j in range(n)]), T)))

    # Open ALL THREE commitments in ONE joint view!
    open_single_tree_tower("A0", A0_rows, A0_pads, ctab_A0, T_A0, N, q, t_a, 32, 2, 64, 2, True, True, True, False, V, rng, view, checks)
    open_single_tree_tower("A1", A1_rows, A1_pads, ctab_A1, T_A1, N, q, t_a, 32, 2, 64, 2, True, True, True, False, V, rng, view, checks)
    open_single_tree_tower("J", J_rows, J_pads, ctab_J, T_J, N, q, t_j, 32, 2, 64, 2,
                           cfg.get("use_u_j", True), cfg.get("use_u_j_pads", True),
                           cfg.get("base_mask_j", True), cfg.get("reveal_u_j", False),
                           V, rng, view, checks)
    rr, ra = ranks(view, V.kind)
    failed = [name for name, f in checks if not is_zero(f)]
    return ra - rr, failed, len(checks)


def main():
    t0 = time.time()
    seeds = [20261, 20262, 20263]
    print("=== PART A: Sol's Exact 4-Stage Tower (W1 -> W2 -> W3 -> W4 -> BASE) ===")
    part_a = [
        ("POS-4stage-fill", True, {}),
        ("POS-4stage-zerofill", True, dict(fill_all=False)),
        ("NEG-no-site-mask", False, dict(site_mask=False)),
        ("NEG-no-U1", False, dict(useU1=False)),
        ("NEG-no-U1-pads", False, dict(useU1_pads=False)),
        ("NEG-reveal-U1", False, dict(revealU1=True)),
        ("NEG-no-U2", False, dict(useU2=False)),
        ("NEG-no-U2-pads", False, dict(useU2_pads=False, fill_all=False)),
        ("NEG-reveal-U2", False, dict(revealU2=True, fill_all=False)),
        ("NEG-no-U3", False, dict(useU3=False, fill_all=False)),
        ("NEG-no-U3-pads", False, dict(useU3_pads=False, fill_all=False)),
        ("NEG-reveal-U3", False, dict(revealU3=True, fill_all=False)),
        ("NEG-no-BaseMask", False, dict(base_mask=False, fill_all=False)),
        ("NEG-t1-gt-q1", False, dict(dt1=1)),
        ("NEG-t2-gt-q2", False, dict(dt2=1)),
        ("NEG-t3-gt-q3", False, dict(dt3=1, fill_all=False)),
        ("NEG-t4-gt-q4", False, dict(dt4=1, fill_all=False)),
        ("NEG-zerofill-W2-t2", False, dict(fill2=False, dt2=1)),
        ("NEG-zerofill-W3-t3", False, dict(fill3=False, dt3=1, fill_all=False)),
        ("NEG-zerofill-W4-t4", False, dict(fill4=False, dt4=1, fill_all=False)),
    ]
    all_ok = True
    for name, expect_hide, cfg in part_a:
        defs, eq_fail = [], 0
        for s in seeds:
            d, failed, nchk = run_sol_4stage_tower(cfg, random.Random(s))
            defs.append(d)
            eq_fail += len(failed)
        ok = (all(d == 0 for d in defs) if expect_hide else all(d > 0 for d in defs)) and eq_fail == 0
        all_ok &= ok
        print(f"  {name:22} expect={'HIDE' if expect_hide else 'LEAK':4} deficits={defs} eq_fail={eq_fail} {'PASS' if ok else 'FAIL'}")

    print("\n=== PART B: Claude's 3-Place Joint Boundary (A0 + J + A1 sharing B1) ===")
    part_b = [
        ("POS-3place-J", True, {}),
        ("NEG-share-B1-J-pair", False, dict(share_b1_sites=True)),
        ("NEG-zero-e-IO", False, dict(zero_e=True)),
        ("NEG-drop-B1-mask", False, dict(mask_b1=False)),
        ("NEG-no-U-J", False, dict(use_u_j=False)),
        ("NEG-no-U-J-pads", False, dict(use_u_j_pads=False, zero_j_fill=True)),
        ("NEG-reveal-U-J", False, dict(reveal_u_j=True, zero_j_fill=True)),
        ("NEG-tJ-gt-qJ", False, dict(dt_j=1)),
        ("NEG-no-BaseMask-J", False, dict(base_mask_j=False)),
    ]
    for name, expect_hide, cfg in part_b:
        defs, eq_fail = [], 0
        for s in seeds:
            d, failed, nchk = run_joint_boundary_3place(cfg, random.Random(s))
            defs.append(d)
            eq_fail += len(failed)
        ok = (all(d == 0 for d in defs) if expect_hide else all(d > 0 for d in defs)) and eq_fail == 0
        all_ok &= ok
        print(f"  {name:22} expect={'HIDE' if expect_hide else 'LEAK':4} deficits={defs} eq_fail={eq_fail} {'PASS' if ok else 'FAIL'}")

    print(f"\nOVERALL: {'ALL PASS' if all_ok else 'FAIL'} ({time.time() - t0:.2f}s)")
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
