#!/usr/bin/env python3
"""B6b slot mask in H: exact joint-view rank test at toy sizes (a falsifier, not a proof).

A linear slot S = sum_x T(x) w(x) (private T, public w) is proved by the masked sumcheck of hashline zk.rs
(b)(i)-(ii): mask g(x) = a_0 + a' prod_j x_j + sum_j sum_{e=1,2} a_{j,e} x_j^e with Fp2 coefficients, challenge
c, the sumcheck on f + c g, S'' = S + c G sent, and the last-round extension T_ext(x, y) = (1 - y) T(x) + y R with
the selector carrying (1 - y). Proposal tested: g's coefficients sit in spare cells of an H row (inside H's fold
domain, under H's pads); g(rho) is a claim on H with no compact pair (its value is what the verifier derives from
the final round); the masked terminal m_T = (1 - rho_y) T~(rho_x) + rho_y R is published and is a site claim on H
whose compact pair (a, b) gives R = a + u b. Everything after that is the tower of b6b_joint_view_toy.py (helpers
copied from b6b_joint_boundary_toy.py): H's fold with U (P-H), the switch, W2's BAT, U2 fold, BASE.
Criterion: rank(R) == rank([R | W]) over F_p.  Standard library only.  Run: python3 -I b6b_slot_mask_toy.py
"""
import random
import time

P = 65537
HALF = pow(2, P - 2, P)
NR = next(a for a in range(2, P) if pow(a, (P - 1) // 2, P) == P - 1)
assert pow(NR, (P - 1) // 2, P) == P - 1          # Euler's criterion
ONE, ZERO, UU = (1, 0), (0, 0), (0, 1)
FZ = ({}, {})


def cadd(x, y):
    return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)


def csub(x, y):
    return ((x[0] - y[0]) % P, (x[1] - y[1]) % P)


def cmul(x, y):
    return ((x[0] * y[0] + NR * x[1] * y[1]) % P, (x[0] * y[1] + x[1] * y[0]) % P)


def cb(a):
    return (a % P, 0)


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
    rows = [{pos[k]: v for k, v in part.items()} for X in view for part in X if part]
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
    return 3 * pow(pow(3, (P - 1) // N, P), x, P) % P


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


def masked_fold(ctab, mrows, prows, Uw, k, eps, T, rng, view, all_checks, tag):
    """row_fold::prove at fixed challenges (copied from b6b_joint_view_toy.py)."""
    checks = []
    extent, width = 1 << k, len(ctab[0])
    m0 = mrows
    pk = cb(pow(2, k, P))
    mask_sum = Fcomb([(pk, Uw[0]), (cmul(pk, cb(HALF)), Fcomb([(ONE, w) for w in Uw[1:]]))])
    brute = Fcomb([(ONE, u_eval(Uw, [cb((b >> (k - 1 - j)) & 1) for j in range(k)])) for b in range(extent)])
    checks.append(("U total", Fsub(mask_sum, brute)))
    view.append(mask_sum)
    target = Fadd(mask_sum, Fmul(T, eps))
    point = []
    for r in range(k):
        rest = k - r - 1
        vals = []
        for X in (0, 1, 2):
            terms = []
            for b in range(1 << rest):
                p = point + [cb(X)] + [cb((b >> (rest - 1 - j)) & 1) for j in range(rest)]
                e = [eqv(p, row) for row in range(extent)]
                for col in range(width):
                    cp = ZERO
                    for row in range(extent):
                        cp = cadd(cp, cmul(e[row], ctab[row][col]))
                    terms.append((cp, Fcomb([(e[row], m0[row][col]) for row in range(extent)])))
            vals.append(Fcomb(terms))
        q0 = vals[0]
        q2 = Fcomb([(cb(HALF), vals[2]), (cb(P - 1), vals[1]), (cb(HALF), vals[0])])
        q1 = Fcomb([(ONE, vals[1]), (cb(P - 1), vals[0]), (cb(P - 1), q2)])
        scale = cb(pow(2, rest, P))
        constant = Fcomb([(scale, u_eval(Uw[:1 + 2 * r], point)),
                          (cmul(scale, cb(HALF)), Fcomb([(ONE, w) for w in Uw[1 + 2 * (r + 1):]]))])
        c = Fadd(Fmul(q0, eps), constant)
        lin = Fadd(Fmul(q1, eps), Fmul(Uw[1 + 2 * r], scale))
        s = Fadd(Fmul(q2, eps), Fmul(Uw[2 + 2 * r], scale))
        checks.append((f"round {r} sum", Fsub(Fcomb([(cb(2), c), (ONE, lin), (ONE, s)]), target)))
        view += [c, s]
        linear = Fcomb([(ONE, target), (cb(P - 2), c), (cb(P - 1), s)])
        checks.append((f"round {r} replayed linear term", Fsub(linear, lin)))
        x = ext_draw(rng)
        target = Fcomb([(ONE, c), (x, linear), (cmul(x, x), s)])
        half = len(mrows) // 2
        mrows = [[Fcomb([(csub(ONE, x), mrows[i][j]), (x, mrows[i + half][j])]) for j in range(width)]
                 for i in range(half)]
        prows = [[Fcomb([(csub(ONE, x), prows[i][j]), (x, prows[i + half][j])]) for j in range(len(prows[0]))]
                 for i in range(half)]
        point.append(x)
    cpt = [ZERO] * width
    for row in range(extent):
        er = eqv(point, row)
        for col in range(width):
            cpt[col] = cadd(cpt[col], cmul(er, ctab[row][col]))
    carry = Fadd(Fcomb([(cmul(eps, cpt[j]), mrows[0][j]) for j in range(width)]), u_eval(Uw, point))
    checks.append(("pending target = evaluate_carry", Fsub(carry, target)))
    all_checks += [(f"{tag}: {name}", f) for name, f in checks]
    return point, target, mrows[0], prows[0], cpt


def tower(V, tag, data_rows, claims, cfg, rng, view, checks, ulayout):
    """One committed tree (base-field rows of 16 cells, each with q1 pads), its U rows outside the fold
    domain, its first masked fold, stage-1 openings, the switch into W2, W2's BAT, fold with U2, BASE.
    claims: list of (terms [(row, col, Fp2 coefficient)], value form), already published by the caller."""
    n, q1, N1 = len(data_rows[0]), cfg.get("q1", 2), 64
    t1 = q1 + cfg.get("dt1", 0)
    n2, q2, N2 = 8, 2, 16
    t2 = q2 + cfg.get("dt2", 0)
    R = len(data_rows)
    k = (R - 1).bit_length()
    absent = (1 << k) - R
    thin = cfg.get("thin_rows", ())          # rows whose last `thin` pads are forced to zero
    th = cfg.get("thin", 1)
    pads = [V.base(q1 - th, "r") + [FZ] * th if r in thin else V.base(q1, "r") for r in range(R)]
    rows = data_rows + [[FZ] * n] * absent
    prows = pads + [[FZ] * q1] * absent
    ctab = [[ZERO] * n for _ in rows]
    T = FZ
    for terms, val in claims:
        w = ext_draw(rng)
        for r, col, coef in terms:
            ctab[r][col] = cadd(ctab[r][col], cmul(w, coef))
        T = Fadd(T, Fmul(val, w))
    checks.append((f"{tag}: batched claims hold", Fsub(
        Fcomb([(ctab[r][j], rows[r][j]) for r in range(R) for j in range(n)]), T)))
    # U: 2k+1 Fp2 words stored as base cells; "row": one row, real and imaginary interleaved;
    # "split": one row of real parts and one row of imaginary parts (J's rows 28 and 29)
    nw = 2 * k + 1
    cells = V.base(2 * nw, "r") if cfg.get("useU", True) else [FZ] * (2 * nw)
    Uw = [(cells[2 * j][0], cells[2 * j + 1][0]) for j in range(nw)]
    if ulayout == "row":
        utags = [[(j, p) for j in range(nw) for p in (0, 1)]]
    else:
        utags = [[(j, 0) for j in range(nw)], [(j, 1) for j in range(nw)]]
    urows = [[cells[2 * j + p] for j, p in tg] + [FZ] * (n - len(tg)) for tg in utags]
    upads = [V.base(q1, "r") for _ in urows]
    eps = ext_draw(rng)
    point, target, fmsg, fpads, cpt = masked_fold(ctab, rows, prows, Uw, k, eps, T, rng, view, checks,
                                                  f"{tag} fold 1")
    pos1 = rng.sample(range(N1), t1)
    syms = {}
    for x in pos1:
        syms[x] = [enc(rows[r], prows[r], N1, x) for r in range(R)]
        syms[x] += [enc(urows[i], upads[i], N1, x) for i in range(len(urows))]
        view += syms[x]
    # switch: W2 = folded message, carried pads, aux (each U row's live cells then its pads), fill
    wU = [ONE] + [v for x in point for v in (x, cmul(x, x))]
    aux, aux_ct, aux_rows = [], [], []
    for i, tg in enumerate(utags):
        start = len(aux)
        aux += [cells[2 * j + p] for j, p in tg] + upads[i]
        aux_ct += [wU[j] if p == 0 else cmul(wU[j], UU) for j, p in tg] + [ZERO] * q1
        aux_rows.append((start, len(tg)))
    meaningful = n + q1 + len(aux)
    R2 = -(-meaningful // n2)
    fill_n = R2 * n2 - meaningful
    fill = V.ext(fill_n, "r") if cfg.get("fill", True) else [FZ] * fill_n
    data = list(fmsg) + list(fpads) + aux + fill
    W2 = [data[i * n2:(i + 1) * n2] for i in range(R2)]
    W2pads = [V.ext(q2, "r") for _ in range(R2)]
    wclaims = []
    ct = [cmul(eps, cpt[j]) for j in range(n)] + [ZERO] * q1 + aux_ct + [ZERO] * fill_n
    wclaims.append((ct, target))
    checks.append((f"{tag}: carried target on W2", Fsub(Fcomb(list(zip(ct, data))), target)))
    a0 = n + q1
    for x in pos1:
        fcol = Fcomb([(eqv(point, r), syms[x][r]) for r in range(R)])
        checks.append((f"{tag}: folded column = generator_at", Fsub(fcol, enc(fmsg, fpads, N1, x))))
        coef = [cb(v) for v in gen_weights(n, q1, N1, x)] + [ZERO] * (len(data) - n - q1)
        wclaims.append((coef, fcol))
        checks.append((f"{tag}: source generator claim", Fsub(Fcomb(list(zip(coef, data))), fcol)))
        g = gen_weights(n, q1, N1, x)
        for i, (start, live) in enumerate(aux_rows):
            coef = [ZERO] * len(data)
            for c in range(live):
                coef[a0 + start + c] = cb(g[c])
            for j in range(q1):
                coef[a0 + start + live + j] = cb(g[n + j])
            wclaims.append((coef, syms[x][R + i]))
            checks.append((f"{tag}: U row {i} generator claim", Fsub(Fcomb(list(zip(coef, data))), syms[x][R + i])))
    c2 = [ZERO] * len(data)
    T2 = FZ
    for coef, val in wclaims:
        beta = ext_draw(rng)
        c2 = [cadd(a, cmul(beta, b)) for a, b in zip(c2, coef)]
        T2 = Fadd(T2, Fmul(val, beta))
    k2 = max(1, (R2 - 1).bit_length())
    ext2 = 1 << k2
    ctab2 = [c2[i * n2:(i + 1) * n2] for i in range(R2)] + [[ZERO] * n2] * (ext2 - R2)
    U2 = V.ext(2 * k2 + 1, "r")
    Fmsg = U2 + V.ext(n2 - len(U2), "r")
    Fpads = V.ext(q2, "r")
    eps2 = ext_draw(rng)
    p2, target2, um, up, cpt2 = masked_fold(ctab2, W2 + [[FZ] * n2] * (ext2 - R2),
                                            W2pads + [[FZ] * q2] * (ext2 - R2), U2, k2, eps2, T2, rng,
                                            view, checks, f"{tag} fold 2")
    eU2 = [ONE] + [v for x in p2 for v in (x, cmul(x, x))]
    pos2 = rng.sample(range(N2), t2)
    wcol = {}
    for y in pos2:
        wcol[y] = [enc(W2[r], W2pads[r], N2, y) for r in range(R2)]
        view += wcol[y] + [enc(Fmsg, Fpads, N2, y)]
    Msu, Rsu, MsF, RsF = V.ext(n2, "r"), V.ext(q2, "r"), V.ext(n2, "r"), V.ext(q2, "r")
    claim_lin = lambda M, MF: Fadd(Fcomb([(cmul(eps2, cpt2[j]), M[j]) for j in range(n2)]),
                                   Fcomb([(eU2[j], MF[j]) for j in range(len(eU2))]))
    tstar = claim_lin(Msu, MsF)
    view.append(tstar)
    lam = ext_draw(rng)
    mix = lambda S, X: [Fcomb([(ONE, s), (lam, v)]) for s, v in zip(S, X)]
    Mpu, Rpu, MpF, RpF = mix(Msu, um), mix(Rsu, up), mix(MsF, Fmsg), mix(RsF, Fpads)
    view += Mpu + Rpu + MpF + RpF
    checks.append((f"{tag}: BASE claim", Fsub(claim_lin(Mpu, MpF), Fcomb([(ONE, tstar), (lam, target2)]))))
    for y in pos2:
        gu, gF = enc(Msu, Rsu, N2, y), enc(MsF, RsF, N2, y)
        view += [gu, gF]
        fold_y = Fcomb([(eqv(p2, r), wcol[y][r]) for r in range(R2)])
        checks.append((f"{tag}: BASE encoding", Fsub(enc(Mpu, Rpu, N2, y), Fcomb([(ONE, gu), (lam, fold_y)]))))
        checks.append((f"{tag}: BASE encoding F", Fsub(enc(MpF, RpF, N2, y),
                                                       Fcomb([(ONE, gF), (lam, enc(Fmsg, Fpads, N2, y))]))))


NV = 5          # the slot's variables: four over T's 16 entries (MSB first), then the extension variable y


def g_monomials(point, with_aprime):
    """g's monomials at a point, in coefficient order: a_0, [a'], a_{j,1}, a_{j,2} for each j."""
    prod = ONE
    for x in point:
        prod = cmul(prod, x)
    mons = [ONE] + ([prod] if with_aprime else [])
    for x in point:
        mons += [x, cmul(x, x)]
    return mons


def run(cfg, rng):
    V = Vars()
    view, checks = [], []
    n = 32
    ap = cfg.get("aprime", True)
    # ---- A row: 30 witness cells, one site pair. H row 0: T (16), 14 witness cells, the terminal's pair.
    # ---- H row 1: g's coefficients as base cells (real, imaginary per coefficient), then uniform fill.
    Arow = V.base(30, "w") + V.base(2, "r")
    T = V.base(16, "w")
    H0 = T + V.base(14, "w") + V.base(2, "r")
    ncoef = 2 + 2 * NV - (0 if ap else 1)
    if cfg.get("base_g", False):
        gcells = V.base(ncoef, "r")
        gco = [(c[0], {}) for c in gcells]
    else:
        gcells = V.base(2 * ncoef, "r")
        gco = [(gcells[2 * j][0], gcells[2 * j + 1][0]) for j in range(ncoef)]
    # the rest of g's row is other H data (at real widths g's cells are a few spare cells of a data row);
    # cfg "gfill" makes it uniform fill instead (the first run of this script, kept as a variant)
    H1 = gcells + V.base(n - len(gcells), "r" if cfg.get("gfill", False) else "w")
    rows = [Arow, H0, H1]
    claims = []
    # an ordinary A site, published with its pair (as in the first toy)
    pa, cma = [ext_draw(rng) for _ in range(4)], ext_draw(rng)
    va = Fcomb([(eqv(pa, i), Arow[i]) for i in range(16)] + [(cma, Arow[30]), (cmul(cma, UU), Arow[31])])
    view.append(va)
    claims.append(([(0, i, eqv(pa, i)) for i in range(16)] + [(0, 30, cma), (0, 31, cmul(cma, UU))], va))
    # ---- the linear slot S = sum_x T(x) w(x), masked sumcheck with the last-round extension -------------
    w = [rng.randrange(1, P) for _ in range(16)]
    tmask = cfg.get("tmask", True)
    Rm = Fcomb([(ONE, H0[30]), (UU, H0[31])]) if tmask else FZ          # R = a + u b, constant over x
    g_at = lambda p: Fcomb(list(zip(g_monomials(p, ap), gco)))

    def f_ext(p):
        x, y = p[:4], p[4]
        wx = ZERO
        for i in range(16):
            wx = cadd(wx, cmul(eqv(x, i), cb(w[i])))
        tx = Fcomb([(eqv(x, i), T[i]) for i in range(16)])
        inner = Fcomb([(csub(ONE, y), tx), (y, Rm)])
        return Fmul(inner, cmul(csub(ONE, y), wx))

    c = ext_draw(rng)
    bits = lambda b, L: [cb((b >> (L - 1 - j)) & 1) for j in range(L)]
    G = Fcomb([(ONE, g_at(bits(b, NV))) for b in range(1 << NV)])
    S = Fcomb([(cb(w[i]), T[i]) for i in range(16)])
    checks.append(("extension keeps the sum", Fsub(Fcomb([(ONE, f_ext(bits(b, NV))) for b in range(1 << NV)]), S)))
    claim = Fadd(S, Fmul(G, c))
    view.append(claim)                                                   # S'' = S + c G
    if cfg.get("send_G", False):
        view.append(G)
    rho = []
    for i in range(NV):
        rest = NV - i - 1
        vals = [Fcomb([(ONE, f_ext(rho + [cb(X)] + bits(b, rest))) for b in range(1 << rest)] +
                      [(c, g_at(rho + [cb(X)] + bits(b, rest))) for b in range(1 << rest)]) for X in (0, 1, 2)]
        h0 = vals[0]
        h2 = Fcomb([(cb(HALF), vals[2]), (cb(P - 1), vals[1]), (cb(HALF), vals[0])])
        h1 = Fcomb([(ONE, vals[1]), (cb(P - 1), vals[0]), (cb(P - 1), h2)])
        checks.append((f"slot round {i} sum", Fsub(Fcomb([(cb(2), h0), (ONE, h1), (ONE, h2)]), claim)))
        view += [h0, h2]                                                 # [constant, quadratic]
        lin = Fcomb([(ONE, claim), (cb(P - 2), h0), (cb(P - 1), h2)])
        r = ext_draw(rng)
        claim = Fcomb([(ONE, h0), (r, lin), (cmul(r, r), h2)])
        rho.append(r)
    rx, ry = rho[:4], rho[4]
    wr = ZERO
    for i in range(16):
        wr = cadd(wr, cmul(eqv(rx, i), cb(w[i])))
    # the masked terminal m_T, published: a site claim on H row 0 with the pair (cm = rho_y, u rho_y)
    mT = Fcomb([(cmul(csub(ONE, ry), eqv(rx, i)), T[i]) for i in range(16)] + [(ry, Rm)])
    view.append(mT)
    tterms = [(1, i, cmul(csub(ONE, ry), eqv(rx, i))) for i in range(16)]
    if tmask:
        tterms += [(1, 30, ry), (1, 31, cmul(ry, UU))]
    claims.append((tterms, mT))
    # the verifier's final check gives g(rho) = (final - (1 - rho_y) w~(rho_x) m_T) / c: a claim on H, no pair
    cinv = (lambda a, b: (a * pow((a * a - NR * b * b) % P, P - 2, P) % P,
                          -b * pow((a * a - NR * b * b) % P, P - 2, P) % P))(*c)
    g_val = Fmul(Fsub(claim, Fmul(mT, cmul(csub(ONE, ry), wr))), cinv)
    checks.append(("derived g(rho) = g(rho)", Fsub(g_val, g_at(rho))))
    mons = g_monomials(rho, ap)
    if cfg.get("base_g", False):
        gterms = [(2, j, mons[j]) for j in range(ncoef)]
    else:
        gterms = [(2, 2 * j + p, mons[j] if p == 0 else cmul(mons[j], UU)) for j in range(ncoef) for p in (0, 1)]
    claims.append((gterms, g_val))
    tower(V, "A+H", rows, claims, cfg.get("H", {}), rng, view, checks, "row")
    rr, ra = ranks(view, V.kind)
    failed = sorted({name for name, f in checks if not is_zero(f)})
    info = dict(view_rows=sum(1 for X in view for part in X if part), w=V.kind.count("w"),
                r=V.kind.count("r"), checks=len(checks))
    return rr, ra, failed, info


CONFIGS = [
    ("honest", True, {}, "g in H row 1 under H's pads; g(rho) an unpaired claim on H; m_T with its pair"),
    ("C-noaprime", False, dict(aprime=False), "g without a'"),
    ("C-sendG", False, dict(send_G=True), "G published besides S + c G"),
    ("C-g-thin", False, dict(H=dict(thin_rows=(2,))), "g's row read at t1 = its pads + 1 (other rows unchanged)"),
    ("C-g-thin2 (extra)", None, dict(H=dict(thin_rows=(2,), thin=2)), "g's row read at t1 = its pads + 2"),
    ("C-g-thin3 (extra)", False, dict(H=dict(q1=3, thin_rows=(2,), thin=3)), "q1 = t1 = 3; g's row: no pads"),
    ("C-g-thin-noa'", False, dict(aprime=False, H=dict(thin_rows=(2,))), "g without a', g's row t1 = pads + 1"),
    ("C-T-nopair", False, dict(tmask=False), "the terminal m_T without its compact pair"),
    ("C-base-g (extra)", None, dict(base_g=True), "g's coefficients in F_p instead of Fp2"),
    ("C-noU (extra)", False, dict(H=dict(useU=False)), "H's fold without U"),
    ("V-gfill honest", None, dict(gfill=True), "variant: rest of g's row uniform fill instead of data"),
    ("V-gfill noaprime", None, dict(gfill=True, aprime=False), "variant with fill: g without a'"),
    ("V-gfill g-thin", None, dict(gfill=True, H=dict(thin_rows=(2,))), "variant with fill: g's row thin"),
    ("V-gfill noU", None, dict(gfill=True, H=dict(useU=False)), "variant with fill: H's fold without U"),
]
SEEDS = [3101, 3102, 3103, 3104]


def main():
    t0 = time.time()
    out, surprises, all_ok = [], [], True
    out.append(f"{'config':18} {'expect':6} {'hidden':6} {'deficit/draw':13} {'eqs':5} {'verdict':11} description")
    for name, expect, cfg, desc in CONFIGS:
        hid, defs, eq_ok, fails, info = 0, [], 0, set(), None
        for s in SEEDS:
            rr, ra, failed, info = run(cfg, random.Random(s))
            hid += rr == ra
            defs.append(ra - rr)
            eq_ok += not failed
            fails |= set(failed)
        all_ok &= eq_ok == len(SEEDS)
        if expect is None:
            ok, label, verdict = True, "open", "reported"
        else:
            ok = (hid == len(SEEDS)) == expect and hid in (0, len(SEEDS))
            label, verdict = ("hide" if expect else "leak"), ("as expected" if ok else "SURPRISE")
        if not ok:
            surprises.append(name)
        out.append(f"{name:18} {label:6} {hid}/{len(SEEDS):<4} {','.join(map(str, defs)):13} "
                   f"{eq_ok}/{len(SEEDS):<3} {verdict:11} {desc}")
        out.append(f"{'':18} view rows {info['view_rows']}, witness unknowns {info['w']}, randomness unknowns "
                   f"{info['r']}, equations checked {info['checks']}" + (f"; FAILED: {sorted(fails)}" if fails else ""))
    head = ["FINDING: no surprise: the honest configuration hid at every draw and every control leaked at every "
            "draw." if not surprises else "FINDING: SURPRISE in " + ", ".join(surprises) + " (see the table).",
            "Honest verifier equations: " + ("all held in every configuration and draw." if all_ok
                                              else "SOME FAILED (see the table)."),
            "B6b slot mask in H (toy; exact arithmetic over F_65537, Fp2 = F_p[u]/(u^2 - %d))" % NR,
            "slot: S = sum_x T(x) w(x), T 16 private base cells, w public; 5 variables (4 + extension y); g degree 2"
            " per variable plus a' (12 Fp2 coefficients)",
            "rows of 32 base cells: A row (30 witness, one site pair); H row 0 (T, 14 witness, m_T's pair);"
            " H row 1 (g's coefficients re/im, then other H data); one fold over the 3 rows (k 2), U in an extra H row",
            "q1 = t1 = 2 unless stated, N1 64; W2 width 8, q2 = t2 = 2, N2 16; U2 oracle; BASE; Gamma not modelled (one slot)",
            f"draws per configuration: {len(SEEDS)}", ""]
    print("\n".join(head + out + ["", f"runtime {time.time() - t0:.1f} s"]))


if __name__ == "__main__":
    main()
