#!/usr/bin/env python3
"""B6b exact joint-view rank test at toy sizes (a falsifier, not a proof).

Geometry follows Sol's b6b code (results/zk60_sol_20261105_w16r3/b6b): two base-field source
trees A and H with compact site pairs (cm, u*cm), the masked row fold of row_fold.rs (U(x) = c +
sum a_i x_i + b_i x_i^2, messages [constant, quadratic], first_fold/shrink on message AND pads),
the switch payload of switch.rs (folded message, carried folded pads, an auxiliary segment for U,
uniform fill; fresh RS pads in a separate buffer), then W2's BAT, a second masked fold with U2, and
a masked BASE as in model.py section 5.

Criterion: at fixed challenges every viewed value is F_p-linear in (witness, randomness); the
view's law does not depend on the witness iff rank(R) == rank([R | W]) over F_p.  The deficit
rank([R|W]) - rank(R) counts independent witness combinations the view reveals.
Standard library only.  Run: python3 -I b6b_joint_view_toy.py
"""
import functools
import random
import time

P = 65537
HALF = pow(2, P - 2, P)


def find_nonresidue():
    for a in range(2, P):
        if pow(a, (P - 1) // 2, P) == P - 1:
            return a
    raise SystemExit("no non-residue")


NR = find_nonresidue()
assert pow(NR, (P - 1) // 2, P) == P - 1      # Euler's criterion: NR is a non-residue, Fp2 is a field
ONE, ZERO, UU = (1, 0), (0, 0), (0, 1)


# ---- Fp2 constants -------------------------------------------------------------------------------
def cadd(x, y):
    return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)


def csub(x, y):
    return ((x[0] - y[0]) % P, (x[1] - y[1]) % P)


def cmul(x, y):
    return ((x[0] * y[0] + NR * x[1] * y[1]) % P, (x[0] * y[1] + x[1] * y[0]) % P)


def cb(a):
    return (a % P, 0)


# ---- linear forms: an Fp2 form is (re, im), each a dict {unknown index: coefficient} ------------
FZ = ({}, {})


def Fcomb(terms):
    """sum of (Fp2 constant) * (Fp2 form)."""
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
    """(rank R, rank [R|W]) by one elimination with the randomness columns first."""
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


# ---- coefficient-form coset code, as generator_at ------------------------------------------------
def coset_point(N, x):
    return 3 * pow(pow(3, (P - 1) // N, P), x, P) % P      # 3 generates F_p^*, so 3*<w_N> is a coset


def gen_weights(n, q, N, x):
    z = coset_point(N, x)
    zn1 = (pow(z, n, P) - 1) % P
    return [pow(z, j, P) for j in range(n)] + [zn1 * pow(z, j, P) % P for j in range(q)]


def enc(msg, pads, N, x):
    g = gen_weights(len(msg), len(pads), N, x)
    return Fcomb([(cb(gj), v) for gj, v in zip(g, list(msg) + list(pads))])


def check_encoder(rng):
    """The encoder equals generator_at's formula and the polynomial m(z) + (z^n - 1) pad(z)."""
    ok = True
    for n, q, N in [(16, 2, 32), (16, 3, 32), (8, 2, 16), (8, 3, 16), (8, 2, 32)]:
        msg = [rng.randrange(P) for _ in range(n)]
        pad = [rng.randrange(P) for _ in range(q)]
        poly = msg + [0] * q
        for j in range(q):
            poly[j] -= pad[j]
            poly[n + j] += pad[j]
        pts = set()
        for x in range(N):
            z = coset_point(N, x)
            pts.add(z)
            ok &= pow(z, N, P) != 1 and pow(z, n, P) != 1
            direct = 0
            for c in reversed(poly):
                direct = (direct * z + c) % P
            horner = lambda v: functools.reduce(lambda acc, c: (acc * z + c) % P, reversed(v), 0)
            closed = (horner(msg) + horner(pad) * (pow(z, n, P) - 1)) % P
            g = gen_weights(n, q, N, x)
            via_g = sum(a * b for a, b in zip(g, msg + pad)) % P
            ok &= direct == closed == via_g
        ok &= len(pts) == N
    return ok


def eqv(point, idx):
    """eq of wide_claim.rs: the first coordinate is the most significant bit."""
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
    """U(x) = c + sum (a_i x_i + b_i x_i^2), words [c, a_0, b_0, a_1, b_1, ...] (Mask::prefix)."""
    terms = [(ONE, Uw[0])]
    for i, x in enumerate(point):
        terms += [(x, Uw[1 + 2 * i]), (cmul(x, x), Uw[2 + 2 * i])]
    return Fcomb(terms)


def masked_fold(ctab, mrows, prows, Uw, k, eps, T, rng, view, all_checks, tag):
    checks = []
    """row_fold::prove at fixed challenges.  ctab: 2^k rows of Fp2 constants; mrows/prows: 2^k rows
    of Fp2 forms (absent rows zero).  Returns (point, pending target, folded message, folded pads)."""
    extent, width = 1 << k, len(ctab[0])
    m0 = mrows                       # the summand is evaluated on the unfolded table at the full point
    pk = cb(pow(2, k, P))
    tail_all = Fcomb([(ONE, w) for w in Uw[1:]])
    mask_sum = Fcomb([(pk, Uw[0]), (cmul(pk, cb(HALF)), tail_all)])          # Mask::total
    brute = Fcomb([(ONE, u_eval(Uw, [cb((b >> (k - 1 - j)) & 1) for j in range(k)]))
                   for b in range(extent)])
    checks.append(("U total = sum of U on the cube", Fsub(mask_sum, brute)))
    view.append(mask_sum)
    target = Fadd(mask_sum, Fmul(T, eps))                                    # start()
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
                    mp = Fcomb([(e[row], m0[row][col]) for row in range(extent)])
                    terms.append((cp, mp))
            vals.append(Fcomb(terms))
        q0 = vals[0]
        q2 = Fcomb([(cb(HALF), vals[2]), (cb(P - 1), vals[1]), (cb(HALF), vals[0])])
        q1 = Fcomb([(ONE, vals[1]), (cb(P - 1), vals[0]), (cb(P - 1), q2)])
        # Mask::round
        scale = cb(pow(2, rest, P))
        pre = u_eval(Uw[:1 + 2 * r], point)
        tail = Fcomb([(ONE, w) for w in Uw[1 + 2 * (r + 1):]])
        constant = Fcomb([(scale, pre), (cmul(scale, cb(HALF)), tail)])
        a_i, b_i = Fmul(Uw[1 + 2 * r], scale), Fmul(Uw[2 + 2 * r], scale)
        c = Fadd(Fmul(q0, eps), constant)
        lin = Fadd(Fmul(q1, eps), a_i)
        s = Fadd(Fmul(q2, eps), b_i)
        checks.append((f"fold round {r}: 2c + l + s = target", Fsub(Fcomb([(cb(2), c), (ONE, lin), (ONE, s)]), target)))
        view += [c, s]                                                       # msg = [c, s]
        linear = Fcomb([(ONE, target), (cb(P - 2), c), (cb(P - 1), s)])     # advance()
        checks.append((f"fold round {r}: replayed linear term", Fsub(linear, lin)))
        x = ext_draw(rng)
        target = Fcomb([(ONE, c), (x, linear), (cmul(x, x), s)])
        half = len(mrows) // 2                                               # first_fold / shrink
        mrows = [[Fcomb([(csub(ONE, x), mrows[i][j]), (x, mrows[i + half][j])]) for j in range(width)]
                 for i in range(half)]
        prows = [[Fcomb([(csub(ONE, x), prows[i][j]), (x, prows[i + half][j])]) for j in range(len(prows[0]))]
                 for i in range(half)]
        point.append(x)
    # evaluate_carry: eps * <c(point), folded message> + U(point) = pending target
    cpt = [ZERO] * width
    for row in range(extent):
        er = eqv(point, row)
        for col in range(width):
            cpt[col] = cadd(cpt[col], cmul(er, ctab[row][col]))
    carry = Fadd(Fcomb([(cmul(eps, cpt[j]), mrows[0][j]) for j in range(width)]), u_eval(Uw, point))
    checks.append(("pending target = evaluate_carry", Fsub(carry, target)))
    all_checks += [(f"{tag}: {name}", f) for name, f in checks]
    return point, target, mrows[0], prows[0], cpt


GEOMETRIES = {
    # A rows, H rows, A sites and H sites as (first flat cell, log2 cells), stage-1 pads, W2 pads
    "G1": dict(ra=2, rh=2, sa=[(0, 3), (16, 3)], sh=[(8, 3)], q1=2, q2=2),
    "G2": dict(ra=3, rh=2, sa=[(0, 5), (24, 3), (32, 3)], sh=[(8, 3), (16, 2)], q1=3, q2=2),
}


def run(geo, cfg, rng):
    ra, rh, sa, sh = geo["ra"], geo["rh"], geo["sa"], geo["sh"]
    n, q1, N1 = 16, geo["q1"], 32
    t1 = q1 + cfg.get("dt1", 0)
    n2, q2, N2 = 8, geo["q2"], 16
    t2 = q2 + cfg.get("dt2", 0)
    place = cfg.get("place", "H")
    V = Vars()
    view, checks, notes = [], [], {}
    # ---- stage 1 sources: base-field data cells, then each site's pair; H's cells 16..23 sum to 0 ----
    wa = V.base(ra * n - 2 * len(sa), "w")
    wh_free = V.base(rh * n - 2 * len(sh) - 1, "w")
    bal = Fcomb([((P - 1, 0), wh_free[16 + i]) for i in range(7)])      # H cells 16..23 sum to zero
    wh = wh_free[:23] + [bal] + wh_free[23:]
    pairs_a, pairs_h = V.base(2 * len(sa), "r"), V.base(2 * len(sh), "r")
    Acells, Hcells = wa + pairs_a, wh + pairs_h                          # Layout: pairs after the message
    A = [Acells[i * n:(i + 1) * n] for i in range(ra)]
    H = [Hcells[i * n:(i + 1) * n] for i in range(rh)]
    padsA = [V.base(q1, "r") for _ in A]
    padsH = [V.base(q1, "r") for _ in H]
    k = (ra + rh - 1).bit_length()                                       # extent = next power of two
    absent = (1 << k) - ra - rh
    rows = A + H + [[FZ] * n] * absent                                   # union: A rows, H rows, zero rows
    pads = padsA + padsH + [[FZ] * q1] * absent
    ctab = [[ZERO] * n for _ in rows]
    T = FZ
    sites = [("A", s, i) for i, s in enumerate(sa)] + [("H", s, i) for i, s in enumerate(sh)]
    for tree, (start, L), si in sites:                                   # a logical cube of 2^L cells
        flat = Acells if tree == "A" else Hcells
        base_row = 0 if tree == "A" else ra
        pc = (len(wa) if tree == "A" else len(wh)) + 2 * si                # Layout::mask_pair
        pt = [ext_draw(rng) for _ in range(L)]
        cm, w = ext_draw(rng), ext_draw(rng)
        val = Fcomb([(eqv(pt, i), flat[start + i]) for i in range(1 << L)])
        terms = [(start + i, eqv(pt, i)) for i in range(1 << L)]
        if cfg.get("mask", True):
            val = Fcomb([(ONE, val), (cm, flat[pc]), (cmul(cm, UU), flat[pc + 1])])
            terms += [(pc, cm), (pc + 1, cmul(cm, UU))]
        for cell, coef in terms:
            rr = base_row + cell // n
            ctab[rr][cell % n] = cadd(ctab[rr][cell % n], cmul(w, coef))
        view.append(val)
        T = Fadd(T, Fmul(val, w))
    wb = ext_draw(rng)                                                    # H balance: Sum claim, value 0
    for i in range(8):
        ctab[ra + 1][i] = cadd(ctab[ra + 1][i], wb)
    checks.append(("batched source claims hold", Fsub(
        Fcomb([(ctab[r][j], rows[r][j]) for r in range(ra + rh) for j in range(n)]), T)))
    # ---- U and its placement -------------------------------------------------------------------
    if cfg.get("useU", True):
        ucells = V.base(2 * (2 * k + 1), "r")
    else:
        ucells = [FZ] * (2 * (2 * k + 1))
    if place == "H":
        Uw = [(ucells[2 * j][0], ucells[2 * j + 1][0]) for j in range(2 * k + 1)]   # real then imaginary
        urow_cells = ucells + [FZ] * (n - len(ucells))
        upads = V.base(q1, "r")                                          # the same q1 pads as H's rows
    else:
        Uw = V.ext(2 * k + 1, "r") if cfg.get("useU", True) else [FZ] * (2 * k + 1)
        nU, qU = 8, cfg.get("qU", t1)
        urow_cells = Uw + [FZ] * (nU - len(Uw))
        upads = V.ext(qU, "r")
    eps = ext_draw(rng)
    point, target, fmsg, fpads, cpt = masked_fold(ctab, rows, pads, Uw, k, eps, T, rng, view, checks, "fold 1")
    if cfg.get("revealU", False):
        view.append(u_eval(Uw, point))
    # ---- stage-1 openings at t1 positions ----------------------------------------------------
    pos1 = rng.sample(range(N1), t1)
    syms = {}
    for x in pos1:
        syms[x] = [enc(rows[r], pads[r], N1, x) for r in range(ra + rh)]   # absent rows: never opened
        usym = enc(urow_cells, upads, N1, x)
        view += syms[x] + [usym]
        syms[x].append(usym)
    # ---- the switch: W2 = folded message, carried pads, aux, fill (pack) ---------------------
    if place == "H":
        aux = ucells + upads                                             # base cells embedded in Fp2
    else:
        aux = Uw + upads
    meaningful = n + q1 + len(aux)
    R2 = -(-meaningful // n2)
    fill_n = R2 * n2 - meaningful
    fill = V.ext(fill_n, "r") if cfg.get("fill", True) else [FZ] * fill_n
    carried = [FZ] * q1 if cfg.get("drop_pads", False) else list(fpads)     # mutation self-test only
    data = list(fmsg) + carried + list(aux) + fill
    W2 = [data[i * n2:(i + 1) * n2] for i in range(R2)]
    W2pads = [V.ext(q2, "r") for _ in range(R2)]
    notes.update(meaningful=meaningful, rows2=R2, fill=fill_n)
    claims = []
    # carried target (carried_target_weight; for U riding as base cells: w on re, u*w on im)
    wU = [ONE] + [v for x in point for v in (x, cmul(x, x))]
    ct = [ZERO] * len(data)
    for j in range(n):
        ct[j] = cmul(eps, cpt[j])                                         # coefficient_at
    a0 = n + q1
    sol_ct = list(ct)
    for i in range(len(aux)):
        sol_ct[a0 + i] = wU[i] if i <= 2 * k else ZERO                   # Sol's weights, literal
    if place == "H":
        for j in range(2 * k + 1):
            ct[a0 + 2 * j], ct[a0 + 2 * j + 1] = wU[j], cmul(wU[j], UU)
    else:
        ct = sol_ct
    claims.append((ct, target))
    checks.append(("carried target claim holds on W2", Fsub(Fcomb(list(zip(ct, data))), target)))
    notes["sol_carried_weight_holds"] = is_zero(Fsub(Fcomb(list(zip(sol_ct, data))), target))
    for x in pos1:
        # folded source column from the opened A/H columns; generator claim (source_generator_weight)
        fcol = Fcomb([(eqv(point, r), syms[x][r]) for r in range(ra + rh)])
        checks.append(("folded column = generator_at(folded msg, folded pads)", Fsub(fcol, enc(fmsg, fpads, N1, x))))
        g = gen_weights(n, q1, N1, x)
        coef = [cb(v) for v in g] + [ZERO] * (len(data) - n - q1)
        claims.append((coef, fcol))
        checks.append(("source generator claim holds on W2", Fsub(Fcomb(list(zip(coef, data))), fcol)))
        # the U symbol's own generator claim on the aux segment
        gu = gen_weights(len(urow_cells), len(upads), N1, x)
        live = [j for j in range(len(urow_cells)) if not is_zero(urow_cells[j])] if cfg.get("useU", True) \
            else list(range(len(aux) - len(upads)))
        coef = [ZERO] * len(data)
        for i, j in enumerate(live):
            coef[a0 + i] = cb(gu[j])
        for j in range(len(upads)):
            coef[a0 + len(aux) - len(upads) + j] = cb(gu[len(urow_cells) + j])
        claims.append((coef, syms[x][-1]))
        checks.append(("U generator claim holds on W2", Fsub(Fcomb(list(zip(coef, data))), syms[x][-1])))
    # ---- W2: BAT, masked fold with U2, U2 in its own oracle F read at W2's positions -------------
    c2 = [ZERO] * len(data)
    T2 = FZ
    for coef, val in claims:
        beta = ext_draw(rng)
        c2 = [cadd(a, cmul(beta, b)) for a, b in zip(c2, coef)]
        T2 = Fadd(T2, Fmul(val, beta))
    k2 = max(1, (R2 - 1).bit_length())
    ext2 = 1 << k2
    ctab2 = [c2[i * n2:(i + 1) * n2] for i in range(R2)] + [[ZERO] * n2] * (ext2 - R2)
    mrows2 = W2 + [[FZ] * n2] * (ext2 - R2)
    prows2 = W2pads + [[FZ] * q2] * (ext2 - R2)
    U2 = V.ext(2 * k2 + 1, "r") if cfg.get("useU2", True) else [FZ] * (2 * k2 + 1)
    Fmsg = U2 + V.ext(n2 - len(U2), "r")
    Fpads = V.ext(q2, "r")
    eps2 = ext_draw(rng)
    p2, target2, um, up, cpt2 = masked_fold(ctab2, mrows2, prows2, U2, k2, eps2, T2, rng, view, checks, "fold 2 (W2)")
    eU2 = [ONE] + [v for x in p2 for v in (x, cmul(x, x))]
    pos2 = rng.sample(range(N2), t2)
    wcol = {}
    for y in pos2:
        wcol[y] = [enc(W2[r], W2pads[r], N2, y) for r in range(R2)]
        view += wcol[y] + [enc(Fmsg, Fpads, N2, y)]
    # ---- BASE (base_case.h): masking oracles, t*, lambda, M' and R', checks at W2's positions ------
    g = cfg.get("gstar", True)
    Msu = V.ext(n2, "r") if g else [FZ] * n2
    Rsu = V.ext(q2, "r") if g else [FZ] * q2
    MsF = V.ext(n2, "r") if g else [FZ] * n2
    RsF = V.ext(q2, "r") if g else [FZ] * q2
    claim_lin = lambda M, MF: Fadd(Fcomb([(cmul(eps2, cpt2[j]), M[j]) for j in range(n2)]),
                                   Fcomb([(eU2[j], MF[j]) for j in range(len(eU2))]))
    tstar = claim_lin(Msu, MsF)
    view.append(tstar)
    lam = ext_draw(rng)
    mix = lambda S, X: [Fcomb([(ONE, s), (lam, v)]) for s, v in zip(S, X)]
    Mpu, Rpu, MpF, RpF = mix(Msu, um), mix(Rsu, up), mix(MsF, Fmsg), mix(RsF, Fpads)
    view += Mpu + Rpu + MpF + RpF
    checks.append(("BASE claim", Fsub(claim_lin(Mpu, MpF), Fcomb([(ONE, tstar), (lam, target2)]))))
    for y in pos2:
        gu_, gF = enc(Msu, Rsu, N2, y), enc(MsF, RsF, N2, y)
        view += [gu_, gF]
        fold_y = Fcomb([(eqv(p2, r), wcol[y][r]) for r in range(R2)])
        checks.append(("BASE encoding, folded W2", Fsub(enc(Mpu, Rpu, N2, y), Fcomb([(ONE, gu_), (lam, fold_y)]))))
        checks.append(("BASE encoding, F", Fsub(enc(MpF, RpF, N2, y),
                                                 Fcomb([(ONE, gF), (lam, enc(Fmsg, Fpads, N2, y))]))))
    rr, ra = ranks(view, V.kind)
    failed = sorted({name for name, f in checks if not is_zero(f)})
    notes.update(view_rows=sum(1 for X in view for part in X if part),
                 w=V.kind.count("w"), r=V.kind.count("r"), checks=len(checks))
    return rr, ra, failed, notes


CONFIGS = [
    # name, expected to hide?, overrides, description
    ("P-H", True, dict(place="H"), "U as an extra row of H's tree, q1 pads, outside the fold domain"),
    ("P-sep", True, dict(place="sep"), "U in its own Fp2 oracle with qU = t1 pads"),
    ("I-zerofill", True, dict(place="H", fill=False), "P-H, W2's unused cells zero, t2 = q2"),
    ("N-sep0", False, dict(place="sep", qU=0), "U oracle without pads"),
    ("N-noU", False, dict(place="H", useU=False), "U = 0"),
    ("N-fill", False, dict(place="H", fill=False, dt2=1), "W2's unused cells zero, t2 = q2 + 1"),
    ("N-t2", False, dict(place="H", dt2=1), "uniform fill (W2's last row only), t2 = q2 + 1"),
    ("N-nomask", False, dict(place="H", mask=False), "published values without the compact pairs"),
    ("N-q1", False, dict(place="H", dt1=1), "t1 = q1 + 1"),
    ("N-revealU", False, dict(place="H", revealU=True), "U at the fold point published"),
    ("N-noBASEmask", False, dict(place="H", gstar=False), "BASE without M*, R*"),
    ("N-noU2", False, dict(place="H", useU2=False), "extra: W2's fold without U2"),
]
SEEDS = [1101, 1102, 1103, 1104]


def main():
    t0 = time.time()
    rng = random.Random(7)
    enc_ok = check_encoder(rng)
    out = ["B6b joint-view rank test (toy; exact arithmetic over F_65537)",
           f"Fp2 = F_p[u]/(u^2 - {NR}); {NR} is a non-residue by Euler's criterion: "
           f"{pow(NR, (P - 1) // 2, P) == P - 1}",
           f"encoder = generator_at formula = m(z) + (z^n - 1) pad(z), all positions: {enc_ok}",
           "G1: A 2 rows, H 2 rows (k 2); n 16 base cells, q1 2, N1 32; A sites 2, H sites 1, H balance;"
           " W2 n2 8 Fp2 cells, q2 2, N2 16",
           "G2: A 3 rows, H 2 rows (k 3, three absent zero rows); n 16, q1 3, N1 32; A sites 3 (one spans"
           " two rows), H sites 2, H balance; W2 n2 8, q2 2, N2 16",
           "t1 = q1 and t2 = q2 unless a configuration says otherwise; U2 in its own oracle F (n2 cells:"
           " U2's words then uniform fill, q2 pads) read at W2's positions; BASE as model.py",
           f"draws per configuration and geometry: {len(SEEDS)}", ""]
    rows, surprises, all_ok, sol_note = [], [], True, set()
    for gname, geo in GEOMETRIES.items():
        for name, expect, cfg, desc in CONFIGS:
            hid, defs, eq_ok, fails, info = 0, [], 0, set(), None
            for s in SEEDS:
                rr, ra, failed, notes = run(geo, cfg, random.Random(s))
                hid += rr == ra
                defs.append(ra - rr)
                eq_ok += not failed
                fails |= set(failed)
                info = notes
                if cfg.get("place", "H") == "H" and cfg.get("useU", True):
                    sol_note.add(notes["sol_carried_weight_holds"])
            all_ok &= eq_ok == len(SEEDS)
            ok = (hid == len(SEEDS)) == expect and (hid in (0, len(SEEDS)))
            if not ok:
                surprises.append(f"{gname} {name}")
            rows.append((f"{gname} {name}", "hide" if expect else "leak", f"{hid}/{len(SEEDS)}",
                         ",".join(map(str, defs)), f"{eq_ok}/{len(SEEDS)}", "as expected" if ok else "SURPRISE",
                         desc, info, fails))
    head = ("FINDING: no surprise: every expected-to-hide configuration hid at every draw and every "
            "control leaked at every draw, in both geometries." if not surprises else
            "FINDING: SURPRISE in " + ", ".join(surprises) + " (see the table).")
    out.insert(0, head)
    out.insert(1, "Honest verifier equations: " + ("all held in every configuration and draw." if all_ok
                                                   else "SOME FAILED (see the table)."))
    out.append(f"{'config':16} {'expect':6} {'hidden':6} {'deficit/draw':13} {'eqs':5} {'verdict':11} description")
    for name, e, h, d, q, v, desc, info, fails in rows:
        out.append(f"{name:16} {e:6} {h:6} {d:13} {q:5} {v:11} {desc}")
        out.append(f"{'':16} view rows {info['view_rows']}, witness unknowns {info['w']}, randomness unknowns "
                   f"{info['r']}, W2 meaningful {info['meaningful']} cells in {info['rows2']} rows, fill "
                   f"{info['fill']}, equations checked {info['checks']}" + (f"; FAILED: {sorted(fails)}" if fails else ""))
    _, _, mut_failed, _ = run(GEOMETRIES["G1"], dict(place="H", drop_pads=True), random.Random(SEEDS[0]))
    out += ["", "Mutation self-test (the equations are not vacuous): G1 P-H with the carried folded pads replaced "
            f"by zero in W2 fails: {mut_failed}"]
    out += ["", "Layout note (not a hiding result): with U riding as base cells (re, im) in H's extra row, "
            "the carried target needs weight w on a word's real cell and u*w on its imaginary cell; "
            "switch.rs carried_target_weight applied literally to that aux layout makes the carried "
            f"claim hold: {sorted(sol_note)} (it fits the P-sep layout of 2k+1 Fp2 words, where it is used).",
            f"runtime {time.time() - t0:.1f} s"]
    print("\n".join(out))


if __name__ == "__main__":
    main()
