#!/usr/bin/env python3
"""Profile J (w16b6j-dev-v1): the verifier-side constant term C of the J run
soundness bound, term by term, in exact rational arithmetic, and the effect of
raising query counts.  Read-only; every formula is cited in README.md.

Run: python3 -I constant_term.py
"""
from fractions import Fraction as Fr
import math

p = 2**64 - 2**32 + 1            # CircuitField.lean:39 (gP), Goldilocks
K = p * p                        # |K| = |Fp2| = p^2
bias = Fr(1) + Fr(p, 2**128)     # B6bFirstFS.lean:521 fp2Bias
BLOCKS = 26                      # joint_boundary.rs:10


def lg(x):
    x = Fr(x)
    return math.log2(x.numerator) - math.log2(x.denominator)


def miss(code_log, width, pads, checks):
    """(1 - (e+1)/N)^t, e = floor((N - (width+pads))/2)  (B6bTowerGeom.lean:138-141)."""
    N = 2**code_log
    e = (N - (width + pads)) // 2
    return Fr(N - (e + 1), N) ** checks


def rung_err(code_log, width, pads, checks, field=None):
    """rungErr (B6bFirstFS.lean:271): max over eps 1/|K|, fold max(B,2)/|K| with B = N
    (BCIKS20 MCA with N bad values, B6bTowerSound.lean Rung.rs_hyps), positions miss^t,
    BAT 1/|K|; bias factors as in FirstFS.lean:288 (bias^2, bias^2, 1, bias^(2(1+2t)))."""
    N = 2**code_log
    E = K if field is None else field
    return max(Fr(1, E) * bias**2, Fr(N, E) * bias**2, miss(code_log, width, pads, checks),
               Fr(1, E) * bias**(2 * (1 + 2 * checks)))


def base_err(code_log, width, pads, checks, field=None):
    """lbaseErr (LaterBase.lean:149): max(A/|K|, miss^t), A = N."""
    N = 2**code_log
    E = K if field is None else field
    return max(Fr(N, E) * bias**2, miss(code_log, width, pads, checks))


def mask_eps(k=34, S=23, Q=256):
    """maskEps (ExecOpeningFS.lean:580) at k = 34 functionals, S = 23 (Budget97.lean:177), Q mask checks
    (the Lean fixes 256; Q is the lever studied here)."""
    return max(Fr(k, K) * bias**2,
               Fr(1025, K - 1) * bias**(2 * (2 * S + 2)),
               Fr(4096 - 1025, 4096) ** Q,
               Fr(1024 + 1534, 4096) ** Q)


def terms(maskQ=256, sharp=False, lk_field=K, fold_field=K):
    """Per-term constants of C (log2 reported by caller).  sharp=True: each round charged its own
    error instead of the window's max (a Lean re-proof; no protocol change)."""
    t = {}
    # --- per block -------------------------------------------------------------------------
    # M: 3 rounds x maskEps (JBlockM.lean:688-689, the `3 * maskEps` summand)
    t['M (mask, 3 rounds x maskEps)'] = BLOCKS * 3 * mask_eps(Q=maskQ)
    # first rung: firstRungV2 (B6bTowerGeom.lean:158-159): width 2^20, pads 275, checks 275, code 2^21, k = 7
    cl, w, pd, q, k = 21, 2**20, 275, 275, 7
    if sharp:   # Rung.firstErr (B6bFirstSound.lean:220): (k N + 3)/|K| + miss
        F = Fr(k * 2**cl + 3, fold_field) * bias**2 + miss(cl, w, pd, q)
    else:       # FirstFS.lean:488: errB + (kr+3) errR   (errB = 1/|K| bias^(2wT), wT tiny -> 1/|K|)
        errR = rung_err(cl, w, pd, q, fold_field)
        F = Fr(1, K) * bias**2 + (k + 3) * errR
    t['F (block first rung)'] = BLOCKS * F
    # later rungs W2 (2^15, 138, 138, code 18, k 6), W3 (1024, 120, 120, code 15, k 6), BASE (2048, 120, 120, code 16)
    Ls = []
    for (cl, w, pd, q, k) in [(18, 2**15, 138, 138, 6), (15, 1024, 120, 120, 6)]:
        if sharp:   # Rung.laterErr (B6bTowerSound.lean:1004): (k N + 2)/|K| + miss
            Ls.append(Fr(k * 2**cl + 2, fold_field) * bias**2 + miss(cl, w, pd, q))
        else:       # LaterRung.lean:150-158: k+3 rounds, each rungErr
            Ls.append((k + 3) * rung_err(cl, w, pd, q, fold_field))
    if sharp:
        Ls.append(Fr(2**16, fold_field) * bias**2 + miss(16, 2048, 120, 120))
    else:           # LaterBase.lean:235: 2 rounds, lbaseErr
        Ls.append(2 * base_err(16, 2048, 120, 120, fold_field))
    t['L (block W2)'] = BLOCKS * Ls[0]
    t['L (block W3)'] = BLOCKS * Ls[1]
    t['L (block BASE)'] = BLOCKS * Ls[2]
    # Lk: LogUp, 3 squeezes (beta, gamma, alpha), each (N + 2M)/|K| bias^2 (LookupW16FS.lean:471-480, its header)
    # N = |iota| + 2|pi|; ASSUMED from the W16R2 Shieldstral T128 recount: U8/U16 word lookups 32,276,480,
    # pairs = exp 524,288 + act 2,097,152; M (distinct table tuples) <= T_d = 127,668.
    Nl = 32_276_480 + 2 * (524_288 + 2_097_152)
    Ml = 127_668
    if sharp:   # per-round escape counts 2M, M, N + 2M - 1 (LookupW16FS.lean header, lk_round_*)
        Lk = Fr(2 * Ml + Ml + Nl + 2 * Ml - 1, lk_field) * bias**2
    else:
        Lk = 3 * Fr(Nl + 2 * Ml, lk_field) * bias**2
    t['Lk (block LogUp)'] = BLOCKS * Lk
    # Sc: slot sumchecks, (sum of rounds) x scEps(dmax), scEps = dmax fibC/|Dig| (WinSc.lean:73,
    # ExecComposeFS.lean:1093).  Slot list (main, ext, deg) of the recount (23 slots) -- ESTIMATE input.
    slots = [(19, 1, 3), (19, 1, 3), (7, 1, 3), (14, 1, 4), (19, 1, 3), (12, 1, 2), (12, 1, 2), (12, 1, 2),
             (10, 2, 3), (10, 2, 3), (12, 1, 2), (12, 1, 2), (12, 1, 2), (14, 1, 2), (19, 1, 4), (19, 1, 4),
             (17, 1, 4), (19, 1, 4), (21, 1, 5), (14, 1, 3), (14, 1, 2), (19, 1, 2), (19, 1, 2)]
    fibC = (2**128 // p + 1) ** 2
    rounds = sum(a + b for a, b, _ in slots) + 3 * 20      # +3 indicator slots at d = 3072 (recount note)
    dmax = max(d for _, _, d in slots)
    t['Sc (block slot sumchecks, est. rounds)'] = BLOCKS * rounds * Fr(dmax * fibC, 2**256)
    # Rel: define draws; ESTIMATE = the engineering zero-check allowance 1179/p^2 times dmax
    t['Rel (block define draws, est.)'] = BLOCKS * Fr(1179 * dmax, K)
    # --- run level ---------------------------------------------------------------------------
    # J's joint tower (JGeom.lean:120-131): source 2^19+275 pads/checks, code 20, k 5; W2 (2^14,120,code 18,k 6);
    # W3 (2^10,120,code 14,k 5); BASE (2^11,120,code 15)
    if sharp:
        J = (Fr(5 * 2**20 + 3, fold_field) * bias**2 + miss(20, 2**19, 275, 275)
             + Fr(6 * 2**18 + 2, fold_field) * bias**2 + miss(18, 2**14, 120, 120)
             + Fr(5 * 2**14 + 2, fold_field) * bias**2 + miss(14, 2**10, 120, 120)
             + Fr(2**15, fold_field) * bias**2 + miss(15, 2**11, 120, 120))
    else:
        J = (Fr(1, K) + 8 * rung_err(20, 2**19, 275, 275, fold_field)
             + 9 * rung_err(18, 2**14, 120, 120, fold_field)
             + 8 * rung_err(14, 2**10, 120, 120, fold_field)
             + 2 * base_err(15, 2**11, 120, 120, fold_field))
    t['J (run joint tower)'] = J
    # stage IN-C / OUT-C openings at q = 0 (BndI.lean:79-88, BndO.lean:77-85): u126 0 c = c/2^126
    t['IN-C opening (jsoEpsIn 0)'] = Fr(4_259_841, 2**126)
    t['OUT-C opening (jsoEpsOut 0)'] = Fr(3_932_161, 2**126)
    return t


def show(title, t):
    print(f"\n== {title}")
    tot = sum(t.values())
    for k_, v in sorted(t.items(), key=lambda kv: -kv[1]):
        print(f"  {k_:<42} 2^{lg(v):8.3f}   share {float(v / tot) * 100:6.2f}%")
    print(f"  {'TOTAL C':<42} 2^{lg(tot):8.3f}")
    return tot


if __name__ == '__main__':
    print("p =", p, " log2|K| =", round(lg(K), 6))
    print("maskEps(34,23) at Q=256: 2^%.3f" % lg(mask_eps()))
    for name, args in [("first rung errR", (21, 2**20, 275, 275)), ("W2", (18, 2**15, 138, 138)),
                       ("W3", (15, 1024, 120, 120))]:
        print(f"{name}: fold N/|K| 2^{lg(Fr(2**args[0], K)):.3f}  miss 2^{lg(miss(*args)):.3f}  rungErr 2^{lg(rung_err(*args)):.3f}")
    print(f"BASE: fold 2^{lg(Fr(2**16, K)):.3f} miss 2^{lg(miss(16, 2048, 120, 120)):.3f}")
    for name, args in [("J src", (20, 2**19, 275, 275)), ("J W2", (18, 2**14, 120, 120)),
                       ("J W3", (14, 2**10, 120, 120)), ("J BASE", (15, 2**11, 120, 120))]:
        print(f"{name}: fold 2^{lg(Fr(2**args[0], K)):.3f}  miss 2^{lg(miss(*args)):.3f}")

    C0 = show("C at J as the Lean windows charge it (per-window max per round)", terms())
    Cs = show("C with per-round errors (Lean re-proof only; no protocol change)", terms(sharp=True))

    print("\n== Option 2 (query counts only): M's mask checks Q_M")
    for Q in [256, 260, 270, 280, 290, 300, 320, 350, 400]:
        c = sum(terms(maskQ=Q).values())
        m = terms(maskQ=Q)['M (mask, 3 rounds x maskEps)']
        print(f"  Q_M {Q}: M 2^{lg(m):8.3f}   C 2^{lg(c):8.3f}")
    print("  (every tower rung's per-round max is its fold line N/|K|, not its column term, except J's W3/BASE)")
    big = terms(maskQ=10**4)
    print(f"  C with every query count -> infinity (M at its 1025/|K| floor): 2^{lg(sum(big.values())):.3f}")

    print("\n== What reaching 2^-100 / 2^-101 needs (not query counts): field of the LogUp and fold challenges")
    for lab, kw in [("LogUp challenges in Fp4 (|K'| = p^4)", dict(lk_field=K * K)),
                    ("LogUp + fold challenges in Fp4", dict(lk_field=K * K, fold_field=K * K)),
                    ("sharp + LogUp in Fp4", dict(sharp=True, lk_field=K * K)),
                    ("sharp + LogUp + folds in Fp4", dict(sharp=True, lk_field=K * K, fold_field=K * K))]:
        for Q in [256, 280, 300]:
            c = sum(terms(maskQ=Q, **kw).values())
            print(f"  {lab:<40} Q_M {Q}: C 2^{lg(c):8.3f}")

    print("\n== receipt cost of one extra mask column, per block and per run")
    mRows, maskPath = 50, 12
    per_col = 8 + mRows * 8 + 32 + maskPath * 32      # ExecBlockWire.lean:112
    J_RECEIPT = 31_275_588                              # MVP_STATUS.md:69-70
    print(f"  per column per block {per_col} B; per run (26 blocks) {26 * per_col} B "
          f"= {26 * per_col / J_RECEIPT * 100:.4f}% of {J_RECEIPT:,} B")
    for Q in [280, 300]:
        extra = (Q - 256) * 26 * per_col
        print(f"  Q_M 256 -> {Q}: +{extra:,} B (+{extra / J_RECEIPT * 100:.2f}%), receipt {J_RECEIPT + extra:,} B")


def min_maskQ(target_log2, **kw):
    for Q in range(256, 512):
        if lg(sum(terms(maskQ=Q, **kw).values())) <= target_log2:
            return Q
    return None


if __name__ == '__main__':
    print("\n== minimal Q_M per target (None = unreachable by Q_M alone)")
    for lab, kw in [("installed fields (Fp2), max form", {}),
                    ("installed fields, per-round (sharp) form", dict(sharp=True)),
                    ("LogUp + folds in Fp4, max form", dict(lk_field=K * K, fold_field=K * K)),
                    ("LogUp + folds in Fp4, sharp form", dict(sharp=True, lk_field=K * K, fold_field=K * K))]:
        r = {tg: min_maskQ(tg, **kw) for tg in (-100, -101)}
        print(f"  {lab:<44} <=2^-100: Q_M {r[-100]}   <=2^-101: Q_M {r[-101]}")
    show("C with LogUp + fold challenges in Fp4, max form, Q_M 256", terms(lk_field=K * K, fold_field=K * K))
