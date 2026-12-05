# Lane J7 100-bit variant ("J100"): LogUp and tower challenges in Fp4, mask checks Q_M = 261

Branch `claude/lean-j7-fp4` (from the main line at `a77105dbb`). Lean first; no Rust change on this branch. The
installed Fp2 statements are untouched; the MVP keeps its recorded deviation until a separate decision.
Source of the numbers: `results/zk60_claude_constant_cost_20261205/` (main line; `constant_term.py`), which found
C at J about 2^-96.15 (LogUp 76%) and that only a 2^256 challenge field for LogUp and the tower, plus Q_M 257 or
261, reaches 2^-100 or 2^-101.

## 1. Design note (posted before code)

### (a) Generic in the challenge field, and what hard-wires Fp2

Generic already (field `E`/`K` arbitrary, the challenge derivation an argument with a bias premise):

| Bound | Where | Field assumptions |
|---|---|---|
| LogUp rounds `lk_round_beta/gamma/alpha`, `lkSt3_rbr` (escape counts 2M, M, N + 2M - 1) | `LookupW16FS.lean:95-198` | `Field K`, `Fintype K`, `N < ringChar K` |
| Rung rounds `rung_rbrWide`, error `rungErr E ι B dg e t βE βR βJ βB` | `B6bFirstFS.lean:271-344` | `Field E`, derivations `chE chR chJ chB` with bias premises `hE hR hJ hB` |
| BASE `lbase_rbrWide`, `lbaseErr E ι A e t βL βJ` | `JTowerSound/LaterBase.lean:149-160` | same pattern |
| Bind `bind_rbrWide` | `B6bFirstFS.lean` (`bind_rbrWide_code` instantiates it) | same pattern |
| RS distance and BCIKS20 MCA with N bad values, `Rung.rs_hyps`, `mca_rsCode` | `B6bTowerSound.lean:985-1000` | any finite field with an embedding of the domain |
| Mask rounds `mask_rbrWide` (three rounds, any derivations with biases) | `ExecOpeningFS.lean:342` | generic; `nQ` (= Q_M) and `m2` are parameters of `mask_rbrWide_code` |
| Run composition `RunFS.run_chain_sound`, `WinF.hF_of_kinds`, `bkCap` | `JRunSoundClosure/RunFS.lean`, `WinF.lean` | errors are opaque `ℝ≥0∞` caps |

Hard-wired to Fp2:

* Challenge derivations: `chalTheta`, `chalRows` (`ExecOpeningFS.lean:402-430`) and `rungRdCode`,
  `lbaseRdCode`, `bindCSub` read one challenge from ONE squeeze through `eF : ZMod p × ZMod p ≃ F` (`fp2Field`,
  `FSChallenge.lean:103`); widths `wE = wR = 1`, `wB = 1 + 2t` (`B6bFirstFS.lean:503-520`).
* Bias factors `(1 + p/2^128)^2` per challenge (`fp2Bias`, `B6bFirstFS.lean:521`; `prob_fp2_vec_le`,
  `FSWideRbr.lean:795`), fixed into `rungCSub`, `lbaseCSub`, `FirstFS.errR`/`errB`, `LaterRung.err`.
* LogUp under FS: `fs_sq_knowledge` (`RelW16Chain.lean:302`) and `block_logup_fs_knowledgeR`
  (`LookupW16FS.lean:471`) take `U`, `hU : U ^ 2 = algebraMap GF K 7`, `hK2 : Module.finrank GF K = 2`, read each
  of `β, γ, α` as `challengeFp2Of d` (ONE squeeze), and carry `/|K|·(1 + p/2^128)^2`.
* `maskEps` (`ExecOpeningFS.lean:580`) fixes `256` and the Fp2 bias; `maskCSub` fixes `nQ := 256`, `m2 := 64`;
  `maskEps_le`, `jMEps`, `Budget97` take `Fintype.card K = gP ^ 2`.
* Shield and J instantiations: `shdP_K = GF[u]/(u^2 - 7)` (`RunShieldBlkInst.lean:61-87`), `hK2` in about 220
  statements (block define, slots, links, extraction); `Rung.laterErr`/`TowerGeom.allowance` are in units of `1/p²`.
* Unchanged by design (they stay Fp2 and keep their current bounds): mask `θ, r` draws (only Q_M changes), slot
  sumchecks `scEps` (`WinSc.lean:73`), define draws (`WinSq`), IO, census and stage windows, the IN-C/OUT-C openings
  (`jsoEpsIn`, `jsoEpsOut`).

### (b) The Fp4 construction and how a challenge is read

* `K4 = Fp2[V]/(V^2 - U)` with `Fp2 = GF[U]/(U^2 - 7)` (the installed Fp2). Equivalently `GF[X]/(X^4 - 7)`
  (`V^4 = 7`), the quartic extension Plonky2 uses for Goldilocks.
* Irreducibility: `V^2 - U` is irreducible over Fp2 iff `U` is not a square in Fp2. If `(a + bU)^2 = U` then
  `a^2 + 7b^2 = 0` and `2ab = 1`, so `b ≠ 0` and `(a/b)^2 = -7`. Since `p ≡ 1 (mod 4)`, `-1 = i^2` in GF, so
  `(i·a/b)^2 = 7`, against `seven_not_square` (`ExecField.lean:482`). Lean: `X_pow_sub_C_irreducible_of_prime` at
  degree 2 over Fp2, as for Fp2 itself; no X^4 Capelli criterion needed.
* Cardinality `|K4| = p^4` from the bijection `(c, d) ↦ c + V·d` (`Hiding.fp2_bijective`, generic in the base field)
  and `|Fp2| = p^2`; `ringChar K4 = p` (algebra over GF).
* A K4 challenge is read from TWO consecutive squeezes (64 bytes): squeeze `2i` gives `c0 + U·c1`, squeeze `2i + 1`
  gives `c2 + U·c3`, challenge `(c0 + U c1) + V (c2 + U c3)`; each 128-bit half reduced mod p as now
  (`fp2Chal`). Bias factor `(1 + p/2^128)^4` per challenge (`prob_fp2_vec_le` at width 2, then the coordinate
  equivalence), at most `3/2` for every width used here (`bias_pow_le_three_halves`). Reading four 64-bit limbs from
  one squeeze instead would cost a bias of about `2^4` (each limb `≈ 2/p`), so two squeezes are chosen.

### (c) Window kinds whose error changes, and the new per-window caps (J100, Q_M = 261)

Per-round caps (all with bias at most 3/2; `|K4| = p^4`; column terms unchanged):

| Kind | Fp2 now (per round) | J100 (per round) | rounds per block or run |
|---|---|---|---|
| Lk (β, γ, α) | (N + 2M)/p² ≈ 2^-102.8 | (N + 2M)/p^4 ≤ 2^-215 (any N + 2M ≤ 2^40) | 3 per block |
| first rung (ε, 7 folds, positions, BAT) | fold 2^21/p² = 2^-107 | column `(1573001/2^21)^275` ≈ 2^-114.10 | kr + 3 = 10 per block, plus the bind |
| W2, W3 | 2^-110, 2^-113 | columns ≈ 2^-114.46, 2^-114.07 | 9 each per block |
| BASE | λ line 2^-112 | column ≈ 2^-114.37 | 2 per block |
| J joint tower (source, W2, W3, BASE) | max(fold, column) | columns ≈ 2^-114.07, 2^-109.43, 2^-108.33, 2^-108.92 | 8, 9, 8, 2 once |
| M (Q_M 256 → 261, m2 64 → 66 squeezes) | (3071/4096)^256 ≈ 2^-106.37 | (3071/4096)^261 ≈ 2^-108.45 | 3 per block |
| IN-C / OUT-C openings, Sc, define draws, IO, census, stage | unchanged | unchanged | |

### (d) Plan

Session 1 (this): `J100/Fp4.lean` (the field, its cardinality, `ringChar`, the coordinate equivalence),
`J100/Chal4.lean` (the two-squeeze K4 derivations and their bias lemmas), `J100/Budget100.lean` (C and the per-query
coefficient at J100 with every term named and cited; Sc, define draws, IO, census and stage windows named symbolic
terms with a stated bound). Later sessions:
1. `rungRdCode4`/`lbaseRdCode4`/bind at K4 (widths `wE = wR = 2`, `wB = 2(1 + 2t)`), instantiating `rung_rbrWide`,
   `lbase_rbrWide`, `bind_rbrWide` with the Chal4 lemmas; `rungCSub4`/`lbaseCSub4` and the `FirstFS`/`LaterRung`
   error twins.
2. Mask at `nQ = 261`, `m2 = 66` (`mask_rbrWide_code` already takes both): `maskCSubQ`, the `jMEps`/`SharpM` twins.
3. LogUp under FS at K4: a twin of `fs_sq_knowledge` with three rounds of width two (one K4 challenge each), its
   bias `(1 + p/2^128)^4`, and `block_logup_fs_knowledgeR` at `ringChar K4 = p`.
4. The executable model: the code's squeeze counts (`pr.W` rules) for the doubled widths, the byte layouts of K4
   messages (fold messages and folded rows become K4), receipt and time counts; only after the bounds, and Rust
   only by separate decision.

## 2. Log

(entries below are filled from the actual gate outputs)
