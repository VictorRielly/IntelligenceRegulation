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

## 2. Session 1: what is proved

All files under `formal/ZK60Formal/Lib/SegmentRun/J100/`; each exports `nonVacuitySpec`/`nonVacuity` in its own
namespace. No existing file changed; no root import added (that is a separate labelled commit, on request).

| File | Content |
|---|---|
| `Fp4.lean` | `K2 = GF[U]/(U^2 - 7)`, `u2_not_sq` (U is not a square in K2), `K4 = K2[V]/(V^2 - U)`, `card_K4 : Fintype.card K4 = gP ^ 4` (through `Nat.card`), `ringChar_K4 = gP`, `e4` with `e4_apply` (the coordinates `(v0.1 + U v0.2) + V (v1.1 + U v1.2)`). Fixtures: `((0,0),(1,0))` reads as `V4`, `V4^2 = U2`; `((1,0),(0,0))` reads as `1`, `1·1 ≠ U2`. |
| `Chal4.lean` | `chal4` (two squeezes), `chal4_prob_le` (bias `(1 + p/2^128)^4`), `chal4Rows` (challenge `i` from squeezes `2·eR i`, `2·eR i + 1`), `chal4Rows_prob_le` (bias `^(4w)`), `chal4_K4_prob_le` (`≤ 3/2`). Fixture: at K4 the all-zero squeezes read as `0`; the event `chal4 b = 0` has positive probability; bound `(1/p^4)·b^4 < 1`. |
| `Budget100.lean` | The evaluated budget (below). |
| `TowerK4.lean` | `rungRdCode4`/`rung_rbrWide_code4` and `lbaseRdCode4`/`lbase_rbrWide_code4`: the generic `rung_rbrWide`/`lbase_rbrWide` with the Chal4 derivations (widths `wE = wR = wL = 2`, `wB = (1 + 2t)·2`), errors exactly `Budget100.rungErr4`/`baseErr4`'s form; `lkSt3_rbr_K4` (LogUp's rounds over K4, `N < p`). Fixture: the field of 16 elements, one-point code, every premise of `lbase_rbrWide_code4` discharged, honest run alive, doomed start at target 1, error `< 1`. |

### The budget (`Budget100.lean`)

Unit `u120 n = n·2^-120`. Per-round bounds, every one a Lean error expression at J's parameters:

| Term | Lean expression | Parameters (source) | Bound |
|---|---|---|---|
| block first rung | `rungErr4 firstRungV2` | 2^21 code, radius 524150, 275 checks (`B6bTowerGeom.lean:158`) | 60 |
| block W2, W3 | `rungErr4 w2V2`, `rungErr4 w3V2` | `:163`, `:168` | 47, 62 |
| block BASE | `baseErr4 baseV2` | `:172` | 50 |
| J source, W2, W3 | `rungErr4 ZK60.J.sourceRung/w2/w3` | `JGeom.lean:120-128` | 62, 1519, 3248 |
| J BASE | `baseErr4 ZK60.J.base` | `JGeom.lean:131` | 2167 |
| bind (block, J) | `bindErr4 wT`, `wT ≤ 2^59` | | 1 |
| mask, Q_M = 261 | `maskEpsQ (K := K2) 34 23 261` (`maskEpsQ_256` is `maskEps`) | `Budget97`'s 34, 23 | 3004 |
| LogUp | `lkErr4 n`, any `n = N + 2M ≤ 2^40` | | 1 |
| IN-C, OUT-C at q = 0 | `jsoEpsIn 0`, `jsoEpsOut 0` (unchanged) | `BndI`, `BndO` | 66561, 61441 |

* **`c100_le_eval`: C ≤ 450,610·2^-120 = 2^-101.218, plus the symbolic rest** (`Σ_k (εSc k + εRel k) + Σ_k εIO k +
  εStg`, the slot sumchecks, define draws, IO, census and stage windows, unchanged by this variant and not
  instantiated at J in Lean). `c100` is `Budget97.jcTot` of the named terms plus `εStg`.
* **`c100_le`: C ≤ 2^-101** when that rest is at most 2^-104 (total ≤ 516,146·2^-120 = 2^-101.02). The cost analysis
  estimates Sc ≈ 2^-112.2 and define draws ≈ 2^-110.8 for the whole run; IO, census and stage are not evaluated
  anywhere yet.
* **`coef100_le`: per-query coefficient ≤ 203,757·2^-120 = 2^-102.36 ≤ 2^-100** when the symbolic caps
  `ε_Sc + ε_IO + nR·ε_Rel` are at most 2^-104 (evaluated part 138,221·2^-120 = 2^-102.92). `coef100` = a block root's
  caps `Σ bkCap` (`WinF.sum_bkCap`) + every tower window's cap + the openings' `(4,259,841 + 3,932,161)/2^126` per
  query. It bounds `RunFS`'s `εmax` for any root holding at most one window of each kind (`WinF.hF_of_kinds`'s
  shape); that shape is assumed, not proved here.
* **`m256_gt`** (failure fixture): at Q_M = 256, `78·maskEps 34 23 > 2^-101`, so the Q_M change is needed.
* Added premises (numeric, no conclusions): `wT, wTJ ≤ 2^59` (bind claim counts), `n ≤ 2^40` (LogUp count; makes the
  analysis's assumed T_d irrelevant), and the 2^-104 bound on the symbolic terms.

### What these theorems do not yet say

The budget evaluates the per-round error EXPRESSIONS. `TowerK4` proves the rung and BASE rounds sound at those
errors with the K4 derivations; the bind at K4, the code-chain sub-protocols (`rungCSub4`, `lbaseCSub4`), the mask
sub-protocol at `nQ = 261`, the LogUp FS twin (three width-2 rounds) and the J composition at K4 are later sessions
(plan §1(d)). Until then the installed Fp2 statements are the only ones about the protocol, and C at J stays ≈ 2^-96.15.

## 2b. Session 2: what is proved

Four more files under `formal/ZK60Formal/Lib/SegmentRun/J100/`, each with `nonVacuitySpec`/`nonVacuity`; no existing
file changed, no root import.

| File | Content |
|---|---|
| `Rest100.lean` | The symbolic rest of session 1 evaluated (below). |
| `CSub4.lean` | `bind_rbrWide_code4` (one K4 challenge per claim, `wT·2` squeezes, error `1/\|F\|·b^(4wT)`), `bindCSub4`, `rungCSub4`, `lbaseCSub4` and their `_rbr` theorems (`rbrWide_toCode`); at K4 `bindCSub4_eps`, `rungCSub4_eps`, `lbaseCSub4_eps`: the errors ARE `Budget100.bindErr4 wT`, `rungErr4 r`, `baseErr4 r`. Fixtures over GF(16): the bind (one claim, `enc = id`, zero coefficients) alive at claim value `0`, doomed at `1`, error `≤ 3/32`; BASE as a chain sub-protocol doomed at target `1` at every header, error `< 1`. |
| `Mask261.lean` | `maskRoundsQ S m2`, `maskCSubQ` (`nQ`, `m2` free, `nQ ≤ 4·m2`) with `maskCSubQ_rbr`; `maskCSubQ_256`: at `(64, 256)` it IS the installed `maskCSub` (`rfl`); `maskCSub261` (`m2 = 66`, `nQ = 261`) with `maskCSub261_rbr`; `maskEpsQ261_le_card`/`_108`: `maskEpsQ 34 23 261 ≤ 3004·2^-120 ≤ 2^-108` at any `\|K\| = p²`; `jMEpsQ` (`jMEps` with `Q·(12 + 2)` Merkle queries) and `jMEpsQ_256` (`rfl`). Fixture: the evaluated error, `m256_gt` (failure at 256), `MaskOpening`'s GF(16) false claim and bound `< 1`. |
| `LkFS4.lean` | `chal4Tr`, `rbrWide_chal4` (escape counts per round give round-by-round soundness on rounds of two squeezes, error `e/\|E\|·b⁴`); `sq4R`, `sq4Sub` (a `SqX` over K4 as a chain sub-protocol), `sq4Sub_rbr`; LogUp: `lkSq4` (three rounds, state `lkSt3`, escape `\|ι\| + 2\|π\| + 2\|κ\|`), `lkSq4_rbr` (`N < p`), `lkSq4Sub_rbr`, `lkSq4Sub_eps` (= `lkErr4`); `cRd_W1_refuses`, `cRd_W2_reads` (the finding below). Fixture: a one-round K4 `SqX` (state "the challenge is `0`"), start doomed, the all-zero squeezes a member, error `< 1`. |

### The rest of the budget at J (`Rest100.lean`)

Each window's verifier charge is at most (its charged steps) × (its sub-protocols' per-step error), every per-step
error a `WinSc.scEps` count `d·fibC/2^256`:

| Window (per block unless stated) | Count at J | Per-step cap | Source | Bound |
|---|---|---|---|---|
| Sc, slot sumchecks | `slotRounds W16R2.shieldSlots = 370` | `scEps 5` | `jPk_slots`; degrees `≤ 5` (`WinCapJ.jPk_dmax`) | with Rel: 673 |
| Rel with the helper layer (option (b)) | `drawTotal = 426` draws | `(4 + 1)·scEps 80` | `InstGeo.jPk_draws`; `WinCapJ.w16r2RelH_dg`, `WinBU.bUPlug_e` | (above) |
| IO | `shieldDraws 21 + 22 = 38` | `scEps 1` | `ioDefSchedJ` | 1 |
| IN-C / OUT-C stage windows (once) | heads `15·2^19 + 2·2^16`; define draws `≤ 4·80·451 + 8·80·451` (`ssh_inc_dg_count`, `ssh_outc_dg_count`); slots `ndS ≤ 2^20` | each sub's own | `WinStS`, `stgLkSqV`, `shdP_eI`, `shdP_eO` | 37,020 |
| census | J's opening = the joint tower | | `RelInst.JStW.census` | in `epsJtw` |

* **`c100J_le`: C ≤ 505,154·2^-120 = 2^-101.053 ≤ 2^-101** with no symbolic term (`450,610` evaluated in session 1
  plus `26·673 + 26·1 + 37,020`). Premises (numeric): `wT, wTJ ≤ 2^59`, `n ≤ 2^40`, the stage logs `≤ 64` (the form of
  the tree's lemmas) and the stage slots' degree-weighted round count `ndS ≤ 2^20` (a property of the statement's stage
  geometry; failure fixture `c100J_gt_big`: at `ndS = 2^30`, C > 2^-101).
* **`coef100J_le`: the per-query coefficient ≤ 2^-100** at `nR = 4 + 1`, `cSc = scEps 5`, `cIO = scEps 1`,
  `cRel = scEps 80`, plus the stage roots' caps `scEps 2^19 + scEps 2^16`; no symbolic premise left.
* The margin is thin (2^-101.053 against 2^-101): the Rel term is bounded at the union cap on every draw
  (`26·426·400` units, about 2^-105.8); the stage IN-C heads (`15·2^19` units, about 2^-105.1) are the largest single
  rest term.

### FINDING (session 2): the chain composition at K4 needs two-wide steps

The code-chain reader `cRdStep` starts a round of width `w` only at a squeeze whose step width `W k` equals `w`. Under
`W1` (every squeeze its own step, the rule `fs_sq_knowledge` and the installed LogUp chain use) a round of two squeezes
never starts (`LkFS4.cRd_W1_refuses`); under a rule with `W k = 2` at those squeezes the round completes
(`cRd_W2_reads`). So every K4 challenge (LogUp's three, the tower's `ε`, fold points, BAT and bind draws) must sit at
a two-wide step of the run's step rule, as `M`'s wide runs do (`JBlockM.JMProf.W = Link.wRuns cM [1, 2S + 2, 64]`). This
is bookkeeping on the Lean side (the rule is a function of the profile's squeeze counters) and needs no extra Rust
operation beyond drawing two consecutive squeezes per K4 challenge; it is recorded for the plan (§4), not built here.
Reading a K4 challenge as two ONE-squeeze rounds is not an option: the first half alone has no useful escape bound.

### What is still not proved

The chain composition (the twin of `fs_sq_knowledge` / `block_logup_fs_knowledgeR` on the two-wide rule), the
extraction bound `jM_bound` at 261 columns (`jMEpsQ`), the `FirstFS`/`LaterRung` error twins on the K4 sub-protocols,
the J composition at K4 and the executable model (§4). Until then the installed Fp2 statements remain the only
statements about the protocol.

## 4. Plan (record only, no code): the J composition at K4, the executable and Fiat–Shamir changes, the Rust list

Nothing in this section is built. It is the work list for a later decision by Victor (Lean first; Rust only after,
by separate decision; nothing to the main line until Victor approves).

### 4.1 Lean: the J composition at K4

1. **The step rule.** A J100 profile twin of `JBlockM.JMProf` whose rule gives two-wide steps at every K4 challenge:
   per block root, LogUp's three challenges become three runs of two squeezes (six squeezes; every later counter on
   the block root moves by `+3`, so `cM` moves by `3`), and `M`'s runs become `[1, 2S + 2, 66]`
   (`Link.wRuns cM [1, 2S + 2, 66]`); on the tower roots, `ε` and each fold point one run of two, BAT `(1 + 2t)·2`,
   the bind `wT·2`, the positions `m2` unchanged. `Link.wRuns` takes one contiguous list of runs from one counter; a
   rule with LogUp's runs before the header's slots and `M`'s after needs a two-segment variant (`wRuns` of a list of
   `(start, runs)` pairs) with its `_pos`, `_le`, `_at` lemmas.
2. **LogUp on the chain**: the twin of `RelW16Chain.fs_sq_knowledge` on that rule (generic `W` and `Steps` through
   `fs_code_chain_sound_sched_log`, the event side as `WinSc.scW_end_J` does for the slots), then the twin of
   `LookupW16FS.block_logup_fs_knowledgeR` with `LkFS4.lkSq4` (`N < p` from the lookup counts), error
   `(q + ℓ + 1)·lkErr4 (N + 2M)` plus the collision terms.
3. **The tower**: `FirstFS`/`LaterRung`/`LaterBase` error twins on `CSub4`'s sub-protocols (`errB = bindErr4`,
   `errR = rungErr4`, `baseErr4`), and `JTowerSound`'s block and joint statements re-instantiated at `K4` with the
   two-wide rule; the RS/MCA facts (`Rung.rs_hyps`, `mca_rsCode`) are generic in the field and need only the domain
   embedding into `K4` (`algebraMap GF K4`).
4. **`M`**: `JBlockM.jM_bound` at `jMEpsQ 34 23 261` (the extraction at `261` columns of depth `12`,
   `261·(12 + 2)` Merkle queries) with `Mask261.maskCSub261_rbr`.
5. **The windows** (`WinF.hF_of_kinds`, `RunFS.run_chain_sound`): the Lk window's cap becomes `lkErr4 (N + 2M)` (the
   `sq4Sub` error), the tower windows' caps `CSub4`'s errors, `M`'s `maskEpsQ 34 23 261`; the others unchanged. Then
   `Rest100.c100J` is the endpoint's constant term once the endpoint's terms are identified with `c100`'s (one
   substitution per term, as `Budget97.jcTot_eq`).
6. **The executable model** (the Lean twins of the Rust changes below): `ExecBlockVerify.blockSlots`'s `β, γ, α`
   (lines 381-383) drawn as K4 values from two squeezes each and LogUp's verifier arithmetic in K4; `B6bTowerExec`'s
   `drawField`, `drawFields`, `advance` (lines 424-446; the fold messages and the target in K4); the bind's draws;
   `ExecOpeningM.mQ = 256` (line 72) and the `64` index squeezes to `261` and `66`; the wire formats
   (`ExecBlockWire`: mask columns `+5` per block at `824` B each; tower fold messages and folded rows in K4, `32` B per
   element instead of `16`); the header squeeze counts (`hdrSq`, `Link.shapeSq`) and item counts (`blockLen`).

### 4.2 Rust (for Victor's later decision; not started)

Paths under `ops/zkp-mvp/gpu-metal/` (read-only survey, 2026-12-05; line numbers at the main line's working tree).

1. **An `Fp4` type** (none exists in `zkp-core` or `hashline`): `Fp4 = Fp2[V]/(V^2 − U)` beside `Fp2`
   (`zkp-core/src/field.rs:136-149`, `U = u`, `u² = 7`), arithmetic, inversion, canonical check, `to_bytes`/`from_bytes`
   (32 bytes, two `Fp2` little-endian; `Fp2` is 16 bytes, `field.rs:198-204`).
2. **The derivation**: `challenge_fp4` in `zkp-core/src/transcript.rs` beside `challenge_fp2` (`:139`) = two
   consecutive `challenge_fp2` squeezes, `(c0 + U c1) + V (c2 + U c3)` (`Chal4.chal4`), with the masker note
   (`masker.note_challenge`) for both halves; `challenge_fp4_vec(n)` = `n` of them in order (`Chal4.chal4Rows`).
3. **Block LogUp in Fp4**: draws `protocol.rs:3976-3978` (prover, `prove_core_after_inner`) and `:4552-4554`
   (verifier, `verify_core_inner`); `Ctx` fields `argument.rs:420-433` become Fp4; every LogUp fraction and table
   value: `protocol.rs` `dd_tuples :545`, `inverses :1144`, `dd_challenge_refusal :1242`, `u8_denominator_inverses
   :1276`, the helper writers `:1071, :1460, :1523, :1980, :3804`, `write_h :1600` (Fp4 helper columns are four base
   words, not two: the H width and every H-column count change), the fills `:2753, :3510, :3615, :3692`,
   `logup_sum_claim :173`; `argument.rs:2970-3039`, `slot_ir.rs:942`, `argument_accuracy.rs` (about 15 readers),
   `range16.rs:51, :234, :246, :306`, `accuracy_act.rs:13`. The slot sumchecks that read these values (the LogUp
   zero-check and sum slots) then run over Fp4 values or must be split by coordinates: **a design decision of its own
   (cost not counted; see the cost analysis §4)**.
4. **The tower in Fp4** (crate `wide/`): the channel `wide/row_fold.rs:187-190` (`Channel::draw -> Fp2`) gains a
   K4 draw; `epsilon` `row_fold.rs:615`, `advance :625-637` (fold message `[Fp2; 2]` → `[Fp4; 2]`, target and point in
   Fp4), `shrink`, the CPU and GPU fold sessions (`row_fold.rs:53-176`, `row_fold/native/source*`, `tower*`), BAT
   `row_fold/native/bat.rs:40-74` (`draw_field`, the scalar and the `a`, `u` draws per position), the bind draws, and
   the published claim values (`Published.value: Fp2`, `:193-195`) → Fp4. The folded rows become Fp4 vectors.
5. **Wire formats**: the tower and joint wires (`astra_column_multiproof::wide` `TowerWire`/`JointWire`, used at
   `hashline/src/private_block/block_compact.rs:196`, `token_io/compact_wire/joint.rs:61, :94`,
   `run_fork_wire.rs:342`), every fold-message and folded-row element 32 bytes instead of 16; `j5_wire_drift.rs:25-26`
   (offsets assume 16-byte words) and its codec copy `wide/row_fold/native/tower/j5_wire_copy.rs`.
6. **The mask**: `hashline/src/zk.rs:692` `MASK_Q = 256 → 261` (the pads follow: `:762-766, :817-821, :851-855`); the
   index draws `:1085, :1183, :1206, :1254` read `MASK_Q`, so the squeezes become `⌈261/4⌉ = 66` with no other change;
   `token_io.rs:227, :296, :1418` (Q check); `MaskOpening::size_bytes`/`write_bytes` (`zk.rs:728-741`). The privacy
   rank checks must be rerun because the pads equal Q_M (cost analysis §3).
7. **Profile and receipts**: a new profile version (the transcript changes for every block and the joint tower);
   the golden receipts, the Lean export tests (`lean_l*_export_tests.rs`, `w16r2_tests.rs:2087` pins
   `challenge_fp2_vec` as `n` independent squeezes) and the J5 fixtures (`j5_block_fixture.rs:92-94`,
   `j5_tower_export.rs:311, :363`) regenerated.

Not counted here (needs a design count before anyone relies on it): the receipt growth of the tower in Fp4 (fold
messages and folded rows double in bytes) and of LogUp in Fp4 (H helper columns double), and the prover and verifier
time. The mask part is +107,120 B a run (+0.34%, cost analysis §4).

## 3. Log

* Session 1. Commits `e5d86b67f` (Fp4 + design note), `1e2181007` (Chal4), `d555b214e` (Budget100), `5e2b1a8d5`
  (TowerK4 + this record). Module builds clean (labels j7x-b2, b4, b6, b8; no J100 warnings). Full gate **j7x-g1
  PASSED** at `5e2b1a8d5`: build 4505 jobs, names OK (44,752 qualified exports, no full collision), non-vacuity OK
  (310 witnesses, the four J100 modules included), axioms OK (1041 modules, 40,546 declarations, only `propext`,
  `Classical.choice`, `Quot.sound`); output SHA-256 `5ae8760f6dcca13318f3c47928931af5f8cc15b64d7763d7835113cbce78c9ee`.
* Next session (as planned then): plan §1(d) items 1-3, the J composition at K4, the symbolic premise.
* Session 2. Commits `94032aceb` (Rest100), `d9565e2b8` (CSub4), `9e0f846e5` (Mask261), `1c6580d7c` (LkFS4). Module
  builds j7x-b10 to b20 (no J100 warnings in the final builds). Full gate **j7x-g2 PASSED** at `9e0f846e5` (4508 jobs,
  names OK, 313 witnesses, axioms OK 1044 modules / 40,619 declarations; SHA-256
  `bc665c6ac9c96cdd276fc4916497df0adb4fc70063f260e5031e2986b0359967`); **j7x-g3 PASSED** at `1c6580d7c` (4509 jobs,
  names OK, 314 witnesses, axioms OK 1045 modules / 40,641 declarations, only `propext`, `Classical.choice`,
  `Quot.sound`; SHA-256 `e94d1842f36ab59686f1f5970455f22dae7f3da82aca6116de830c870a0f1207`).
* Next: §4.1 items 1-2 (the two-wide step rule and the LogUp chain twin), then 3-5; §4.2 waits for Victor.
