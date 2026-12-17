# Zero-knowledge seal lane (route (b1)), record

Branch `claude/seal-zk`, gate prefix `szk`. Target (coordinator correction, session 1): construct
`B1HidJoint.JDeployedB1WitnessSJ` (`JPrivacy/B1HidJoint.lean:734`), conclusion
`B1HidJoint.jDeployedS_zkL_and_sem_d63_b1J` (line 787). Scope: pieces [B] and [D] (piece [C] is the
parallel `Ast*` lane; the seal bridge `FinSl12` -> SJ witness is the parallel Sol lane).

## Session 1

### Merge
- Fast-forward to `agy/b1` @ `9f41dc523`, then merge `claude/seal-red` @ `269bfa627`: merge commit `a7434fb52`
  (root imports: both sides kept, no duplicates).
- Baseline build `szk-b1` (`lake build ZK60Formal`): see the gate log section below.

### Item 2 (dropped by the coordinator)
A draft `ZkSeal12.lean` (`FinSl12.sealSUV12` with `W : JDeployedB1WitnessSJ`, through
`jDeployedS_zkL_and_sem_d63_b1J` and `FinSeal.zkSUV_of_S` / `semSUV_of_S`) was written before the coordinator
dropped the item; it stays untracked in `drafts/ZkSeal12.lean`, unchecked, for the Sol lane's reference only.
Observation for that lane: the SJ witness takes exactly the parameters of the old `W`
(`Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB`), and its conclusion is at `jPublishedLeak R geom`,
`εzkTarget` and `fun q => εzkTarget q 1`, the forms `ProductionReadyL` asks for; the swap needs no new seal premise.

(The rest of this record is filled in below as the session proceeds.)

### Inventory of the privacy lane's piece-[B] drafts (posted 2026-12-16T08:05Z)
19 files, 41,636 lines, copied hash-equal to the manifest into `drafts/neon/`. All: 0 sorry / admit / axiom; no
native_decide, extern, unsafe, opaque, notations, agent names or dates; each in its own namespace, no `_root_`.
One linear import chain: B1SliceCore (on gated B1HidJoint) -> B1TowerOps -> B1TowerSuffix -> B1TowerBlk ->
B1TowerJnt -> B1StageOps -> B1StageProg -> B1StageRunIn -> B1StageRun -> B1RunProg -> B1PackRes ->
{B1StageShape, B1TowerShape} -> B1ShapeIndep -> B1WireDet -> B1TowerDet -> B1StageDet -> B1FSModel -> B1ExpSpec.
All serve FM / hk / hP / expSpec; none serves [C] or [D]. Main results: `B1RunProg.jRunFixedProg_run`,
`B1FSModel.jB1FM` (FSModelD over `JAdmInput R`, admissible inputs only), `B1FSModel.jB1FM_prove` (= S.prove),
`B1ExpSpec.jB1ExpSpec : JB1SpecJ (jB1FM ..) x H` (every admissible x, every H; public premises hdom, hsh, hx0).
Counts: jRunPts = 243,511,759 = tr 107,153 + leaves 121,702,400 + nodes 121,702,206; 118,127 trailing pads;
nS slack 0, nH slack 0 (nL = jZKShape.leaves).
Note: every draft file is over the 800-line guideline (1,007 to 4,322 lines); they are gated as the privacy lane
planned them, not split.

### FINDING b1-inadm and the ruling
The SJ witness needs FM over all inputs; FSModelD.vis is input-independent; on inadmissible x the output is the
constant (none, error ()). With jB1FM's vis, point 0 (token leaf 0, opened on some accepting v) would be constant on
inadmissible x (vis_pts + causality) and could not be exposed. Coordinator ruling (08:05:57Z board): option (a)
accepted with conditions: SJ type, FinSl12's public premises, εzkTarget untouched; k and the nS / nD / nH / pts counts
and caps shown unchanged; indices 0 and 1 never visible at any v; their exposure through an unopened salt for every
admissible v and H, salt chosen causally; any new premise -> STOP, FINDING, option (b) fallback.

### Plan for option (a) (the all-inputs lift; new files, names to be checked case-insensitively)
Indices below are the model's point indices; `K = jZKShape.pts = 243,629,886`.

1. `B1Shift2.lean` (est. 300-450 lines), generic over `PProg` families: the shifted model
   `modelD2 pad0 pad1 prog ...` with `k = K`, points `0 -> padA c`, `1 -> padB c`, `i + 2 -> ptsOf pad (prog x c) H
   (v ∘ (+2), extended by default) i`, `out x c v := outOf (prog x c) (v ∘ (+2))`, `vis v 0 = vis v 1 = False`,
   `vis v (i+2) := vis0 (v ∘ (+2)) i`, `vp` likewise. Lemmas: causal / sep / dep_sep / vis_pts (direct);
   `chainVals` of the shifted points at `i + 2` = `chainVals` of the original at `i` for `i < K - 2` (induction);
   `prove` equality given `outOf` reads only `v j` for `j < jRunPts` (`jRunPts + 2 ≤ K`: slack 118,127).
2. Front pads: `padA c := jPadQ 0 (xor of the 2,048 token-plane leaf salts)`, `padB c := jPadQ 1 (xor of the
   2^14 IN-C A-tree leaf salts)`; causal (no `v`), key `none`, prefixes `le64 0` / `le64 1` distinct from every
   other pad (trailing pads carry `le64 j`, `j ≥ jRunPts`). Exposure: at every `v`, `jOpenedCols_ep_length` gives
   exactly 256 opened indices per endpoint tree (< 2,048 and < 2^14), so an unopened salt exists in each group; the
   lens at `v` sets the least unopened one (a function of `v` only, so `LineInv` holds along `c`-lines). Bytewise
   xor is injective in each argument. `hout` along that lens: `B1ExpSpec.jRunFixedProg_outOf_unopened`.
3. `B1SliceShift.lean` (est. 900-1,200 lines): a twin of `B1SliceCore.jB1SpecJ_of_sliceSpecJ` producing
   `JB1SpecJ (modelD2 ..) x H` from the SAME premises that `B1ExpSpec` already discharges for `jRunFixedProg`
   (so none of the 41k-line chain is reproved). Counts: nS = old nS (two front pads in, two trailing pads out),
   nD unchanged, depF unchanged; nH: the two front pads are hidden on accepting `v`, so the hidden count needs
   `≤ jRunLeafLen - 2`: at least one opened leaf in each of the two endpoint trees at every `v` (from
   `jOpenedCols_ep_length` and `jOpenedCols_lt`), proved from the leaf schedule (`B1StageDet.jRunSchedJ_leaf_at`),
   est. 200 lines. No new premise is expected; if one appears, STOP (ruling item 3).
4. `B1Inadm.lean` (est. 300-450 lines): the inadmissible branch with the SAME vis / vp: points `0, 1` as above
   (c-exposed), `i ≥ 2`: single pads `jPadQ i (v 0)` / pair pads on `(v 0, v 1)` (message lengths differ), split so
   that single ≤ chain + leaves and pair ≤ nodes; `vp` on `out.1 = none` returns the pad formula; `accepts := False`,
   `refDep := {i | i ≥ 2}`, `oR` constant, `pR` = progVis (reads `v` only at indices ≥ 2, since 0 and 1 are never
   visible), `depF = ∅`. Lenses on `v 0` / `(v 0, v 1)` keep refDep fixed.
5. `B1AllIn.lean` (est. 250-400 lines): FM over `shieldS0.Tok → ℕ` by cases on `classifySpecP R x`, `hk`, `hP`
   (admissible: `jB1FM_prove` + item 1; inadmissible: both sides `(none, error ())` with no query),
   `hnone_out`, `expSpec`. Then `pOC` / `hrun` / `hbd` from `B1TopT` / `QLTop` / `QLTopB` (already gated).
Order: items 1, 2, 4 (small, independent), then 3, then 5. Then piece [D].

### Chain checks (szk-c-*, szk-b-*)
All 19 drafts, unchanged bytes (SHA-256 equal to the privacy lane's manifest), checked single-file then built as
modules in chain order: every check exit 0, 0 errors, no sorry, 0 warnings in the file; wall 5-55 s each (B1StageProg
the slowest, 55 s, 10.6 GiB peak). Log: `drafts/chain_check.log`.

Audit of the exported statements: `B1RunProg.jRunFixedProg_run` (premises `hPins`, `hdom`, `hfit`),
`B1FSModel.jB1FM_prove` (same plus `hx0`), `B1ExpSpec.jB1ExpSpec` (`hdom`, `hsh`, `hx0`): public only, all at S's
objects (`jDeployedShieldProtocolS`, `dInstS`, `dSampleS`), every intermediate hypothesis discharged inside the
chain. Satisfiable at the seal's premises: `hPins` is a seal binder; `hfit` from `hp` by `FarDepSJ.hhf_of_pinS`
(2,761 ≤ 2^20 ≤ Lq); `hdom`, `hsh` from `hdom : cfg.domain = jRunDomainBytes` and `hp` with `2^20 ≤ Lq`; `hx0` is
handled by a case split in the all-inputs lift (no admissible input: every input takes the inadmissible branch).

### Option (a), item 1: `ZkSShift2.lean` (named under the lane's `ZkS` prefix, not `B1Shift2`)
Generic over `FSModelD`: `sh2`, `ptsS`, `shift2 M padA padB` (same `k`, `dep`; points 0, 1 = pads; point `i + 2` =
`M`'s point `i` at `sh2 v`), `shift2_vis_zero` / `shift2_vis_one` (never visible, any `v`), `shift2_pts_zero` /
`shift2_pts_one`, `shift2_chain` (shifted honest chain from index 2 = `M`'s on `j + 2 < k`), `OutLow M` and
`shift2_prove` (provers equal when `M`'s output reads only values below `k - 2`). NV: three-point model, agreement
at `r = 0`, failure control at `r = 2` (output reading a dropped value). Checked `szk-sh3` exit 0, no warnings.

Remaining sub-obligations of option (a), in order (see the plan above for the items):
- `OutLow (jB1FM ..)`: `PProg.outOf (jRunFixedProg ..) v` reads only `v j` for `j < jRunPts` (`jRunPts + 2 ≤ K`,
  slack 118,127). Expected from the `PtLen jRunPts` facts in `B1RunProg` (`jRunSliceSpecJ .hptLen`) plus an
  `outOf` congruence on `extend v` below the program length; locate or prove in `ZkSOutLow.lean`.
- Item 2, front pads (`ZkSPads.lean`): bytewise xor on `Dig = List.Vector UInt8 32` (`dxor`, injective in each
  argument via `UInt8` xor associativity / self-inverse), `padA c := jPadQ 0 (xor of jLeafSalt c ⟨.inl .te, p⟩ over
  p : Fin 2^11)`, `padB c := jPadQ 1 (same over .inl .inA, 2^14 leaves)`. The exposing lens at `ω = (c, v)`: set
  the least column `p` NOT in `jOpenedCols (extend v) tid` (exists: `jOpenedCols_ep_length` = 256 < 2^11) to
  `s_p xor xorAll c xor e` (`jCoinsSetLeaf`); it depends on `v` only, so `LineInv` holds; `get_set` / `set_get` /
  `set_set` from xor algebra and `FullSaltedCoinsCountBridge`'s set/get lemmas (private there: reprove locally
  through `jFullSaltedSaltLens`, as `B1SliceCore.jSaltLens` does).
- Item 3 (`ZkSSliceShift*.lean`, split under 800 lines each): twin of `B1SliceCore.jB1SpecJ_of_sliceSpecJ` for
  `shift2 (modelD ..) padA padB`, from the same premises `B1ExpSpec.jB1ExpSpec` passes (its lenses are static:
  salt lenses for leaves, `jJointVCoordLens` at a coordinate below `i`, `jJointVPairLens L R` for nodes, default
  pair lens `(0, 1)` for non-nodes; in the twin they move to `m + 2` / `(L + 2, R + 2)` / `(2, 3)`), plus the
  `nH` tightening (hidden on accept ≤ jRunLeafLen − 2, one opened leaf in each of `.te` and `.inA`).
- Items 4, 5 as planned above.

### Scope update (coordinator, board 08:41Z)
GPT Sol's seal bridge `SolSealB1J.sealSUV12_b1` (sol/seal-zkb, W : JDeployedB1WitnessSJ) is gated and accepted. Sol
takes piece [D] (`SolB1D*`); this lane does NOT build [D]. This lane: option (a) (the FM over all inputs, under the
ruling's conditions), then the final SJ-witness assembly from [B] (here), [C] (Astra) and [D] (Sol), fields not yet
delivered taken as named parameters.
For the assembly: the J10 audit marks `B1TowerDet` and `B1WireDet` non-vacuous only on a toy instance (NV_TOY_ONLY).
Their lemmas are consumed inside `B1ExpSpec.jB1ExpSpec`, whose only premises are the public `hdom`, `hsh`, `hx0`;
the assembly must still show those three at S from the seal's public premises (see the audit note above), which
discharges the two files' premises at S along the way.

### Revised design for the front pads (item 2), session 1 probe
`UInt8` has no `AddCommGroup` instance here (probe `szk-p1`), so drop the xor: let the pad message carry the whole
salt group. `padA c := (none, le64 0 ++ flatten (List.ofFn fun p : Fin 2^11 => (jLeafSalt c ⟨.inl .te, p⟩).toList))`
(8 + 65,536 = 65,544 bytes ≤ 2^20 ≤ Lq), `padB c` likewise over `⟨.inl .inA, p⟩`, `p : Fin 2^14` (8 + 524,288 =
524,296 bytes ≤ 2^20). Key `none` and lengths unlike every `jPadQ` (40 bytes) and every keyed query, so no
collision. Exposure: the lens at `(c, v)` is `B1SliceCore.jJointSaltLens _ ⟨tid, p v⟩` (joint) / `jSaltLens ⟨tid, p v⟩`
(`hsel`), with `p v` the least column not in `jOpenedCols (extend v) tid` (exists: 256 opened < 2^11, 2^14); the
lens reads `v` only, so `LineInv` holds; injectivity along it is the extraction of block `p` (32 bytes at offset
8 + 32 p) from the message (a take/drop lemma on `flatten` of equal-length blocks, about 60 lines); `hout` along it is
`B1ExpSpec.jRunFixedProg_outOf_unopened`. No new premise.

## Session 2

### FINDING b1-inadm-2 (board, 12-16T12:49Z) and the ruling
Option (a) fails on the inadmissible branch, whatever the pads: on an inadmissible input the output is constant
(`hnone_out`), so `vis_pts` makes every visible point coin-free (`vp` reads no coin); a token-plane leaf's visibility is
decided by later opening challenges, so causality makes it coin-free at every prefix; then (i) a hidden-on-accept leaf
cannot be coin-exposed, so every `v` must be refusing for the spec, and (ii) on refusing `v`, `href` forces every
coordinate a visible query reads into `refDep` while `hsel_ref` forces the lens of a point hidden at some refusing `v`
off `refDep`, so `exposes` fails. My session-1 step "pR reads v only at indices >= 2" was wrong (the visible queries
`jPadQ i (v 0)` read `v 0`). Coordinator ruling: (a) WITHDRAWN; (b) ACCEPTED: an additive twin of the FSModelD
framework in `ZkS*` files, preferred form `vis : Out → (Fin k → D) → Fin k → Prop` (reads the output, the same
information `vp` uses); identical final conclusion, constants and caps; show what `vis` reads is available to the
simulator from the published leak; Astra reviews the twin framework before the twin witness is assembled.
Parked (no longer needed): OutLow, front pads, shifted spec twin. `ZkSShift2` (gated, Astra PASS) stays in the tree.

### Static-visibility inadmissible model (`ZkSInadm.lean`, gate szk-g3)
`inadmFM Lq hL20 oI : FSModelD (QB Lq) Dig X (JFullSaltedCoins ..) Out`, `k = jZKShape.pts`, out `oI`, dep `∅`,
vis `1 ≤ i`; point 0 = `jPadQ 0 (salt of te column 0)` (hidden), points `1 .. chain+leaves-1` single pads
`jPadQ i (v (i-1))`, last `nodes` points pair pads `pairQ i (v (i-2)) (v (i-1))`. `inadmSpecJ .. x H : JB1SpecJ`
for every `x`, `H`: accepts `True`, refDep `∅`, nS = chain+leaves, nD = nodes, nH = 1, depF = ∅
(`inadmSpecJ_counts`). Checked szk-in7 exit 0, no warnings.

### Twin inventory (option (b)), est. 1,500-1,700 lines
Only `unprog_count`, `unprog_law_eq`, `hid_cardJ`, `fs_stepJ`, `oneStep_of_fsModelJ`, `zk_within_target_of_shapeJ`,
`B1ExposureSpecJ` (+ `hK` / `hKc` / `hUJ`), `JB1SpecJ` (+ `jB1J_*`), the witness and the ZK theorem mention `vis`
(through `progVis` / `hidEv`). `progEv`, `collEv`, `realEv`, `coll_card`, `real_count_eq`, `apCountD`, `apBad_cardD`,
`b1_mem_card_on`, `jPointCountSpec_*`, `jHidBudgetKUJ` do not: reuse them through a vis-free view of the twin model.
`unprog_law_eq` works verbatim (event is a function of the output). Files (cheapest first):
1. `ZkSOFS` twin structure `FSModelO` (vis reads the output), `progVis`, `progVis_agree`, `hidEv`, `unprog_count`,
   `unprog_law_eq`, `hid_cardJ`, `fs_stepJ` (~400);
2. `ZkSOShape` `oneStep_of_fsModelO`, `zk_within_target_of_shapeO` (~120);
3. `ZkSOSpec` twin `B1ExposureSpecJ` + `hK` / `hKc` / `hUJ` (~300);
4. `ZkSOWit` twin `JB1SpecJ` + budgets, twin witness, ZK theorem with the identical conclusion (~250);
5. `ZkSOLift` FSModelD → FSModelO (vis o := M.vis), spec transfer (~150);
6. `ZkSOAll` combined FM (vis o := if o.1 = none then 1 ≤ i else jVis), hk / hP / hnone_out / expSpec (~300).
Leak availability (ruling condition 3): `vis` reads only the published output `o`, which the simulator holds.
Sol's [D] (`SolB1D*`, 12 files at ac47c3e6e): none mentions `vis` or `FSModelD`. Sol's bridge
`SolSealB1J.sealSUV12_b1` takes `W : JDeployedB1WitnessSJ` and needs a 77-line twin taking the twin witness.

### Option (b) framework twin, gated before the HOLD (now superseded, kept, additive)
`ZkSOFS` (szk-g4, 0fa9343e2 / root 8451c7679): `FSModelO` (vis reads the output), `toD`, `progVis`, `hidEv`,
`unprog_count`, `unprog_law_eq`, `hid_cardJO`, `fs_stepO`. `ZkSOShape` + `ZkSOAtD` (szk-g5, 815e602c3 / 77cc06486):
`oneStep_of_fsModelO` and the zero-knowledge theorem (NOTE: named `ZkSOShape.zk_within_target_of_shapeJ`, an unrenamed
copy; it lives in its own namespace), `fixD`, `atD`, `mkD_congr`, `fixSpec`, `progVis_atD`, `hK_atD` / `hKc_atD` /
`hUJ_atD`. `ZkSOWit` (szk-g6, 43eef9995 / 1ef78d996): `JDeployedB1WitnessSO`, `jDeployedS_zkL_and_sem_d63_b1O`.
Untracked draft, stopped: `drafts/ZkSOAll.lean` (all-input `mixFM`). Coordinator ruling (13:1xZ): GPT Astra's route
REPLACES option (b); no more option-(b) files.

### Astra's route: `oneStepW_ref` analysis
The SJ type cannot consume an admissible-subtype model (its `expSpec` ranges over all inputs, which b1-inadm-2
refutes). `ZKHonestStep.oneStepW_ref`'s remap (requests mapped into the subtype with a fixed fallback, stand-in
likewise via `hstd`, post-adversary replaced by `A₂ a o₀` on inadmissible requests, empty case direct) works over the
unchanged `B1HidJoint.fs_stepJ`. So: a WITNESS-TYPE twin.

### Witness-type twin (gate szk-g7)
`ZkSAWit.lean`: `RemapStepJ` (the remap step as a NAMED HYPOTHESIS, the exact statement Astra's lemma must prove:
`OneStep P W` with `oneStep_of_fsModelJ`'s error, from `o₀`, `hun`, `hstd`, an `FSModelD` over `{x // adm x}`, `hP`,
`hHV` over admissible pairs, `hK` / `hKc` / `hUJ`), `zk_within_target_of_shapeA`, `JDeployedB1WitnessSA` (FM over
`JAdmInput R`; `hP`, `hdecomp_some`, `expSpec` over admissible inputs; no `hnone_out`; every other field the SJ
witness's), `jDeployedS_zkL_and_sem_d63_b1A (hRemap) (geom) (W)` with the conclusion of `..._b1J` word for word
(o₀ = `(none, error ())` from `jDeployedS_inadmissible_refuses`; `hstd` from `standin_classifySpecP_eq`).
`ZkSAInst.lean`: `BPartA` (FM, hk, hP, expSpec), `bPartAdm` (jB1FM / jB1FM_prove / jB1ExpSpec), `bPartEmpty`
(`emptyFM` over the empty input type), `bPartA` (by cases), `bPartA_FM_adm`.

### Remaining plan (next session)
1. Astra's gated `RemapStepJ` proof: check its statement matches `ZkSAWit.RemapStepJ` exactly (or add a 5-line adapter).
2. Batch merge (astra/seal-params, sol/seal-zkb) then check and gate `drafts/ZkSAsm.lean` (`assembleSA`: pOC / hrun /
   hbd from QLTop / QLTopB, [B] from `bPartA`, [C] from AstParams with draw readers `jdOf bdOf hdOf` as the remaining
   interface, [D] `D1 D2 build hdecomp_some` as named parameters typed at the [C] objects).
3. The seal bridge twin of `SolSealB1J.sealSUV12_b1` taking `JDeployedB1WitnessSA` + `RemapStepJ` (Sol's file, 77 lines).
4. Satisfiability at S of every remaining premise of the final statement (hPins, hdom, hfit: see session 1 audit note).

## Session 3

### Merge
- `astra/seal-params` @ `f7705c1eb` (remap lemma `b789504ec` + its root import; [C] `AstParams`): merge commit
  `6c9dfaf06` (root imports: both sides kept, no duplicates).
- `claude/seal-j7b` @ `eda5b1e78` (statement 1, `SBHfB.hF_all`, `SBFin13`): merge commit `f8ea3a7c7`, no conflict.
- `lake build ZK60Formal` (szk-b2): 5,786 jobs, 0 errors.

### Cross-model check of the remap lemma (`AstAdmJoint.oneStep_of_admModelJ` against `ZkSAWit.RemapStepJ`)
Same variable block and instances (`[Inhabited D]` explicit in both), same `o₀`, `hun`, `hstd`, `FM` over
`{x // adm x}`, `hP`; `K` / `Kc` / `KUJ` and `hK` / `hKc` / `hUJ` textually identical to `oneStep_of_fsModelJ`'s, with
`x` ranging over the admissible subtype (the counts mean the same per-input bounds); the error term is
`oneStep_of_fsModelJ`'s character for character. No extra premise. Only difference: `hHV` quantifies over every pair
`x, x'` with `x'.1 = standin ..`; the named hypothesis names `x' = ⟨standin .., (hstd x.1).mpr x.2⟩`; bridged by
`Subtype.ext` (5 lines). The proof: remaps requests into the subtype with a fixed fallback, replaces the
post-adversary by `A₂ a o₀` on refused requests, uses the unchanged `fs_stepJ`; empty subtype handled directly.
Read in full: no gap found.

### Gate szk-g8 (steps 2-4): `ZkSRemap`, `ZkSAsm`, `ZkSSeal14` (+ root import lines)
PASSED: proof `af0929b37`, root `28d7d8665` (`git diff` empty after commit; pre-gate SHA-256 of all four files equal
after the gate). 2,441 source modules, no placeholders; NONVACUITY OK 1,624; AXIOMS OK 2,357 modules / 70,194
declarations, standard three only; J4 / J5 OK; the two archived corpus inputs absent and skipped (as before); gate
output SHA-256 `445fff12..`. J10 (f8ea3a7c7..28d7d8665): PASS_WITH_SPOTLIGHTS, NV_TOY_ONLY on the three modules (their
NV are the lemma fixture, the fit arithmetic and the public-premise sample, as in `SBFin13`). Name scan: no collisions.
Single-file checks szk-c1 (ZkSRemap), szk-c3 (ZkSAsm), szk-c4 (ZkSSeal14): exit 0, no warnings; module builds szk-b3/b4/b5
clean; `#print axioms` (szk-c5): standard three for `remapStepJ_holds`, `assembleS`, `jDeployedSUV_productionReadyL14D`.

- `JPrivacy/ZkSRemap.lean`: `remapStepJ_holds : ZkSAWit.RemapStepJ` (from `AstAdmJoint.oneStep_of_admModelJ`,
  `hHV` adapter by `Subtype.ext`); `jDeployedS_zkL_and_sem_d63_b1Adm (geom) (W : JDeployedB1WitnessSA ..)`: the `_b1J`
  conclusion word for word, NO `hRemap` binder.
- `JPrivacy/ZkSAsm.lean`: `DPartA .. B` (piece [D]: readers `jdOf bdOf hdOf` + `D1 D2 build hdecomp_some` typed at the
  [C] objects `astJointRung (jdOf W v)` etc.); `assembleSA B Dp : JDeployedB1WitnessSA` (pOC/hrun/hbd from QLTop/QLTopB,
  [B] from `B`, [C] from AstParams: `astKs`, `astQs`, `astHostCoeffs`, `astJoint_coins_eq`, `astBlk_coins_eq`);
  `hdomS`, `hfitS` (bPartA's `hdom` / `hfit` from the seal's public `hdom`, `hp`, `hL20`); `bPartS hPins hdom hp`;
  `assembleS hPins hdom hp Dp`.
- `JRunSoundClosure/ZkSSeal14.lean`: `sealSUV14` / `jDeployedSUV_productionReadyL14` (FinSl12.sealSUV12's term with
  `hF := SBHfB.hF_all ..` and ZK / semantic fields from `jDeployedS_zkL_and_sem_d63_b1Adm geom W` via
  `FinSeal.zkSUV_of_S` / `semSUV_of_S`, `W : JDeployedB1WitnessSA`); `sealSUV14D` / `jDeployedSUV_productionReadyL14D`
  (`W := ZkSAsm.assembleS .. hPins hdom hp Dp`).

### Exact binders of `jDeployedSUV_productionReadyL14D` (from `#check`, szk-c5)
Conclusion: `ProductionReadyL (classifyModelP R) (classifyArithP R) (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights
hIn hOut cfg dBase rJ tJ rB tB) (jPublishedLeak R geom) εcTarget εJ_d111 εsTarget εzkTarget`.
Binders: `Lq hL20 R cfg hp`, field `K` with `hL64 h64 U hU hbij hK`, `sJ0 b0 o0 s0 nI hR geom hdom hWeights hIn hOut
dBase rJ tJ rB tB`, `cfg.P₀.statement.inp.Valid`, `inp.V = 131072`, `embeddingFold = embFoldL ..`, `out.Valid`,
`nI ≤ 32`, `o0.1.1 = []`, `32 ≤ ioIn ∧ 32 ≤ ioOut`, `R.Valid`, `hPins`, and `Dp : ZkSAsm.DPartA .. (bPartS .. hPins hdom
hp)`. `jDeployedSUV_productionReadyL14`: the same with `W : JDeployedB1WitnessSA ..` in place of `Dp`. No `hF`, no
`hRemap`, no old-type `W`.

### Remaining premises and their status (step 5)
1. Public premises (all but `Dp`): exactly `SBFin13.sealSUV13`'s; satisfiable together at `Lq = 2^20`, `R = admRunS`,
   `cfg = jDeployedConfigS admRunS` (`FinSl10.pubSatAdm`, gated; audited with statement 1). The extra uses here
   (`hdomS`, `hfitS`) are derived from `hdom`, `hp`, `hL20`, which `pubSatAdm` supplies.
2. `Dp : DPartA ..` (piece [D], lane: GPT Sol, `SolB1D*`). Fields and what each needs:
   - `jdOf bdOf hdOf`: the run's tower / host draws at the answer vector `v` (AstParams leaves them to the consumer:
     "decoupled from the model's answer-vector indices"). Any function types-checks; `hdecomp_some` forces the actual
     readers (Sol's challenge cursors, "independent parameters until the enclosing tagged program supplies them").
   - `D1`: `JNativeL1DataB (AdmissibleFor R verdict) jInstalledEpSpec astKs (astJointRung (jdOf W v)) ..`;
     `hcosJ`/`hhonJ`/`hcosB`/`hhonB` from `astJoint_coset`/`astJoint_honest`/`astBlk_coset`/`astBlk_honest`
     (universal); `cosetHb := 7` (`cosetHb_ne_zero`); the claim identities `hclaimJ`/`hclaimB` and the endpoint data
     are OPEN ([D]; AstParams: "optional tower claim identities are not part of this checkpoint").
   - `D2`, `build`, `hdecomp_some`: OPEN ([D]). `hdecomp_some` reads `(bPartS ..).FM W`, which is `jB1FM ..` when an
     admissible input exists (`ZkSAInst.bPartA_FM_adm`) and `emptyFM` otherwise (then `hdecomp_some` is vacuous;
     `D1`/`D2` are still required at every `verdict`, over an empty `AdmissibleFor R verdict`).
   - Note for the [D] lane: `D1`/`D2`/`build` are required at EVERY `verdict : ℕ` and every `v`, including verdicts
     with no admissible input (data type empty: the `Dt`-indexed fields and the claim identities are vacuous;
     `hcosJ`/`hhonJ`/`hcosB`/`hhonB` come from AstParams for every draw; `cmB := 1` meets `hcmB`; the PCS endpoint
     data `PcsStdData` / `PcsAHData` must still be built at `astKs`).
No finding: no premise carries a conclusion; constants and caps unchanged (`jZKShape`, a=30 b=29 c=28 r=64, εzkTarget).

### Plan for the rest
- Piece [D] (GPT Sol, `SolB1D*` on `sol/seal-zkb`): deliver a term of `ZkSAsm.DPartA .. (ZkSAsm.bPartS .. hPins hdom hp)`
  (or of `DPartA .. B` for the `B` it prefers, then `assembleSA`). Plug-in: `ZkSSeal14.sealSUV14D .. Dp` becomes the seal
  with no non-public binder; nothing else in this lane needs to change.
- The draw readers are the one interface the parameter library left open; whoever proves `hdecomp_some` fixes them.
- Optional: a sample `DPartA` at `admRunS` for an end-to-end non-vacuity of `sealSUV14D` once [D] lands.
