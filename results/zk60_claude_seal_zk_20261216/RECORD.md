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
