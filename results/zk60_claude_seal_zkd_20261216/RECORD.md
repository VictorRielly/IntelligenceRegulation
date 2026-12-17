# ZK-D lane record (piece [D]: D1 tower fields and D2), sessions 1-6

Branch `claude/seal-zkd` (from `claude/seal-zk`, which already contains `astra/seal-params` through `f7705c1eb`).
Gate prefix `szkd`. Owned files: `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/ZkSD*.lean`, this record, untracked
`drafts/` beside it.

Target: `ZkSAWit.JDeployedB1WitnessSA` fields `D1 W v verdict : JNativeL1DataB (AdmissibleFor R verdict)
jInstalledEpSpec ks (rJv W v) (tJv W v) (rBv W v) (tBv W v)` (every field except `endpoints`) and
`D2 W v verdict s : ShdSegL2Data GF shdP_K (AdmissibleFor R verdict) (JNativeL1Coins ..) (JNativeL1View ..)
(D1 W v verdict).view (shdSegKind s) (shdSegHosts (hc W v) s) shdP_U 7 (shdP_L2Spec s) (qs s)`, at EVERY `v`.

## Gated pieces

| gate | file | lines | content |
|---|---|---|---|
| szkd-g1 | `JPrivacy/ZkSDTow.lean` | 376 | `JointCensus`, `BlkCensus`, `TowData` (all D1 fields but `endpoints`), `TowData.withEp` (join with any endpoint part), `withEp_view` (rfl), `TowData.ofAst` (coset shift 7, coset and honesty from the parameter library at any draws), idle censuses, `JointCensus.pick` / `BlkCensus.pick` (actual census on the good set, idle elsewhere), tower laws, non-vacuity with failure control |

| szkd-g2 | `JPrivacy/ZkSDAsm.lean` | 210 | `TowSide Vs Dts` (draw readers `jdOf` / `bdOf` + per-`v`, per-verdict censuses), `TowSide.D1` (exact `DPartA.D1` type), `D1_view`, `D1_cosetHb`, `TowSide.idle`, **`dPartA_of`** (builds `ZkSAsm.DPartA` from a tower side, `hdOf`, endpoints, `D2`, `build`, `hdecomp_some`; checked against `DPartA`), non-vacuity |

Merged `claude/seal-zk` @ `28d7d8665` (assembly with `DPartA`) as `d4b99c652`.

## Interface (gated in szkd-g1)

```
structure ZkSDTow.TowData (Dt) (rJ restJ rB restB)        -- cosetHb .. hclaimB, grouped
def TowData.withEp (T : TowData Dt rJ restJ rB restB) (ep : JEndpointPcsData Dt E ks) :
    JNativeL1DataB Dt E ks rJ restJ rB restB
theorem TowData.withEp_view : (T.withEp ep).view d ω = (ep.view d ω.1, T.view d ω)   -- rfl
def TowData.ofAst (dJ : JointTowerDraws) (dB : Fin blocks → BlkTowerDraws)
    (J : JointCensus Dt (astJointRung dJ) (astJointTail dJ))
    (B : ∀ k, BlkCensus Dt (astBlkRung (dB k)) (astBlkTail (dB k))) :
    TowData Dt (astJointRung dJ) (astJointTail dJ) (astBlkRung ∘ dB) (astBlkTail ∘ dB)
def JointCensus.pick (good : Prop) (act : good → JointCensus Dt rJ restJ) : JointCensus Dt rJ restJ
def BlkCensus.pick  (good : Prop) (act : good → BlkCensus Dt rB restB) : BlkCensus Dt rB restB
```

So `D1 W v verdict := (TowData.ofAst (dJ v) (dB v) (JointCensus.pick (goodJ v) actJ) (fun k => BlkCensus.pick
(goodB v k) (actB k))).withEp (endpoints W v verdict)`, with `rJv W v := astJointRung (dJ v)` etc.

Refusal: the tower part exists at every `v`. Outside the named challenge condition `good` the census is the idle one
(zero weights, zero source). That is sound for `hdecomp_some` only if every `v` outside `good` is refused (output
constant in `x` and coins): a named obligation on the refusal split. `good` will consist ONLY of conditions the deployed
code checks (no challenge equal to `0` or `1` at a selected terminal, `takePreparedTerminal`; nonzero mask coefficient,
implied by the former).

## Plan for the rest (in order)

1. Draws from `v` (`TowSide.jdOf` / `bdOf`, and `hdOf` for D2): read off the fixed-schedule tower programs
   (`B1TowerJnt.jointTowerFixedProgGen`: bind, prep, fold W2, index draws; block twin in `B1TowerBlk`). The `w` field
   is NOT a draw: it is `initialWeights` of the batched claim terms (`jntPrepTuple`: `claimBatch` then
   `initialWeights`), lifted to `shdP_K`; it must be shown to depend on the claims' terms only (coefficients,
   points), not on their values, so that it is a function of `v` alone. `claimBatch` / `initialWeights` can fail
   (`getD`): that is a refusal and belongs in `good`.
2. Joint census `actJ` (54 sites): `tsJ d i` the selected terminal of site `i` (challenges from `v`, evaluation the
   plane evaluation of input `d`), `buildJ d m fJ` the 27 planes and the filled mask row, `batWJ` from `v`,
   `hclaimJ` from `JointRecTrueJ.rec_true` per site plus linearity of `rowClaim` in the weight table.
3. Block census `actB k` (155 sites each): `cdB`/`cmB` from the terminal challenges, `evalB` the A / H claim
   evaluations, `buildB` the packed A / H source with pairs and fills, `hclaimB` from `BlkTowerTrueJ.sites_true` /
   `blk_hTrue_J` (the LogUp balance adds `0`) and the claim-weight tables.
4. D2 (28 segments): the J analogue of the W16R2 construction (`HonestShieldU1ZKProgView.shdU1_D2_*_raw`), with `T`
   read from the joint and block terminals in the tower view and the endpoint openings in the endpoint view.

## Open points and obligations on other lanes

* Refusal split (endpoint lane): for `dPartA_of`'s `hdecomp_some` at every `v` outside the tower side's `good`
  predicate, the output must be constant in `x` and coins (so `build` may ignore the idle tower view there).
* `ClaimHC.towerC_terms_J` is stated at `jPk` (v1); the block census at S needs the `jPkR lrV2` form or a one-sided
  normal-form bridge (no v1 / rule-lr defeq).
* D2 has no J v2 analogue of `FullRunTraceU1`; the slot facts must come from the B1 stage twins.
* Empty verdicts: nothing in the tower side or the idle censuses needs an input; no finding.


## Session 2

| gate | file | lines | content |
|---|---|---|---|
| szkd-g3 | `JPrivacy/ZkSDRead.lean` | 347 | position readers `chAt` / `idxAt` / `idxFin`; `rungAt`, `laterAt`, `baseLam`, `baseIdx`, suffix offsets; first-rung positions of the joint (`jointBatPos` .. `jointSuffixPos`) and block (`blkBatPos` .. `blkSuffixPos`) towers, tied to the programs' offsets (`jointIdxPos_eq`, `jointSuffixPos_eq`, `blkIdxPos_eq`, `blkSuffixPos_eq`); **`claimBatch_snd`** (on success the batch terms are `batchTerms` of the claims' terms and draws), **`batchW_values`** (the weight list does not depend on the claim values); **`jointDrawsAt u b terms`**, **`blkDrawsAt k u b tA tH`** (the library's draw records), `jointBase = jOutOpenBase + 389`, `blkBase k = jBlkBodyBase k + 1373`; `gJ_fits` .. `blkLater_fits` (deployed shapes = the library's rungs, by `decide`) |
| szkd-g3 | `JPrivacy/ZkSDSched.lean` | 245 | every reader position is a SQUEEZE of the right transcript in the programs' own schedules: `later_eps/rho/idx/draws`, `base_lam/idx`, `suffix_w2/w3/base`, `joint_bat` (`.stage`), `joint_eps/rho/idx/draws` (`.jointOpen`), `joint_suffix`, `blk_*` (`.stage` / `.blkOpen`), `blk_suffix`; failure control: the position before `eps` is an absorb |
| szkd-g4 | `JPrivacy/ZkSDTerm.lean` | 131 | `evalPlaneTable_isSome`, `terminalFor_isSome_eq` / **`terminalFor_isSome`** (equal plane lengths: both or neither), **`terminalFor_public`** (equal slices, log, point, before/own/after: the census's `hpubJ`), `sourcePlane_length` (`width`), `terminalFor_sourcePlane`; NO FINDING (failure is data-independent) |
| szkd-g4 | `JPrivacy/ZkSDPlace.lean` | 82 | **`run_joint`**: `jRunSchedJ p = jointTowerSchedJ jointBase (jointBase - 1) p` on the joint tower's range; `run_joint_eps`, `run_joint_bat` (whole-run squeezes); failure control |

Conventions fixed by the readers: fold point `rho j` = round `j`'s squeeze (round order; `eqW` and `rowEqWeight` both
weigh entry `0` to the top row bit); `s` = `decodeChIdx` of the `(checks + 3) / 4` index squeezes; `sig`, `al t`, `be t`
= the `draws` block's scalar and `(a, u)` pairs. The block record's `batW` (155 entries) takes the first 155 of the 156
claim draws and is not read by `astBlkRung` / `astBlkTail` (the census's `batW` is the load-bearing table).

### Refusal split, checked against GPT Sol's `SolB1DRefusal.model_refused_at`

Sol refuses on `¬ jAccepts .. v`. The tower side will take `good v := jAccepts .. v` EXACTLY (not a separate list of
challenge conditions), so every `v` outside `good` is refused by `model_refused_at` with no gap. The census on `good`
then needs, from acceptance, `ChallengesOk` of every selected terminal (no challenge `0`/`1`: the code's
`takePreparedTerminal` check) and the `claimBatch` / `initialWeights` success: an acceptance-transfer lemma
(`jAccepts v -> code checks passed`), which is the same transfer Sol lists as priority (2).

### `terminalFor` failure is data-independent (gated szkd-g4, `ZkSDTerm`)

`OwnedSlot.terminalFor plane p rho es` refuses only on `es[p.extRound]?` and `evalPlaneTable`'s guards, which read
the point's length and the plane's LENGTH; every joint plane has `width` words (`PreparedPairSource.messageLength`).
So the refusal is a function of the challenges and the public table: NO FINDING. The draft proves `terminalFor_isSome`,
`terminalFor_public` (equal slices, log, point, before/own/after: this is `hpubJ`) and `sourcePlane_length`.

## Plan for the rest (in order; updated session 2)

1. (done in szkd-g4: `ZkSDTerm`, `ZkSDPlace`.)
2. Claim-terms readers (for `w`): `termsRef v` = the projected census terms (`WideExec.projectSite`) of the run at the
   reference input `Classical.choice hx0` (as `jAccepts` is defined), read from the OUT-C slot cursor via the stage
   results (`B1ShapeIndep.jOutcFixedProgGen_res_eq` / `jOutcOpenEndProg_res_eq` split points: the cursor is
   `rSl.2.2.1` of `(jOutcSlotsProg .. before ..).res H v (base + jOutcHeadLen ..)`, `before` from the block chain's
   result; both lemmas are `private`, so restate them through `open private` or re-prove the split); at any admissible input
   the terms agree by the chain's `CensusShapeEq` (`B1StageShape`, `B1ShapeIndep.finishCensusProjection_shapeEq`), and
   `batchW_values` then gives the same `w`. Block A/H claim terms likewise from the block body results.
3. Whole-run placement: joint DONE (`ZkSDPlace.run_joint`); blocks through `jBlkChainSchedJ` (recursive; one lemma per block index).
4. Joint census `actJ v (h : jAccepts v)`: `tsJ d i` from `terminalFor (sourcePlane (prep d) i) p rho es` (exists by
   `terminalFor_isSome` from the reference input's success), `hpubJ` from `terminalFor_public`, `hokJ` from the
   acceptance transfer, `buildJ` the 27 planes + filled mask row, `hclaimJ` from `JointRecTrueJ.rec_true` and
   linearity of `rowClaim` in `w` (now `tableOf (termsWList ..)`).
5. Block census as before (`ClaimHC` at `jPkR lrV2` or a one-sided bridge; never a v1 / rule-lr defeq).
6. D2 is left to the D2 lane.

## Next session (session 1 note, superseded by the plan above)

Start at plan item 1 (draw readers), then item 2 (joint census), then item 3, then D2. Each piece in its own
`ZkSD*.lean` file, about 400 lines, gated as `szkd-g3`, `szkd-g4`, ...

Joint census basis (for item 2): `tsJ d i` is the `T` of `OwnedSlot.terminalFor (OwnedSlot.sourcePlane prep i) p rho es
= some T`, and `JointRecTrueJ.rec_true` gives the per-site claim on the filled source. `terminalFor` is an `Option`:
its failure must be shown to depend on `v` only (`es[p.extRound]?` and the guards of `evalPlaneTable`, which read the
plane's length and the point's length, not the words); check this first, since a data-dependent failure would be a
FINDING.


## Session 3

| gate | file | lines | content |
|---|---|---|---|
| szkd-g5 | `JPrivacy/ZkSDJCen.lean` | ~470 | **the actual joint census** from per-site selections: `SiteSel` (selected table `p`, slot point `rho`, slot round challenges `es`), `selTerm s plane` (every field but `eval` from `s`; `hpubJ` holds by construction), `SelOk s` (value-free code checks), `terminalFor_sel` (under `SelOk`, on a `width`-word plane, `terminalFor` IS `selTerm`), `selRec` / `selTerms` / `jTerms` (the census records' projected terms, value-free), `prepOf` / `buildOf` (prepared and filled source at an input message, mask pairs, filler), `filled_maskPair`, **`joint_claim`** (the joint tower's claim on `buildOf msg m fJ` = `Σ_i chAt u (jointBatPos b i) · execTerminals (selTerm ..) m i` at EVERY message, mask-pair vector and filler), **`jointCensusOf u b Sel hsel msg hmsg : JointCensus Dt (astJointRung (jointDrawsAt u b (jTerms Sel))) (astJointTail ..)`**; NV: one-word selection passes, challenge `1` fails |
| szkd-g5 | `JPrivacy/ZkSDSide.lean` | ~135 | `JointReaders Vs Dts` (`good`, `u`, `Sel`, `hsel : good -> SelOk`, `msg`, `hmsg`), **`TowSide.ofReaders R bdOf Bk : ZkSDAsm.TowSide Vs Dts`** (`jdOf := jointDrawsAt (u W v) jointBase (jTerms (Sel W v))`, `J := JointCensus.pick (good W v) (jointCensusOf ..)`), `ofReaders_J_pos/_neg/_tsJ/_jdOf`; NV: good / idle branches differ |

### Plan change (item 1), with the reason

The joint census's `tsJ d i` (a `SelectedTerminal`) needs the slot's table `p`, point `rho` and round challenges `es`,
not only the census record's terms (`TermClaim` keeps `coef = κ·cd` and `mask = cm`, not `es`). So the reader is not
"terms from the OUT-C cursor" but **the site selections `Sel v i = (p_i, rec_i.rho, rec_i.es)`**: `p_i` the selected
private table of site `i`'s owned slot (`selectedPrivate lane 0 df.tabs`, public), `rec_i` that slot's `SlotRec`
(main and extension challenges, squeezes at fixed answer positions; the D2 lane reads the same slot rounds). The
weight table `w` then follows (`jTerms Sel`), with no reference input needed for the joint tower.

### Named obligations (posted)

* **hSelAcc** (acceptance transfer, joint sites): `∀ v, jAccepts .. v → ∀ i : Fin sites, ZkSDJCen.SelOk (SelOf v i)`.
  Expected discharge: at the reference input, each owned slot's `ownedSlotPost` success (`B1StageOps`): `checkSelected
  = .ok` gives `terminalFor = some` (owned round present, `evalPlaneTable` guards: point length, span fit) and `recordOf
  = some` (one slice, log `< 2^32`); `pushAll` success gives the census push checks (canonical point). The challenge
  clause (`es` canonical, none `0` / `1`) is the slot prover's own refusal (`slotProve` errors when `es.any (isZero ||
  = 1)`; precedent `HonestShieldSegRefusal.slotProve_ok_struct`: every accepted slot has `e.Canon ∧ e ≠ 0 ∧ e ≠ 1` for
  every `e ∈ r.es`); the J v2 fixed-program twin `HonestShieldZKFixedOps.slotProveFixedProg` carries the same guard (`if es.any (fun x =>
  x.isZero || decide (x = Fp2.one)) then (none, [])`): CONFIRMED, no finding.
* **msg reader**: `msgOf x` = the joint source message (27 planes, `planes * width` words) of input `x`, as the run's
  prepared source holds it.
* **SelOf reader**: positions of each site's owned slot in the whole run (IN-C, the 26 blocks, OUT-C).

## Plan for the rest (session 3 update, in order)

1. The `SelOf` / `msgOf` readers. Concrete route for `SelOf`: the stage slot loop's cursor keeps every slot's
   `SlotRec` (`OwnedSchedule.SlotCursor.recs`: `draws`, `rho`, `es`). Site `i`'s owner is fixed by `Stage.site`
   (IN-C output = site 0; block `k` input `2k + 1`, output `2(k + 1)`; OUT-C input = site 53). So `SelOf v i :=
   (selectedPrivate lane 0 (P.define s (histOf β γ α recs<s) rec.draws).tabs, rec.rho, rec.es)` with `rec` the owned
   slot's record in the stage's final cursor at the reference input (`Classical.choice hx0`, as `jAccepts`), and the
   shape-independence of the stage results (`B1ShapeIndep`) carries it to every admissible input. `p` reads `define`'s
   draws, so it is a function of `v` too. Gate result szkd-g5: 2449 sources, AXIOMS OK 2365 modules / 70488 decls
   standard 3, NONVACUITY OK 1632, names OK, J4/J5 OK; proof `e65866e9e`, root `25ef4816c`. Then the `hSelAcc`
   statement at S and the `hSelAcc` statement at S.
2. Block whole-run placement through `jBlkChainSchedJ`.
3. Block census at `blkDrawsAt`: the twin of `ZkSDJCen` with compact terminals (`cd`, `cm` from the slot challenges,
   `eval` the A / H claim evaluations, the balance claim adding `0` on every input: needs the LogUp balance identity
   under the code-checked alpha guard), one-sided bridges only (no v1 / rule-lr defeq).
4. `TowSide` at S: `TowSide.ofReaders` with `good W v := jAccepts .. v` (through `hk`), the readers, block side.

### Session 3, second piece: `hSelAcc` at one owned slot (gate szkd-g6)

| gate | file | lines | content |
|---|---|---|---|
| szkd-g6 | `JPrivacy/ZkSDSelAcc.lean` | 252 | `selOk_of_check` (challenge check + `terminalFor` + `recordOf` + canonical record point -> `SelOk`), `jStTail_rec`, `pushAll_one`, **`post_selOk`** (accepted `ownedSlotPost` at `sel = some lane` -> `SelOk` of the checked table with the slot record's `rho` / `es`), `selRhoFullAt` / `selRhoAt` / `selEsAt` (the slot's sumcheck challenges at `b + draws + 3 + 2r + 1`, the same positions as the D2 lane's `slotRPos`), **`step_selOk`** (accepted `ownedSlotStepProg` step at a selected slot -> `∃ pT, SelOk (pT, selRhoAt .., selEsAt ..)`) |

Coordinator's direction (after szkd-g5): discharge `hSelAcc` from the D2 lane's acceptance lemmas. Done at the slot
level with NO premise beyond the accepted step: every `SelOk` clause is covered (challenge canonicity from
`challengeFp2Of`, no `0` / `1` from `slotProveFixedProg`'s guard via `slotProveFixedProg_res_some`, owned round /
point length / span fit from `terminalFor`, one slice / log bound from `recordOf`, canonical point from `censusPush`'s
`SiteClaimOk`). The D2 branch was not merged (not needed: the same code facts are read directly).

What is left for `hSelAcc` at S (posted): (a) the site-to-slot map: for each site `i`, the stage, the slot index and
the step base `b_i` in the whole run (IN-C output slot = site 0, block `k` input / output slots = sites `2k + 1` /
`2(k + 1)`, OUT-C input slot = site 53), with `jAccepts v` -> that step's result is `some` (the D2 lane's
`ZkSD2Run.jAccepts_checks` / `chain_some` / `tail_some` give the accepted stages and loops; `ownedSlots_some`'s
per-slot decomposition gives the step); (b) the table reader `pT_i v` (the existential `pT` of `step_selOk` made a
function: `selectedPrivate lane 0` of the slot's definition at its draws and history), so `SelOf v i := (pT_i v,
selRhoAt .. (b_i) s_i, selEsAt .. (b_i) s_i)`.


## Session 4

Merged `claude/seal-zkd2` @ `d3d068432` (`9724bcc13`) and `sol/seal-zkb` @ `dc13c6b25` (`19d49e2e7`; root-import
conflict: kept both).

| gate | file | lines | content |
|---|---|---|---|
| szkd-g7 | `JPrivacy/ZkSDSelMap.lean` | ~500 | **`hSelAcc` at S, no premise beyond `jAccepts`**: `tabOf lane df` (the lane's `selectedPrivate` table), `step_rec`, **`step_sel`** (accepted selected step: `define` succeeds on the cursor's history and the step's draws `ZkSD2Def.slotDr`, and `SelOk (tabOf lane df, selRhoAt .., selEsAt ..)`; the table is the one `checkSelected` checked, via `SolB1DSelected.owned_step_selected`), `loopSel` / **`loop_selOk`** (every selected slot of an accepted loop), stage twins `jIncSlotsProg_sel` / `jIncGen_sel` / `jBlkGen_sel` / `jOutcSlotsProg_sel` / `jOutcGen_sel`, the site map `inSel` / `blkSel` / `outSel` / **`siteSel C u i`** (site 0 = IN-C slot 1 output; `2k+1` / `2(k+1)` = block `k` slot 21 input / 22 output; 53 = OUT-C slot 0 input), **`jAccepts_sel`** (at every `x`, `cs`, at `C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))`), **`selOf cfg hx0 v`** (the `Sel` reader, at the reference input `Classical.choice hx0`) and **`selOf_ok`** |
| szkd-g8 | `JPrivacy/ZkSDMsg.lean` | ~100 | **`jointMsgOf R hR hWeights hIn verdict d`** (the 27 planes of `d`'s trajectory, `ShieldSample.prepare`'s message), `jointMsgOf_length`, `blkState_congr`, **`sample_message`** (the deployed sample `dSampleStatic .. x cs` holds exactly `jointMsgOf .. verdict ⟨x.1, hx⟩`, every coin tuple) |
| szkd-g8 | `JPrivacy/ZkSDBPlace.lean` | ~160 | `blkOff`, `blkLen_k`, `blkBase_eq`, `blk_tower`, `chain_at` (chain schedule on block `k`'s range), `run_chain`, **`run_blk`** (`jRunSchedJ p = blockTowerSchedJ k (blkBase k) (blkBase k - 1) p` on the tower range), `run_blk_eps`, `run_blk_bat`, failure control `run_blk_before_eps` |

So the joint readers for `ZkSDSide.JointReaders` at S are: `good W v := jAccepts .. (v' W v)`, `u := extend (v' W v)`,
`Sel := selOf cfg hx0 (v' W v)`, `hsel := selOf_ok ..`, `msg := jointMsgOf R hR hWeights hIn`, `hmsg :=
jointMsgOf_length ..`, where `v' W v := fun i => v (Fin.cast (B.hk W).symm i)` (`BPartA.hk : (FM W).k = jZKShape.pts`).

## Plan for the rest (session 4 update, in order)

1. **Per-input agreement of the selections** (needed by `hdecomp_some`, not by `hSelAcc`): `siteSel (C x) u =
   siteSel (C x0) u` for admissible `x`, `x0`. IN-C and blocks: `(shieldConfigR lrV2 P).input` / `.middle` are equal
   across verdicts (`B1ShapeIndep.shieldConfigR_verdict_eq`, private: `open private`); OUT-C: `outcBp_verdict_shapeEq`
   (`BlockParamsShapeEq` + `SlotDefShapeEq` on every `define`: private tables equal, so `selectedPrivate` equal) plus
   the shape fields `draws` / `slotShape` / `slotN` / `endpointLogN` for `selRhoAt` / `selEsAt`. Also the run's plane
   index: the selected step reads `sourcePlane prepared cur.pairs.next`; show `cur.pairs.next` = the site index at
   each selected step (pairs cursor of the stage chain), so the run's terminal is `selTerm (selOf ..) (planeOf
   (jointMsgOf ..) i)`.
2. **Block term readers** `tA_k v`, `tH_k v` for `bdOf W v k := blkDrawsAt k (extend v) (blkBase k) tA tH`: the
   value-free terms of the block's A / H claims (`cur1.acc.claims.a` / `.h` after the 23-slot loop) as functions of
   `v` (the `AccShapeEq` of `ownedSlotsFixedProg_res_shape` keeps terms; read at the reference input as `selOf`).
3. **Block census** `actB k` at `blkDrawsAt` (new `ZkSDBCen*.lean`, the compact-terminal twin of `ZkSDJCen`):
   `cd` / `cm` from the slot challenges (`hcm : cm ≠ 0`: `maskCoef es r = es[r] · ∏_{j>r} (1 - e_j)`, nonzero by the code's no-`0`/no-`1` check on `es` (`SlotChecks.e_ok`) once the canonical-word product has no zero divisors (to prove; post a FINDING if not)); `eval d`
   the A / H claim values of input `d`; `build` the packed A / H source (`blockSourceAR` / `blockSourceHR`) with mask
   pairs and fill; `hclaim` from `ClaimsRJ.blk_hTrue_JR` (rule-lr form, `cfgAlgsR lrV2`) with `hBal` transferred from
   `BlkBalTrueJ.hBal_fromAdmissible` by ONE-SIDED bridges: prove `((cfgAlgsR lrV2 P).middle k).P.logupSumClaim =
   logupSumW16 c0` and the v1 side equal to the same normal form separately (hazard: never a v1 / rule-lr `rfl`;
   precedent `SBFr.lean:213`). The balance claim (claim 156) adds `0`; the census's `batW` has the first 155.
4. **`TowSide` at S**: `TowSide.ofReaders R bdOf Bk` with the joint readers above and `Bk := BlkCensus.pick (good) actB`;
   type `ZkSDAsm.TowSide (fun W => Fin (B.FM W).k → Dig) (AdmissibleFor R)` exactly.
5. D2 stays with the D2 lane.


## Session 5

| gate | file | lines | content |
|---|---|---|---|
| szkd-g9 | `JPrivacy/ZkSDSelAt.lean` | 307 | **plan item 1**: `selectedPrivate_shapeEq`, `tabOf_shapeEq` (shape-equal tables select the same private table), `selRhoAt_congr` / `selEsAt_congr` / `slotDr_congr` (shape fields only), `inSel_congr`, `blkSel_congr`, `outDf_congr`, `outSel_eq` (normal form), **`outSel_congr`** (from `B1ShapeIndep.OutcBpShapeEq`), **`siteSel_congr`**, **`selOf_verdict`** (at EVERY verdict the deployed configuration's site map is `selOf`: `shieldConfigR_verdict_eq` via `open private`, `outcBp_verdict_shapeEq`), **`selOf_at`** (every admissible input); `take_site`, **`step_site`** (an accepted selected step is at its site index: `Stage.site stage lane = some cur.pairs.next`; it checked `tabOf lane df` on `sourcePlane prepared cur.pairs.next` with `selRhoAt` / `selEsAt`) |
| szkd-g9 | `JPrivacy/ZkSDBSite.lean` | 305 | block census, site part: `dataParts`, `reCoef`, `dataSum`; `partVal_data`, `sum_partVal_data`, `balSum_data` (data parts read only data words); **`oneSite_reCoef`** (an accepted site claim's mask coefficient is canonical and NOT zero: the code's `oneSite` guard `re.coef ≠ 0`); **`site_compact`** (an accepted site claim's terms read `dataSum + cm · fp2 U mm` on a packed source whose pair at the claim's ordinal is `mm`); `dataC`, `pairsOf` / `pairsOf_at` (pair at ordinal `os[i]` is site `i`'s), **`packSource_some`**; `mapM_getElem`, `ordOf`, `ords`, **`siteClaims_at`** |
| szkd-g9 | `JPrivacy/ZkSDBCen.lean` | 583 | **the block census** from a block selection `BlkSel` (`ac`, `hc`, `bal`: the arguments of `mapShieldClaims`): `srcOf`, **`tA S` / `tH S`** (the term readers for `blkDrawsAt`, as functions of the selection), `BlkSelOk` (the deployed `srcOk`), `site_ok`, **`cmOf_ne`** (`hcm`, no premise beyond `BlkSelOk`), `wordsA` / `wordsH` / `buildU` (packed A / H words of any input data, the 155 pairs at their ordinals, the filler), `batch_fit`, `site_val`, `bal_val`, **`blk_claim`** (the block tower claim at `blkDrawsAt k u b (tA S) (tH S)` is `Σ_i batW_i · compactTerminal U 1 (cm i) (eval d i) (m i)` for EVERY data, pair vector and fill, given `hBal`), **`blkCensusOf k u b S hS dA dH hBal : BlkCensus Dt (astBlkRung (blkDrawsAt k u b (tA S) (tH S))) (astBlkTail ..)`** |

### Findings and audit notes (session 5)

* `hcm` follows from a code check with no premise: the deployed block source map (`BlockSources.oneSite`, inside
  `mapShieldClaims`, which the deployed block refuses on: `jBlkAssemble`'s `srcOk`) guards `re.coef ≠ 0` with
  `re.coef` canonical; the census's `cm i` IS that coefficient, so `cm i ≠ 0` in `shdP_K`. NO FINDING. (The slot's
  `maskCoef` route is not needed.)
* `cd := 1`: the census carries the data reading `eval d i` with the slot's `cd` folded in (the claim's data parts
  already carry the coefficient `κ·cd`); the hiding lemma needs only `cm ≠ 0`, and the view's compact terminal is the
  same number (`cd·b + cm·pair`).
* Consume-once is a code check: `siteClaims` refuses unless the ordinals are duplicate-free and one per layout site,
  so `pairsOf` places each census pair at exactly one ordinal.
* `hBal` is the ONLY input-dependent premise of the block census: the balance's point-free reading on the input's H
  data is `0`. At S it comes from `BlkBalTrueJ.hBal_fromAdmissible` (any `(β, γ, α)`) at `P := dInstStatic cfg
  (verdictOf x)` (`dSampleStatic` IS `ShieldSample.fromAdmissible` at that `P`), with the one-sided bridges
  `((cfgAlgs P).middle k).P.logupSumClaim = logupSumW16 c0` and `ClaimsRJ.jPkR_logupJ` (rule-lr side), never a v1 /
  rule-lr defeq; `balSum` on `dataC` words equals `balSum` on the sample's words through `toGF` (pointwise, any
  data length).
* Kernel hazards met (both avoided): a defeq check between two OUT-C configurations' `bp` (`rfl` for `loopHist V₂.bp
  .. = loopHist V₁.bp ..`) hit kernel deep recursion; go through generic normal forms (`∀ P, loopHist P .. = ⟨..⟩`).
  Unifying a structure field with `dataC ..` (a `List.ofFn` over 37M words) hit maximum recursion; `rw` to the
  structure literal, `refine` with `?_` holes, `dsimp only`, then `exact`.

Gate szkd-g9: zk lean PASSED (names OK, NONVACUITY OK, AXIOMS OK, J4 / J5 OK); proof `5c8936d13`, root `c08cc6fb5`.

## Plan for the rest (session 5 update, in order)

1. **Block selection reader at S** `blkSelOf cfg hx0 v k : ZkSDBCen.BlkSel`, from the answers (as `selOf`): fold the
   23 slots of block `k` with `slotClaims (atLog P e) (selRhoAt ..) (selEsAt ..) 0 (loopDf ..).tabs` (zero values),
   `bal := ((shieldConfigR lrV2 P).middle k).logupSumClaim`. Then (a) the run's `cur'.acc.claims` agree with it up to
   values (parts equal, values canonical) at every admissible input: per step `acc' = slotAcc ..`
   (`B1WireDet.slotProveFixedProg_res_some_det` / `HonestShieldZKTraceExtract.slotProveFixedProg_res_some`); (b)
   `oneSite` / `siteClaims` / `mapShieldClaims` read only parts and value canonicity, so `BlkSelOk (blkSelOf ..)`
   follows from the accepted run's `srcOk` (`jBlkAssemble`), from `jAccepts` through the block decomposition of
   `ZkSDSelMap.jBlkGen_sel`.
2. **Data readers and `hBal` at S**: `dA d := ((dSampleStatic .. ⟨d⟩ cs₀).middle k).a.data`, `dH d := (( .. ).middle
   k).h (blkBga ..).data`; `hBal` as in the audit note above.
3. **`TowSide` at S**: `TowSide.ofReaders R bdOf Bk` with the joint readers (session-4 note), `bdOf W v k :=
   blkDrawsAt k (extend v') (blkBase k) (tA S) (tH S)` at `S := blkSelOf .. v' k`, `Bk := BlkCensus.pick (jAccepts ..
   v') (fun h => blkCensusOf k (extend v') (blkBase k) S (hOk h) dA dH hBal)`, `good := jAccepts` through the
   `BPartA.hk` cast; check against `ZkSDAsm.TowSide (fun W => Fin (B.FM W).k → Dig) (AdmissibleFor R)`; post TOWER
   SIDE READY.
4. For `hdecomp_some` (not this lane's TowSide, recorded for the assembler): `selOf_at` and `step_site` give the run's
   joint terminal at site `i` as `selTerm (selOf ..) (planeOf (jointMsgOf ..) i)`; the block terminals need the run's
   claims = `blkSelOf`'s up to values (item 1a) and `site_compact` at the run's actual pairs.


## Session 6

Merged nothing new (main line already an ancestor; `claude/seal-zkd2` not needed).

Gate szkd-g10: zk lean PASSED (names OK, NONVACUITY OK, AXIOMS OK, J4 / J5 OK); proof `b4cfcdbb1`, root `4cabfa199`.

| gate | file | lines | content |
|---|---|---|---|
| szkd-g10 | `JPrivacy/ZkSDBSel.lean` | 540 | **plan item 1, the block selection reader**: `PartsZ` / `ClRel` (equal parts claim by claim, reader values `0`), **`jSlotClaims_rel`** (the code's slot claims loop with the prover's terms and with none: success transfers, `ClRel`), `post_claims`, **`step_claims`**, `stepCl` / **`loopCl`** (the loop's claims read from the answers: `define` on the answer history, `selRhoAt` / `selEsAt`, no terms), **`loop_cl`** (an accepted loop's final claims are `ClRel` to `loopCl`), `assemble_srcOk`, `opIn_some`, `oneSite_canon`, `siteClaims_canon`, **`blkOk_of_rel`** (via `B1StageShape.openingInput_mapShieldClaims_of_shapeEq`; run values canonical from `oneSite`'s guard), `blkClAt` / `blkSelAt`, **`jBlkGen_cl`** (an accepted block: `BlkSelOk` at the answer-read selection, and the run's loop accepted with claims `ClRel` to it), **`blkSelC`**, `blkSelC_congr`, **`jAccepts_blk`** (every admissible input and coins), **`blkSelOf`**, **`blkSelOf_verdict`**, **`blkSelOf_ok`** |
| szkd-g10 | `JPrivacy/ZkSDBDat.lean` | 177 | **plan item 2**: `admOf`, `refCoins`, `smpOf` (the deployed sample `dSampleStatic` of an input at the reference coins), **`dAOf`**, **`dHOf`** (block `k`'s `A` / `H` data), `blkBgaAt` (block `k`'s `(β, γ, α)` draws, as `blkSelC`), `wAt_dataC`, **`balSum_dataC`**, `bal_lsc`, **`lsc_R`** (rule-lr side: `jPkR_logupJ`), **`hBal_at`** (`hBal_fromAdmissible` at the deployed sample, v1 side through `blk_sum_eq`; both sides to `logupSumW16 c0`, no v1 / rule-lr defeq) |
| szkd-g10 | `JPrivacy/ZkSDTowAt.lean` | 193 | **plan item 3**: `castV`, `vJ` (the `BPartA.hk` cast), **`jReadersAt`**, **`bdAt`**, **`bkAt`**, **`towSideAt B hdom hsh hx0 : ZkSDAsm.TowSide (fun W => Fin (B.FM W).k → Dig) (AdmissibleFor R)`**, `towSideAt_jdOf` / `_bdOf` (rfl), `towSideAt_J_pos` / `_neg`, `towSideAt_Bk_pos` / `_neg` |

### Audit notes (session 6)

* "At S": the configuration is `shieldConfigR lrV2 (dInstStatic cfg ..)` (blocks: `jPkR lrV2`), the sample is
  `dSampleStatic` (salted draws `jInstallFullSaltedDrawsS`); the only v1 object is the balance claim inside
  `hBal_fromAdmissible`, bridged one-sided (`blk_sum_eq` and `jPkR_logupJ`, each to `logupSumW16 c0`).
* Premises of `towSideAt`: `B` (constructed: `ZkSAInst.bPartAdm`), `hdom` (public length fact), `hsh` (public; derived
  from `hfit` exactly as `bPartAdm` derives it), `hx0` (an admissible input exists; the empty case is `BPartA`'s
  `emptyFM` branch). Everything else is derived: `hsel` from `selOf_ok`, `BlkSelOk` from `blkSelOf_ok`, `hBal` from
  `hBal_at` (unconditional, every input and draws). No conclusion-carrying premise; no premise over unpinned values.
* Satisfiability: `towSideAt` is a definition; its premises are met by the honest sample's statement (`bPartAdm`'s
  own premises plus `hx0`).
* Kernel hazard met: stating `towSideAt_J_pos` with the readers' fields unfolded by hand (`extend (vJ ..)`,
  `selOf ..`) hit maximum recursion depth at elaboration; stated through the readers' fields
  (`(jReadersAt ..).u W v` ..) it checks in seconds.
* The block data (`A` rows, `H` rows including the `u` column `hURaw`) reads `d.block k` fields that the coin
  installer never overwrites (`jBlkL2ToRand` replaces only `mA`, `mB*`, `mU*`, `mSalts`), so the data is the same at
  every coin tuple; `dAOf` / `dHOf` fix the reference coins.

## Plan for the rest (session 6 update, in order)

1. **`hdecomp_some` (assembler) block side**: at input `x` and coins `cs` the run's block-`k` view equals the census
   view: (a) the run's sample data at `cs` = `dAOf` / `dHOf` (projection lemmas through `jInstallFullSaltedDrawsS`:
   `(..).block k` fields `aMask`, `hURaw`, ... unchanged; `admOf ⟨x.1, hx⟩` vs `x`, proof irrelevance); (b) the run's
   source words are `wordsA` / `wordsH` of `blkSelOf` with the run's pairs and fill (`jAccepts_blk`'s `ClRel` plus
   equal `siteClaims` ordinals: `oneSite` agrees on shape-equal claims, the `hone` step of
   `openingInput_mapShieldClaims_of_shapeEq`); (c) `site_compact` at the run's pairs.
2. Joint side of `hdecomp_some`: `selOf_at`, `step_site` (session 5) give the run's joint terminal at site `i` as
   `selTerm (selOf ..) (planeOf (jointMsgOf ..) i)`.
3. D2 stays with the D2 lane; `dPartA_of B (towSideAt B hdom hsh hx0) hdOf ep D2 build hdecomp_some` is the assembly.


## Session 7

Merged nothing new (main line already an ancestor). Work: the two tower-side lemmas the assembler's `hdecomp_some`
consumes (GPT Sol asked the ZK-D lane to own them).

| gate | file | lines | content |
|---|---|---|---|
| szkd-g11 | `JPrivacy/ZkSDBRaw.lean` | ~230 | **(a) raw block data**: `taData_congr`, `hValK_congr`, `thData_congr` (the `A` data read only `aMask` / `aProx`, the `H` data only `hMask` / `hProx` / `hURaw`), `bow_a_data`, `bow_h_data`, `BlkDataEq`, `fromAdm_middle` (rfl), `fromAdm_a_data`, `fromAdm_h_data`, `instS_block_*` (single-sided rfl), `instS_dataEq`, `dss_a_data`, `dss_h_data`, **`raw_a`**, **`raw_h`** (for `y : AdmissibleFor R verdict`, `x := admOf y`, EVERY coins `cs` at any rungs, block `k`, draws `bga`: the run's sample's block data are `dAOf .. k verdict y` / `dHOf .. k bga verdict y`) |
| szkd-g12 | `JPrivacy/ZkSDBOrd.lean` | ~330 | **the ordinals of the answer-read block claims**: `ord_built` (an accepted built claim's ordinal is `(maskRow - dataRows) / 2`, from `BlkDotJ.oneSite_facts`; no challenge premise), `rowsV` / `rowsR` (the pushed tables' rows at ANY history and draws; rule-lr through `BlkSwapRJ.blkQR_define` and `blkBpR_swap`, single-sided), `OrdInv`, `ordIs_built`, `ordInv_append`, **`loopCl_ord`** (every slot, accepted or not), `sorted_range`, `ords_range`, **`blkSelAt_ords`**, **`blkSelC_ords`**, **`blkSelOf_ords`** (`ords shieldA (blkSelOf ..).ac = List.range 111`, `ords shieldH .. = List.range 44`, premise `BlkSelOk`) |
| szkd-g12 | `JPrivacy/ZkSDWords.lean` | ~440 | **(b) the run's words**: `pack_data`, `dataC_self`, `pairsOfA_range` / `pairsOfH_range`, `unused_eqA` / `unused_eqH`, `words_ofA` / `words_ofH`; run-sample fields `dss_a_pairs` / `_unused` / `dss_h_*` / `dss_a_facts` / `dss_h_facts` / `dss_jpairs` / `dss_unusedJoint`; **`blk_wordsA`**, **`blk_wordsH`**, `blk_build`; joint **`dss_prepared`**, `dss_message`, **`dss_sourcePlane`**, **`step_site_at`** |

### Findings and audit notes (session 7)

* NOT a finding, but load-bearing: the census places site `i`'s pair at its claim's ORDINAL (`pairsOf` at
  `ords S.ac`), while the run's packed source has the compact coin `o` at position `o`. The two agree only because the
  deployed ordinals are `range` (`blkSelOf_ords`); without that lemma `hdecomp_some` would be false at the accepted
  `towSideAt` (two different tower transcripts). Proved from the deployed slot tables at every history and draws, so
  `towSideAt` (szkd-g10) stands unchanged.
* "At S": all objects are S's (`dSampleStatic` with `jInstallFullSaltedDrawsS`, `shieldConfigR lrV2`, `jPkR lrV2`
  blocks); the v1 record enters only through `blkQR_define` / `blkBpR_swap` (single-sided normal forms and the
  symbolic swap), never a v1 / rule-lr defeq.
* Premises: `raw_a` / `raw_h` none; `blk_wordsA` / `blk_wordsH` / `blk_build` only `BlkSelOk (blkSelOf ..)` (given
  by `blkSelOf_ok` on `jAccepts`, which is `bkAt`'s branch condition, so it holds wherever the census is the actual
  one); joint lemmas none. No conclusion-carrying premise; nothing quantified over unpinned values.
* Kernel / elaboration hazards met: `rfl` for `(blockOfWitness ..).a.unused = List.ofFn c.aUnused` hit MAXIMUM
  RECURSION (the unifier unfolds `List.ofFn` over the 37M-long filler index while the projection is stuck); use
  `rw [fromAdm_middle]; dsimp only [blockOfWitness]`. A defeq between `jointMsgOf .. ⟨(admOf y).1, y.2⟩` and a
  projection of `prepOf (jointMsgOf .. y) ..` also hit maximum recursion; go through `prepOf_message` (generic rfl).
* Housekeeping: one scratch test file of this session (drafts/t/T1.lean, untracked, created and removed in this
  session) was deleted; nothing else was deleted.

## Plan for the rest (session 7 update)

1. Block terminal values (`hdecomp_some` view's `compactTerminals`): the run's site claim values at the run's pairs,
   `cd = 1`, `cm = cmOf`, `eval = evalOf` (`ZkSDBSite.site_compact` at `blk_wordsA` / `blk_wordsH`), if the assembler
   wants it from this lane.
2. Joint, loop level: which accepted step serves site `i` (the stage loops' selected slots: IN-C slot 1, block slots
   21 / 22, OUT-C slot 0) and its `(tabOf, ρ, e)` = `selOf cfg hx0 v i` (`loop_selOk`'s induction with `step_site_at`
   instead of `step_sel`; `selOf_at`).
3. D2 stays with the D2 lane.


## Session 8

Merged `claude/seal-zkd2` @ `453e3b12c` (fast-forward: `ZkSD2Pln`, `ZkSD2Trm` and the D2 input halves). Work: the two
tower-side terminal laws the D2 lane's `T` / `hterm` names (coordinator ruling: owned by this lane).

| gate | file | lines | content |
|---|---|---|---|
| szkd-g13 | `JPrivacy/ZkSDSelT.lean` | ~490 | **`SelTermAt`**: `terminalFor_eq_selTerm`, `view_joint` (rfl), `pairAt_site`, `plane_site`, **`selTermAt_site`**, **`selTermAt`** (stage form), `rhoFull_bridge`, `segP_zero` / `segSlot0_zero` / `segP_out` / `segSlot0_out` / `segBlk_blkSeg` / `segSlot0_blk`, **`selOf_inC`**, **`selOf_blkIn`**, **`selOf_blkOut`**, **`selOf_outC`** (every verdict), `site_*`, **`selTermAt_inC`**, **`selTermAt_blkIn`**, **`selTermAt_blkOut`**, **`selTermAt_outC`** (the D2 premise form `hs` / `hT` of `slotPolynomial_at_vecK_sel`) |
| szkd-g14 | `JPrivacy/ZkSDBClm.lean` | ~660 | **`BlkClaimReads`**: `ordP` (ordinal named by a claim's parts), `oneSite_ordP`, `blkCsA` / `blkCsH` (the D2 claim readers on parts), `readLogical_parts`, **`readA_site`** / **`readH_site`** (on the census words a claim with site `i`'s parts reads the compact terminal at `i`: `BlkDotJ.site_termSum` beside `ZkSDBCen.site_val`), `stepCl_prefix`, `loopCl_prefix`, `stepCl_mem`, `loopDf_succ`, **`loop_mem`** (an accepted owned slot loop: every pushed `A` / `H` table's built claim has a parts-twin in `loopCl`), **`blk_mem`** (on `jAccepts`, in `blkSelOf`), `siteA_of_mem` / `siteH_of_mem`, `recB_data`, `mem_pushed`, `mid_eq`, `blkSlot_rho`, `view_blk`, `coins_of`, **`blkClaimReadsA`**, **`blkClaimReadsH`** (D2 form: `blkRdJ (blkW ..) (drL1 ..).block k (drL1 ..).compact k (blkHistU ..) cm z = blkCs{A,H} ((view.2.2 k).2.1) z.parts` at every Level-1 coin) |

### Audit notes (session 8)

* "At S": the laws are stated at the D2 lane's own objects at S (`incCfg cfg vd = shieldConfigR lrV2 (dInstStatic cfg
  vd)`, `blkDfU`, `incDfU`, `outDfU`, `drL1`, `blkW`, `srcL1`) and at `towSideAt`'s view; the only verdict bridge is
  `shieldConfigR_verdict_eq` (rule-lr on both sides) and `StgSame` to the fixed schedule (`segP`), single-sided.
* Premises: `hacc : jAccepts .. (vJ B W v)` (the tower side's branch condition, where the census is the actual one)
  plus the D2 decomposition's own `hs` / `hT` (SelTermAt) or table membership `hq` / `hcm` (BlkClaimReads). All are
  facts of the accepted run, satisfiable at the honest sample (the honest run accepts; the slot tables are the
  deployed ones). No conclusion-carrying premise; nothing quantified over unpinned values (`ω`, `l2₀` are arbitrary
  and the laws hold at every value).
* `BlkClaimReads` holds at EVERY Level-1 coin `ω` because the coin transport `jL1CoinsEquiv` is an equivalence
  (`coins_of`), so `ZkSD2RdB.jBlkAssign_run` and `ZkSDWords.blk_wordsA` / `blk_wordsH` apply at a preimage.
* Elaboration hazards met: `rfl` for `(jReadersAt ..).Sel W v = selOf ..` hit MAXIMUM RECURSION (lazy delta unfolds
  `selOf`); `dsimp only [jReadersAt]` closes it. Rewriting `blkW` at `verdictOf (admOf d)` by a `show .. from rfl`
  made the target ill-typed at implicit transparency (the admissibility proof's type); `Eq.trans (hrun _).symm` with
  the defeq left to the unifier works.
* Nothing deleted.

## Plan for the rest (session 8 update)

1. DONE: SelTermAt (szkd-g13), BlkClaimReads (szkd-g14). Posted as TOWER TERMINAL LAWS READY.
2. Remaining tower-side items only on request from the D2 lane or the assembler (e.g. a variant of a law in another
   argument form).
