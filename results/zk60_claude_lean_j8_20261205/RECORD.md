# J8 continuation (profile J, `w16b6j-dev-v1`): honest producer and wire readback

Lane worktree; main line merged first (root-import conflict: both sides kept).

## State on arrival

- `JHonest/EndpointWireReadback.lean` (gated, PASS WITH NOTES). Open notes N1-N5 from the cross-model review.
- The public names of the installed verifier's private components already exist on the main line:
  `JRunSoundClosure/RunPub.lean` (closure lane) defines `runStepsPub`, `stageStepsPub`, `wireBlockTowerPub`,
  `wireJointTowerPub`, `verifyReceipt_pub` and the `rfl` field lemmas `runStepsPub_state`, `_pos`, `_decodeIn`,
  `_bindRoot`, `_absorbStage`, `_decodeFrame`, `_decodeOut` (plus `_evalClaims`, `_load`, `_passed`, `_stageOk`,
  `_layoutOk`, `_boundary`, `_flags`). Item 1 of this lane is therefore already met; J8 does not add a second copy
  (a duplicate would give two names for one term). J8 files import `RunPub` where they need the installed record.

## FINDING 10 (`verifyReceiptH` / `entryAt`) and J8

J8's statements are completeness / readback statements at a FIXED oracle `H`. The closure lane's
`WireVerifyH.verifyReceiptH_entryAt` shows that at a fixed `H`, `verifyReceipt H V` with
`V.entry = entryAt … H` IS `verifyReceiptH H V (entryAt …)`. So every J8 theorem concluding on `verifyReceipt H V`
(or on the run record's fields, which ignore the entry: `iR_withEntry` etc.) transfers with no restatement. The only
J8 object reading the entry is the release path `WireVerify.shieldReceipt` (starts the honest trace at
`R.entry.transcript`); instantiated with `R.entry := entryAt … P.H` it starts at the deployed `st.transcript()`.
No twin file is needed now; `EmittedRunAccept` will be stated at a fixed oracle and its corollary at
`verifyReceiptH` written once `WireVerifyH` is on the main line.

## Plan (in order)

1. (met by `RunPub`, see above)
2. New file `JHonest/EndpointWireReadbackI.lean` (no gated file changed):
   - N4: installed adapters `runStepsPub_decodeIn_of_ok`, `runStepsPub_decodeOut_of_ok`.
   - N2 + N4: `emitJOut_readbackI`, the OUT-C readback at the installed joint geometry with `hJointDec` dropped
     (derived from the attached tower check via `decodeJoint_of_jointVerifyX`), concluding on `decodeJointOut`
     (`.ok`, with the decoded attachment) and, at the record, on `(runStepsPub H V).decodeOut`.
   - N3: block-tower mask widths at the installed /2 geometry (`blockFirstGeometry`): H's paired first fold
     (`uWords` of the union row cube), H's own cube, W2, W3, W4 (vacuous); corollaries `commitH_total`,
     `commit_after_switch_block_w2/_w3/_w4`, and the joint source `commitJointSource_total`.
   - N1: FINDING (below), not code.
3. `EmittedRunAccept`, then the refusal cover.

## FINDING N1 (producer-output premises), For the coordinator

`emitJIn_readback` / `emitJOut_readback` (and the new twins) assume `hSegProps`: `EndPaths`, `CoreCanon`,
`CoreShape` and `FirstColRoot` (M, A, H, and IN-C's token) of the segment `OwnedEndpoints.inc` / `outc` return.
That segment's openings come from `LocalOpenings` (three abstract algorithms) and are accepted by
`IncV.maskVerify` / `pcsVerify` / `epVerify`, which are abstract structure fields. For an arbitrary `V` and
`openings` the properties do NOT follow (a verifier field accepting everything with an opener returning ragged
columns meets `hEmit` and violates `CoreShape`), so they cannot be derived at the parametric statement. They can only
come from the installed instance:
- (a) RECOMMENDED: derive them at the installed instance from the installed verifiers' acceptance
  (`ProtocolClassify.shdP_incV` / `shdP_outcV`, built by `outcVAt` / its IN-C twin; NOT YET CHECKED that their
  `pcsVerify` / `maskVerify` cover column count, row length, path length, canonicity and the Merkle path to the root;
  `FirstColRoot` would be the first column's path check). One lemma per
  verifier ("accepted => shaped, canonical, first column authenticates"), then the installed corollaries of the
  readback theorems with `hSegProps` discharged. Multi-session; touches no gated file.
- (b) derive them from the honest openers (`OpeningBackends.endpointFrom`: `HonestOpen.bOpen` / `bMask` over the
  committed tables) via their path laws. Needs the same shape facts from the opener side; no cheaper.
- (c) keep `hSegProps` as named premises of the stage-local openers, documented as open (status quo).
An installed-shape FIXTURE of the readback theorems is not feasible by evaluation (2^20-wide sources); (a) replaces it.

## N1 ruling (coordinator) and the route each premise takes

Ruling: (b) from what the honest openers emit; (a) only for checks the honest producer evaluates on its own output;
(c) as an INTERIM for EmittedRunAccept pieces 2-5; the final J8 statement may not keep the three premises.

| premise (IN-C / OUT-C `hSegProps`, block frames) | route | where |
|---|---|---|
| `FirstColRoot` M, A, H (to the head's roots), token (to `epRoot`) | (b) | `OpenerLaws.maskFrom_laws` / `pcsFrom_laws` (guarded root + `verifyPath_honest`); IN-C: `WriterShape.incSegProps` |
| `EndPaths`, token `pathsDepth` | (b) | same |
| `CoreCanon` mask, A, H; close `HidingCanon` | (b) | same, under DATA premises on the witness tables (`TableOk`: columns canonical, as long as the table has rows) |
| `CoreCanon` slots | (b) OPEN, interim (c) | `WriterShape.SlotsCanon`: a law of the owned slot producer alone. Blocker: a canonicity law for `jStSlotProve` over `ConcreteSlots.slotData` (the analogue of `HonestShieldCore.slotProve_shape_canon`, which takes the local slot-sum arithmetic premise and the slot data's canonical scalar / terms) |
| `CoreShape`, close `HidingShape`, `hgt` | (a) | the producer's own writer check `InWire.validateStageWireShape` (`WriterShape.validate_shape`; IN-C via `encodeJIn_validate`, OUT-C via `Bookends.writeJOutFrame_cuts`); blocks: `encodeInstalledJBlock`'s `jValidates` (slots, mask) |
| A/H group counts (if route (b) shapes are wanted) | (a) | the producer's own `V.checkOpening` (`groupZclaims_length_of_checkOpeningExec`) |

Remaining public instance facts (not producer output): `DimOf lt blk`, `DimOf epLogN ed` (the stage `Dim`s carry
the commit shape's counts, 0 < checks), `encCols <= 2^64`; at `shdP_stgDim` / `shdP_epDim` these hold by evaluation.
DATA premises: `TableOk` of the sample's A, H (every draw) and token tables; at `inOfWitness` these are the installed
tables' column laws (`shdP_incTA_cols_len` etc. exist, some private).

## `EmittedRunAccept` decomposition (statement at a fixed oracle, at `RunPub`'s installed record)

Target: a completed honest run (`WireRun.drive` / `InstalledProducer.produceTrace` at `NativeWiring.plan`, started at
`freshJState statementStart.state statementStart …`, the verifier's `R.state tr0` with `V.entry.transcript =
some statementStart`) publishes frames with `verifyReceipt H V frames = some ()`, via `RunReplay.trace_accept`.
1. `EmittedRunSteps.runTrace_steps` / `drive_steps`: the completed run IS the chain of the plan's own steps (no
   premise). Done (see log).
2. Per block `k`: `WireRun.emitBlock_cuts` + `ReadbackBlock.writtenBlock_replay` + `BlockWire.decodeInstalledJBlock_of_encode`
   (`PackedMaskFits` from `EmittedBlockStep.packedMaskFits`) + `EmittedBlockStep.blockRun_of_decodedRead` at
   `runStepsPub H V`; public-statement premises `V.load/passed/stageOk/layoutOk`, and the instance equalities
   (`V.blocksAt k` = the plan's block params, `V.maskTag`, `V.blockDigest`, `V.tags`, `V.blockKey`, `V.nttLog`), which
   hold by `rfl` at `shieldPublic`. Producer-output premises `CoreCanon` / `CoreShape` of the block frame: FINDING N1 class.
3. IN-C: `emitJIn_readback` + `runStepsPub_decodeIn_of_ok`; `seg.bRoot = none` from `OwnedEndpoints.inc`.
4. OUT-C: `emitJOut_readbackPub`; `jointTower_verifyDecoded` turns `jointVerifyX` into `jointVerify (wireJointTowerPub)`;
   the joint root equals the IN-C-decoded root (`before.owner.sourceSeal.root` = `A.sourceRoot source`, from `sealJSource`).
5. Assemble `RunTrace` and apply `RunReplay.trace_accept`; then the `verifyReceiptH` corollary through
   `WireVerifyH.verifyReceiptH_entryAt` once that file is on the main line.
Then the refusal cover (probability bound with witness and a failure fixture of positive mass).

## Log

- `0e173b270` `JHonest/EndpointWireReadbackI.lean` (N4, N2, N3) + this record; `d7f848f63` root import line only.
  Module build `j8c-b1` clean (no warnings in the file). Gate `zk_j8c-g1.out` PASSED (SHA-256
  `8de5fb561da0fe17b7f7ab8191e4fdf59ff0bf468c8515bf0c1412c068db1949`, 4,589 jobs, 394 witnesses, 1,125 modules /
  42,377 decls, standard axioms only). Coordination entry posted.
- `EmittedRunAccept` piece 1: `JHonest/EmittedRunSteps.lean` (`runTrace_steps`, `drive_steps`; witness `nonVacuity`,
  failure fixture `toyRefused`). Module build `j8c-b3` clean.
- Session 2. `8115254c8` `JHonest/OpenerLaws.lean` (N1 route (b) at the opener level: `firstColRoot_honest`,
  `maskFrom_ok`, `maskFrom_laws`, `shapePrm`, `shapePrm_nn`, `pcsFrom_ok`, `pcsFrom_laws`, `openMAH_cuts`; negative
  control `pcsFrom_wrongRoot`); `197609bb1` root import line only. Module build `j8c-b4` clean. Gate `zk_j8c-g3.out`
  PASSED (SHA-256 `41e45d58e7ca69ecebcb96679f7d434853188e6babbb63661567ff0b0adeca03`, 4,591 jobs, 396 witnesses,
  1,127 modules / 42,399 decls, standard axioms only). Coordination entry posted.
- `e277e74e5` `JHonest/WriterShape.lean` (`validate_shape` route (a); `incSegProps` route (b); `encodeJIn_validate`;
  `emitJIn_readbackN1` = `emitJIn_readback` at the installed openers with `hSegProps` discharged except the interim
  `SlotsCanon`); `8db5ec6d3` root import line only. Single-file check `j8c-c2` clean. Gate `zk_j8c-g4.out` PASSED (SHA-256
  `e28e6f6560abab9d49155b732f1590de69381b480164d769a8f7f9dedf94c2f4`, 4,592 jobs, 397 witnesses, 1,128 modules / 42,414 decls, standard axioms only).

## Plan from here (session 3) [superseded, see session 3 log]

1. OUT-C twin: `outcSegProps` (as `incSegProps`, no token) + `emitJOut_readbackN1` from `emitJOut_readbackI` /
   `emitJOut_readbackPub` with `CoreShape` from `writeJOutFrame_cuts`' validate result (g's `maskPath` = 12 and
   `blk.path` = `V.blk.path` as instance facts).
2. Block frames: `CoreShape` from `jValidates` (route (a)); mask `CoreCanon` / paths from `maskFrom_laws` (the block
   M opener is `maskFrom ... 23 ms.mask`); slots interim as `SlotsCanon`'s block twin.
3. `SlotsCanon` by route (b): canonicity of `jStSlotProve` over `ConcreteSlots.slotData`, then of `proveLoop`.
4. `EmittedRunAccept` pieces 2-5 (decomposition above), with only the interim slot-canonicity law left from N1.
5. Instance facts at `shieldConfig`: `DimOf` at `shdP_stgDim` / `shdP_epDim`, and `TableOk` at `inOfWitness` /
   `outOfWitness`.

## Session 3 log

- Main line `e521d69e1` merged first (`58004a139`, no conflict).
- `fa9342e43` `JHonest/WriterShapeOut.lean` (item 1, the OUT-C twin): `outcCuts`, `outcSegProps` (route (b): `EndPaths`,
  `CoreCanon` of M/A/H, `FirstColRoot` of M/A/H at the installed openers), `emitJOut_readbackN1` (= `emitJOut_readbackPub`
  at the installed openers with `hSegProps`, `hgt`, `hdom` discharged; `CoreShape`/`hgt` by route (a) from
  `writeJOutFrame_cuts`' validate result). Interim premise `SlotsCanonOut`.
- `f3beb36aa` `JHonest/SlotCanonLaw.lean` (item 3, SlotsCanon ruling): `DataCanon` (a law of the slot data: scalar,
  round strategy (`WCanon`) and terminal words canonical at every input); `scProve_canon`, `slotProve_sp`,
  `jStSlotProve_canon`, `value_canon` (the selected terminal's value is canonical for every terminal and pair),
  `ownSlotData_canon`, `ownedAdvance_canon`, `proveLoop_canon`; `slotsCanon_of_data` / `slotsCanonOut_of_data` discharge
  both interim premises; `slotData_canon`: the installed `ConcreteSlots.slotData` satisfies `DataCanon` at every input;
  `emitJIn_readbackN2` / `emitJOut_readbackN2`: the endpoint readbacks with no interim premise.
  FINDING (hsum): canonicity needs no sum premise. The round words are canonical by construction (`honestW` writes
  `ofK` images at every challenge), so `hsum` / `SlotSum` is not a premise of any J8 statement; the slot sum itself is
  checked by the producer's own native replay (`readSlots` compares the produced slots with `jIncSlots` / `jOutcSlots`
  / `jBlockSlots` on its own output: route (a)).
- `a18051478` root import lines only. Gate `zk_j8c-g5.out` PASSED (SHA-256
  `add304bd75f55fef70c74f6d2f0a3358fa724822bb8bc96ab67f67821db017a8`, 4,611 jobs, 416 witnesses, 1,147 modules /
  42,700 decls, standard axioms only). Coordination entry posted.
- `4b33650c3` `JHonest/BlockFrameProps.lean` (item 2): `jValidates_shape` / `encodeBlock_shape` (route (a), at a
  `NoLegacy` geometry), `blockProve_canon` (route (b): slots by `proveLoop_canon`, `M` by the opener law;
  `maskFrom_canon`), `emitBlock_census`, `emitBlock_readback` (EmittedRunAccept piece 2 at the block level).
- `96a14345d` `JHonest/InstalledPremises.lean`: `TableOk` at every installed table (`mkPcsTable_ok`, `inOfWitness_ok`,
  `outOfWitness_ok`, `epTable_ok`, `fromAdmissible_tables`); `incDims` / `outcDims` by evaluation;
  `algorithms_slotCanon`, `algorithms_blockMask`; joint witness `jointIn` (`RemainingIn` at one-row tables and the
  installed `Dim`s), `zeroData_canon`, negative control `ragged_refused`.
- `0d0ac127c` root import lines only. Gate `zk_j8c-g6.out` PASSED (SHA-256
  `c0d10eef7eecd61b70fbfc280462f33f2ece8bbfcf312039f27c35c11061c43f`, 4,613 jobs, 418 witnesses, 1,149 modules /
  42,754 decls, standard axioms only). Coordination entry posted.
- `JHonest/BlockRunPub.lean`: `decodeFrame_of_ok`, `blockRun_pub` (an emitted owned block is a `BlockRun` of the
  installed record `runStepsPub` / `jBlockSteps H V.blocksAt` / `wireBlockTowerPub`; premises: block `k`'s public
  statement checks, `takeWrittenBlock`, the instance equalities `V.blocksAt k = J k` and the tower tags / cfg / first
  reader, `NoLegacy`, `maskDom`, the input laws), negative control `decodeFrame_layoutRefused`. Commit `48320735a`; `48a57e221` root import line only. Gate `zk_j8c-g7.out`
  PASSED (SHA-256 `2467ab5ce94a26bd52cfd88d451eacd53715df10fdb7a8e0434ab2f13ea0f855`, 4,614 jobs, 419 witnesses,
  1,150 modules / 42,759 decls, standard axioms only).

## N1 status after session 3

All producer-output premises of the IN-C / OUT-C readbacks and of the block frames are discharged at the installed
instance: route (b) for openings and slots (`OpenerLaws`, `SlotCanonLaw`), route (a) for shapes (`WriterShape`,
`WriterShapeOut`, `BlockFrameProps`). Remaining premises are on INPUTS only (`TableOk`, `DataCanon`, the `M` opener
law; all proved at the installed instance in `InstalledPremises`) and public instance facts (`DimOf`, `encCols`,
`NoLegacy`, `maskDom`, instance equalities).

## Plan from here (session 4) [superseded, see session 4 log]

1. Piece 5, `RunTrace` assembly at `runStepsPub` from `EmittedRunSteps.drive_steps`: cursor `i` of `orderedCursors`
   (IN-C at 0, block `k` at `k + 1`, OUT-C at 27); invariants along the run (binding = `R.state tr0` from
   `freshJState`, `owner.sourceSeal` constant, `root = sourceSeal.root = A.sourceRoot source` from `startWithCommit` /
   `sealJSource_reads_filled`); IN-C via `emitJIn_readbackN2` + `runStepsPub_decodeIn_of_ok`; blocks via
   `blockRun_pub`; OUT-C via `emitJOut_readbackN2`, `censusFinish`, `projectWide`, and `jointVerifyX` ->
   `jointVerify (wireJointTowerPub)`; then `RunReplay.trace_accept`.
2. Instance equalities at `shieldPublic` (`V.blocksAt`, tags/cfg/first, `maskTag`, `blockDigest`, `input`/`output`)
   by `rfl`, and the `verifyReceiptH` / `entryAt` corollary via `WireVerifyH.verifyReceiptH_entryAt`.
3. The refusal cover (probability bound, witness, failure fixture of positive mass).

## Session 4 log

- Main line `444acea32` merged first (`e3cc1c5ed`, no conflict).
- `e5ffb4543` `JHonest/RunInvariants.lean` (piece 3): `step_keeps` (every returning step of a `WireRun.Plan` keeps the
  binding and the sealed source), `drive_run` (`drive_steps` plus these invariants up to position 28), `cursor_inC` /
  `cursor_block` / `cursor_outC`, negative control `step_done`. `JHonest/EmittedRunTrace.lean` (pieces 4-5 and item 2):
  `start_some` (the start is the fresh state over a sealed source whose root is the committed source's root),
  `emitJIn_keyed` (the producer's own `enterJIn` check), `jPk_maskDom` (4096, by evaluation), adapters
  `stagePub_inC_of_ok`, `stagePub_outC_of_ok`, `wireJointTowerPub_eq`, `statementPreHeader_ok`; instance equalities at
  `shieldPublic` (all `rfl`); `emittedRun_trace` (the `RunTrace` at `runStepsPub` etc.: IN-C by `emitJIn_readbackN2`
  with `seg.bRoot = none` from `jIncVerify_ok`; blocks by `blockRun_pub`; OUT-C by `emitJOut_readbackN2`, the census
  finish and wide claims from the producer's own `finishJoint`, the joint tower through `jointTower_verifyWire`; the
  root the joint tower opens is the root IN-C binds); `emittedRun_accept` (`verifyReceipt` accepts, via
  `RunReplay.trace_accept`). `5eda6a3fd` root import lines only. Gate `zk_j8c-g8.out` PASSED (SHA-256
  `56e9ca6108321093e68d31e15a8aae189970991840b55e7e9561aec82765c1e7`, 4,629 jobs, 434 witnesses, 1,165 modules /
  43,009 decls, standard axioms only). Coordination entry posted.
- Item 4, `NoLegacy`: holds by evaluation at every installed block (`JRunInst.jPk_noLegacy`: `jNoLeg` zeroes the legacy
  dimensions); discharged inside `emittedRun_trace`. No premise left.
- `JHonest/EmittedRunAccept.lean` (item 3): `emittedRunAcceptOf`, `emittedRunAccept` (at `verifyReceiptH` /
  `entryAt`, the admissible sample `ShieldSample.fromAdmissible`), `shieldReceipt_emitted` (the release publishes
  exactly a completed honest run's frames). `JHonest/ReleaseRefusal.lean` (item 5, first piece): `trace_refusal_cover`,
  `trace_refusal_le` (witness and failure fixture of positive mass, bound 1/4 < 1), `release_refusal_cover`.
  Commit `ea6944626`; `d55da41c7` root import lines only. Gate `zk_j8c-g9.out` PASSED (SHA-256
  `00276bc17b3284e1d4f9c48c2f4e3ed06e1da02f87f5f97807584ceeef0b9892`, 4,631 jobs, 436 witnesses, 1,167 modules /
  43,032 decls, standard axioms only).

## `EmittedRunAccept`: statement and premises

`emittedRunAccept P R base domain key hw stmt L hR hWeights hIn hOut tok hv d tr frames hEntry hIO hStmt hLayout hRun
hDone : verifyReceiptH P.H (shieldPublic P R) (entryAt base domain key hw stmt) frames = some ()`.

| premise | kind |
|---|---|
| `P : ShieldInstance`, `R : PublicRunData`, `base`, `domain`, `key`, `hw`, `stmt` | public instance data |
| `hR : ShieldU1Run P.statement`, `hWeights`, `hIn`, `hOut` (statement validity) | public (statement relation) |
| `tok`, `hv : classifySpecP P.statement tok = some P.verdict` | witness (admissible input) |
| `d : Draws` | coins (any) |
| `L` (a `LocalReady` family) | none read (any family) |
| `hEntry : EntryFlags base` | public (entry flags) |
| `hIO`, `hStmt` (every block statement loads and checks), `hLayout` | public (statement checks) |
| `hRun : shieldTrace P L (fromAdmissible ..) (clsStart domain key hw P.H stmt) = some tr`, `hDone : tr.publicView = .ok frames` | the run's completion (the emission the statement is about) |

The DATA premise `TableOk` is discharged at the admissible sample (`fromAdmissible_tables`); `NoLegacy`, `maskDom`,
`DimOf`, `encCols`, slot `DataCanon` and the `M` opener law by evaluation / by the installed algorithms. No premise is
on the producer's output beyond its completion.

## Plan from here (session 5)

1. The per-step refusal covers of the installed plan: a concrete `LocalReady` family for IN-C, each block and OUT-C
   (events on the original draw, `cover` laws, per-event bounds), and the start's commitment (`jointCommit`); then
   `trace_refusal_le` at `releaseParts` gives the installed refusal bound.

## FINDING (refusal cover), For the coordinator

`release_refusal_cover` reduces a refusal of the installed release (on a sample meeting `TableOk`, with a start) to a
fired event of the 28 parts' `LocalReady` covers; the verifier's readback never refuses a completed honest run
(`shieldReceipt_emitted`). What is NOT proved: any concrete `LocalReady` family for the installed plan. Each part needs
its events and a `cover` law, i.e. a totality analysis of the honest step: IN-C (`enterJIn` guards, the slot loop,
`maskFrom` / `pcsFrom` / token openers, the encoder), each block (`OwnedBlock.prove`: slot loop, `commitA` /
`commitH` over `packSource`, the tower openers, `encodeInstalledJBlock`), OUT-C (slot loop, openers,
`finishJoint`'s census count, `attachVerified`: `jointOpen` then `jointVerifyX` on the honest attachment, i.e. the
joint tower's completeness), and the start's `jointCommit`. Options: (a) prove totality per step (most sites are
deterministic given the witness and need `events := []` with a totality proof; the random sites are the drawn
challenges where an honest component can refuse, bounded by the existing `site_refusal_le` pattern); (b) keep the
reduction and state completeness conditional on readiness (current form); (c) split: deterministic totality first
(blocks, endpoints), random sites after. Recommended: (c).
