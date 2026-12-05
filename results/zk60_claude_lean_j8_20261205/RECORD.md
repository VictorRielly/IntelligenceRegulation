# J8 continuation (profile J, `w16b6j-dev-v1`): honest producer and wire readback

Branch `sol/lean-j8`. Main line merged first (root-import conflict: both sides kept).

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

## N1 ruling (coordinator, 11:56:06Z) and the route each premise takes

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
  42,377 decls, standard axioms only). Coordination entry 11:51:25Z.
- `EmittedRunAccept` piece 1: `JHonest/EmittedRunSteps.lean` (`runTrace_steps`, `drive_steps`; witness `nonVacuity`,
  failure fixture `toyRefused`). Module build `j8c-b3` clean.
- Session 2. `8115254c8` `JHonest/OpenerLaws.lean` (N1 route (b) at the opener level: `firstColRoot_honest`,
  `maskFrom_ok`, `maskFrom_laws`, `shapePrm`, `shapePrm_nn`, `pcsFrom_ok`, `pcsFrom_laws`, `openMAH_cuts`; negative
  control `pcsFrom_wrongRoot`); `197609bb1` root import line only. Module build `j8c-b4` clean. Gate `zk_j8c-g3.out`
  PASSED (SHA-256 `41e45d58e7ca69ecebcb96679f7d434853188e6babbb63661567ff0b0adeca03`, 4,591 jobs, 396 witnesses,
  1,127 modules / 42,399 decls, standard axioms only). Coordination entry 12:05:58Z.
- `e277e74e5` `JHonest/WriterShape.lean` (`validate_shape` route (a); `incSegProps` route (b); `encodeJIn_validate`;
  `emitJIn_readbackN1` = `emitJIn_readback` at the installed openers with `hSegProps` discharged except the interim
  `SlotsCanon`); `8db5ec6d3` root import line only. Single-file check `j8c-c2` clean. Gate `zk_j8c-g4.out` PASSED (SHA-256
  `e28e6f6560abab9d49155b732f1590de69381b480164d769a8f7f9dedf94c2f4`, 4,592 jobs, 397 witnesses, 1,128 modules / 42,414 decls, standard axioms only).

## Plan from here (session 3)

1. OUT-C twin: `outcSegProps` (as `incSegProps`, no token) + `emitJOut_readbackN1` from `emitJOut_readbackI` /
   `emitJOut_readbackPub` with `CoreShape` from `writeJOutFrame_cuts`' validate result (g's `maskPath` = 12 and
   `blk.path` = `V.blk.path` as instance facts).
2. Block frames: `CoreShape` from `jValidates` (route (a)); mask `CoreCanon` / paths from `maskFrom_laws` (the block
   M opener is `maskFrom ... 23 ms.mask`); slots interim as `SlotsCanon`'s block twin.
3. `SlotsCanon` by route (b): canonicity of `jStSlotProve` over `ConcreteSlots.slotData`, then of `proveLoop`.
4. `EmittedRunAccept` pieces 2-5 (decomposition above), with only the interim slot-canonicity law left from N1.
5. Instance facts at `shieldConfig`: `DimOf` at `shdP_stgDim` / `shdP_epDim`, and `TableOk` at `inOfWitness` /
   `outOfWitness`.

