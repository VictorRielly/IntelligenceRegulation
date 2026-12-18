# D112 check 2: Lean configuration against the Rust, items D4, D6, D7, D9, D17, D14

> **Note added 2026-12-18, on publication.** This is a read-only scoping report from 2026-12-17, kept as written except that machine paths are
> shortened. It describes the tree BEFORE the D113 work: what it lists as missing was done afterwards or is a limit recorded in D114
> (`docs/zkmatrix-poc/ZK60_DECISIONS.md`). Line numbers refer to that earlier tree. Lean modules named here were renamed on 2026-12-18
> (`SolB1D*` is now `ZkDec*`, `SolPos*` is `OpnPos*`, `SolSealB1J` is `CmbSealB1J`); the full map is in
> `results/zk60_claude_neutral_rename_20261218/RECORD.md`.

Read-only, 2026-12-17, worktree the batch worktree. Nothing was built or run. Paths:
Lean = `formal/ZK60Formal/…`; `pb/` = `ops/zkp-mvp/gpu-metal/hashline/src/private_block/`; `zkp-core/` and `wide/` are
the hashline path dependencies (`hashline/Cargo.toml:35`), read only where a transcript call needed it.

Main fact used throughout. The sealed protocol's verifier is
`verifyReceiptHR lrV2 (liftH G) (cfg.pubAt s) (entryAtV …)` (`Lib/SegmentRun/JPrivacy/DeployedV2V.lean:160-170`), that is,
`ZK60.J.accept` with `runStepsR`, `jBlockSteps` and `stageSteps` (`JPrivacy/LeafRuleRun.lean:525-527`). `stageSteps` calls
only `jIncVerify` / `jOutcVerify` (`JHonest/WireVerify.lean:178-182`). It never calls the sequential
`IncV.verify` / `OutcV.verify` (`StageVerifyExec.lean:292, 360`) or the W16R2 block `blockVerify`
(`ExecBlockVerify.lean:390-406`). The seal is stated for every `cfg : JDeployedConfigS` that meets `JConfigPinsS`
(`JPrivacy/SolB1DSeal.lean:112-136`), so a field that the J verifier and prover never read cannot change any conclusion.

---------------------------------------------------------------------------------------------------------------------
## D4. IN-C/OUT-C boundary geometry

**Verdict: IRRELEVANT TO THE SEAL.** The six fields `bLogN, bRows, bDataRows, bSites, bInRow, bOutRow` hold W16R2
values (14/38/32) where W16B6B has 12/134/128. They are read only by sequential-mode code that J never runs, and by
`buildClaim` for IO claims that J records or refuses instead. The two live `IncGeo` fields, `epDataRows = 1` and
`epRows = 6`, match the Rust. In J mode the accept/reject verdict, the transcript, the receipt bytes and the honest
prover's output do not depend on the dead values.

**(a) Lean readers reachable from the sealed protocol.**
- Values: `shdP_incGeo b = ⟨14, 38, b, 1, 6⟩` and `shdP_outcGeo b = ⟨14, 38, 32, 2, b⟩` (`RunShieldInstP.lean:148-149,
  191-192`). They are used through `shdP_incVR` / `shdP_outcVR` (`JPrivacy/LeafRuleExec.lean:226-236`) and
  `shieldConfigR` (`LeafRuleRun.lean:352-356`). At the deployed instance `inRow = jP0InRow = 128` and
  `outRow = jP0OutRow = 130` (`DeployedV2Inst.lean:173-181`), pinned by `JConfigPinsS` (`JHonest/SampleSJ.lean:225-236`).
  So `bInRow = 128 > bRows = 38`, which is not a consistent W16R2 geometry. No proof needs consistency: the seal holds
  at these values.
- `bRows` is read only in `IncV.frame` (`absorb_root "B"`, `StageVerifyExec.lean:269-271`), `OutcV.bCheck` (`:343-345`)
  and `bVerify` (`:650`; `LeafRuleExec.lean:226`). J replaces `IncV.frame` with `jIncFrame`, which absorbs no B root
  (`JRunStage.lean:270`), and refuses any B root (`:289`). `jOutcVerify` calls neither `bCheck` nor `bVerify`
  (`JRunStage.lean:388-410`). `bDataRows` and `bSites` are read only in `bCheck`.
- `bLogN` is read in three places:
  - `incLay` / `outcLay` → `Sched.rowLog` (`StageVerifyExecInC.lean:85-100`, `StageVerifyExecOutC.lean:95-117`). No
    definition reads the field `Sched.rowLog` (a search finds only the unrelated `Exec.Block.rowLog`). So `lay`,
    `mGeom`, the wire geometry `jOutStageGeom` (`JHonest/OutWire.lean:88-91`) and `jInStageGeom`
    (`JHonest/InWire.lean:15-16`) do not depend on `bLogN`.
  - `stageBP … eLog` → `endpointLogN` (`StageVerifyExecLay.lean:222-245`), and through it `incElog` (IN-C slots 1-3)
    and `jOutcSlots` (`fun _ => V.bp.endpointLogN`, `JRunStage.lean:378-386`). `endpointLogN` is read only by
    `Exec.Block.rowLog` for `.inp` / `.out` claims inside `buildClaim` (`ExecBlockVerify.lean:214-234`). `buildClaim`
    also reads `p.maskRow`, which is `bInRow` or `bOutRow` (`StageVerifyExecInC.lean:182`, `StageVerifyExecOutC.lean:145`).
  - In J, the IN-C slot 1 Out table and the OUT-C slot 0 In table are the selected lanes. They go through `recordOf`,
    which reads only `p.slices, p.log, point, cd, cm, value` (`JBlockVerify.lean:129-150`). `p.log = bInLog = bOutLog =
    log2(128·4096) = 19`, independent of the geometry. The other IO claims are IN-C slot 0 (built at `epLogN = 8`,
    `incElog`, `StageVerifyExecInC.lean:104`), OUT-C `.out` claims (refused if any, `JRunStage.lean:399`) and OUT-C
    unselected `.inp` claims (returned as `ic`, refused unless empty). Their accept/reject does not depend on their
    contents.
- What the fields model: the W16R2 sequential `B_in` / `B_out` commitment (depth `bLogN`, `bRows` rows, data rows,
  sites, reserved pair). They do not model the J joint commitment. In J the joint commitment is `JGeom.tower`: width
  2^19, 28 logical rows, 54 sites (`JGeom.lean:120-140`). It matches `joint_boundary.rs:10-23`.
- Prover: `inSlot` / `outSlot` use `atLog … bLogN` (`LeafRuleRun.lean:390-404`), but `ConcreteSlots.patchSelected`
  overwrites the selected terminal from the joint plane at `p.log` (`JHonest/ConcreteSlots.lean:25-36`,
  `JHonest/OwnedSlot.lean:44-49`). No other IO table exists in those slots, so the receipt bytes are independent.
- Same class: the blocks' `covParamsW16 … endpointLogN := 14` (`BlockW16U1Cover.lean:94`) and `ioIn/ioOut = 130/128`
  are dead in J, because block IO claims at slots 21/22 are always recorded (`JBlockVerify.lean:105-108`).

**(b) The Rust J v2 joint mode.**
- Profile geometry: `endpoint_log_n = 12`, rows `128 + MASK_ROWS` (`pb/shape.rs:323-326, 736-742`). `BoundarySpec`
  has `data_rows = 2^19 >> 12 = 128`, `commitment_rows = 128 + 2·sites + 2 = 134` and `mask_row(s) = 128 + 2s`
  (`pb/boundary.rs:182-207`).
- IN-C: `row_log = [lt, lt, ep_log_n, sh.endpoint_log_n]` (`pb/token_io/stage_in_c.rs:54`). The B_in table is
  `b.io(Cm::Out, b_in_log = 19, …, b_in_row)` (`:203, :552`). The joint run has no B root and absorbs no "B" root
  (`:538-545`). Slot `SIC_QZC` is routed to `Lane::Out` (`:258`). `run_stage_slot_inner` refuses unless exactly one
  table of the lane exists, then calls `io.record(lane, &p.slices, p.log, …)` instead of
  `build_claim(sched.row_log[..])` (`pb/token_io.rs:1031-1036, 1146-1153`).
- `StageIo::record` uses only `slices, log, point, cd, cm, value`, and the site comes from the stage schedule
  (`pb/joint_boundary.rs:94-97, 439-445`).
- OUT-C: in joint mode it returns before `boundary::check_opening` / the `B_out` PCS, and refuses a non-empty `ic`
  (`pb/token_io/stage_out_c.rs:822-830`). `b_out_row = b_spec.mask_row(1)?` (`:793`) is stored in the table but never
  recorded.
- Blocks: `argument.rs:2366-2370` (record vs `build_claim(row_log)`), and `verify_core_joint` refuses reconstructed
  sequential claims (`pb/protocol.rs:4496-4502`).
- Neither side reads `endpoint_log_n`, `commitment_rows` or the `mask_row` value in J v2 joint mode. The one Rust
  effect is that `mask_row(0)` / `mask_row(1)` must not error, which holds for the fixed statement (sites ≥ 2).

**(c) Consequence.** The transcript, receipt bytes and verdict are the same functions of the oracle for any values
of the six fields. So the seal's soundness, completeness and ZK statements hold for the deployed Rust as far as this
item goes. The only defect is descriptive: `IncV` and `OutcV` carry a W16R2 boundary that does not exist in J.

---------------------------------------------------------------------------------------------------------------------
## D6. `checkOpening := fun _ _ _ _ => .ok ()`

**Verdict: IRRELEVANT TO THE SEAL. In effect a MATCH: neither J verifier runs this check.** The field
`ShieldInstance.checkOpening` (`JHonest/NativeWiring.lean:115`) becomes `BlockParams.checkOpening` of each block
through `jPkR → covParamsW16R` (`LeafRuleExec.lean:242-273`, `BlockW16U1Cover.lean:109`).

- Lean: only the sequential `blockVerify` reads it (`ExecBlockVerify.lean:402, 406`). `jBlockSteps` reads `preChecks`,
  `maskPath`, the slots, `maskVerify`, `logupSumClaim` and `srcEval`, and never `checkOpening`
  (`JRunBridge.lean:106-131`). Its `pre` requires the legacy A/H openings to be empty (`:109`).
- Rust J block: `verify_core_inner` takes the compact branch, calls `block_compact::verify`, and returns before the
  A/H `check_opening` (`pb/protocol.rs:4582-4586`; the check at `:4588-4618` is the non-compact path).
- Where the Rust's real opening checks are modelled in the sealed verifier:
  - Stage A/H `protocol::check_opening` (`pb/token_io/stage_in_c.rs:567, 573`; `stage_out_c.rs:810, 816`) is modelled
    by the method `IncV.checkOpening` / `OutcV.checkOpening` = `checkOpeningExec` at the stage layout
    (`StageVerifyExec.lean:259-261, 336-338`), called in `jIncVerify` / `jOutcVerify`.
  - The PCS openings are modelled by `pcsAtR` (`LeafRuleExec.lean:211-226`).
  - The token endpoint is modelled by `checkTokenEp` + `epVerify` (`JRunStage.lean:300-301`), matching
    `check_token_endpoint_opening` (`stage_in_c.rs:579`).
  - The block A/H compact opening is modelled by `jSourceClaims` (balance, `srcEval`) and `jBlockTower`
    (`bindBlock`, `firstBlockR`, `laterChainR`) (`JRunBridge.lean:99-104, 136-`), matching `block_compact::verify`.
  - The joint boundary is modelled by `bindJoint` + `firstJointR` + `laterChainR` (`LeafRuleRun.lean:459-470`).
  - M is modelled by `maskFieldR`.
- The 291 files that pass the field are proofs or other models. The seal quantifies over it.
- **Direction (general rule).** Soundness transfers from Lean to Rust exactly when Rust-accepts ⇒ Lean-accepts, under
  the same oracle and statement. Then {Rust accepts ∧ false statement} ⊆ {Lean accepts ∧ false statement}, and a
  prover that makes Rust accept also makes Lean accept, so Lean's extractor applies. A looser Lean verifier is
  therefore the safe direction for (knowledge) soundness, with two conditions:
  - the skipped check must not change the transcript (Rust `check_opening` takes `&Transcript`, `pb/protocol.rs:329`);
  - every query must be covered by Lq (D7).

  Completeness points the other way. It needs honest-Lean-accept ⇒ Rust-accept, which a looser Lean verifier does not
  give, so a stricter Rust check needs separate evidence that the honest receipt passes it. Zero knowledge is about
  the prover and the leak, not the verifier.

---------------------------------------------------------------------------------------------------------------------
## D7. Oracle query length Lq

**Verdict: MATCH.** The longest single keyed BLAKE3 input of a J v2 run is 69,688 B, far below 2^20 = 1,048,576.
- What Lq bounds: `QB L` holds the oracle inputs of at most L bytes (`ExecMerkle.lean:185`). `liftH` maps a longer
  input to `zeroDig` (`:194`), and the OC twins return `zeroDig` without asking (`JRunSoundClosure/TermPrim.lean:47`).
  The model is therefore faithful only if every Rust query is at most Lq. The seal holds for every Lq with
  2^20 ≤ Lq < 2^64, so any larger Lq is also available. No probability target depends on Lq.
- One `absorb` is one hash over `state(32) ‖ le64|label| ‖ label ‖ le64|data| ‖ data`, so its length is
  48 + |label| + |data| (`zkp-core/src/transcript.rs:59-76`; the Lean `absorbMsg` in `ExecTranscript.lean:75-76`).
- Largest data, from the stage A/H ZK-PCS (R1_MVP: `lt = 12`, rate 1/4, Q = 256, `pb/token_io.rs:191`):
  - `pcs-vec` / `pcs-prox` vectors of n + q = 4096 + 256 = 4,352 Fp2 = 69,632 B, giving 69,687 / 69,688 B per query.
  - The verifier checks `v.len() == n + q` before absorbing (`zkp-core/src/pcs.rs:1209-1225`), so an adversary cannot
    lengthen them. Lean absorbs per vector (`ExecBlockVerify.lean:469`), with `vec = 2^12 + 256` (`RunShieldInstP.lean:127`).
- The next largest are about 32.8 KB: BASE `b6b-base-masked-message` (2,048 Fp2, `wide/row_fold/native/tower.rs:386`)
  and the M opening (MASK_VEC 1,024 Fp2, `pb/wire.rs:23`). Merkle column and salted-leaf inputs are at most
  32 + 8·76 = 640 B. The run header is 2,761 B (`FarDepSJ.lean:194`).
- The IN-C wire limit of 1,415,208 B (`JDeployedConstsJ.lean:991`) bounds a frame, not a hash input. Frames are
  decoded field by field (`JRunProf.lean:371-387`; `pb/wire/compact.rs:88-100`, tower at most `MAX_TOWER = 2^20` B and
  never hashed whole), and the end tag is a `posTag` squeeze (`ExecBlockVerify.lean:413-416`).
- Outside Lq: the public-data digests (`BlockPublic::digest`, `emb_digest` / `w_digest`) hash whole tables of
  hundreds of MB. Lean takes them as constants, not oracle queries. That is D5, the certificate lane's item.

---------------------------------------------------------------------------------------------------------------------
## D9. Decoder query counts

**Verdict: MATCH, as upper bounds.** 3,328 and 11,008 follow exactly from Rust constants. 47,742 is not a decoder
count: it is the Lean per-block replay budget, a proved upper bound on the Lean computation. Its tower decode term
(12,100) also follows from Rust constants.

The leaf rule at v2 is SaltedColumn, one hash per leaf (`bd = 1`, D109). The cost per opened column is 1 + depth.
- **OUT-C, 11,008** (`QCntS.lean:342-345`) = M + A + H:
  - M: (1 + 12)·256. `MASK_CHECKS = MASK_Q = 256` and `MASK_PATH = MASK_LOG_DOM = 12` (`pb/wire.rs:23-32`,
    `hashline/src/zk.rs:691-692`).
  - A and H: 2·(1 + 14)·256. Stage `log_cols = 12`, rate 1/4 gives a depth-14 tree; Q = 256 (`pb/token_io.rs:191`).
  - Total 3,328 + 3,840 + 3,840 = 11,008. OUT-C has no close in joint mode (`OutWire.lean:82-84`).
- **Block frame, 3,328** (`QCntS.lean:320-328`): the J block frame carries only M and the tower
  (`pb/wire/joint.rs:105`, `read_mask_and_tower`), so the count is (1 + 12)·256.
- **47,742** (`QCntS.lean:314-317`) = 2 + (16 + 7,370) + 1,551 + (12,100 + 12 + 1,551 + 13,506 + 10,083) + 1,551.
  - 7,370 is 1,258 for the 23 real slots plus 4 × 1,528 for padding slots, under the Lean cap nB = 1,551. It is a
    modelling budget with no Rust twin.
  - 12,100 = 2 × 275 × (1 + 21) for the A and H source trees (`pb/block_compact.rs:104`, `policy(275), 21`).
  - 13,506 and 10,083 are formula budgets (`JPrivacy/QLFirst.lean:244-246`, `QLAuth.lean:486`) on the /2 geometry
    (W2 138/18, W3 120/15, BASE 120/16: `pb/block_compact.rs:98-107`; Lean `B6bTowerGeom.lean:158-181`).
- Direction: the counts enter only as `Bounded` budgets (`qPreS ≤ 2^25`). They are proved for the Lean computation.
  A Rust verifier with the same hash sequence uses no more. These counts are typed by hand and not exported; the
  measured count of plan 2-B would confirm them.

---------------------------------------------------------------------------------------------------------------------
## D17. ACT bound

**Verdict: MATCH (Lean looser, the safe direction).** Rust refuses any scaled ACT word with
|w| > `scaled_abs` = 32767·2^16 = 2,147,418,112 for the Shieldstral registry (`pb/accuracy_tables.rs:16`, applied in
`pb/accuracy_aligned.rs:44-45`; the V3 spec uses `Registry::Shieldstral`, `pb/shape.rs:312`).
- Lean requires |act g i| ≤ 2^31 = 2,147,483,648 (`CircuitBlock.lean:221`). That is 65,536 looser, so every table the
  Rust accepts meets the Lean premise.
- `act0`: Rust refuses `words[2048] != 0` and `words.len() != 4096` (`pb/accuracy_act.rs:22`); Lean `act 0 2048 = 0`
  (`CircuitBlock.lean:229`). They match.
- Reads: Rust looks up only registered groups and keys 0..4095, otherwise a miss (`pb/accuracy_act.rs:14-28, 70`).
  Lean `ActTable` reads only G < nG and 0 ≤ i < 4096 (`CircuitRopeAct.lean:133-134`). Values outside never matter.
  Lean's export readers extend by 0 (`actF`, `BlockW16U1ExportCheck.lean:744`), which meets the bound.

---------------------------------------------------------------------------------------------------------------------
## D14. exp table extension

**Verdict: MATCH; the extension is unobservable.** Lean reads `exp` only on [0, 256), so any extension that meets
`0 ≤ exp i ≤ 2^fe` gives the same theorem instance, and the real table extended by 0 meets it.
- Lean reads:
  - `ExpTable` requires 0 ≤ i < 256 (`CircuitRopeAct.lean:125-126`).
  - The integer model `softmaxF` returns `none` unless every index `best − s_j` lies in [0, 256)
    (`CircuitStage.lean:296-300`).
  - The convention already in the export readers is 0 outside the range (`expF`, `BlockW16U1ExportCheck.lean:743`,
    `BlockTabExportCheck.lean:181`).
- Rust:
  - The table must have exactly 256 entries, `exp[0] = 2^fe`, every value in [0, 2^fe], non-increasing
    (`hashline/src/private_block.rs:643-656`). This is stricter than Lean's `exp0` / `exp1` (`CircuitBlock.lean:219-220`), so
    the Rust table meets the Lean premise.
  - An out-of-range delta is refused (`pb/witness_accuracy.rs:798, 887, 917, 934`), which matches `softmaxF = none`.
- Minor, not a seal issue: Rust computes `total` from `exp[(best − s) as usize]` before that refusal
  (`witness_accuracy.rs:789, 876-877`). An index of 256 or more would panic, and the release profile aborts, instead of
  refusing. With scores in [−127, 127] (`MASK_SCORE = −127`, `pb/layout.rs:75`) every index is at most 254, so this
  cannot happen.

---------------------------------------------------------------------------------------------------------------------
## Changes needed

None of the six items requires a change for the seal's conclusions to carry over to the deployed Rust. Optional
hardening, smallest first:
1. **D7, Rust.** Add the longest-query figure (69,688 B) as one exporter field, plus one Lean `decide` that it is at
   most 2^20. Or confirm it with the counting hook of plan 2-B.
   Size: 1 field, 1 lemma, 2 files.
2. **D9, Rust and Lean.** Export 3,328, 11,008 and 12,100 from the Rust constants (`zk.rs`, `wire.rs`,
   `block_compact.rs`) and link them by `rfl` to `frameS_eq`, `outNdS_eq` and `qdS_eq`.
   Size: 3 fields, 3 equalities, 1 link file (the plan 2-A file).
3. **D4, Lean.** Link the two live fields `epDataRows = 1` and `epRows = 6` to the generated constants (2 equalities
   in the 2-A link file). Optionally add one congruence lemma: `verifyReceiptHR lrV2` and the honest receipt do not
   change when `bLogN`, `bRows`, `bDataRows`, `bSites`, `bInRow`, `bOutRow`, block `endpointLogN`, `ioIn` and `ioOut`
   change. This makes the irrelevance kernel-checked.
   Size: about 4-6 lemmas in 1 new file (`jIncVerify`, `jOutcVerify`, `jSlotClaims`, `patchSelected`, wire geometry).
   Rewriting `shdP_incGeo` / `shdP_outcGeo` to 12/134/128 is not recommended: 2 definitions, but they ripple into the
   W16R2 lineage proofs (52 uses in `InstalledCover28InC` alone) and change nothing proved.
4. **D6, Lean.** Optionally prove that `verifyReceiptHR lrV2` ignores `P₀.checkOpening`, or rename or document the
   field as "sequential block check, unused in J".
   Size: 1 lemma (or 1 docstring) in 1 file.
5. **D14 and D17.** No change. When R_prod is built, use `expF` / `actF`, which extend by 0 (0 new definitions;
   they exist). Tightening the Lean `Valid` to the Rust bounds is possible (2 clauses) but not needed.
