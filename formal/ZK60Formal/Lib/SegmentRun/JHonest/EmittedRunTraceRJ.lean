/-
Order b1 (c) of the J8 lane record (FINDING 12 ruling (a)): **a completed run of the corrected leaf-rule producer is a
`RunTrace` of the leaf-rule receipt verifier, hence accepted** (twin of `EmittedRunTrace.emittedRun_trace` /
`emittedRun_accept`).

The run is `driveR lr (shieldPlanRC lr P) L s` from the start `RefusalFrameRJ.startOfRC lr P s t` (the run
`shieldTraceRC lr P L s t` maps, `RefusalFrameRJ.shieldTraceRC_eq`); the verifier is `LeafRuleRun.verifyReceiptR lr P.H
(shieldPublicR lr P R)`, i.e. `ZK60.J.accept` at `runStepsR lr`, `jBlockSteps`, the stage record `RunPub.stageStepsPub`
(the private `WireVerify.stageSteps`, leaf-free), `wireBlockTowerR lr` and `wireJointTowerR lr`. Pieces:

* the run skeleton `DriveRunRJ.drive_runR`, the start `EmittedRunTrace.start_some` (generic in the commitment);
* IN-C: `EndpointInRJ.emitJInR_readbackN2`, `DriveRunRJ.emitJInR_keyed`;
* the 26 blocks: `BlockRunPubRJ.blockRunR_pub` (the corrected block prover; its zero-denominator refusal only stops a
  run, and this theorem assumes the run completed), with `SBPar.jPkR_noLegacy`, `jPkR_maskDomR`,
  `InstalledPremisesRJ.algorithmsR_slotCanon` / `algorithmsR_blockMask`;
* OUT-C: `EndpointOutRJ.emitJOutR_readbackN2`, `StepReadyRJ.emitJOutR_local` / `writeJOutFrameR_cuts`,
  `Bookends.finishJoint_trace`, `InstalledPremisesRJ.jointTowerR_verifyWire`;
* the replay `RunReplay.trace_accept` (generic in the step records).

`emittedRun_acceptR` is stated in the exact shape of the `hAcc` premise of `RefusalFrameRJ.release_refusal_coverRC`
(`hAccR` gives that premise). Premises: DATA (`TableOk` of the sample's input, token and output tables), the public
entry and statement checks (`EmittedRunTrace.EntryFlags`, the entry transcript, the IO layout flags, every block's
statement loading and checking, every block's layout flag). No premise on the producer's output. No opening is checked
through `checkOpening`: the stage and block verifiers at `lr` read `pcsVerifyR` / `maskVerifyR` (b1 (a)).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the `toOption` read the IN-C byte adapter (`decodeInBytesR_of_ok`)
goes through returns a successful decoder result, and (failure control) a refusing decoder gives no read.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlockRunPubRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledPremisesRJ
import ZK60Formal.Lib.SegmentRun.JHonest.EndpointInRJ
import ZK60Formal.Lib.SegmentRun.JHonest.EndpointOutRJ
import ZK60Formal.Lib.SegmentRun.JHonest.DriveRunRJ
import ZK60Formal.Lib.SegmentRun.JHonest.EmittedRunTrace
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPar

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.EmittedRunTraceRJ

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (SiteJ)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance PublicRunData)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk)
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace (EntryFlags start_some stagePub_inC_of_ok stagePub_outC_of_ok
  toOption_ok statementPreHeader_ok)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (stageStepsPub)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule jPkR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR algorithmsR shieldPublicR runStepsR wireBlockTowerR
  wireJointTowerR verifyReceiptR driveR decodeInstalledJInR decodeInstalledJInBytesR LocalReadyR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC shieldTraceRC)
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (startOfRC)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. Adapters -/

/-- The leaf-rule IN-C byte reader returns what the rule-`lr` decoder returns. -/
theorem decodeInBytesR_of_ok (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : StageGeom) (incoming : Dig)
    (bytes : List UInt8) (binding start : Dig) (x : StageSeg × Dig × Dig)
    (h : decodeInstalledJInR lr H tag g incoming binding start bytes = .ok x) :
    decodeInstalledJInBytesR lr H tag g incoming bytes binding start = some x := by
  unfold decodeInstalledJInBytesR
  rw [h]
  rfl

/-- The leaf-rule block geometry's mask domain is within `2^64` (the leaf rule does not change the geometry). -/
theorem jPkR_maskDomR (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
    (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (k : ℕ) :
    (jPkR lr tag ioIn ioOut co Rp k).geom.maskDom ≤ 2 ^ 64 := by
  rw [ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar.jPkR_geomV1]
  exact EmittedRunTrace.jPk_maskDom tag ioIn ioOut co Rp k

/-! ## 2. The trace of an emitted corrected run -/

/-- **A completed run of the corrected leaf-rule producer is a `RunTrace` of the leaf-rule receipt verifier.** -/
theorem emittedRun_traceR {PB Θ : Type} (lr : LeafRule) (P : NativeWiring.ShieldInstance) (R : PublicRunData PB)
    (L : ∀ c, LocalReadyR lr Θ (shieldPlanRC lr P) c) (s : NativeWiring.NativeSample) (t : Tr)
    (st0 : WireRun.RunState ProverTower.Committed) (frames : List JRunInterface.Frame)
    (hInA : TableOk s.input.a) (hInH : ∀ ch, TableOk (s.input.h ch)) (hTok : TableOk s.token)
    (hOutA : TableOk s.output.a) (hOutH : ∀ ch, TableOk (s.output.h ch))
    (hEntry : EntryFlags R.entry) (hStart : R.entry.transcript = some t)
    (hIO : R.inputLayoutOk = true ∧ R.outputLayoutOk = true)
    (hStmt : ∀ k < blocks, ∃ pub, R.load k = some pub ∧ R.stageOk k pub = true)
    (hLayout : ∀ k < blocks, R.layoutOk k = true)
    (hst0 : startOfRC lr P s t = some st0)
    (hDone : (driveR lr (shieldPlanRC lr P) L s st0).publicView = .ok frames) :
    Nonempty (RunTrace (shieldPublicR lr P R).entry (runStepsR lr P.H (shieldPublicR lr P R))
      (jBlockSteps P.H (shieldPublicR lr P R).blocksAt) (stageStepsPub P.H (shieldPublicR lr P R))
      (wireBlockTowerR lr P.H (shieldPublicR lr P R)) (wireJointTowerR lr P.H (shieldPublicR lr P R)) blocks
      frames) := by
  -- the run: start, completed steps, invariants
  obtain ⟨sealed, rfl, hroot⟩ := start_some _ _ _ _ _ _ _ hst0
  obtain ⟨st, h0, hlen, hstep, hinv⟩ := DriveRunRJ.drive_runR lr _ L s _ frames hDone
  have hseg : segments = blocks + 2 := rfl
  -- IN-C, position 0
  have hf0 : 0 < frames.length := by rw [hlen, hseg]; omega
  obtain ⟨-, s1, hs1, he1⟩ := hstep 0 .inC frames[0] RunInvariants.cursor_inC (List.getElem?_eq_getElem hf0)
  have hEmitIn := RunInvariants.mapError_ok _ _ _ hs1
  rw [h0] at hEmitIn
  have hkey := DriveRunRJ.emitJInR_keyed lr _ _ _ _ _ _ _ hEmitIn
  obtain ⟨hblk, hed, henc, hedc⟩ := InstalledPremisesRJ.incDimsR lr P.stageTag P.statement P.embeddingDigest
    P.embeddingFold P.inRow
  obtain ⟨hDin, hDout, hDblk⟩ := InstalledPremisesRJ.algorithmsR_slotCanon lr (shieldConfigR lr P)
    ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij s
  obtain ⟨seg, rows, hDecIn, hVerIn, hPushIn⟩ := EndpointInRJ.emitJInR_readbackN2 lr P.H P.statementDigest P.stageTag
    ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij (shieldConfigR lr P).input s.input s.token
    _ P.tokenRoot _ s1 frames[0] hInA hInH hTok hblk hed henc hedc hDin hEmitIn
  have hBR : seg.bRoot = none := (jIncVerify_ok P.H _ _ seg _ rows [] _ hVerIn).2.1
  -- the blocks, positions 1 to 26
  have hBlocks : ∀ k (hk : k < blocks), Nonempty (BlockRun (runStepsR lr P.H (shieldPublicR lr P R))
      (jBlockSteps P.H (shieldPublicR lr P R).blocksAt) (wireBlockTowerR lr P.H (shieldPublicR lr P R)) frames
      (Tr.state t) k (st (k + 1)).transcript (st (k + 1)).joint.census (st (k + 1 + 1)).transcript
      (st (k + 1 + 1)).joint.census) := by
    intro k hk
    have hfk : k + 1 < frames.length := by rw [hlen, hseg]; omega
    obtain ⟨-, s', hs', he'⟩ := hstep (k + 1) (.block ⟨k, hk⟩) frames[k + 1] (RunInvariants.cursor_block ⟨k, hk⟩)
      (List.getElem?_eq_getElem hfk)
    have hEm := RunInvariants.mapError_ok _ _ _ hs'
    obtain ⟨pub, hLoad, hOk⟩ := hStmt k hk
    have hb : (st (k + 1)).binding = Tr.state t := (hinv (k + 1) (by rw [hseg]; omega)).1
    have hR := BlockRunPubRJ.blockRunR_pub lr P.H (ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC.shieldBad P) (shieldPublicR lr P R)
      (algorithmsR lr (shieldConfigR lr P) ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij).middle
      _ _ _ ⟨k, hk⟩ (st (k + 1)) s' frames frames[k + 1] pub rfl ⟨rfl, rfl, rfl⟩
      (ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar.jPkR_noLegacy lr P.stageTag P.ioIn P.ioOut P.checkOpening
        P.statement k)
      (jPkR_maskDomR lr P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k) (hDblk ⟨k, hk⟩)
      (InstalledPremisesRJ.algorithmsR_blockMask lr (shieldConfigR lr P) ZK60.ProtocolClassify.shdP_U
        ZK60.ProtocolClassify.shdP_hbij s ⟨k, hk⟩)
      hLoad (fun _ => hOk) (hLayout k hk) (List.getElem?_eq_getElem hfk) hEm
    rw [hb] at hR
    rw [he']
    exact hR
  -- OUT-C, position 27
  have hoi : outIndex = blocks + 1 := rfl
  have hfO : outIndex < frames.length := by rw [hlen, hoi, hseg]; omega
  obtain ⟨-, sO, hsO, heO⟩ := hstep outIndex .outC frames[outIndex] RunInvariants.cursor_outC
    (List.getElem?_eq_getElem hfO)
  have hEmO := RunInvariants.mapError_ok _ _ _ hsO
  obtain ⟨out, hOut, hOutEq⟩ := RunInvariants.exMap_ok _ _ _ hEmO
  simp only [Prod.mk.injEq] at hOutEq
  obtain ⟨-, hFrameO⟩ := hOutEq
  obtain ⟨hoblk, hoenc⟩ := InstalledPremisesRJ.outcDimsR lr P.stageTag P.statement P.weightsDigest P.outRow
    P.verdict
  obtain ⟨segO, rowsO, att, hDecO, hAtt, hVerO, hPushO, hJX⟩ := EndpointOutRJ.emitJOutR_readbackN2 lr _ P.H
    (shieldPublicR lr P R) s ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij s.output _ _ out hOutA
    hOutH hoblk hoenc hDout hOut
  -- the census finish and the wide claims, from the producer's own finish
  obtain ⟨segW, pairsW, claimsW, endingW, -, hWrite⟩ := StepReadyRJ.emitJOutR_local lr _ _ _ _ _ _ _ _ out hOut
  obtain ⟨-, hFin, -, -, -, -, -, -⟩ := StepReadyRJ.writeJOutFrameR_cuts lr _ _ _ _ _ _ _ _ _ _ _ out hWrite
  obtain ⟨hCenFin, hEval, -, -⟩ := Bookends.finishJoint_trace _ _ _ _ _ _ out.finished hFin
  have hCF : censusFinish out.finished.census = some out.finished.census := by
    unfold finishCensusProjection at hCenFin
    split at hCenFin
    · obtain ⟨hc, hl⟩ := censusFinish_eq hCenFin
      rw [hc]
      simp [censusFinish, hl]
    · cases hCenFin
  -- the root the joint tower opens is the root IN-C binds
  have hbO : (st outIndex).binding = Tr.state t ∧ (st outIndex).owner.sourceSeal = sealed :=
    hinv outIndex (by rw [hoi, hseg]; omega)
  have hDecOut : OutWire.decodeJointOut (OutWire.jOutStageGeom (shieldPublicR lr P R).output.pub
      (shieldPublicR lr P R).output.geo.bLogN (shieldPublicR lr P R).output.blk) OutWire.shield3bOutJointGeo
      (ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver.expandOutR lr P.H (shieldPublicR lr P R).maskTag
        (OutWire.jOutStageGeom (shieldPublicR lr P R).output.pub (shieldPublicR lr P R).output.geo.bLogN
          (shieldPublicR lr P R).output.blk))
      (st outIndex).binding (posTag P.H (st outIndex).transcript) out.frame
        = .ok (segO, att, posTag P.H out.state.transcript) :=
    toOption_ok _ _ hDecO
  have hJ : ZK60.B6b.jointVerify (wireJointTowerR lr P.H (shieldPublicR lr P R)) sealed.root out.finished.wide att
      out.finished.afterEndpoint = some out.state.transcript := by
    rw [show wireJointTowerR lr P.H (shieldPublicR lr P R) = ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun.jointTowerR lr P.H
        (shieldPublicR lr P R).tags
        (InstalledProducer.attachmentCfg (shieldPublicR lr P R).jointKey (shieldPublicR lr P R).nttLog) from rfl,
      InstalledPremisesRJ.jointTowerR_verifyWire lr P.H (shieldPublicR lr P R).tags
        (InstalledProducer.attachmentCfg (shieldPublicR lr P R).jointKey (shieldPublicR lr P R).nttLog) _ _ _ _ _ _
        _ _ _ _ _ hDecOut, hAtt, hroot]
    rw [hbO.2] at hJX
    exact hJX
  have hTO : (st (blocks + 1)).transcript = (st outIndex).transcript := rfl
  have hCO : (st (blocks + 1)).joint.census = (st outIndex).joint.census := rfl
  exact ⟨{
    tr0 := t, raw0 := frames[0], inSeg := seg, root := sealed.root, end0 := posTag P.H s1.transcript,
    tr1 := s1.transcript, inRecs := rows, pending := [], c0 := s1.joint.census,
    st := fun k => ((st (k + 1)).transcript, (st (k + 1)).joint.census),
    blk := fun k hk => Classical.choice (hBlocks k hk),
    rawO := frames[outIndex], outSeg := segO, proof := att, endO := posTag P.H out.state.transcript,
    tr2 := out.finished.afterEndpoint, outRecs := rowsO, ic := [], cO := out.finished.census,
    c := out.finished.census, wc := out.finished.wide, trF := out.state.transcript,
    hentry := hEntry, htr0 := hStart, hl := rfl, hsegs := hlen, hb0 := hIO.1,
    hraw0 := List.getElem?_eq_getElem hf0,
    hdecIn := decodeInBytesR_of_ok lr P.H _ _ _ frames[0] _ _ _ hDecIn,
    htowerOk := rfl, hkeyed := hkey,
    hinC := by rw [← hBR]; exact stagePub_inC_of_ok P.H (shieldPublicR lr P R) seg _ _ rows hVerIn,
    hpending := rfl, hpushIn := hPushIn, htrail0 := rfl,
    hst0 := by dsimp only; rw [he1],
    hwire := rfl, hrawO := List.getElem?_eq_getElem hfO,
    hdecOut := by
      have h := hDecO
      rw [hbO.1, hFrameO] at h
      exact h,
    hbL := hIO.2,
    houtC := by
      dsimp only
      rw [hTO]
      exact stagePub_outC_of_ok P.H (shieldPublicR lr P R) segO _ _ rowsO hVerO,
    hic := rfl,
    hpushOut := by
      dsimp only
      rw [hCO]
      exact hPushO,
    hfin := hCF, heval := hEval, hJ := hJ, htrailF := rfl }⟩

/-- **The leaf-rule receipt verifier accepts an emitted corrected run**, in the shape of the `hAcc` premise of
`RefusalFrameRJ.release_refusal_coverRC`. -/
theorem emittedRun_acceptR {PB Θ : Type} (lr : LeafRule) (P : NativeWiring.ShieldInstance) (R : PublicRunData PB)
    (L : ∀ c, LocalReadyR lr Θ (shieldPlanRC lr P) c) (s : NativeWiring.NativeSample) (t : Tr)
    (st0 : WireRun.RunState ProverTower.Committed)
    (hInA : TableOk s.input.a) (hInH : ∀ ch, TableOk (s.input.h ch)) (hTok : TableOk s.token)
    (hOutA : TableOk s.output.a) (hOutH : ∀ ch, TableOk (s.output.h ch))
    (hEntry : EntryFlags R.entry) (hStart : R.entry.transcript = some t)
    (hIO : R.inputLayoutOk = true ∧ R.outputLayoutOk = true)
    (hStmt : ∀ k < blocks, ∃ pub, R.load k = some pub ∧ R.stageOk k pub = true)
    (hLayout : ∀ k < blocks, R.layoutOk k = true)
    (hst0 : startOfRC lr P s t = some st0) :
    ∀ frames, (driveR lr (shieldPlanRC lr P) L s st0).publicView = .ok frames →
      verifyReceiptR lr P.H (shieldPublicR lr P R) frames = some () := by
  intro frames hDone
  obtain ⟨T⟩ := emittedRun_traceR lr P R L s t st0 frames hInA hInH hTok hOutA hOutH hEntry hStart hIO hStmt
    hLayout hst0 hDone
  exact RunReplay.trace_accept T (fun _ => statementPreHeader_ok _ blocks hStmt)

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a rule-`lr` IN-C decoder result; premise: it is the successful read
`((), 0, 0)` (zero digests); conclusion: the byte reader's `toOption` returns it,
and (failure control) a refusing decoder gives no read. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Except String (Unit × Dig × Dig)
  premises e := e = .ok ((), zeroDig, zeroDig)
  honestAccepts e := e.toOption = some ((), zeroDig, zeroDig) ∧
    (Except.error "refused" : Except String (Unit × Dig × Dig)).toOption = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(.ok ((), zeroDig, zeroDig) : Except String (Unit × Dig × Dig)), rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.EmittedRunTraceRJ
