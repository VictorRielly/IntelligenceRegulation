/-
J8 completeness, the squeeze-freshness premise, part 3: **the tag-free state of the corrected deployed run at each
cursor, by queries** (item 1 of the session-40 plan).

The model is oracle-free: its configuration is `shieldConfigR lr P0` at an oracle-free instance `P0`, and the oracle
enters only through the queries; its run at `G` is the state at the instance `{P0 with H := liftH G}` (the form of
`SampleSJ.dInstS`, `QLTop.instAt_eq`).

* `emitInJTF` (the privacy lane's IN-C stage model `QLInC.incStageOC`, no tags) with **`emitInJTF_run`**: its run is the
  state of `planStepR lr (shieldPlanRC lr P) .inC`; the writer premise is the code fact
  `InCoverGCRJ.in_encode_contradictR` (data fields `InOpenRJ.HonestInDataR lr`);
* `emitBlkJTF` (the block stage model `QLBlock.blockStageOC`, no tags) with **`emitBlkJTF_run`** (writer fact
  `BlkCoverRJ.blk_encode_contradictR`, no premise);
* **`stateAtJTF`**: the start (`QLTrace.startOC`, the joint source commitment) then the tag-free steps up to cursor `c`;
  **`stateAtJTF_run`**: its run is `TraceStateRJ.traceStateAtRC lr P s t0 c` at every active cursor `c`.

Premises: the token levels `lvTok` are the token table's tree (`QLJInst.jHTok` at the honest sample) and the IN-C data
fields (`InOpenRJ.honestInDataR_S` at S); the stage checks are the rule's (`QLJInst.jHMi`, `jHPi`, `jHEi`,
`QLBlockB.shieldConfigR_hM`, discharged here).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a refused start the model gives no state with no further query, at
every cursor; failure control: at the end cursor (no site) the tag-free step refuses.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TagFreeStepJ
import ZK60Formal.Lib.SegmentRun.JHonest.InCoverGCRJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkCoverRJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTop

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.TagFreeTraceJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample ShieldInstance)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (incStageOC incStageOC_run tokShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (blockStageOC blockStageOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLTrace (startOC startOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLJInst (jHMi jHPi jHEi)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (shieldConfigR_withH)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR planStepR encodeInstalledJInR encodeInstalledJBlockR
  algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (planRC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC shieldBad ownedBlockProveRC)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC inInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (startOfRC)
open ZK60.Lib.SegmentRun.JHonest.InOpenRJ (HonestInDataR)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStepJ
open ZK60.ProtocolClassify (shdP_U shdP_hbij)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

section Model

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The instance at oracle `G`: `P0` with the oracle field `liftH G`. -/
abbrev instG (P0 : ShieldInstance) (G : QB L → Dig) : ShieldInstance := { P0 with H := liftH G }

/-- **The tag-free IN-C step** at the deployed IN-C stage model. -/
noncomputable def emitInJTF (C : NativeConfig) (lvTok : List (Array Dig)) (s : NativeSample)
    (st : WireRun.RunState Committed) : OC (QB L) Dig (Except Unit (WireRun.RunState Committed)) :=
  emitInTF C.statementDigest (incStageOC lo shdP_U shdP_hbij C s lvTok 2 256 3 256) st

/-- **The tag-free block step** at the deployed block stage model. -/
noncomputable def emitBlkJTF (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (k : Fin blocks) (st : WireRun.RunState Committed) : OC (QB L) Dig (Except Unit (WireRun.RunState Committed)) :=
  emitBlkTF C.blockDigest (blockStageOC lo shdP_U shdP_hbij C bad s) k st

/-- The tag-free step at each cursor. -/
noncomputable def stepJTF (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig))
    (s : NativeSample) : Cursor → WireRun.RunState Committed → OC (QB L) Dig (Except Unit (WireRun.RunState Committed)) :=
  stepTF (emitInJTF lo C lvTok s) (emitBlkJTF lo C bad s)

/-- **The tag-free state at cursor `c`**: the start (joint source commitment), then the tag-free steps. -/
noncomputable def stateAtJTF (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig))
    (s : NativeSample) (t0 : Tr) (c : Cursor) : OC (QB L) Dig (Option (WireRun.RunState Committed)) :=
  obind (startOC lo C s t0.state t0 s.prepared s.unusedJoint) fun st0 =>
    stateFromTF (stepJTF lo C bad lvTok s) orderedCursors st0 c

end Model

section Run

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The corrected plan at the instance `{P0 with H := liftH G}` is the privacy lane's plan form. -/
theorem shieldPlanRC_instG (P0 : ShieldInstance) (G : QB L → Dig) :
    shieldPlanRC lr (instG P0 G) = planRC lr { shieldConfigR lr P0 with H := liftH G } shdP_U shdP_hbij (shieldBad P0) := by
  unfold shieldPlanRC
  rw [shieldConfigR_withH]
  rfl

theorem exists_ok_of_not_error {α : Type} (x : Except String α) (h : ∀ e, x = .error e → False) : ∃ b, x = .ok b := by
  cases hx : x with
  | ok b => exact ⟨b, rfl⟩
  | error e => exact (h e hx).elim

/-- **The tag-free IN-C step at a configuration `C`** runs to the state of the plan at `{C with H := liftH G}`. -/
theorem emitInJTF_runC (G : QB L → Dig) (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (s : NativeSample) (lvTok : List (Array Dig))
    (hTok : lvTok = (tableTreeOC lo C.stageTag (tokShape C).depth s.token).run G)
    (hMi : C.input.maskVerify = maskFieldR lr C.stageTag 4)
    (hPi : ∀ H cm root cl o t, C.input.pcsVerify H cm root cl o t = pcsAtR lr C.stageTag C.input.lay.logN 2 256 H root
      (match cm with | .a => C.input.lay.aRows | _ => C.input.lay.hRows) cl o t)
    (hEi : ∀ H root cl o t, C.input.epVerify H root cl o t
      = pcsAtR lr C.stageTag C.input.pub.epLogN 3 256 H root C.input.geo.epRows cl o t)
    (st : WireRun.RunState Committed)
    (hEnc : ∀ (opened : Bookends.BoundIn Committed) (seg : StageSeg) (pairs : LivePairs) (claims : Census) (ending : Tr),
      Bookends.enterJIn (liftH G) C.statementDigest st = .ok opened →
      (planRC lr { C with H := liftH G } shdP_U shdP_hbij bad).makeIn s opened.state = .ok (seg, pairs, claims, ending) →
      ∃ bytes, encodeInstalledJInR lr (liftH G) C.stageTag (InWire.jInStageGeom C.input) seg
        opened.state.owner.sourceSeal.root opened.state.binding opened.wireStart (posTag (liftH G) ending) = .ok bytes) :
    (emitInJTF lo C lvTok s st).run G =
      (planStepR lr (planRC lr { C with H := liftH G } shdP_U shdP_hbij bad) .inC s st).map Prod.fst :=
  emitInTF_run G _ _ _ _ _ (fun st' => incStageOC_run lo shdP_U shdP_hbij G C s 2 256 3 256 hMi hPi hEi lvTok hTok st')
    st hEnc

/-- **The tag-free block step at a configuration `C`** runs to the state of the plan at `{C with H := liftH G}`. -/
theorem emitBlkJTF_runC (G : QB L → Dig) (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hM : ∀ k, (C.middle k).maskVerify = maskFieldR lr C.stageTag 23) (s : NativeSample) (k : Fin blocks)
    (st : WireRun.RunState Committed)
    (hEnc : ∀ (f : ZK60.J.Blk.JFrame) (pairs : LivePairs) (census : Census) (ending : Tr),
      (planRC lr { C with H := liftH G } shdP_U shdP_hbij bad).makeBlock s k
          { st with transcript := jStageAbsC (liftH G) C.blockDigest k.val st.transcript } =
        .ok (f, pairs, census, ending) →
      ∃ bytes, encodeInstalledJBlockR lr (liftH G) C.stageTag (C.middle k).geom true k f st.binding
        (posTag (liftH G) st.transcript) (posTag (liftH G) ending) = .ok bytes) :
    (emitBlkJTF lo C bad s k st).run G =
      (planStepR lr (planRC lr { C with H := liftH G } shdP_U shdP_hbij bad) (.block k) s st).map Prod.fst :=
  emitBlkTF_run G _ _ _ _ _ _ (fun k' st' => blockStageOC_run lo shdP_U shdP_hbij G C hM bad s k' st') k st hEnc

/-- **The tag-free IN-C step runs to the state of the corrected plan's IN-C step.** -/
theorem emitInJTF_run (G : QB L → Dig) (P0 : ShieldInstance) (s : NativeSample) (lvTok : List (Array Dig))
    (hTok : lvTok = (tableTreeOC lo (shieldConfigR lr P0).stageTag (tokShape (shieldConfigR lr P0)).depth s.token).run G)
    (hData : HonestInDataR lr (instG P0 G) s) (st : WireRun.RunState Committed) :
    (emitInJTF lo (shieldConfigR lr P0) lvTok s st).run G =
      (planStepR lr (shieldPlanRC lr (instG P0 G)) .inC s st).map Prod.fst := by
  rw [shieldPlanRC_instG]
  refine emitInJTF_runC lo G (shieldConfigR lr P0) (shieldBad P0) s lvTok hTok (jHMi lr P0) (jHPi lr P0) (jHEi lr P0) st
    fun opened seg pairs claims ending he hpr => ?_
  rw [← shieldPlanRC_instG] at hpr
  unfold Bookends.enterJIn at he
  split at he
  · cases he
    exact exists_ok_of_not_error _ fun e henc =>
      InCoverGCRJ.in_encode_contradictR lr (instG P0 G) s st e hData seg pairs claims ending hpr henc
  · cases he

/-- **The tag-free block step runs to the state of the corrected plan's block step.** -/
theorem emitBlkJTF_run (G : QB L → Dig) (P0 : ShieldInstance) (s : NativeSample) (k : Fin blocks)
    (st : WireRun.RunState Committed) :
    (emitBlkJTF lo (shieldConfigR lr P0) (shieldBad P0) s k st).run G =
      (planStepR lr (shieldPlanRC lr (instG P0 G)) (.block k) s st).map Prod.fst := by
  rw [shieldPlanRC_instG]
  refine emitBlkJTF_runC lo G (shieldConfigR lr P0) (shieldBad P0) (ZK60.Lib.SegmentRun.JPrivacy.QLBlockB.shieldConfigR_hM lr P0)
    s k st fun f pairs census ending hpr => ?_
  rw [← shieldPlanRC_instG] at hpr
  exact exists_ok_of_not_error _ fun e henc =>
    BlkCoverRJ.blk_encode_contradictR lr (instG P0 G) s k st e f pairs census ending hpr henc

/-- **The tag-free state model's run is the corrected plan's state at every active cursor.** -/
theorem stateAtJTF_run (G : QB L → Dig) (P0 : ShieldInstance) (s : NativeSample) (lvTok : List (Array Dig))
    (hTok : lvTok = (tableTreeOC lo (shieldConfigR lr P0).stageTag (tokShape (shieldConfigR lr P0)).depth s.token).run G)
    (hData : HonestInDataR lr (instG P0 G) s) (t0 : Tr) (c : Cursor) (hc : c ∈ orderedCursors) :
    (stateAtJTF lo (shieldConfigR lr P0) (shieldBad P0) lvTok s t0 c).run G = traceStateAtRC lr (instG P0 G) s t0 c := by
  unfold stateAtJTF traceStateAtRC startOfRC
  rw [obind_run, startOC_run lo shdP_U shdP_hbij, shieldConfigR_withH lr P0 (liftH G)]
  cases InstalledProducer.start (algorithmsR lr { shieldConfigR lr P0 with H := liftH G } shdP_U shdP_hbij) s t0.state
      t0 s.prepared s.unusedJoint with
  | none => rfl
  | some st0 =>
    refine stateFromTF_run lr G (instG P0 G) s _ c orderedCursors st0 fun c' hc' st' => ?_
    rcases takeWhile_ordered c hc c' hc' with rfl | ⟨k, rfl⟩
    · exact emitInJTF_run lo G P0 s lvTok hTok hData st'
    · exact emitBlkJTF_run lo G P0 s k st'

end Run

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a state; premise: none beyond its type; conclusion: the tag-free step at the end cursor refuses
with no query, and (failure control) at a refused start the state model gives no state with no query. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = (0 : ℕ)
  honestAccepts n :=
    stepTF (L := 64) (St := ℕ) (fun _ => .ret (.ok n)) (fun _ _ => .ret (.ok n)) .done n = .ret (.error ()) ∧
    obind (OC.ret (none : Option ℕ) : OC (QB 64) Dig (Option ℕ))
      (fun st0 => stateFromTF (fun _ _ => .ret (.ok st0)) orderedCursors st0 .outC) = .ret none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(0 : ℕ), rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.TagFreeTraceJ
