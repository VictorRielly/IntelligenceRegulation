/-
The shared query-log model of the honest prover, part 34: the driver's budget.

* `runTraceOC_bounded` (the trace asks at most the sum of its steps' budgets), `planStepOC_bounded` (`curB`),
  `driveOC_bounded`;
* the attachment's budget on projected claims: `projectWide_shape` (a projected claim list has `sites` claims of three
  terms each), `bindJB_projected` (`bindJB` is then `bindJBn sites`), `attachOC_bounded` (`attachB`);
* **`driveJOC_bounded`**: the deployed driver asks at most `driveJB` queries on every input and answer, when the stage
  tables have at most the given row counts; `driveJOC_shield_bounded`: at the deployed configuration and the honest
  sample, at the exported row counts (`QLJInst.jRows`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the empty trace asks nothing (`ncTrace_bounded0`), and `bindJBn` grows with
the site count (`ncBindJBn`, so a projection with more sites would need more queries: the failure control).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLJInst
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLEmitB
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLBlockC

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLDriveB

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (Role SiteJ JointCfg)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape (classifySpecP)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.ShieldSample (fromAdmissible Draws)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLDrive (schedStepOC runTraceOC planStepOC driveOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerB (produceJointTowerOC_bounded jointPB)
open ZK60.Lib.SegmentRun.JPrivacy.QLJoint (bindJB jointVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLAttach (attachOC emitInJ emitBlkJ emitOutJ driveJOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLStageB (incSB incStageOC_bounded outcSB outcStageOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlockC (blockSB blockStageOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmitB (wgB poB emitJInOC_bounded emitBlockOC_bounded emitJOutOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (siteAbsOps siteAbsOps_length)

/-! ## 1. The trace and the driver -/

section Trace

variable {L : ℕ} {Owner : Type}

/-- **The trace asks at most the sum of its steps' budgets.** -/
theorem runTraceOC_bounded :
    ∀ (steps : List (State Owner → OC (QB L) Dig (Except Unit (State Owner × Frame)))) (bs : List ℕ),
      List.Forall₂ (fun a b => ∀ st, (a st).Bounded b) steps bs → ∀ s, (runTraceOC steps s).Bounded bs.sum
  | [], [], _, s => trivial
  | a :: as, b :: bs, .cons h hs, s => by
    have hb : (runTraceOC (a :: as) s).Bounded (b + (bs.sum + 0)) := by
      rw [runTraceOC]
      refine OC.Bounded.bind (h s) fun r => ?_
      rcases r with e | ⟨t, f⟩
      · exact ret_bounded (I := QB L) (O := Dig) _ _
      · exact OC.Bounded.bind (runTraceOC_bounded as bs hs t) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0
    exact hb.mono (by rw [List.sum_cons, Nat.add_zero])

/-- One cursor's budget from the three emitters' budgets. -/
def curB (bIn : ℕ) (bBlk : Fin blocks → ℕ) (bOut : ℕ) : Cursor → ℕ
  | .inC => bIn + 0
  | .block k => bBlk k + 0
  | .outC => bOut + 0
  | .done => 0

variable {Ω Source Wide : Type}

theorem planStepOC_bounded (emitIn : Ω → State (Bookends.Owner Source) →
      OC (QB L) Dig (Except String (State (Bookends.Owner Source) × Frame)))
    (emitBlk : Ω → Fin blocks → WireRun.RunState Source →
      OC (QB L) Dig (Except String (WireRun.RunState Source × Frame)))
    (emitOut : Ω → WireRun.RunState Source → OC (QB L) Dig (Except String (Bookends.FinalOut Source Wide)))
    (ω : Ω) (bIn : ℕ) (bBlk : Fin blocks → ℕ) (bOut : ℕ) (hIn : ∀ s, (emitIn ω s).Bounded bIn)
    (hBlk : ∀ k s, (emitBlk ω k s).Bounded (bBlk k)) (hOut : ∀ s, (emitOut ω s).Bounded bOut)
    (c : Cursor) (s : WireRun.RunState Source) :
    (planStepOC emitIn emitBlk emitOut c ω s).Bounded (curB bIn bBlk bOut c) := by
  unfold planStepOC curB
  cases c with
  | inC => exact OC.Bounded.bind (hIn s) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0
  | block k => exact OC.Bounded.bind (hBlk k s) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0
  | outC => exact OC.Bounded.bind (hOut s) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0
  | done => trivial

/-- **The driver asks at most the sum of the cursors' budgets.** -/
theorem driveOC_bounded (emitIn : Ω → State (Bookends.Owner Source) →
      OC (QB L) Dig (Except String (State (Bookends.Owner Source) × Frame)))
    (emitBlk : Ω → Fin blocks → WireRun.RunState Source →
      OC (QB L) Dig (Except String (WireRun.RunState Source × Frame)))
    (emitOut : Ω → WireRun.RunState Source → OC (QB L) Dig (Except String (Bookends.FinalOut Source Wide)))
    (ω : Ω) (cB : Cursor → ℕ) (h : ∀ c s, (planStepOC emitIn emitBlk emitOut c ω s).Bounded (cB c))
    (start : WireRun.RunState Source) :
    (driveOC emitIn emitBlk emitOut ω start).Bounded ((orderedCursors.map fun c => cB c + 0).sum) := by
  unfold driveOC
  refine runTraceOC_bounded _ _ ?_ start
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun c _ st => ?_
  unfold schedStepOC
  split
  · exact OC.Bounded.bind (h c st) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0
  · trivial

end Trace

/-! ## 2. The attachment's budget on projected claims -/

section Attach

/-- `bindJB` at `n` projected sites (three terms each). -/
def bindJBn (n : ℕ) : ℕ := (2 + 21 * n) + (n + 9)

theorem projectWide_shape (c : Census) (w : List SiteJ) (h : WideExec.projectWide c = some w) :
    w.length = sites ∧ ∀ x ∈ w, x.terms.length = 3 := by
  unfold WideExec.projectWide at h
  split at h
  · rename_i hc
    cases h
    refine ⟨by rw [List.length_map]; exact hc.1, fun x hx => ?_⟩
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    rfl
  · cases h

theorem zipIdx_siteAbs_len (w : List SiteJ) (hw : ∀ x ∈ w, x.terms.length = 3) :
    ∀ n, ((w.zipIdx n).flatMap fun x => siteAbsOps x.2 x.1).length = 21 * w.length := by
  induction w with
  | nil => intro n; rfl
  | cons a l ih =>
    intro n
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, siteAbsOps_length,
      hw a (List.mem_cons_self ..), ih (fun x hx => hw x (List.mem_cons_of_mem a hx)) (n + 1), List.length_cons]
    omega

theorem bindJB_projected (c : Census) (w : List SiteJ) (h : WideExec.projectWide c = some w) :
    bindJB w = bindJBn sites := by
  obtain ⟨hl, ht⟩ := projectWide_shape c w h
  unfold bindJB bindJBn
  rw [zipIdx_siteAbs_len w ht 0, hl]

/-- The joint verifier's budget at `n` projected sites. -/
def jointVBn (bd : ℕ) (C : JointCfg) (n : ℕ) : ℕ :=
  bindJBn n + (QLJoint.firstJB bd C.geo.src + (QLAuth.chainB bd C.geo.later + (2 + 0)))

/-- **The attachment's budget** (the producer's joint tower at `sites` projected claims). -/
def attachB (bd : ℕ) (C : JointCfg) : ℕ :=
  bindJBn sites + ((3 + 4 * C.geo.src.rowVars) + ((C.geo.later.w2.domain * bd + C.geo.later.w2.domain)
    + (1 + (C.geo.src.checks + (QLJoint.firstJB bd C.geo.src + (QLTowerP.suffixPB bd C.geo.later
    + (jointVBn bd C sites + 0)))))))

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

theorem attachOC_bounded (C : NativeConfig) (s : NativeSample) (src : Committed) (c : Census) (w : List SiteJ)
    (t : Tr) (h : WideExec.projectWide c = some w) :
    (attachOC lo C s src w t).Bounded (attachB lo.bd (InstalledProducer.attachmentCfg C.jointKey C.nttLog)) := by
  have hb := produceJointTowerOC_bounded lo C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog) src w t
    s.joint.switch
  refine hb.mono (le_of_eq ?_)
  unfold jointPB jointVB attachB jointVBn
  rw [bindJB_projected c w h]

end Attach

/-! ## 3. The deployed driver's budget -/

section DriveJ

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- The deployed IN-C emitter's budget. -/
def inJB (bd : ℕ) (C : NativeConfig) (nA nH nTok lr' q elr eq : ℕ) : ℕ :=
  (2 + (2 + 0)) + (incSB bd C nA nH nTok lr' q elr eq + (2 + ((wgB bd (InWire.jInStageGeom C.input) [0, 1, 2, 3] + 0)
    + 0)))

/-- The deployed block emitter's budget at block `k`. -/
def blkJB (bd : ℕ) (C : NativeConfig) (k : Fin blocks) : ℕ :=
  2 + (2 + (blockSB bd C k + (2 + ((((bd + (BlockWire.maskColumns (C.middle k).geom).depth) *
    (BlockWire.maskColumns (C.middle k).geom).count + 0) + 0) + 0))))

/-- The deployed OUT-C emitter's budget. -/
def outJB (bd : ℕ) (C : NativeConfig) (nA nH lrO qO : ℕ) : ℕ :=
  outcSB bd C nA nH lrO qO + (0 + ((attachB bd (InstalledProducer.attachmentCfg C.jointKey C.nttLog) + 0) +
    (2 + (2 + ((poB bd (OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) 0 +
    (poB bd (OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) 1 +
    (poB bd (OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) 2 + 0))) + 0)))))

/-- **The deployed driver's budget**: the sum over the 28 cursors. -/
def driveJB (bd : ℕ) (C : NativeConfig) (iA iH iT oA oH lr' q elr eq lrO qO : ℕ) : ℕ :=
  (orderedCursors.map fun c => curB (inJB bd C iA iH iT lr' q elr eq) (blkJB bd C) (outJB bd C oA oH lrO qO) c + 0).sum

/-- **The deployed driver asks at most `driveJB` queries**, on every input and answer, when the stage tables have at
most the given row counts. -/
theorem driveJOC_bounded (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig))
    (lr' q elr eq lrO qO : ℕ) (s : NativeSample) (iA iH iT oA oH : ℕ)
    (hiA : s.input.a.rows.length ≤ iA) (hiH : ∀ ch, (s.input.h ch).rows.length ≤ iH)
    (hiT : s.token.rows.length ≤ iT) (hoA : s.output.a.rows.length ≤ oA) (hoH : ∀ ch, (s.output.h ch).rows.length ≤ oH)
    (start : WireRun.RunState Committed) :
    (driveJOC lo U hbij C bad lvTok lr' q elr eq lrO qO s start).Bounded
      (driveJB lo.bd C iA iH iT oA oH lr' q elr eq lrO qO) := by
  unfold driveJOC driveJB
  refine driveOC_bounded _ _ _ s _ (fun c st => planStepOC_bounded _ _ _ s _ _ _ (fun st' => ?_) (fun k st' => ?_)
    (fun st' => ?_) c st) start
  · exact emitJInOC_bounded lo _ _ _ _ _ (fun st'' => incStageOC_bounded lo U hbij C s lvTok lr' q elr eq iA iH iT hiA
      hiH hiT st'') st'
  · exact emitBlockOC_bounded lo _ _ _ _ _ (blockSB lo.bd C) (fun k' st'' => blockStageOC_bounded lo U hbij C bad s k'
      st'') k st'
  · exact emitJOutOC_bounded lo _ _ _ _ _ _ (fun src c w t hw => attachOC_bounded lo C s src c w t hw) _ _
      (fun st'' => outcStageOC_bounded lo U hbij C s lrO qO oA oH hoA hoH st'') st'

/-- **At J and the honest sample**: the deployed driver at the exported row counts. -/
theorem driveJOC_shield_bounded (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hW : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : Draws)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig)) (start : WireRun.RunState Committed) :
    (driveJOC lo U hbij (shieldConfigR lr P) bad lvTok 2 256 3 256 2 256 (fromAdmissible P hR hW hIn hOut tok hv d)
      start).Bounded (driveJB lo.bd (shieldConfigR lr P) 41 76 6 76 38 2 256 3 256 2 256) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := QLJInst.jRows P hR hW hIn hOut tok hv d
  exact driveJOC_bounded lo U hbij _ bad lvTok 2 256 3 256 2 256 _ 41 76 6 76 38 h1 h2 h3 h4 h5 start

end DriveJ

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Fixture**: the empty trace asks nothing. -/
theorem ncTrace_bounded0 (s : State Unit) : (runTraceOC (L := 64) [] s).Bounded 0 :=
  runTraceOC_bounded [] [] .nil s

/-- **Failure control**: `bindJBn` grows with the site count. -/
theorem ncBindJBn (n : ℕ) : bindJBn n < bindJBn (n + 1) := by
  unfold bindJBn
  omega

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = sites
  honestAccepts n := bindJBn n < bindJBn (n + 1) ∧ ∀ s : State Unit, (runTraceOC (L := 64) [] s).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨sites, rfl, ncBindJBn sites, ncTrace_bounded0⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLDriveB
