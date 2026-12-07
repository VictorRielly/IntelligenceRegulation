/-
The shared query-log model of the honest prover, part 30: the attachment computation, and the driver at the deployed
plan.

* `produceJointTowerR_verified` (rule-`lr` twin of `OutEncodeHonest.produceJointTower_verified`): the joint tower
  prover returns only bytes that the joint verifier accepts from the same transcript, root and sites, with the ending
  it returns;
* `attachVerifiedR_algR`: at the native witness algorithms the attachment IS the producer's own joint tower (the second
  verification repeats the producer's last step, so it is not run again);
* **`attachOC`** (one `produceJointTowerOC` call) with **`attachOC_run`** (= `attachVerifiedR lr` at
  `algorithmsR lr {C with H := liftH G}`);
* `planStepOC_at`/`driveOC_at`: the driver's run lemma with the emitter premises at ONE sample (the stored token levels
  belong to that sample);
* the deployed emitters `emitInJ`, `emitBlkJ`, `emitOutJ`, **`driveJOC`** with **`driveJOC_run`**: its run is
  `driveR lr (planRC lr {C with H := liftH G} U hbij bad) Lr s start` when the stage checks are the rule's (premises
  `hMb`, `hMi`, `hPi`, `hEi`, `hMo`, `hPo`) and `lvTok` is the token table's tree (`hTok`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the attachment with no claim site refuses with no query
(`ncAttach_nil`, failure fixture); `driveJOC_run` itself is the positive statement (every emitter premise is discharged
at J in part 32).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLEmitJOut
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLDrive

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLAttach

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (Role SiteJ JointCfg)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.ScheduledTrace (scheduledPart scheduledParts)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerB (produceJointTowerOC produceJointTowerOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (incStageOC incStageOC_run incRoots incOpen incSlotD tokShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLOutC (outcStageOC outcStageOC_run outRoots outOpen outSlotD)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (blockStageOC blockStageOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmit (emitJInOC emitJInOC_run emitBlockOC emitBlockOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmitJOut (emitJOutOC emitJOutOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLDrive (schedStepOC schedStepOC_run runTraceOC runTraceOC_run planStepOC driveOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule jointVerifyXR maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (produceJointTowerR jointOpenR pcsFromR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR attachVerifiedR driveR partR planStepR LocalReadyR
  emitJInR emitBlockR emitJOutR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (planRC ownedBlockProveRC)

/-! ## 1. The attachment is the producer's own joint tower -/

section Attach

private theorem qaObindSome {α β : Type} {x : Option α} {f : α → Option β} {y : β} (h : (x >>= f) = some y) :
    ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

/-- **The rule-`lr` joint tower prover returns only verified bytes** (its last step runs the joint verifier on the bytes
it returns, from the same transcript, root and sites, and returns that verifier's ending). -/
theorem produceJointTowerR_verified (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg)
    (src : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins) (bytes : List UInt8) (ending : Tr)
    (h : produceJointTowerR lr H tags C src claims outer coins = some (bytes, ending)) :
    jointVerifyXR lr H tags C outer src.oracle.root claims bytes = some ending := by
  unfold produceJointTowerR at h
  obtain ⟨_, -, h⟩ := qaObindSome h
  obtain ⟨⟨_, child, ws⟩, -, h⟩ := qaObindSome h
  dsimp only at h
  obtain ⟨⟨target, terms⟩, -, h⟩ := qaObindSome h
  dsimp only at h
  obtain ⟨coeff, -, h⟩ := qaObindSome h
  obtain ⟨⟨fold, s⟩, -, h⟩ := qaObindSome h
  dsimp only at h
  obtain ⟨w2, -, h⟩ := qaObindSome h
  obtain ⟨⟨positions, _⟩, -, h⟩ := qaObindSome h
  dsimp only at h
  obtain ⟨columns, -, h⟩ := qaObindSome h
  obtain ⟨b2, -, h⟩ := qaObindSome h
  obtain ⟨⟨tail, _⟩, -, h⟩ := qaObindSome h
  dsimp only at h
  obtain ⟨e, hv, h⟩ := qaObindSome h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact hv

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

theorem algorithmsR_jointOpen (lr : LeafRule) (C : NativeConfig) (s : NativeSample) :
    (algorithmsR lr C U hbij).jointOpen s = jointOpenR lr C.H C.towerTags C.jointKey C.nttLog s.joint := rfl

theorem algorithmsR_sourceRoot (lr : LeafRule) (C : NativeConfig) (src : Committed) :
    (algorithmsR lr C U hbij).sourceRoot src = src.oracle.root := rfl

/-- **At the native witness algorithms the attachment is the producer's own joint tower.** -/
theorem attachVerifiedR_algR (lr : LeafRule) (C : NativeConfig) (s : NativeSample) (src : Committed)
    (w : List SiteJ) (t : Tr) :
    attachVerifiedR lr (algorithmsR lr C U hbij) C.H C.towerTags C.jointKey C.nttLog s src w t
      = produceJointTowerR lr C.H C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog) src w t
          s.joint.switch := by
  unfold attachVerifiedR
  rw [algorithmsR_jointOpen, algorithmsR_sourceRoot]
  unfold jointOpenR
  cases hp : produceJointTowerR lr C.H C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog) src w t
      s.joint.switch with
  | none => rfl
  | some be =>
    obtain ⟨b, e⟩ := be
    have hv := produceJointTowerR_verified lr C.H C.towerTags _ src w t _ b e hp
    show (jointVerifyXR lr C.H C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog) t src.oracle.root w b
      >>= fun ended => some (b, ended)) = some (b, e)
    rw [hv]
    rfl

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **The attachment by queries**: the producer's joint tower, once (its own last step is the attachment's verify). -/
def attachOC (C : NativeConfig) (s : NativeSample) (src : Committed) (w : List SiteJ) (t : Tr) :
    OC (QB L) Dig (Option (List UInt8 × Tr)) :=
  produceJointTowerOC lo C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog) src w t s.joint.switch

/-- **The attachment's run is `attachVerifiedR lr` at the native algorithms**, on every input. -/
theorem attachOC_run (G : QB L → Dig) (C : NativeConfig) (s : NativeSample) (src : Committed) (w : List SiteJ)
    (t : Tr) :
    (attachOC lo C s src w t).run G
      = attachVerifiedR lr (algorithmsR lr { C with H := liftH G } U hbij) (liftH G) C.towerTags C.jointKey C.nttLog
          s src w t :=
  (produceJointTowerOC_run lo G _ _ src w t _).trans
    (attachVerifiedR_algR U hbij lr { C with H := liftH G } s src w t).symm

end Attach

/-! ## 2. The driver with its premises at one sample -/

section DriveAt

variable {lr : LeafRule} {L : ℕ} {Ω Source Wide Θ : Type}

theorem planStepOC_at (G : QB L → Dig) (P : WireRun.Plan Ω Source Wide)
    (emitIn : Ω → State (Bookends.Owner Source) →
      OC (QB L) Dig (Except String (State (Bookends.Owner Source) × Frame)))
    (emitBlk : Ω → Fin blocks → WireRun.RunState Source →
      OC (QB L) Dig (Except String (WireRun.RunState Source × Frame)))
    (emitOut : Ω → WireRun.RunState Source → OC (QB L) Dig (Except String (Bookends.FinalOut Source Wide)))
    (ω : Ω)
    (hIn : ∀ s, (emitIn ω s).run G = emitJInR lr P.H P.stmtD P.tag P.inGeom (P.makeIn ω) s)
    (hBlk : ∀ k s, (emitBlk ω k s).run G
      = emitBlockR lr P.H P.tag P.blockDigest P.blockGeom P.blockRev2 (P.makeBlock ω) k s)
    (hOut : ∀ s, (emitOut ω s).run G = emitJOutR lr P.H P.tag P.outGeom OutWire.shield3bOutJointGeo
      P.evalClaims (P.attach ω) (P.makeOut ω) s)
    (c : Cursor) (s : WireRun.RunState Source) :
    (planStepOC emitIn emitBlk emitOut c ω s).run G = planStepR lr P c ω s := by
  unfold planStepOC planStepR
  cases c with
  | inC => rw [OC.run_bind, hIn]; rfl
  | block k => rw [OC.run_bind, hBlk]; rfl
  | outC => rw [OC.run_bind, hOut]; rfl
  | done => rfl

/-- **The driver's run is `driveR lr P L ω start`** when the emitters run to the spine's at the ONE sample `ω`. -/
theorem driveOC_at (G : QB L → Dig) (P : WireRun.Plan Ω Source Wide) (Lr : ∀ c, LocalReadyR lr Θ P c)
    (emitIn : Ω → State (Bookends.Owner Source) →
      OC (QB L) Dig (Except String (State (Bookends.Owner Source) × Frame)))
    (emitBlk : Ω → Fin blocks → WireRun.RunState Source →
      OC (QB L) Dig (Except String (WireRun.RunState Source × Frame)))
    (emitOut : Ω → WireRun.RunState Source → OC (QB L) Dig (Except String (Bookends.FinalOut Source Wide)))
    (ω : Ω)
    (hIn : ∀ s, (emitIn ω s).run G = emitJInR lr P.H P.stmtD P.tag P.inGeom (P.makeIn ω) s)
    (hBlk : ∀ k s, (emitBlk ω k s).run G
      = emitBlockR lr P.H P.tag P.blockDigest P.blockGeom P.blockRev2 (P.makeBlock ω) k s)
    (hOut : ∀ s, (emitOut ω s).run G = emitJOutR lr P.H P.tag P.outGeom OutWire.shield3bOutJointGeo
      P.evalClaims (P.attach ω) (P.makeOut ω) s)
    (start : WireRun.RunState Source) :
    (driveOC emitIn emitBlk emitOut ω start).run G = driveR lr P Lr ω start := by
  unfold driveOC driveR scheduledParts
  refine runTraceOC_run G ω _ _ ?_ start
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun c _ st => ?_
  exact schedStepOC_run G c _ (partR lr P c (Lr c)) ω
    (fun s => planStepOC_at G P emitIn emitBlk emitOut ω hIn hBlk hOut c s) st

end DriveAt

/-! ## 3. The driver at the deployed plan -/

section DriveJ

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- The deployed IN-C emitter (the IN-C stage on the stored token levels `lvTok`). -/
noncomputable def emitInJ (C : NativeConfig) (lvTok : List (Array Dig)) (lr' q elr eq : ℕ) (s : NativeSample)
    (st : State (Bookends.Owner Committed)) :
    OC (QB L) Dig (Except String (State (Bookends.Owner Committed) × Frame)) :=
  emitJInOC lo C.statementDigest C.stageTag (InWire.jInStageGeom C.input) (incStageOC lo U hbij C s lvTok lr' q elr eq) st

/-- The deployed block emitter (the corrected block stage, refusal predicate `bad`). -/
noncomputable def emitBlkJ (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (k : Fin blocks) (st : WireRun.RunState Committed) :
    OC (QB L) Dig (Except String (WireRun.RunState Committed × Frame)) :=
  emitBlockOC lo C.stageTag C.blockDigest (fun k => (C.middle k).geom) (fun _ => true) (blockStageOC lo U hbij C bad s)
    k st

/-- The deployed OUT-C emitter (the OUT-C stage, then the attachment `attachOC`). -/
noncomputable def emitOutJ (C : NativeConfig) (lrO qO : ℕ) (s : NativeSample) (st : WireRun.RunState Committed) :
    OC (QB L) Dig (Except String (Bookends.FinalOut Committed (List SiteJ))) :=
  emitJOutOC lo C.stageTag (OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk)
    OutWire.shield3bOutJointGeo WideExec.projectWide (attachOC lo C s) (outcStageOC lo U hbij C s lrO qO) st

/-- **The deployed driver by queries** (the 28 scheduled steps at the deployed emitters). -/
noncomputable def driveJOC (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig))
    (lr' q elr eq lrO qO : ℕ) (s : NativeSample) (start : WireRun.RunState Committed) :
    OC (QB L) Dig (Trace (WireRun.RunState Committed) Frame) :=
  driveOC (fun ω => emitInJ lo U hbij C lvTok lr' q elr eq ω) (emitBlkJ lo U hbij C bad) (emitOutJ lo U hbij C lrO qO)
    s start

/-- **The deployed driver's run is `driveR lr` at the corrected deployed plan** (`planRC` at
`{C with H := liftH G}`), when the stage checks are the rule's and `lvTok` is the token table's tree. -/
theorem driveJOC_run (G : QB L → Dig) (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (lr' q elr eq lrO qO : ℕ)
    (hMb : ∀ k, (C.middle k).maskVerify = maskFieldR lr C.stageTag 23)
    (hMi : C.input.maskVerify = maskFieldR lr C.stageTag 4)
    (hPi : ∀ H cm root cl o t, C.input.pcsVerify H cm root cl o t = pcsAtR lr C.stageTag C.input.lay.logN lr' q H root
      (match cm with | .a => C.input.lay.aRows | _ => C.input.lay.hRows) cl o t)
    (hEi : ∀ H root cl o t, C.input.epVerify H root cl o t
      = pcsAtR lr C.stageTag C.input.pub.epLogN elr eq H root C.input.geo.epRows cl o t)
    (hMo : C.output.maskVerify = maskFieldR lr C.stageTag 8)
    (hPo : ∀ H cm root cl o t, C.output.pcsVerify H cm root cl o t = pcsAtR lr C.stageTag C.output.lay.logN lrO qO H
      root (match cm with | .a => C.output.lay.aRows | _ => C.output.lay.hRows) cl o t)
    {Θ : Type} (Lr : ∀ c, LocalReadyR lr Θ (planRC lr { C with H := liftH G } U hbij bad) c)
    (s : NativeSample) (lvTok : List (Array Dig))
    (hTok : lvTok = (tableTreeOC lo C.stageTag (tokShape C).depth s.token).run G)
    (start : WireRun.RunState Committed) :
    (driveJOC lo U hbij C bad lvTok lr' q elr eq lrO qO s start).run G
      = driveR lr (planRC lr { C with H := liftH G } U hbij bad) Lr s start := by
  unfold driveJOC
  refine driveOC_at G _ Lr _ _ _ s (fun st => ?_) (fun k st => ?_) (fun st => ?_) start
  · exact emitJInOC_run lo G _ _ _ _ _ (fun st' => incStageOC_run lo U hbij G C s lr' q elr eq hMi hPi hEi lvTok hTok st') st
  · exact emitBlockOC_run lo G _ _ _ _ _ _ (fun k' st' => blockStageOC_run lo U hbij G C hMb bad s k' st') k st
  · exact emitJOutOC_run lo G _ _ _ _ _ _ (fun src w t => attachOC_run U hbij lo G C s src w t) _ _
      (fun st' => outcStageOC_run lo U hbij G C s lrO qO hMo hPo st') st

end DriveJ

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Failure fixture**: the attachment with no claim site refuses, with no query. -/
theorem ncAttach_nil (C : NativeConfig) (s : NativeSample) (src : Committed) (t : Tr) (G0 : QB 256 → Dig) :
    (attachOC (lrV2OC (L := 256)) C s src [] t).run G0 = none
      ∧ (attachOC (lrV2OC (L := 256)) C s src [] t).Bounded 0 :=
  QLTowerB.ncJointTower_refuses _ _ src t _ G0

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List SiteJ
  premises w := w = []
  honestAccepts w := ∀ (C : NativeConfig) (s : NativeSample) (src : Committed) (t : Tr) (G0 : QB 256 → Dig),
    (attachOC (lrV2OC (L := 256)) C s src w t).run G0 = none ∧ (attachOC (lrV2OC (L := 256)) C s src w t).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[], rfl, fun C s src t G0 => ncAttach_nil C s src t G0⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLAttach
