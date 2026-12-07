/-
The shared query-log model of the honest prover, part 35: the start state and the trace.

* **`startOC`** (`InstalledProducer.start` at the native witness algorithms: the joint source commitment ONCE, on the
  prepared pairs and the filler, then the fresh IN-C state) with **`startOC_run`** and `startOC_bounded`;
* **`traceOC`** (the start, then the deployed driver from it) with **`traceOC_run`**: its run is
  `LeafRuleRunC.traceRC lr` at `{C with H := liftH G}` (the corrected trace the deployed protocol uses) when the
  stage checks are the rule's and `lvTok` is the token table's tree; `traceOC_bounded` (`startB + driveJB`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the start's budget is the joint source tree's (`startB_eq`, a closed
count), and a refused joint commitment gives no start state (`ncStart_none`, the failure control).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLDriveB

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLTrace

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (jointCommitOC jointCommitOC_run jointCommitOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (tokShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLAttach (driveJOC driveJOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLDriveB (driveJB driveJOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (jointCommitR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR driveR LocalReadyR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (planRC traceRC)

/-! ## 1. The start state -/

section Start

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **The start by queries**: the joint source commitment once, then the fresh IN-C state. -/
def startOC (C : NativeConfig) (s : NativeSample) (binding : Dig) (t : Tr) (p : PreparedPairSource)
    (filler : Fin pairFillerCount → Fp) : OC (QB L) Dig (Option (WireRun.RunState Committed)) :=
  (jointCommitOC lo C.towerTags C.jointKey C.nttLog s.joint (p.filled filler)).bind fun r =>
    .ret (r.map fun src => Bookends.freshJState binding t ⟨src, src.oracle.root, p, filler⟩)

theorem algorithmsR_commit {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (C : NativeConfig) (s : NativeSample) :
    (algorithmsR lr C U hbij).commit s = jointCommitR lr C.H C.towerTags C.jointKey C.nttLog s.joint := by
  simp only [algorithmsR]

/-- **The start's run is `InstalledProducer.start` at the native algorithms.** -/
theorem startOC_run {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (G : QB L → Dig) (C : NativeConfig) (s : NativeSample)
    (binding : Dig) (t : Tr) (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp) :
    (startOC lo C s binding t p filler).run G
      = InstalledProducer.start (algorithmsR lr { C with H := liftH G } U hbij) s binding t p filler := by
  unfold startOC InstalledProducer.start InstalledProducer.startWithCommit Bookends.sealJSource
  simp only [algorithmsR_commit, QLAttach.algorithmsR_sourceRoot]
  rw [OC.run_bind, jointCommitOC_run]
  cases jointCommitR lr (liftH G) C.towerTags C.jointKey C.nttLog s.joint (p.filled filler) with
  | none => rfl
  | some src => rfl

/-- The start's budget: the joint source tree. -/
def startB (bd : ℕ) (C : NativeConfig) : ℕ :=
  (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.domain * bd +
    (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.domain + 0

theorem startOC_bounded (C : NativeConfig) (s : NativeSample) (binding : Dig) (t : Tr) (p : PreparedPairSource)
    (filler : Fin pairFillerCount → Fp) : (startOC lo C s binding t p filler).Bounded (startB lo.bd C) :=
  OC.Bounded.bind (jointCommitOC_bounded lo _ _ _ _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

end Start

/-! ## 2. The trace -/

section Trace

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The trace by queries**: the start, then the deployed driver from it. -/
noncomputable def traceOC (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig))
    (lr' q elr eq lrO qO : ℕ) (s : NativeSample) (statementStart : Tr) :
    OC (QB L) Dig (Option (Trace (WireRun.RunState Committed) Frame)) :=
  (startOC lo C s statementStart.state statementStart s.prepared s.unusedJoint).bind fun o =>
    match o with
    | none => .ret none
    | some st => (driveJOC lo U hbij C bad lvTok lr' q elr eq lrO qO s st).bind fun tr => .ret (some tr)

/-- **The trace's run is the corrected deployed trace `traceRC lr`** at `{C with H := liftH G}`. -/
theorem traceOC_run (G : QB L → Dig) (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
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
    (hTok : lvTok = (tableTreeOC lo C.stageTag (tokShape C).depth s.token).run G) (statementStart : Tr) :
    (traceOC lo U hbij C bad lvTok lr' q elr eq lrO qO s statementStart).run G
      = traceRC lr { C with H := liftH G } U hbij bad Lr s statementStart := by
  unfold traceOC traceRC LeafRuleRunC.produceTraceRC
  rw [OC.run_bind, startOC_run lo U hbij]
  cases InstalledProducer.start (algorithmsR lr { C with H := liftH G } U hbij) s statementStart.state statementStart
      s.prepared s.unusedJoint with
  | none => rfl
  | some st =>
    show (OC.bind _ _).run G = _
    rw [OC.run_bind, driveJOC_run lo U hbij G C bad lr' q elr eq lrO qO hMb hMi hPi hEi hMo hPo Lr s lvTok hTok st]
    rfl

/-- **The trace's budget**: the start, then the driver. -/
theorem traceOC_bounded (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig))
    (lr' q elr eq lrO qO : ℕ) (s : NativeSample) (iA iH iT oA oH : ℕ)
    (hiA : s.input.a.rows.length ≤ iA) (hiH : ∀ ch, (s.input.h ch).rows.length ≤ iH)
    (hiT : s.token.rows.length ≤ iT) (hoA : s.output.a.rows.length ≤ oA) (hoH : ∀ ch, (s.output.h ch).rows.length ≤ oH)
    (statementStart : Tr) :
    (traceOC lo U hbij C bad lvTok lr' q elr eq lrO qO s statementStart).Bounded
      (startB lo.bd C + (driveJB lo.bd C iA iH iT oA oH lr' q elr eq lrO qO + 0)) := by
  unfold traceOC
  refine OC.Bounded.bind (startOC_bounded lo C s _ _ _ _) fun o => ?_
  rcases o with _ | st
  · exact ret_bounded (I := QB L) (O := Dig) _ _
  · exact OC.Bounded.bind (driveJOC_bounded lo U hbij C bad lvTok lr' q elr eq lrO qO s iA iH iT oA oH hiA hiH hiT
      hoA hoH st) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

end Trace

/-! ## 3. Non-vacuity -/

section NonVac

/-- **The start's budget is the joint source tree's**, a count closed in the configuration. -/
theorem startB_eq (bd : ℕ) (C : NativeConfig) :
    startB bd C = OutWire.shield3bOutJointGeo.src.domain * bd + OutWire.shield3bOutJointGeo.src.domain + 0 := rfl

/-- **Failure fixture**: a refused joint commitment gives no start state, whatever the oracle. -/
theorem ncStart_none (binding : Dig) (t : Tr) (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp) :
    (OC.ret (none : Option Committed) : OC (QB 64) Dig (Option Committed)).bind
      (fun r => .ret (r.map fun src => Bookends.freshJState binding t ⟨src, src.oracle.root, p, filler⟩))
      = .ret none := rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises bd := bd = 1
  honestAccepts bd := (∀ C : NativeConfig, startB bd C
      = OutWire.shield3bOutJointGeo.src.domain * bd + OutWire.shield3bOutJointGeo.src.domain + 0)
    ∧ ∀ (binding : Dig) (t : Tr) (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp),
      (OC.ret (none : Option Committed) : OC (QB 64) Dig (Option Committed)).bind
        (fun r => .ret (r.map fun src => Bookends.freshJState binding t ⟨src, src.oracle.root, p, filler⟩))
        = .ret none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), rfl, fun C => startB_eq 1 C, ncStart_none⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLTrace
