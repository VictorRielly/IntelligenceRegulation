/-
Profile J (`w16b6j-dev-v1`), the extraction term's far case: **its `CloseIn` body is the J7 lane's `StgClJ.CloseInJ`.**

* **`jfxFarEv_iff`**: `FarBndJ.jfxFarEv … A G` is `RunAcc ∧ ¬ StgClJ.CloseInJ … (A.runLog G).2` (`Iff.rfl`);
* `jfxFarEv_eq`: the same as an equation of predicates (`rfl`), so `FarBndJ.jfx_far_bndIH` reads as
  `Pr[RunAcc ∧ ¬ CloseInJ (the stage prover's log)] ≤ u126 q 655,361`, the form `StgClJ.prH_split_cl`'s `b` asks for.

No premises beyond the event's parameters.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `FarBndJ`'s (the bound is below `1` at `q = 2^64`, the not-close conjunct
has a concrete member).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarBndJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StgClJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FarClJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarBndJ (jfxFarEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StgClJ (CloseInJ)
open scoped ENNReal

section Ev

variable {L : ℕ} {Sg : ZK60.J.Sig}

/-- **THE FAR CASE'S `CloseIn` IS `CloseInJ`** at the prover's log (`Iff.rfl`). -/
theorem jfxFarEv_iff (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {Hdr : Type} (s : ClsStmt Hdr)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) {α : Type} (A : OC (QB L) Dig α) (G : QB L → Dig) :
    jfxFarEv tag h64 key domain hs hL s E R B I BT JT l segs A G
      ↔ RunAcc E R B I BT JT l segs G ∧ ¬ CloseInJ Hdr tag L h64 key domain hs hL s (A.runLog G).2 :=
  Iff.rfl

/-- The event as a predicate equals the `CloseInJ` form (for rewriting under `prH`). -/
theorem jfxFarEv_eq (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {Hdr : Type} (s : ClsStmt Hdr)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) {α : Type} (A : OC (QB L) Dig α) :
    jfxFarEv tag h64 key domain hs hL s E R B I BT JT l segs A
      = fun G => RunAcc E R B I BT JT l segs G ∧ ¬ CloseInJ Hdr tag L h64 key domain hs hL s (A.runLog G).2 :=
  rfl

end Ev

/-! ## Non-vacuity -/

/-- The component's non-vacuity: `FarBndJ`'s. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := FarBndJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := FarBndJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.FarClJ
