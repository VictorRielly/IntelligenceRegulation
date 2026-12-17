/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-anc1: **the census replay `Rb`** (the verifier's pass to the
joint anchor), the replaying component of `SBXz.hLaterJ_ASLZ` at the census.

* **`RbC PreOC kJ J b`**: `PreOC b` (the replay of the run to the outer transcript `tr2`, the decoded root, the wide
  claims' sites and the joint frame), then `FirstJointJCov.bindJointOC kJ J 54 tr2 root sites` (the outer bind chain
  to the anchor, the draws and the child's eight header absorbs); it returns the prover's output `b` with both results,
  so the census window's heads are a function of the replay's output;
* `RbC_fst` (the output keeps `b`), **`RbC_bounded`** (`qPre + 1200` queries: `PreOC`'s budget and
  `bindJointOC_bounded`), `RbC_run_none` / `RbC_run_some` (the run, one-sided).

No premise carries a conclusion. No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the replay that refuses at once (`PreOC := fun _ => ret none`) the
census replay asks no query and returns `(b, none)`; failure control: it never returns `some` there.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (bindJointOC bindJointOC_bounded)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)

section Rb

variable {L : ℕ} {σ : Type}

/-- The replay's result: the run's replay to `tr2` (transcript, decoded root, sites, joint frame) and the bind's. -/
abbrev RbOut := Option ((Tr × Dig × List SiteJ × LaterP) × Option (Tr × Tr × List Fp2))

/-- **The census replay**: `PreOC b`, then the outer bind to the anchor (with the child's header absorbs) on its
transcript, root and sites; the prover's output `b` is kept. -/
def RbC (PreOC : σ × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (kJ : Dig)
    (J : JointGeo) (b : σ × List (List UInt8)) : OC (QB L) Dig ((σ × List (List UInt8)) × RbOut) :=
  (PreOC b).bind fun r =>
    match r with
    | none => OC.ret (b, none)
    | some x => (bindJointOC (L := L) kJ J 54 x.1 x.2.1 x.2.2.1).bind fun y => OC.ret (b, some (x, y))

variable (PreOC : σ × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (kJ : Dig)
  (J : JointGeo)

/-- **The census replay asks at most `qPre + 1200` questions.** -/
theorem RbC_bounded (qPre : ℕ) (hPre : ∀ b, (PreOC b).Bounded qPre) (b : σ × List (List UInt8)) :
    (RbC PreOC kJ J b).Bounded (qPre + 1200) := by
  unfold RbC
  refine (hPre b).bind (q := 1200) (fun r => ?_)
  rcases r with _ | x
  · trivial
  · have h := (bindJointOC_bounded (L := L) kJ J 54 x.1 x.2.1 x.2.2.1).bind (q := 0)
      (k := fun y => OC.ret (b, some (x, y))) (fun _ => trivial)
    exact h

/-- The census replay's output keeps the prover's output. -/
theorem RbC_fst (b : σ × List (List UInt8)) (G : QB L → Dig) : ((RbC PreOC kJ J b).run G).1 = b := by
  unfold RbC
  rw [OC.run_bind]
  rcases ((PreOC b).run G) with _ | x
  · rfl
  · dsimp only
    rw [OC.run_bind]
    rfl

/-- The census replay when the run's replay refuses. -/
theorem RbC_run_none (b : σ × List (List UInt8)) (G : QB L → Dig) (h : (PreOC b).run G = none) :
    (RbC PreOC kJ J b).run G = (b, none) := by
  unfold RbC
  rw [OC.run_bind, h]
  rfl

/-- The census replay when the run's replay returns `x`: the bind's result at `x`. -/
theorem RbC_run_some (b : σ × List (List UInt8)) (G : QB L → Dig) (x : Tr × Dig × List SiteJ × LaterP)
    (h : (PreOC b).run G = some x) :
    (RbC PreOC kJ J b).run G = (b, some (x, (bindJointOC (L := L) kJ J 54 x.1 x.2.1 x.2.2.1).run G)) := by
  unfold RbC
  rw [OC.run_bind, h]
  dsimp only
  rw [OC.run_bind]
  rfl

end Rb

/-- The refusing replay. -/
def pre0 : Unit × List (List UInt8) → OC (QB 64) Dig (Option (Tr × Dig × List SiteJ × LaterP)) := fun _ => OC.ret none

/-- The component's non-vacuity (gate convention): at the replay that refuses at once, the census replay asks no
question (`Bounded 0`) and returns `(b, none)`; failure control: its result is never `some`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises _ := ∀ b, (pre0 b).Bounded 0
  honestAccepts d := ∀ (b : Unit × List (List UInt8)) (G : QB 64 → Dig),
    (RbC pre0 d shield3bOutJointGeo b).Bounded 1200 ∧ (RbC pre0 d shield3bOutJointGeo b).run G = (b, none)
      ∧ ∀ x, ((RbC pre0 d shield3bOutJointGeo b).run G).2 ≠ some x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨zeroDig, fun _ => trivial, fun b G => ⟨?_, ?_, ?_⟩⟩
  · exact (RbC_bounded pre0 _ _ 0 (fun _ => trivial) b).mono (by omega)
  · exact RbC_run_none pre0 _ _ b G rfl
  · intro x
    rw [RbC_run_none pre0 _ _ b G rfl]
    simp

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb
