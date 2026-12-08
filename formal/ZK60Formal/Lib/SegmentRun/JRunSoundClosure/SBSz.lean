/-
Profile J v2 (D109), lane J7b, satisfiability of `SBCz.J7CenOpZ`'s census-replay fields at S (the public part).

* **`hfitC_S`**: `J7CenOpZ.hfitC` at S's joint geometry `shield3bOutJointGeo`: the eight header operations of
  `jointChildOps kJ key shield3bOutJointGeo root t` are absorbs fitting `48 + |l| + |x| ≤ L` for every `384 ≤ L`
  (`FirstJointJCov.jointChildOps_bounds`), whatever the joint key, outer key, root and transcript;
* **`h8_of_h9`**: `9 ≤ a2` gives the window start `a2 - 1 ≥ 8` that `SBNs.hposC` needs.

No premise carries a conclusion (`384 ≤ L` is public: `2^20 ≤ Lq` at S). No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 384` the header's first operation is an absorb that fits
(a concrete member); failure control: at `L = 0` it does not fit.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCz
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBSz

open ZK60 ZK60.Sound ZK60.Exec ZK60.J
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (jointChildOps jointChildOps_bounds)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)

/-- **`J7CenOpZ.hfitC` AT S**: every header operation of the census child at S's joint geometry is an absorb fitting
`L` (`384 ≤ L`). -/
theorem hfitC_S {L : ℕ} (hL384 : 384 ≤ L) (kJ : Dig) :
    ∀ (key' root : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key' shield3bOutJointGeo root t,
      ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L := by
  intro key' root t op hop
  have hb := jointChildOps_bounds hL384 kJ key' shield3bOutJointGeo rfl root t op hop
  cases op with
  | absorb l x => exact ⟨l, x, rfl, hb.2.2⟩
  | squeeze => simp [jointChildOps] at hop

/-- `9 ≤ a2` gives the census window start `a2 - 1 ≥ 8`. -/
theorem h8_of_h9 {a2 : ℕ} (h : 9 ≤ a2) : 8 ≤ a2 - 1 := by omega

/-- The header's first operation fits at `L`. -/
def firstFits (L : ℕ) : Prop :=
  ∃ l x, (jointChildOps zeroDig zeroDig shield3bOutJointGeo zeroDig (Tr.mk zeroDig 0 none)).head? = some (Op.absorb l x)
    ∧ 48 + l.length + x.length ≤ L

/-- Honest: at `L = 384` the first header operation is an absorb that fits; control: at `L = 0` it does not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := L = 384
  honestAccepts L := firstFits L ∧ ¬ firstFits 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(384 : ℕ), rfl, ⟨_, _, rfl, by decide +kernel⟩, ?_⟩
  rintro ⟨l, x, h, hle⟩
  simp only [jointChildOps, List.head?_cons, Option.some.injEq, Op.absorb.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp at hle

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBSz
