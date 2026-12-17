/-
Profile J v2 (D109), the reduction lane, block D data (the coordinator's item 3b), part 1: **`msX` from the mask rows
and `hlin` by definition**.

The dry run's `hlin : ∀ k cu rt, MLin U (msX k cu rt) (Rm k cu rt) 512` asks that every functional read of `M` is the
sum, over its terms, of `mdot` on the decoded mask rows. Taking `msX` to BE that sum (`msXOf`) makes `hlin` hold for
every row table `Rm`, in particular for S's (the salted mask-row extraction, still to supply):

* **`msXOf U Rm`**, **`hlinOf`** (`rfl`).

No premise. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `K := GF`, `U := 0` and the zero rows, the empty term list reads `0`
(`MLin` holds at `msXOf`); failure control: the constant functional `1` is not linear on the zero rows (`MLin`
fails), so `hlin` is not automatic for an arbitrary `msX`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.CoverW16Unmask
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedMs

open ZK60 ZK60.Exec ZK60.Exec.Block
open ZK60.Circuit (GF)

section Ms

variable {K : Type} [Field K] [Algebra GF K] {C R : Type}

/-- **The mask functionals read linearly off the rows `Rm`** (width `512`). -/
noncomputable def msXOf (U : K) (Rm : ℕ → C → R → ℕ → ℕ → K) : ℕ → C → R → List (ℕ × List Fp2) → K :=
  fun k cu rt ts => (ts.map (mdot U (Rm k cu rt) 512)).sum

/-- **`hlin` at `msXOf`**, by definition. -/
theorem hlinOf (U : K) (Rm : ℕ → C → R → ℕ → ℕ → K) : ∀ k cu rt, MLin U (msXOf U Rm k cu rt) (Rm k cu rt) 512 :=
  fun _ _ _ _ => rfl

end Ms

section NonVac

/-- Honest: `msXOf` at the zero rows is `MLin`; control: the constant `1` is not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := MLin (0 : GF) (msXOf (0 : GF) (fun (_ : ℕ) (_ _ : Unit) (_ _ : ℕ) => (0 : GF)) 0 () ())
      (fun _ _ => 0) 512 ∧ ¬ MLin (0 : GF) (fun _ => 1) (fun _ _ => 0) 512

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), trivial, hlinOf _ _ 0 () (), fun h => ?_⟩
  have := h []
  simp at this

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedMs
