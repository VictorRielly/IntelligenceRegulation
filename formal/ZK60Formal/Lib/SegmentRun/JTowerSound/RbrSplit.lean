/-
D102 step 7, lane J7 tower soundness, groundwork for fix (E) of the BAT-round reader gap (`ChildW.lean`): **a
round-by-round sound protocol splits at any round into two round-by-round sound protocols** with the same error.

The executable rung absorbs several items between its positions round and its BAT round, which the scheduled reader
cannot read inside one sub-protocol (`rdAlive_two_absorbs`). Fix (E) reads the rung as TWO sub-protocols: its first
`m` rounds, then its remaining rounds with the first `m` rounds' reading as part of the statement. This module proves
the two round-by-round soundness facts:

* **`rbrWide_take`**: the first `m ≤ n` rounds keep `RbrWide` (same state, same error);
* `stTail` (the tail's state: statement `(x, τ₀)`, alive unless `τ₀` has `m` rounds and `x`'s state of `τ₀ ++ τ` is
  doomed), `stTail_nil` (the tail's start state is the head's final state: the hand-off), **`rbrWide_tail`**: the
  rounds `m … n − 1` are `RbrWide` with widths `w (m + i)` and the same error.

No probability bound beyond the given one (a subset of the given event). Only `propext`, `Classical.choice`,
`Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.ChildW

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open scoped ENNReal

section Split

variable {X M D : Type} [Fintype D] [Nonempty D]

/-- **The first `m` rounds of a round-by-round sound protocol are round-by-round sound.** -/
theorem rbrWide_take {n : ℕ} {w : ℕ → ℕ} {St : X → List (M × List D) → Prop} {ε : ℝ≥0∞} (h : RbrWide n w St ε)
    (m : ℕ) (hm : m ≤ n) : RbrWide m w St ε :=
  ⟨fun x τ msg hl hst => h.round x τ msg (lt_of_lt_of_le hl hm) hst⟩

/-- **The tail's state**: the statement carries the head's reading `τ₀`; alive unless `τ₀` has exactly `m` rounds and
the protocol's state of `τ₀ ++ τ` is doomed. -/
def stTail (m : ℕ) (St : X → List (M × List D) → Prop) (x : X × List (M × List D)) (τ : List (M × List D)) : Prop :=
  x.2.length = m → St x.1 (x.2 ++ τ)

/-- **The hand-off**: the tail's start state is the head's state of its `m`-round reading. -/
theorem stTail_nil (m : ℕ) (St : X → List (M × List D) → Prop) (x : X) (τ₀ : List (M × List D))
    (hl : τ₀.length = m) : stTail m St (x, τ₀) [] ↔ St x τ₀ := by
  simp [stTail, hl]

/-- **The rounds `m … n − 1` are round-by-round sound** as a protocol of their own (widths `w (m + i)`), the head's
reading in the statement. -/
theorem rbrWide_tail {n : ℕ} {w : ℕ → ℕ} {St : X → List (M × List D) → Prop} {ε : ℝ≥0∞} (h : RbrWide n w St ε)
    (m : ℕ) : RbrWide (n - m) (fun i => w (m + i)) (stTail m St) ε := by
  refine ⟨fun x τ msg hl hst => ?_⟩
  obtain ⟨x, τ₀⟩ := x
  simp only [stTail, Classical.not_imp] at hst
  obtain ⟨hlen, hdoom⟩ := hst
  have hr := h.round x (τ₀ ++ τ) msg (by rw [List.length_append, hlen]; omega) hdoom
  have hL : (τ₀ ++ τ).length = m + τ.length := by rw [List.length_append, hlen]
  have key : ∀ (L : ℕ) (hL' : (τ₀ ++ τ).length = L),
      (PMF.uniformOfFintype (Fin (w L) → D)).toOuterMeasure
        {b | St x ((τ₀ ++ τ) ++ [(msg, List.ofFn b)])} ≤ ε := by
    intro L hL'
    subst hL'
    exact hr
  refine le_trans (MeasureTheory.OuterMeasure.mono _ (fun b hb => ?_)) (key (m + τ.length) hL)
  have hb' := hb hlen
  simpa [List.append_assoc] using hb'

end Split

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.RbrSplit

open ZK60.Sound ZK60.Lib.SegmentRun.JTower

/-- The fixture's state: a reading is alive when it has at most one round. -/
def nvSt (_ : Unit) (τ : List (Unit × List Bool)) : Prop := τ.length ≤ 1

/-- The component's non-vacuity (gate convention): the hand-off of the split at `m = 1` holds for the fixture's
state (the tail's start state on a one-round reading is the head's state, which is alive), and the tail's state on a
two-round head reading continued by one more round is DOOMED (`stTail` is not trivially true). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ([((), [true])] : List (Unit × List Bool)).length = 1
  honestAccepts _ := (stTail 1 nvSt ((), [((), [true])]) [] ↔ nvSt () [((), [true])])
    ∧ nvSt () [((), [true])]
    ∧ ¬ stTail 1 nvSt ((), [((), [true])]) [((), [false])]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, stTail_nil 1 nvSt () _ rfl, by simp [nvSt], by simp [stTail, nvSt]⟩

end ZK60.Lib.SegmentRun.JTowerSound.RbrSplit
