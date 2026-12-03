/-
D102 step 1 (`ZK60_D102_LEAN_COMPONENTS.md` §3.2, "error budget as data"; D103's requirement that error terms stay
symbolic): **error terms as explicit functions of the parameters**.

Each component exports its error as a FUNCTION of a parameter record `Θ` (queries, rate, field size, repetitions,
table sizes, ...), never as a closed constant. Composition appends budgets and keeps every term symbolic
(`total_append`), so a profile's report of each term against a target (D63's `2^-100`, the 97-bit floor) is computed
by evaluating the same budget at the profile's parameters, and the slack of a cheaper parameter choice is computed the
same way.

* `ErrTerm Θ` (a label and a bound `Θ → ℝ≥0∞`), `Budget Θ` (a list of terms), `Budget.total b θ` (their sum at `θ`).
* `total_nil`, `total_cons`, **`total_append`**: the sum under composition, at every parameter value.
* **`total_mono`** (term-by-term bounds bound the total), `total_le_card_mul` (`n` terms each within `ε` give `n·ε`,
  the coarse form the path-wise count replaces).
* `Budget.slack`, **`slack_pos_iff`**: the room left under a target at `θ` is positive exactly when the total is below
  the target; `total_le_of_slack`.
* `Budget.reparam`: a budget read through a change of parameters (`total_reparam`), so a component written for its own
  parameters joins a profile's budget unchanged.
* **Non-vacuity**: `budget_example` (a two-term budget at a parameter value, computed), `total_pos_of_mem` (a positive
  term makes a positive total), `total_depends_on_param` (the total is a function of the parameter, not a constant).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib.Data.ENNReal.BigOperators
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal

/-- **One error term**, a function of the parameters `Θ`: what it bounds (a label for the report) and its bound. -/
structure ErrTerm (Θ : Type) where
  label : String
  bound : Θ → ℝ≥0∞

/-- **A budget**: the terms of a composition, in order, each a function of the parameters. -/
abbrev Budget (Θ : Type) := List (ErrTerm Θ)

namespace Budget

variable {Θ : Type}

/-- **The total of a budget at the parameters `θ`.** -/
noncomputable def total (b : Budget Θ) (θ : Θ) : ℝ≥0∞ := (b.map (fun t => t.bound θ)).sum

@[simp] theorem total_nil (θ : Θ) : total ([] : Budget Θ) θ = 0 := rfl

@[simp] theorem total_cons (t : ErrTerm Θ) (b : Budget Θ) (θ : Θ) : total (t :: b) θ = t.bound θ + total b θ := by
  simp [total]

/-- **Composition appends budgets**, at every parameter value. -/
theorem total_append (b₁ b₂ : Budget Θ) (θ : Θ) : total (b₁ ++ b₂) θ = total b₁ θ + total b₂ θ := by
  simp [total, List.map_append, List.sum_append]

/-- **Term-by-term bounds bound the total.** -/
theorem total_mono (θ : Θ) : ∀ (b b' : Budget Θ), List.Forall₂ (fun t t' => t.bound θ ≤ t'.bound θ) b b' →
    total b θ ≤ total b' θ
  | [], [], _ => le_rfl
  | t :: b, t' :: b', h => by
    rcases List.forall₂_cons.mp h with ⟨h1, h2⟩
    rw [total_cons, total_cons]
    exact add_le_add h1 (total_mono θ b b' h2)

/-- **A budget whose terms are each within `ε` is within `n·ε`**, `n` its length (the coarse count). -/
theorem total_le_card_mul (b : Budget Θ) (θ : Θ) (ε : ℝ≥0∞) (h : ∀ t ∈ b, t.bound θ ≤ ε) :
    total b θ ≤ (b.length : ℝ≥0∞) * ε := by
  induction b with
  | nil => simp
  | cons t b ih =>
    rw [total_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * ε)]
    exact add_le_add (h t List.mem_cons_self) (ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')))

/-- **A positive term makes a positive total.** -/
theorem total_pos_of_mem (b : Budget Θ) (θ : Θ) (t : ErrTerm Θ) (ht : t ∈ b) (hp : 0 < t.bound θ) :
    0 < total b θ := by
  induction b with
  | nil => simp at ht
  | cons t₀ b ih =>
    rw [total_cons]
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact lt_of_lt_of_le hp le_self_add
    · exact lt_of_lt_of_le (ih ht') le_add_self

/-- **The slack under a target** at the parameters `θ` (a target may itself depend on the parameters, as
`εsTarget q` does on the query count). -/
noncomputable def slack (b : Budget Θ) (target : Θ → ℝ≥0∞) (θ : Θ) : ℝ≥0∞ := target θ - total b θ

/-- **Positive slack is exactly a total below the target.** -/
theorem slack_pos_iff (b : Budget Θ) (target : Θ → ℝ≥0∞) (θ : Θ) : 0 < slack b target θ ↔ total b θ < target θ := by
  unfold slack
  exact tsub_pos_iff_lt

/-- **A total within the target** when the slack is positive. -/
theorem total_le_of_slack (b : Budget Θ) (target : Θ → ℝ≥0∞) (θ : Θ) (h : 0 < slack b target θ) :
    total b θ ≤ target θ :=
  ((slack_pos_iff b target θ).mp h).le

/-- **A budget read through a change of parameters**: a component written for its own parameters `Θ'` joins a profile
whose parameters `Θ` determine them. -/
def reparam {Θ' : Type} (f : Θ → Θ') (b : Budget Θ') : Budget Θ := b.map (fun t => ⟨t.label, t.bound ∘ f⟩)

theorem total_reparam {Θ' : Type} (f : Θ → Θ') (b : Budget Θ') (θ : Θ) :
    total (reparam f b) θ = total b (f θ) := by
  simp [total, reparam, Function.comp_def]

end Budget

/-! ## Non-vacuity -/

/-- **A two-term budget as functions of a parameter `n`**: each term `1/n`; at `n = 4` the total is `1/2`. -/
theorem budget_example :
    Budget.total [⟨"a", fun n : ℕ => (n : ℝ≥0∞)⁻¹⟩, ⟨"b", fun n : ℕ => (n : ℝ≥0∞)⁻¹⟩] 4 = (2 : ℝ≥0∞)⁻¹ := by
  simp only [Budget.total_cons, Budget.total_nil, add_zero]
  rw [← two_mul, show ((4 : ℕ) : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- **The total is a function of the parameter, not a constant**: the one-term budget `1/n` differs at `1` and `2`. -/
theorem total_depends_on_param :
    Budget.total [⟨"a", fun n : ℕ => (n : ℝ≥0∞)⁻¹⟩] 1 ≠ Budget.total [⟨"a", fun n : ℕ => (n : ℝ≥0∞)⁻¹⟩] 2 := by
  simp only [Budget.total_cons, Budget.total_nil, add_zero]
  intro h
  have h2 : ((2 : ℕ) : ℝ≥0∞)⁻¹ ≠ ((1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Ne, inv_inj, Nat.cast_inj]
    norm_num
  exact h2 h.symm


/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace Budget

/-- **Premises and honest acceptance of a budget**: the two-term budget `1/n + 1/n` at the parameter `n = 4`
(premise); its total is `1/2` (honest acceptance: the computed report, `budget_example`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 4
  honestAccepts n :=
    Budget.total [⟨"a", fun n : ℕ => (n : ℝ≥0∞)⁻¹⟩, ⟨"b", fun n : ℕ => (n : ℝ≥0∞)⁻¹⟩] n = (2 : ℝ≥0∞)⁻¹

/-- The fixture `n = 4`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(4 : ℕ), rfl, budget_example⟩

end Budget

end ZK60.Lib
