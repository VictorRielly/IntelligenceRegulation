/-
D102 step 2 (`ZK60_D102_LEAN_COMPONENTS.md` §4), the ninth foundation adapter: **the refusal classes as a
component.**

`HidingRefusal.lean` sorts every refusal of the code's prover into five classes and proves, at the honest-verifier
level, what each leaks: (A) public, (C) challenge-only and (D) structural refusals leak nothing (`attempt_law_eq`);
(E) a data-dependent LogUp refusal ("`α` is an inverted value") moves every event of the attempt by at most
`(N + N')/|K|` (`logup_attempt_prob_le`); (B) input admissibility is a deterministic function of the input and must be
leaked (`refusal_output_must_be_leaked`). `Lib/Honest.lean`'s `RefusalKind` names the two kinds a component carries.
Here:

* **`RefusalClass Dt Ch`**: a refusal predicate on data and challenges with its kind; `challengeOnly` comes with the
  proof that the predicate does not read the data; `dataDependent N` with the LogUp form: the refusal is "`α` lies in
  the public part `A rest` or the data's part `B d rest`", at most `N` data values.
* **`refusalErr N N' |K| = (N + N')/|K|`** (D103): the two-world distance of a data-dependent class.
* **`RefusalClass.law_eq`** (classes A, C, D): a challenge-only class with views of one law at every challenge value
  gives attempts of one law (`attempt_law_eq`).
* **`RefusalClass.prob_le`** (class E): two data, each event of the attempt moves by at most `refusalErr`
  (`logup_attempt_prob_le`).
* **Witness**: the zero-draw refusal (`α = 0` on `GF(16)`) is challenge-only, and its attempt laws agree for two data
  (`zeroDraw_law_eq`); the dictionary refusal (`α` equal to the data's value) is data-dependent with `N = 1`, and its
  bound applies (`dictRefusal_prob_le`) with `refusalErr 1 1 16 = 2/16 < 1` (`dictRefusal_err_lt_one`); the refusal
  does happen (`dictRefusal_happens`: at `α = d`), so the bounded event is not empty by construction.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.Honest
import ZK60Formal.Lib.Sumcheck
import ZK60Formal.HidingRefusal
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open ZK60.Hiding

/-- **The two-world distance of a data-dependent refusal** with at most `N` and `N'` data values over a field of
`cardK` elements: `(N + N')/|K|` (D103). -/
noncomputable def refusalErr (N N' cardK : ℕ) : ℝ≥0∞ := ((N + N' : ℕ) : ℝ≥0∞) / cardK

/-- **A refusal class** on data `Dt` and challenges `K × Ch` (`α`, then the rest): its predicate and kind; a
challenge-only class does not read the data; a data-dependent class of count `N` is "`α` in the public part or in the
data's part", the data's part of at most `N` values. -/
structure RefusalClass (Dt K Ch : Type) [DecidableEq K] where
  refuse : Dt → K × Ch → Prop
  kind : RefusalKind
  pubPart : Ch → Finset K
  dataPart : Dt → Ch → Finset K
  shape : ∀ d ch, refuse d ch ↔ ch.1 ∈ pubPart ch.2 ∪ dataPart d ch.2
  count : ∀ d ch, (dataPart d ch).card ≤ (match kind with | .challengeOnly => 0 | .dataDependent N => N)

namespace RefusalClass

variable {Dt K Ch Co V : Type} [DecidableEq K]

/-- A challenge-only class reads no data: its data part is empty. -/
theorem dataPart_empty (R : RefusalClass Dt K Ch) (h : R.kind = .challengeOnly) (d : Dt) (ch : Ch) :
    R.dataPart d ch = ∅ := by
  have hc := R.count d ch
  rw [h] at hc
  exact Finset.card_eq_zero.mp (Nat.le_zero.mp hc)

/-- **Classes (A), (C), (D): a challenge-only refusal leaks nothing.** With views of one law at every challenge value,
the attempts for two data have one law. -/
theorem law_eq [Fintype K] [Nonempty K] [Fintype Ch] [Nonempty Ch] [Fintype Co] [Nonempty Co]
    (R : RefusalClass Dt K Ch) (h : R.kind = .challengeOnly) (d d' : Dt) (view view' : K × Ch → Co → V)
    (hv : ∀ ch, (PMF.uniformOfFintype Co).map (view ch) = (PMF.uniformOfFintype Co).map (view' ch)) :
    (PMF.uniformOfFintype ((K × Ch) × Co)).map
        (attempt (fun ch : K × Ch => ch.1 ∈ R.pubPart ch.2 ∪ R.dataPart d ch.2) view)
      = (PMF.uniformOfFintype ((K × Ch) × Co)).map
          (attempt (fun ch : K × Ch => ch.1 ∈ R.pubPart ch.2 ∪ R.dataPart d' ch.2) view') := by
  have hd : R.dataPart d = R.dataPart d' := by
    funext ch
    rw [R.dataPart_empty h, R.dataPart_empty h]
  rw [hd]
  exact attempt_law_eq _ view view' hv

/-- **Class (E): a data-dependent refusal of count `N`.** For two data, every event of the attempt moves by at most
`refusalErr N N |K|`. -/
theorem prob_le [Fintype K] [Nonempty K] [Fintype Ch] [Nonempty Ch] [Fintype Co] [Nonempty Co]
    (R : RefusalClass Dt K Ch) {N : ℕ} (h : R.kind = .dataDependent N) (d d' : Dt) (view view' : K × Ch → Co → V)
    (hv : ∀ ch, (PMF.uniformOfFintype Co).map (view ch) = (PMF.uniformOfFintype Co).map (view' ch))
    (E : Set (Option ((K × Ch) × V))) :
    ((PMF.uniformOfFintype ((K × Ch) × Co)).map
        (attempt (fun ch : K × Ch => ch.1 ∈ R.pubPart ch.2 ∪ R.dataPart d ch.2) view)).toOuterMeasure E
      ≤ ((PMF.uniformOfFintype ((K × Ch) × Co)).map
          (attempt (fun ch : K × Ch => ch.1 ∈ R.pubPart ch.2 ∪ R.dataPart d' ch.2) view')).toOuterMeasure E
        + refusalErr N N (Fintype.card K) :=
  logup_attempt_prob_le R.pubPart (R.dataPart d) (R.dataPart d') N N
    (fun c => by have := R.count d c; rw [h] at this; exact this)
    (fun c => by have := R.count d' c; rw [h] at this; exact this) view view' hv E

end RefusalClass

/-! ## Witnesses over `GF(16)` -/

section Witness

/-- **The zero-draw refusal** (`"zero batching challenge"`): refuse when `α = 0`, whatever the data. -/
noncomputable def zeroDrawClass : RefusalClass GF16 GF16 Unit where
  refuse _ ch := ch.1 ∈ ({0} : Finset GF16) ∪ ∅
  kind := .challengeOnly
  pubPart _ := {0}
  dataPart _ _ := ∅
  shape _ _ := Iff.rfl
  count _ _ := by simp

/-- **The dictionary refusal** (class (E), `"zero LogUp denominator"` on a private table entry `d`): refuse when `α`
is `0` (the public table) or the data's value `d`. -/
noncomputable def dictClass : RefusalClass GF16 GF16 Unit where
  refuse d ch := ch.1 ∈ ({0} : Finset GF16) ∪ {d}
  kind := .dataDependent 1
  pubPart _ := {0}
  dataPart d _ := {d}
  shape _ _ := Iff.rfl
  count _ _ := by simp

/-- The view: the challenges themselves (a data-independent law at every challenge value). -/
def chView : GF16 × Unit → Unit → GF16 × Unit := fun ch _ => ch

/-- **The zero-draw attempts have one law** for the data `0` and `1` (`law_eq`). -/
theorem zeroDraw_law_eq :
    (PMF.uniformOfFintype ((GF16 × Unit) × Unit)).map
        (attempt (fun ch : GF16 × Unit => ch.1 ∈ zeroDrawClass.pubPart ch.2 ∪ zeroDrawClass.dataPart 0 ch.2) chView)
      = (PMF.uniformOfFintype ((GF16 × Unit) × Unit)).map
          (attempt (fun ch : GF16 × Unit => ch.1 ∈ zeroDrawClass.pubPart ch.2 ∪ zeroDrawClass.dataPart 1 ch.2)
            chView) :=
  zeroDrawClass.law_eq rfl 0 1 chView chView (fun _ => rfl)

/-- **The dictionary refusal's bound applies** for the data `0` and `1`, at every event. -/
theorem dictRefusal_prob_le (E : Set (Option ((GF16 × Unit) × (GF16 × Unit)))) :
    ((PMF.uniformOfFintype ((GF16 × Unit) × Unit)).map
        (attempt (fun ch : GF16 × Unit => ch.1 ∈ dictClass.pubPart ch.2 ∪ dictClass.dataPart 0 ch.2) chView)).toOuterMeasure E
      ≤ ((PMF.uniformOfFintype ((GF16 × Unit) × Unit)).map
          (attempt (fun ch : GF16 × Unit => ch.1 ∈ dictClass.pubPart ch.2 ∪ dictClass.dataPart 1 ch.2) chView)).toOuterMeasure E
        + refusalErr 1 1 (Fintype.card GF16) :=
  dictClass.prob_le rfl 0 1 chView chView (fun _ => rfl) E

/-- **The bound is below `1`**: `2/16`. -/
theorem dictRefusal_err_lt_one : refusalErr 1 1 (Fintype.card GF16) < 1 := by
  rw [refusalErr, card_GF16]
  exact ENNReal.div_lt_of_lt_mul (by rw [one_mul]; exact_mod_cast (by norm_num : 1 + 1 < 16))

/-- **The data-dependent refusal happens**: at `α = d` the attempt with data `d` is refused. -/
theorem dictRefusal_happens (d : GF16) : dictClass.refuse d (d, ()) := by
  simp [dictClass]

/-- The data-dependent refusal differs between the two data at `α = 1`: the two worlds disagree on a challenge. -/
theorem dictRefusal_differs : dictClass.refuse 1 (1, ()) ∧ ¬ dictClass.refuse 0 (1, ()) := by
  simp [dictClass]

end Witness

/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace Refusal

/-- **Premises and honest acceptance of the refusal classes**: the fixture is a datum `d`; the premises: the
zero-draw class is challenge-only and the dictionary class has count `1`; honest acceptance: an attempt with data `d`
at a challenge `α ∉ {0, d}` is served (not refused) by both classes. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := GF16 × GF16
  premises _ := zeroDrawClass.kind = .challengeOnly ∧ dictClass.kind = .dataDependent 1
  honestAccepts x := ¬ zeroDrawClass.refuse x.1 (x.2, ()) ∧ ¬ dictClass.refuse x.1 (x.2, ())

/-- The datum `0` and the challenge `1`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0, 1), ⟨rfl, rfl⟩, by simp [zeroDrawClass], by simp [dictClass]⟩

end Refusal

end ZK60.Lib
