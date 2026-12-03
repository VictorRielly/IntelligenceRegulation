/-
D102 step 1 (`ZK60_D102_LEAN_COMPONENTS.md` §3.1, §3.2): **the commitment component and its parallel composition**.

A `CommitComponent` bundles a commitment's executable verifier with its model (`verify`, `accepts`, `verify_iff`: the
executable check equals the model predicate, D102 note (c)), its failure event's probability at the parameters
(`failProb θ`: binding or extraction failure, defined concretely by each instance, e.g. `extract_fail_run` for the
salted Merkle commitment) with its SYMBOLIC bound (`failErr θ`, a function of the parameters, D103) and the proof
`fail_le`, and its hiding: a view of the opening, the public part, and a `CoinShift`.

* **`CommitComponent.par`**: two commitments side by side, on the pair of messages and the pair of coins. Its verifier
  is the conjunction; its failure bound the SUM of the two (a union bound; `par_failErr`); its hiding the coin shift of
  the pair (`CoinShift.prod` on the projections); its budget the two budgets appended (`par_budget_total`).
* `CommitComponent.hide_law_eq`: the opening's view has one law for any two messages with the same public part.
* **Non-vacuity**: `padCommit` (the one-time pad `m + c`: hiding with nothing public, failure `0`, an executable
  check `r = m + p` with its model), `padCommit_rejects` (the verifier refuses a wrong opening: the acceptance
  predicate has content), `padCommit_par_hides` (the parallel composite's law equality at an instance).

Generic in every type; error terms are functions of a parameter type `Θ`. Only `propext`, `Classical.choice`,
`Quot.sound`.
-/
import ZK60Formal.Lib.CoinShift
import ZK60Formal.Lib.Budget
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal

/-- **The coin shift read through a map on the data.** -/
theorem CoinShift.comap {Data Data' Coins V Pub : Type} [AddGroup Coins] {view : Data → Coins → V}
    {pub : Data → Pub} (h : CoinShift view pub) (f : Data' → Data) :
    CoinShift (fun d c => view (f d) c) (fun d => pub (f d)) where
  shift d d' hp := h.shift (f d) (f d') hp

/-- **A commitment component**: executable verifier and its model, failure probability with a symbolic bound, and
hiding by a coin shift. -/
structure CommitComponent (Msg Coins Root Claim Proof View Pub Θ : Type) [AddGroup Coins] where
  commit : Msg → Coins → Root
  verify : Root → Claim → Proof → Bool
  accepts : Root → Claim → Proof → Prop
  verify_iff : ∀ r cl p, verify r cl p = true ↔ accepts r cl p
  failProb : Θ → ℝ≥0∞
  failErr : Θ → ℝ≥0∞
  fail_le : ∀ θ, failProb θ ≤ failErr θ
  view : Msg → Coins → View
  pub : Msg → Pub
  hides : CoinShift view pub

namespace CommitComponent

variable {Msg Coins Root Claim Proof View Pub Θ : Type} [AddGroup Coins]

/-- **The component's error as a budget** (one term, a function of the parameters). -/
def budget (c : CommitComponent Msg Coins Root Claim Proof View Pub Θ) (label : String) : Budget Θ :=
  [⟨label, c.failErr⟩]

/-- **The opening's view has one law for any two messages with the same public part.** -/
theorem hide_law_eq [Fintype Coins] [Nonempty Coins] (c : CommitComponent Msg Coins Root Claim Proof View Pub Θ)
    {m m' : Msg} (hp : c.pub m = c.pub m') :
    (PMF.uniformOfFintype Coins).map (c.view m) = (PMF.uniformOfFintype Coins).map (c.view m') :=
  c.hides.law_eq hp

variable {Msg₂ Coins₂ Root₂ Claim₂ Proof₂ View₂ Pub₂ : Type} [AddGroup Coins₂]

/-- **Two commitments side by side**: messages, coins, roots, claims, proofs, views and public parts in pairs; the
verifier the conjunction; the failure bound the sum. -/
def par (c₁ : CommitComponent Msg Coins Root Claim Proof View Pub Θ)
    (c₂ : CommitComponent Msg₂ Coins₂ Root₂ Claim₂ Proof₂ View₂ Pub₂ Θ) :
    CommitComponent (Msg × Msg₂) (Coins × Coins₂) (Root × Root₂) (Claim × Claim₂) (Proof × Proof₂)
      (View × View₂) (Pub × Pub₂) Θ where
  commit m c := (c₁.commit m.1 c.1, c₂.commit m.2 c.2)
  verify r cl p := c₁.verify r.1 cl.1 p.1 && c₂.verify r.2 cl.2 p.2
  accepts r cl p := c₁.accepts r.1 cl.1 p.1 ∧ c₂.accepts r.2 cl.2 p.2
  verify_iff r cl p := by rw [Bool.and_eq_true, c₁.verify_iff, c₂.verify_iff]
  failProb θ := c₁.failProb θ + c₂.failProb θ
  failErr θ := c₁.failErr θ + c₂.failErr θ
  fail_le θ := add_le_add (c₁.fail_le θ) (c₂.fail_le θ)
  view m c := (c₁.view m.1 c.1, c₂.view m.2 c.2)
  pub m := (c₁.pub m.1, c₂.pub m.2)
  hides := (c₁.hides.comap Prod.fst).prod (c₂.hides.comap Prod.snd)

/-- The parallel failure bound is the sum of the two, at every parameter value. -/
theorem par_failErr (c₁ : CommitComponent Msg Coins Root Claim Proof View Pub Θ)
    (c₂ : CommitComponent Msg₂ Coins₂ Root₂ Claim₂ Proof₂ View₂ Pub₂ Θ) (θ : Θ) :
    (c₁.par c₂).failErr θ = c₁.failErr θ + c₂.failErr θ := rfl

/-- **The parallel budget is the two budgets appended** (each term symbolic). -/
theorem par_budget_total (c₁ : CommitComponent Msg Coins Root Claim Proof View Pub Θ)
    (c₂ : CommitComponent Msg₂ Coins₂ Root₂ Claim₂ Proof₂ View₂ Pub₂ Θ) (l₁ l₂ : String) (θ : Θ) :
    Budget.total (c₁.budget l₁ ++ c₂.budget l₂) θ = (c₁.par c₂).failErr θ := by
  rw [Budget.total_append]
  simp [budget, par_failErr]

end CommitComponent

/-! ## Non-vacuity -/

section Witness

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- **The one-time-pad commitment**: root `m + c`; an opening `(m, p)` is checked as `r = m + p`; nothing public;
failure probability `0` at every parameter. -/
def padCommit (Θ : Type) : CommitComponent G G G G G G Unit Θ where
  commit m c := m + c
  verify r m p := decide (r = m + p)
  accepts r m p := r = m + p
  verify_iff _ _ _ := decide_eq_true_iff
  failProb _ := 0
  failErr _ := 0
  fail_le _ := le_rfl
  view m c := m + c
  pub _ := ()
  hides := coinShift_pad

/-- **The verifier refuses a wrong opening** (on `ZMod 2`): the acceptance predicate has content. -/
theorem padCommit_rejects : (padCommit (G := ZMod 2) Unit).verify 0 1 0 = false := by decide

/-- **The verifier accepts the honest opening.** -/
theorem padCommit_accepts (m c : G) : (padCommit (G := G) Unit).verify ((padCommit (G := G) Unit).commit m c) m c = true :=
  by simp [padCommit]

/-- **The parallel composite of two pads hides both messages at once** (`hide_law_eq` at an instance). -/
theorem padCommit_par_hides [Fintype G] (m m' : G × G) :
    (PMF.uniformOfFintype (G × G)).map (((padCommit (G := G) Unit).par (padCommit (G := G) Unit)).view m)
      = (PMF.uniformOfFintype (G × G)).map (((padCommit (G := G) Unit).par (padCommit (G := G) Unit)).view m') :=
  CommitComponent.hide_law_eq _ rfl

end Witness


/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace CommitComponent

/-- **Premises and honest acceptance of a commitment**: the one-time-pad commitment on `ZMod 2`, a message and coins
(no further premise); its executable verifier accepts the honest opening (honest acceptance, `padCommit_accepts`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ZMod 2 × ZMod 2
  premises _ := True
  honestAccepts x :=
    (padCommit (G := ZMod 2) Unit).verify ((padCommit (G := ZMod 2) Unit).commit x.1 x.2) x.1 x.2 = true

/-- The fixture `(1, 1)` (and `padCommit_rejects` shows a wrong opening is refused). -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨((1, 1) : ZMod 2 × ZMod 2), trivial, padCommit_accepts 1 1⟩

end CommitComponent

end ZK60.Lib
