/-
D102 step 1 (`ZK60_D102_LEAN_COMPONENTS.md` §3.2, "Trees"): **components on a tree of chains** (`fork`), the D55
fork-join and J's nested transcripts, on `FSTreeRbr.lean`'s `fs_tree_sound`.

A tree (`Tree`: forks, then a join whose head the verifier computes from the forks' chains) carries one component per
branch. Each branch component's rounds and widths are the tree's; its state is the branch state; its acceptance is
the branch's acceptance.

* `IOPComponent.toRbrWide`: a component whose every round error is within `ε` is `RbrWide` with `ε` (the form the tree
  theorem takes; the tree count is the coarse `(q + ℓT)·ε`, as `fs_tree_sound`'s; a path-wise tree theorem is not in
  the tree yet).
* **`fork_sound`**: for a tree whose branches are components (`hn`, `hw`), a false statement dooming some fork at its
  start (`hstart`), and a doomed accepted fork dooming the join's start (`hhand`): a `q`-query prover gets the tree
  verifier to accept a false statement with probability at most `(q + ℓT)·ε + collBound (q + ℓT) + collBound (q + ℓT + 1)`;
  the join's `hfinal` premise is DISCHARGED from the join component's `final`.
* `fork_budget`: the tree's error as a budget term, a function of the parameters `(q, ε)` (D103).
* **Non-vacuity**: `IOPComponent.toRbrWide` at `trivialIOP` (`trivial_toRbrWide`), and `forkErr_mono` (the tree's
  error grows with the query count: the term is not a constant).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.IOPComponent
import ZK60Formal.FSTreeRbr
import ZK60Formal.FSComposeBlock
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open ZK60.Sound

namespace IOPComponent

variable {Stmt Msg D : Type} [Fintype D] [Nonempty D]

/-- **A component whose round errors are all within `ε` is round-by-round sound with `ε`.** -/
theorem toRbrWide (c : IOPComponent Stmt Msg D) (ε : ℝ≥0∞) (h : ∀ i, i < c.rounds → c.err i ≤ ε) :
    RbrWide c.rounds c.width c.state ε where
  round x τ m hτ hns := (c.rbr.round x τ m hτ hns).trans (h τ.length hτ)

end IOPComponent

/-- **The tree's error term**, a function of the query count and the per-round rate, for the tree's query budget
`ℓT` and digest type `D`. -/
noncomputable def forkErr (D : Type) [Fintype D] (ℓT : ℕ) (q : ℕ) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ((q + ℓT : ℕ) : ℝ≥0∞) * ε + collBound (q + ℓT) D + collBound (q + ℓT + 1) D

/-- **The tree's error as a budget term** over the parameters `(q, ε)`. -/
noncomputable def fork_budget (D : Type) [Fintype D] (ℓT : ℕ) : Budget (ℕ × ℝ≥0∞) :=
  [⟨"tree (fork/join)", fun θ => forkErr D ℓT θ.1 θ.2⟩]

section ForkSound

variable {X J M D B Q : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **Fiat–Shamir soundness of components on a tree of chains** (`fs_tree_sound` with each branch a component). -/
theorem fork_sound (T : Tree X J M D B) (C : ChainEnc (TItem X J M) Q D) {Mf : Type} {Lg : X → Prop}
    (comp : B → IOPComponent (X × J) M D) (hn : ∀ b, T.n b = (comp b).rounds) (hw : ∀ b, T.w b = (comp b).width)
    (ε : ℝ≥0∞) (hε : ∀ b i, i < (comp b).rounds → (comp b).err i ≤ ε)
    (accF : ℕ → X × J → List (M × List D) → Mf → Prop)
    (hstart : ∀ x, ¬ Lg x → ∃ k < T.nf, ¬ (comp (T.fk k)).state (x, T.fkHead k) [])
    (hhand : ∀ x (τs : List (List (TItem X J M × D))) k τ ptr mf, k < T.nf → τs[k]? = some τ →
      T.decode (T.fk k) τ = some (ptr, none, []) → ptr.length = T.n (T.fk k) →
      ¬ (comp (T.fk k)).state (x, T.fkHead k) ptr → accF k (x, T.fkHead k) ptr mf →
        ¬ (comp T.jn).state (x, T.joinOf x τs) [])
    (q : ℕ) (A : OC Q D (X × (ℕ → List M) × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ Lg (A.run H).1
        ∧ T.Accepts C accF (fun xj ptr (_ : Mf) => (comp T.jn).accepts xj ptr) H (A.run H).1 (A.run H).2.1
          (A.run H).2.2.1 (A.run H).2.2.2)
      ≤ forkErr D T.ℓT q ε := by
  refine T.fs_tree_sound C accF _ (fun b => (comp b).state) ε (fun b => ?_) hstart hhand
    (fun x j ptr mf hl hns ha => hns ((comp T.jn).final (x, j) ptr (by rw [← hn]; exact hl) ha)) q A hA
  rw [hn b, hw b]
  exact (comp b).toRbrWide ε (hε b)

end ForkSound

/-! ## Non-vacuity -/

/-- **A zero-round component is round-by-round sound with any `ε`.** -/
theorem trivial_toRbrWide {Stmt Msg D : Type} [Fintype D] [Nonempty D] (lang : Stmt → Prop) (ε : ℝ≥0∞) :
    RbrWide 0 (fun _ => 1) (fun x (_ : List (Msg × List D)) => lang x) ε :=
  (trivialIOP (Msg := Msg) (D := D) lang).toRbrWide ε (fun i hi => absurd hi (Nat.not_lt_zero i))

/-- **The tree's error term grows with the query count**: the term is not a constant. -/
theorem forkErr_mono (D : Type) [Fintype D] (ℓT : ℕ) {q q' : ℕ} (h : q ≤ q') (ε : ℝ≥0∞) :
    forkErr D ℓT q ε ≤ forkErr D ℓT q' ε := by
  unfold forkErr
  refine add_le_add (add_le_add (mul_le_mul' ?_ le_rfl) (collBound_mono (by omega))) (collBound_mono (by omega))
  exact_mod_cast (by omega : q + ℓT ≤ q' + ℓT)


/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace Fork

/-- **Premises and honest acceptance of the fork's branch interface**: a zero-round branch component for a true claim
`n = 0` with every round error within `ε = 0` (premises of `IOPComponent.toRbrWide`); the branch is round-by-round
sound with `ε = 0` and accepts the honest (empty) transcript (honest acceptance). A fixture of a whole tree run (forks
and join on `FSTreeRbr`'s chains) is not built here: see the record. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises x := (trivialIOP (Msg := Unit) (D := Bool) (fun n : ℕ => n = 0)).lang x
    ∧ ∀ i, i < (trivialIOP (Msg := Unit) (D := Bool) (fun n : ℕ => n = 0)).rounds →
      (trivialIOP (Msg := Unit) (D := Bool) (fun n : ℕ => n = 0)).err i ≤ 0
  honestAccepts x := RbrWide 0 (fun _ => 1) (fun y (_ : List (Unit × List Bool)) => y = 0) 0
    ∧ (trivialIOP (Msg := Unit) (D := Bool) (fun n : ℕ => n = 0)).accepts x []

/-- The fixture `0`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, ⟨trivial_toRbrWide _ 0, rfl⟩⟩

end Fork

end ZK60.Lib
