/-
D102 step 1 (`ZK60_D102_LEAN_COMPONENTS.md` §3.1, §3.2): **the public-coin component and its sequential composition**,
the soundness core.

An `IOPComponent` bundles a public-coin protocol's round schedule (`rounds`, vector-challenge `width`s, `hasMsg`), the
claim it certifies (`lang`), its round-by-round state (`state`), its per-round errors (`err`, a function of the round
index, so a profile's budget is computed from it, D103), the round-by-round soundness proof (`rbr`, `RbrWideT`), the
start condition (a false claim starts doomed) and its verifier predicate (`accepts`, which implies the final state).
It generalizes `SubProt`/`SubProtP` (`FSCompose.lean`, `FSPathSched.lean`) and `RungRd`/`rungSt` (`B6bFirstFS.lean`).

* **`IOPComponent.fs_sound`**: Fiat–Shamir on one chain with the path-wise count (`fs_chain_sound_of_rbrWideT`): a false
  claim is accepted with probability at most `q·εmax + Σ_{i < rounds} err i + coll`.
* `IOPComponent.budget`: the component's errors as a `Budget` (`Lib/Budget.lean`); `budget_total`: its total is the
  query-free term.
* **`IOPComponent.seq`**: two components on one transcript, the second's statement the first's statement and
  transcript, with a hand-off (`hand`: the second starting alive means the first ended alive). `seq_rbr`: the
  composition is round-by-round sound with each round at its own error; `seq_budget`: its budget is the two budgets
  appended. `B6bFirstPath.lean`'s bind-then-child is the instance with a one-round first component.
* **Non-vacuity**: `trivialIOP` (zero rounds, `lang` any decidable claim: its `accepts` is exactly `lang`), and
  `trivialIOP_accepts_iff`, `trivialIOP_not_accepts` (the predicate has content: a false claim is not accepted).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.FSPathRbr
import ZK60Formal.FSPath
import ZK60Formal.Lib.Budget
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open Finset ZK60.Sound

/-- **A public-coin component** (the soundness core of D102's `IOPComponent`). -/
structure IOPComponent (Stmt Msg D : Type) [Fintype D] [Nonempty D] where
  rounds : ℕ
  width : ℕ → ℕ
  width_pos : ∀ i, 0 < width i
  hasMsg : ℕ → Bool
  lang : Stmt → Prop
  state : Stmt → List (Msg × List D) → Prop
  err : ℕ → ℝ≥0∞
  rbr : RbrWideT rounds width state (fun _ τ _ => err τ.length)
  start : ∀ x, ¬ lang x → ¬ state x []
  accepts : Stmt → List (Msg × List D) → Prop
  final : ∀ x τ, τ.length = rounds → accepts x τ → state x τ

namespace IOPComponent

variable {Stmt Msg D : Type} [Fintype D] [Nonempty D]

/-- **The component's errors as a budget** (round `i`'s term `err i`). -/
noncomputable def budget (c : IOPComponent Stmt Msg D) : Budget Unit :=
  (List.range c.rounds).map (fun i => ⟨"round " ++ toString i, fun _ => c.err i⟩)

/-- A list sum over `List.range` is the `Finset.range` sum. -/
theorem lsum_map_range (f : ℕ → ℝ≥0∞) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, lsum_map_range f n, Finset.sum_range_succ]; simp

theorem budget_total (c : IOPComponent Stmt Msg D) : c.budget.total () = ∑ i ∈ range c.rounds, c.err i := by
  unfold budget Budget.total
  rw [List.map_map]
  exact lsum_map_range (fun i => c.err i) c.rounds

/-- The errors summed along any transcript of at most `rounds` rounds. -/
theorem trSum_le (c : IOPComponent Stmt Msg D) (x : Stmt) (τ : List (Msg × List D)) (hτ : τ.length ≤ c.rounds) :
    trSumFrom (fun (_ : Stmt) (τ : List (Msg × List D)) (_ : Msg) => c.err τ.length) x [] τ
      ≤ ∑ i ∈ range c.rounds, c.err i := by
  refine (trSum_le_along _ x c.err [] τ (fun j hj => ?_)).trans ?_
  · exact le_of_eq (by simp [min_eq_left hj.le])
  · simp only [List.length_nil, zero_add]
    exact Finset.sum_le_sum_of_subset (range_subset_range.mpr hτ)

variable {Q : Type} [Fintype Q] [DecidableEq Q] [DecidableEq D]

/-- **Fiat–Shamir soundness of a component on one chain, path-wise.** -/
theorem fs_sound (c : IOPComponent Stmt Msg D) {Mf : Type} (m₀ : Msg) (C : ChainEnc (PItem Stmt Msg) Q D)
    (εmax : ℝ≥0∞) (hε : ∀ i, i < c.rounds → c.err i ≤ εmax) (q : ℕ) (A : OC Q D (Stmt × List Msg × Mf))
    (hA : A.Bounded q) :
    prH (fun H => ¬ c.lang (A.run H).1
        ∧ chainAcceptsW c.rounds c.width c.width_pos c.hasMsg m₀ (fun x τ (_ : Mf) => c.accepts x τ) C H
          (A.run H).1 (A.run H).2.1 (A.run H).2.2)
      ≤ (q : ℝ≥0∞) * εmax + ∑ i ∈ range c.rounds, c.err i
        + collBound (q + ℓW c.rounds c.width + 1) D + collBound (q + ℓW c.rounds c.width + 1 + 1) D :=
  fs_chain_sound_of_rbrWideT (hasMsg := c.hasMsg) (m₀ := m₀) c.width_pos C c.rbr εmax
    (fun _ τ _ hτ => hε τ.length hτ) _ (fun x τ hτ => c.trSum_le x τ hτ) c.start
    (fun x τ _ hl hns ha => hns (c.final x τ hl ha)) q A hA

end IOPComponent

/-! ## Sequential composition with a hand-off -/

section Seq

variable {Stmt Msg D : Type} [Fintype D] [Nonempty D]

/-- The composed widths, errors, message flags: the first component's rounds, then the second's. -/
def seqW (n₁ : ℕ) (w₁ w₂ : ℕ → ℕ) : ℕ → ℕ := fun i => if i < n₁ then w₁ i else w₂ (i - n₁)

noncomputable def seqE (n₁ : ℕ) (e₁ e₂ : ℕ → ℝ≥0∞) : ℕ → ℝ≥0∞ := fun i => if i < n₁ then e₁ i else e₂ (i - n₁)

def seqM (n₁ : ℕ) (m₁ m₂ : ℕ → Bool) : ℕ → Bool := fun i => if i < n₁ then m₁ i else m₂ (i - n₁)

/-- **The composed state**: the first component's on its own rounds; after them, the second's on the statement and
the first's transcript, read on the rounds after. -/
def seqSt (n₁ : ℕ) (S₁ : Stmt → List (Msg × List D) → Prop)
    (S₂ : Stmt × List (Msg × List D) → List (Msg × List D) → Prop) (x : Stmt) (τ : List (Msg × List D)) : Prop :=
  if τ.length ≤ n₁ then S₁ x τ else S₂ (x, τ.take n₁) (τ.drop n₁)

/-- **The sequential composition is round by round, each round at its own error.** -/
theorem seq_rbr (c₁ : IOPComponent Stmt Msg D) (c₂ : IOPComponent (Stmt × List (Msg × List D)) Msg D)
    (hand : ∀ x τ₁, τ₁.length = c₁.rounds → c₂.state (x, τ₁) [] → c₁.state x τ₁) :
    RbrWideT (c₁.rounds + c₂.rounds) (seqW c₁.rounds c₁.width c₂.width) (seqSt c₁.rounds c₁.state c₂.state)
      (fun _ τ _ => seqE c₁.rounds c₁.err c₂.err τ.length) where
  round x τ m hτ hns := by
    by_cases hlt : τ.length < c₁.rounds
    · -- a round of the first component
      have hns' : ¬ c₁.state x τ := by
        simpa [seqSt, show τ.length ≤ c₁.rounds by omega] using hns
      have hw : seqW c₁.rounds c₁.width c₂.width τ.length = c₁.width τ.length := by simp [seqW, hlt]
      have he : seqE c₁.rounds c₁.err c₂.err τ.length = c₁.err τ.length := by simp [seqE, hlt]
      rw [he]
      refine (le_of_eq (prob_ofFn_congr (D := D) hw
        (fun ds => seqSt c₁.rounds c₁.state c₂.state x (τ ++ [(m, ds)])))).trans ?_
      refine le_trans (MeasureTheory.measure_mono fun b hb => ?_) (c₁.rbr.round x τ m hlt hns')
      have hl : (τ ++ [(m, List.ofFn b)]).length ≤ c₁.rounds := by simp; omega
      have hb' : seqSt c₁.rounds c₁.state c₂.state x (τ ++ [(m, List.ofFn b)]) := hb
      rw [seqSt, if_pos hl] at hb'
      exact hb'
    · -- a round of the second component
      have hge : c₁.rounds ≤ τ.length := by omega
      have hk : (τ.drop c₁.rounds).length < c₂.rounds := by simp; omega
      have hns' : ¬ c₂.state (x, τ.take c₁.rounds) (τ.drop c₁.rounds) := by
        rcases Nat.lt_or_eq_of_le hge with hgt | heq
        · simpa [seqSt, show ¬ τ.length ≤ c₁.rounds by omega] using hns
        · have h1 : ¬ c₁.state x τ := by simpa [seqSt, heq.symm.le] using hns
          rw [List.drop_eq_nil_of_le heq.symm.le, List.take_of_length_le heq.symm.le]
          exact fun h => h1 (hand x τ heq.symm h)
      have hw : seqW c₁.rounds c₁.width c₂.width τ.length = c₂.width (τ.drop c₁.rounds).length := by
        simp [seqW, hlt]
      have he : seqE c₁.rounds c₁.err c₂.err τ.length = c₂.err (τ.drop c₁.rounds).length := by
        simp [seqE, hlt]
      rw [he]
      refine (le_of_eq (prob_ofFn_congr (D := D) hw
        (fun ds => seqSt c₁.rounds c₁.state c₂.state x (τ ++ [(m, ds)])))).trans ?_
      refine le_trans (MeasureTheory.measure_mono fun b hb => ?_)
        (c₂.rbr.round (x, τ.take c₁.rounds) (τ.drop c₁.rounds) m hk hns')
      have hl : ¬ (τ ++ [(m, List.ofFn b)]).length ≤ c₁.rounds := by simp; omega
      have ht : (τ ++ [(m, List.ofFn b)]).take c₁.rounds = τ.take c₁.rounds :=
        List.take_append_of_le_length hge
      have hd : (τ ++ [(m, List.ofFn b)]).drop c₁.rounds = τ.drop c₁.rounds ++ [(m, List.ofFn b)] :=
        List.drop_append_of_le_length hge
      have hb' : seqSt c₁.rounds c₁.state c₂.state x (τ ++ [(m, List.ofFn b)]) := hb
      rw [seqSt, if_neg hl, ht, hd] at hb'
      exact hb'

/-- **The sequential composition** of two components with a hand-off, as a component: its claim the first's, its
acceptance the second's on the first's transcript (the transcript at full length). -/
noncomputable def IOPComponent.seq (c₁ : IOPComponent Stmt Msg D)
    (c₂ : IOPComponent (Stmt × List (Msg × List D)) Msg D)
    (hand : ∀ x τ₁, τ₁.length = c₁.rounds → c₂.state (x, τ₁) [] → c₁.state x τ₁) : IOPComponent Stmt Msg D where
  rounds := c₁.rounds + c₂.rounds
  width := seqW c₁.rounds c₁.width c₂.width
  width_pos i := by
    unfold seqW
    split
    · exact c₁.width_pos i
    · exact c₂.width_pos _
  hasMsg := seqM c₁.rounds c₁.hasMsg c₂.hasMsg
  lang := c₁.lang
  state := seqSt c₁.rounds c₁.state c₂.state
  err := seqE c₁.rounds c₁.err c₂.err
  rbr := seq_rbr c₁ c₂ hand
  start x hx := by
    have h0 : ([] : List (Msg × List D)).length ≤ c₁.rounds := by simp
    simp only [seqSt, h0, ↓reduceIte]
    exact c₁.start x hx
  accepts x τ := c₂.accepts (x, τ.take c₁.rounds) (τ.drop c₁.rounds)
  final x τ hl ha := by
    by_cases hz : c₂.rounds = 0
    · -- the second component has no round: its acceptance gives its start, the hand-off the first's end
      have hd : τ.drop c₁.rounds = [] := List.drop_eq_nil_of_le (by omega)
      have hs₂ := c₂.final _ _ (by rw [hd]; simp [hz]) ha
      rw [hd] at hs₂
      have hle : τ.length ≤ c₁.rounds := by omega
      have := hand x (τ.take c₁.rounds) (by simp; omega) hs₂
      simpa [seqSt, hle, List.take_of_length_le hle] using this
    · have hs₂ := c₂.final _ _ (by simp; omega) ha
      have hle : ¬ τ.length ≤ c₁.rounds := by omega
      simpa [seqSt, hle] using hs₂

/-- **The budget of a sequence is the two budgets appended** (round errors in order). -/
theorem seq_err_sum (c₁ : IOPComponent Stmt Msg D) (c₂ : IOPComponent (Stmt × List (Msg × List D)) Msg D)
    (hand : ∀ x τ₁, τ₁.length = c₁.rounds → c₂.state (x, τ₁) [] → c₁.state x τ₁) :
    ∑ i ∈ range (c₁.seq c₂ hand).rounds, (c₁.seq c₂ hand).err i
      = ∑ i ∈ range c₁.rounds, c₁.err i + ∑ i ∈ range c₂.rounds, c₂.err i := by
  show ∑ i ∈ range (c₁.rounds + c₂.rounds), seqE c₁.rounds c₁.err c₂.err i = _
  rw [Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl (fun i hi => by simp [seqE, Finset.mem_range.mp hi])
  · exact Finset.sum_congr rfl (fun i _ => by simp [seqE])

end Seq

/-! ## Non-vacuity -/

section Witness

variable {Stmt Msg D : Type} [Fintype D] [Nonempty D]

/-- **A zero-round component**: it certifies `lang` by checking it. -/
def trivialIOP (lang : Stmt → Prop) : IOPComponent Stmt Msg D where
  rounds := 0
  width _ := 1
  width_pos _ := Nat.one_pos
  hasMsg _ := false
  lang := lang
  state x _ := lang x
  err _ := 0
  rbr := ⟨fun _ τ _ hτ _ => absurd hτ (Nat.not_lt_zero _)⟩
  start _ hx := hx
  accepts x _ := lang x
  final _ _ _ h := h

/-- Its acceptance is exactly the claim. -/
theorem trivialIOP_accepts_iff (lang : Stmt → Prop) (x : Stmt) (τ : List (Msg × List D)) :
    (trivialIOP (Msg := Msg) (D := D) lang).accepts x τ ↔ lang x := Iff.rfl

/-- **The acceptance predicate has content**: a false claim is not accepted. -/
theorem trivialIOP_not_accepts : ¬ (trivialIOP (Stmt := ℕ) (Msg := Unit) (D := Bool) (fun n => n = 0)).accepts 1 [] := by
  show ¬ (1 = 0)
  decide

end Witness


/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace IOPComponent

/-- **Premises and honest acceptance of a component**: the zero-round component for the claim `n = 0`, at a statement
satisfying its claim (premise); its verifier accepts the honest (empty) transcript (honest acceptance). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises x := (trivialIOP (Msg := Unit) (D := Bool) (fun n : ℕ => n = 0)).lang x
  honestAccepts x := (trivialIOP (Msg := Unit) (D := Bool) (fun n : ℕ => n = 0)).accepts x []

/-- The fixture `0` (and `trivialIOP_not_accepts` shows the statement `1` is refused). -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, rfl⟩

end IOPComponent

end ZK60.Lib
