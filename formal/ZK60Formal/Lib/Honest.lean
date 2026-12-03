/-
D102 step 1 (`ZK60_D102_LEAN_COMPONENTS.md` §3.1, `IOPComponent`'s `honest`, `complete`, `refusal`): **the honest
prover, completeness and refusals of a component**, kept beside the soundness core (`IOPHonest c` over a component
`c`), so that `seq`, `fork` and every soundness theorem stay unchanged.

The honest prover answers each round from the statement, the witness and the challenges. Completeness: for a true
instance the honest transcript is accepted unless the run REFUSES (the code's refusals: a zero draw where zero is not
allowed, a degenerate challenge). The refusal probability over uniform challenges is bounded by `refuseErr param`, a
function of the parameters (D103). `HidingRefusal.lean`'s challenge-only and data-dependent refusal classes are the two
`RefusalKind`s.

The challenges are drawn uniformly: `W` digests per round (`W` at least every round's width), round `i` reading its
first `width i` of them (`chOfW`). The refusal bound holds for every such `W`, so composed components share one draw.

* `IOPHonest`: the witness relation `rel`, the honest messages `msgs`, the refusal predicate `refuses`, its kind, the
  parameters `param` and the bound `refuseErr`, with **`refuse_le`** (the refusal probability over uniform challenges
  is at most `refuseErr param`) and **`complete`** (a true instance's honest transcript is accepted or the run refuses).
* **`IOPHonest.complete_prob`**: a true instance's honest transcript is rejected with probability at most
  `refuseErr param`.
* **`IOPHonest.seq`**: the honest side along `IOPComponent.seq` (the first component reads only its own rounds'
  challenges, the second the rest): complete, with refusal bound the sum (`prob_or_prod_le`: a uniform pair, the first
  refusal, then the second at each first draw that does not refuse).
* **Witnesses**: `zeroDrawIOP` (one round, one Boolean challenge; the verifier rejects the draw `false`) and its honest
  side `zeroDrawHonest` (refuses on `false`; `refuse_le` at `1/2` from the exact probability of one coordinate,
  `prob_coord`); `zeroDraw_complete_prob` and `zeroDraw_seq_complete_prob` apply `complete_prob` to the component and to
  its composition with itself.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.IOPComponent
import ZK60Formal.HidingRefusal
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open ZK60.Sound

/-- **The two refusal kinds** (`HidingRefusal.lean`): refusals that depend only on the challenges (a zero draw), and
refusals that may depend on the data, with a count of the bad values per round. -/
inductive RefusalKind
  | challengeOnly
  | dataDependent (count : ℕ)
  deriving DecidableEq

/-! ## Uniform challenges -/

section Draw

variable {D : Type}

/-- **Round `i`'s challenge vector read off a draw** of `W` digests per round: its first `min (width i) W` digests
(all of them when `width i ≤ W`); none past the last round. -/
def chOfW (n : ℕ) (wd : ℕ → ℕ) (W : ℕ) (v : Fin n → Fin W → D) : ℕ → List D := fun i =>
  if h : i < n then List.ofFn (fun j : Fin (min (wd i) W) => v ⟨i, h⟩ (Fin.castLE (Nat.min_le_right _ _) j)) else []

/-- The challenges of the first `n` rounds (none after). -/
def cutCh (n : ℕ) (ch : ℕ → List D) : ℕ → List D := fun i => if i < n then ch i else []

/-- The challenges after the first `n` rounds, renumbered from `0`. -/
def shiftCh (n : ℕ) (ch : ℕ → List D) : ℕ → List D := fun j => ch (n + j)

/-- The first rounds of a draw for two schedules in a row are the first schedule's draw. -/
theorem cutCh_chOfW_append (n₁ n₂ : ℕ) (w₁ w₂ : ℕ → ℕ) (W : ℕ) (v₁ : Fin n₁ → Fin W → D)
    (v₂ : Fin n₂ → Fin W → D) :
    cutCh n₁ (chOfW (n₁ + n₂) (seqW n₁ w₁ w₂) W (Fin.append v₁ v₂)) = chOfW n₁ w₁ W v₁ := by
  funext i
  unfold cutCh chOfW
  by_cases hi : i < n₁
  · rw [ite_eq_left hi, dite_eq_left (by omega), dite_eq_left hi]
    have hw : min (seqW n₁ w₁ w₂ i) W = min (w₁ i) W := by simp [seqW, hi]
    rw [List.ofFn_congr hw]
    congr 1
    funext j
    have : (⟨i, by omega⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨i, hi⟩ := rfl
    rw [this, Fin.append_left]
    rfl
  · rw [ite_eq_right hi, dite_eq_right hi]

/-- The later rounds of a draw for two schedules in a row are the second schedule's draw. -/
theorem shiftCh_chOfW_append (n₁ n₂ : ℕ) (w₁ w₂ : ℕ → ℕ) (W : ℕ) (v₁ : Fin n₁ → Fin W → D)
    (v₂ : Fin n₂ → Fin W → D) :
    shiftCh n₁ (chOfW (n₁ + n₂) (seqW n₁ w₁ w₂) W (Fin.append v₁ v₂)) = chOfW n₂ w₂ W v₂ := by
  funext j
  unfold shiftCh chOfW
  by_cases hj : j < n₂
  · rw [dite_eq_left (by omega), dite_eq_left hj]
    have hw : min (seqW n₁ w₁ w₂ (n₁ + j)) W = min (w₂ j) W := by
      simp [seqW, show (n₁ + j) - n₁ = j by omega]
    rw [List.ofFn_congr hw]
    congr 1
    funext k
    have : (⟨n₁ + j, by omega⟩ : Fin (n₁ + n₂)) = Fin.natAdd n₁ ⟨j, hj⟩ := rfl
    rw [this, Fin.append_right]
    rfl
  · rw [dite_eq_right (by omega), dite_eq_right hj]

end Draw

/-! ## Probability on a uniform pair and on one coordinate -/

section Prob

/-- **A uniform pair, then two events**: if the first event has probability at most `e₁` and, at every first value
where it fails, the second has probability at most `e₂`, their union has probability at most `e₁ + e₂`. -/
theorem prob_or_prod_le {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (A : α → Prop)
    (B : α → β → Prop) (e₁ e₂ : ℝ≥0∞) (hA : (PMF.uniformOfFintype α).toOuterMeasure {a | A a} ≤ e₁)
    (hB : ∀ a, ¬ A a → (PMF.uniformOfFintype β).toOuterMeasure {b | B a b} ≤ e₂) :
    (PMF.uniformOfFintype (α × β)).toOuterMeasure {p | A p.1 ∨ B p.1 p.2} ≤ e₁ + e₂ := by
  classical
  rw [ZK60.Hiding.uniform_prod_eq_bind, PMF.toOuterMeasure_bind_apply]
  have hterm : ∀ a, ((PMF.uniformOfFintype β).map (fun b => (a, b))).toOuterMeasure {p | A p.1 ∨ B p.1 p.2}
      ≤ (if A a then 1 else 0) + e₂ := by
    intro a
    rw [PMF.toOuterMeasure_map_apply]
    by_cases ha : A a
    · rw [ite_eq_left ha]
      exact le_add_right (ZK60.Hiding.toOuterMeasure_le_one _ _)
    · rw [ite_eq_right ha, zero_add]
      refine le_trans (le_of_eq ?_) (hB a ha)
      congr 1
      ext b
      simp [ha]
  calc ∑' a, (PMF.uniformOfFintype α) a
        * ((PMF.uniformOfFintype β).map (fun b => (a, b))).toOuterMeasure {p | A p.1 ∨ B p.1 p.2}
      ≤ ∑' a, (PMF.uniformOfFintype α) a * ((if A a then 1 else 0) + e₂) :=
        ENNReal.tsum_le_tsum (fun a => mul_le_mul' le_rfl (hterm a))
    _ = ∑' a, ({a | A a} : Set α).indicator (PMF.uniformOfFintype α) a
        + ∑' a, (PMF.uniformOfFintype α) a * e₂ := by
        rw [← ENNReal.tsum_add]
        congr 1
        funext a
        rw [mul_add, Set.indicator_apply]
        by_cases ha : A a <;> simp [ha]
    _ = (PMF.uniformOfFintype α).toOuterMeasure {a | A a} + e₂ := by
        rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ e₁ + e₂ := add_le_add hA le_rfl

/-- **One coordinate of a uniform draw is uniform.** -/
theorem prob_coord {n W : ℕ} {D : Type} [Fintype D] [Nonempty D] (i : Fin n) (j : Fin W) (P : D → Prop) :
    (PMF.uniformOfFintype (Fin n → Fin W → D)).toOuterMeasure {v | P (v i j)}
      = (PMF.uniformOfFintype D).toOuterMeasure {d | P d} := by
  classical
  let e : (Fin n → Fin W → D) ≃ D × (({k // k ≠ j} → D) × ({k // k ≠ i} → Fin W → D)) :=
    (Equiv.funSplitAt i (Fin W → D)).trans
      ((Equiv.prodCongr (Equiv.funSplitAt j D) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  calc (PMF.uniformOfFintype (Fin n → Fin W → D)).toOuterMeasure {v | P (v i j)}
      = (PMF.uniformOfFintype (Fin n → Fin W → D)).toOuterMeasure {v | (fun p => P p.1) (e v)} := rfl
    _ = (PMF.uniformOfFintype (D × (({k // k ≠ j} → D) × ({k // k ≠ i} → Fin W → D)))).toOuterMeasure
          {p | P p.1} := prob_equiv_comp e (fun p => P p.1)
    _ = (PMF.uniformOfFintype D).toOuterMeasure {d | P d} := by
        rw [ZK60.Hiding.uniform_prod_eq_bind, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
        congr 1
        funext d
        rw [PMF.toOuterMeasure_map_apply, Set.indicator_apply]
        by_cases hd : P d
        · have hs : (fun b => (d, b)) ⁻¹' {p : D × (({k // k ≠ j} → D) × ({k // k ≠ i} → Fin W → D)) | P p.1}
              = Set.univ := by
            ext b
            simp [hd]
          rw [hs, (PMF.toOuterMeasure_apply_eq_one_iff _ Set.univ).mpr (Set.subset_univ _)]
          simp [hd]
        · have hs : (fun b => (d, b)) ⁻¹' {p : D × (({k // k ≠ j} → D) × ({k // k ≠ i} → Fin W → D)) | P p.1}
              = ∅ := by
            ext b
            simp [hd]
          rw [hs, MeasureTheory.measure_empty]
          simp [hd]

end Prob

/-! ## The honest side of a component -/

/-- **The honest side of a component**: the prover, completeness, and refusals with a symbolic bound. -/
structure IOPHonest {Stmt Msg D : Type} [Fintype D] [Nonempty D] (c : IOPComponent Stmt Msg D) (Wit Θ : Type) where
  rel : Stmt → Wit → Prop
  msgs : Stmt → Wit → (ℕ → List D) → ℕ → Msg
  refuses : Stmt → Wit → (ℕ → List D) → Prop
  kind : RefusalKind
  param : Θ
  refuseErr : Θ → ℝ≥0∞
  refuse_le : ∀ W, (∀ i, i < c.rounds → c.width i ≤ W) → ∀ x w, rel x w →
    (PMF.uniformOfFintype (Fin c.rounds → Fin W → D)).toOuterMeasure
      {v | refuses x w (chOfW c.rounds c.width W v)} ≤ refuseErr param
  complete : ∀ x w (ch : ℕ → List D), rel x w →
    c.accepts x ((List.range c.rounds).map (fun i => (msgs x w ch i, ch i))) ∨ refuses x w ch

namespace IOPHonest

variable {Stmt Msg D Wit Θ : Type} [Fintype D] [Nonempty D] {c : IOPComponent Stmt Msg D}

/-- **The honest transcript at the challenges `ch`.** -/
def honestTr (h : IOPHonest c Wit Θ) (x : Stmt) (w : Wit) (ch : ℕ → List D) : List (Msg × List D) :=
  (List.range c.rounds).map (fun i => (h.msgs x w ch i, ch i))

theorem honestTr_length (h : IOPHonest c Wit Θ) (x : Stmt) (w : Wit) (ch : ℕ → List D) :
    (h.honestTr x w ch).length = c.rounds := by
  simp [honestTr]

/-- **Without a refusal, a true instance's honest transcript is accepted.** -/
theorem complete_of_not_refuses (h : IOPHonest c Wit Θ) {x : Stmt} {w : Wit} {ch : ℕ → List D} (hr : h.rel x w)
    (hn : ¬ h.refuses x w ch) : c.accepts x (h.honestTr x w ch) :=
  (h.complete x w ch hr).resolve_right hn

/-- **Completeness in probability**: over uniform challenges (`W` digests per round, at least every width), a true
instance's honest transcript is rejected with probability at most `refuseErr param`. -/
theorem complete_prob (h : IOPHonest c Wit Θ) (W : ℕ) (hW : ∀ i, i < c.rounds → c.width i ≤ W) {x : Stmt}
    {w : Wit} (hr : h.rel x w) :
    (PMF.uniformOfFintype (Fin c.rounds → Fin W → D)).toOuterMeasure
      {v | ¬ c.accepts x (h.honestTr x w (chOfW c.rounds c.width W v))} ≤ h.refuseErr h.param :=
  le_trans (MeasureTheory.measure_mono (fun _ hv => ((h.complete x w _ hr).resolve_left hv)))
    (h.refuse_le W hW x w hr)

/-- The refusal bound as a budget term. -/
def budget (h : IOPHonest c Wit Θ) (label : String) : Budget Θ := [⟨label, h.refuseErr⟩]

end IOPHonest

/-! ## Completeness along `seq` -/

section Seq

variable {Stmt Msg D Wit Wit₂ Θ : Type} [Fintype D] [Nonempty D]

/-- **The honest side along a sequence.** The first component's honest side reads only its own rounds' challenges
(`cutCh`), the second's the rest (`shiftCh`) on the first's statement and honest transcript, with a hand-down witness
`pass`; `passes`: an accepted first transcript of a true instance makes the second statement true with the handed-down
witness. Both sides share their parameters (`hθ`); the refusal bound is the sum. -/
noncomputable def IOPHonest.seq (c₁ : IOPComponent Stmt Msg D) (c₂ : IOPComponent (Stmt × List (Msg × List D)) Msg D)
    (hand : ∀ x τ₁, τ₁.length = c₁.rounds → c₂.state (x, τ₁) [] → c₁.state x τ₁)
    (h₁ : IOPHonest c₁ Wit Θ) (h₂ : IOPHonest c₂ Wit₂ Θ) (hθ : h₂.param = h₁.param)
    (pass : Stmt → Wit → (ℕ → List D) → Wit₂)
    (passes : ∀ x w ch, h₁.rel x w → c₁.accepts x (h₁.honestTr x w ch)
      → h₂.rel (x, h₁.honestTr x w ch) (pass x w ch)) :
    IOPHonest (c₁.seq c₂ hand) Wit Θ where
  rel := h₁.rel
  msgs x w ch i :=
    if i < c₁.rounds then h₁.msgs x w (cutCh c₁.rounds ch) i
    else h₂.msgs (x, h₁.honestTr x w (cutCh c₁.rounds ch)) (pass x w (cutCh c₁.rounds ch)) (shiftCh c₁.rounds ch)
      (i - c₁.rounds)
  refuses x w ch := h₁.refuses x w (cutCh c₁.rounds ch)
    ∨ h₂.refuses (x, h₁.honestTr x w (cutCh c₁.rounds ch)) (pass x w (cutCh c₁.rounds ch)) (shiftCh c₁.rounds ch)
  kind := h₁.kind
  param := h₁.param
  refuseErr θ := h₁.refuseErr θ + h₂.refuseErr θ
  refuse_le W hW x w hr := by
    have hW₁ : ∀ i, i < c₁.rounds → c₁.width i ≤ W := fun i hi => by
      have := hW i (by show i < c₁.rounds + c₂.rounds; omega)
      simpa [IOPComponent.seq, seqW, hi] using this
    have hW₂ : ∀ j, j < c₂.rounds → c₂.width j ≤ W := fun j hj => by
      have := hW (c₁.rounds + j) (by show c₁.rounds + j < c₁.rounds + c₂.rounds; omega)
      simpa [IOPComponent.seq, seqW, show c₁.rounds + j - c₁.rounds = j by omega] using this
    let e := (Fin.appendEquiv c₁.rounds c₂.rounds : (Fin c₁.rounds → Fin W → D) × (Fin c₂.rounds → Fin W → D)
      ≃ (Fin (c₁.rounds + c₂.rounds) → Fin W → D)).symm
    have hset : ∀ v : Fin (c₁.rounds + c₂.rounds) → Fin W → D,
        Fin.append (e v).1 (e v).2 = v := fun v => (Fin.appendEquiv c₁.rounds c₂.rounds).apply_symm_apply v
    calc (PMF.uniformOfFintype (Fin (c₁.rounds + c₂.rounds) → Fin W → D)).toOuterMeasure
          {v | h₁.refuses x w (cutCh c₁.rounds (chOfW (c₁.rounds + c₂.rounds) (seqW c₁.rounds c₁.width c₂.width) W v))
            ∨ h₂.refuses (x, h₁.honestTr x w (cutCh c₁.rounds
                (chOfW (c₁.rounds + c₂.rounds) (seqW c₁.rounds c₁.width c₂.width) W v)))
              (pass x w (cutCh c₁.rounds (chOfW (c₁.rounds + c₂.rounds) (seqW c₁.rounds c₁.width c₂.width) W v)))
              (shiftCh c₁.rounds (chOfW (c₁.rounds + c₂.rounds) (seqW c₁.rounds c₁.width c₂.width) W v))}
        = (PMF.uniformOfFintype (Fin (c₁.rounds + c₂.rounds) → Fin W → D)).toOuterMeasure
          {v | (fun p : (Fin c₁.rounds → Fin W → D) × (Fin c₂.rounds → Fin W → D) =>
              h₁.refuses x w (chOfW c₁.rounds c₁.width W p.1)
              ∨ h₂.refuses (x, h₁.honestTr x w (chOfW c₁.rounds c₁.width W p.1))
                (pass x w (chOfW c₁.rounds c₁.width W p.1)) (chOfW c₂.rounds c₂.width W p.2)) (e v)} := by
          congr 1
          ext v
          simp only [Set.mem_ofPred_eq]
          conv_lhs => rw [← hset v]
          rw [cutCh_chOfW_append, shiftCh_chOfW_append]
      _ = (PMF.uniformOfFintype ((Fin c₁.rounds → Fin W → D) × (Fin c₂.rounds → Fin W → D))).toOuterMeasure
          {p | h₁.refuses x w (chOfW c₁.rounds c₁.width W p.1)
            ∨ h₂.refuses (x, h₁.honestTr x w (chOfW c₁.rounds c₁.width W p.1))
              (pass x w (chOfW c₁.rounds c₁.width W p.1)) (chOfW c₂.rounds c₂.width W p.2)} :=
          prob_equiv_comp e (fun p : (Fin c₁.rounds → Fin W → D) × (Fin c₂.rounds → Fin W → D) =>
            h₁.refuses x w (chOfW c₁.rounds c₁.width W p.1)
              ∨ h₂.refuses (x, h₁.honestTr x w (chOfW c₁.rounds c₁.width W p.1))
                (pass x w (chOfW c₁.rounds c₁.width W p.1)) (chOfW c₂.rounds c₂.width W p.2))
      _ ≤ h₁.refuseErr h₁.param + h₂.refuseErr h₁.param := by
          refine prob_or_prod_le _ (fun v₁ v₂ => h₂.refuses (x, h₁.honestTr x w (chOfW c₁.rounds c₁.width W v₁))
            (pass x w (chOfW c₁.rounds c₁.width W v₁)) (chOfW c₂.rounds c₂.width W v₂)) _ _
            (h₁.refuse_le W hW₁ x w hr) (fun v₁ hv₁ => ?_)
          rw [← hθ]
          exact h₂.refuse_le W hW₂ _ _ (passes x w _ hr (h₁.complete_of_not_refuses hr hv₁))
  complete x w ch hr := by
    by_cases hr₁ : h₁.refuses x w (cutCh c₁.rounds ch)
    · exact Or.inr (Or.inl hr₁)
    have ha₁ := h₁.complete_of_not_refuses hr hr₁
    have hr₂ := passes x w _ hr ha₁
    rcases h₂.complete _ _ (shiftCh c₁.rounds ch) hr₂ with ha₂ | hr₂'
    · refine Or.inl ?_
      show c₂.accepts (x, (((List.range (c₁.rounds + c₂.rounds)).map _).take c₁.rounds))
        (((List.range (c₁.rounds + c₂.rounds)).map _).drop c₁.rounds)
      rw [List.range_add, List.map_append, List.take_left' (by simp), List.drop_left' (by simp), List.map_map]
      have e₁ : (List.range c₁.rounds).map (fun i => ((if i < c₁.rounds then h₁.msgs x w (cutCh c₁.rounds ch) i
            else h₂.msgs (x, h₁.honestTr x w (cutCh c₁.rounds ch)) (pass x w (cutCh c₁.rounds ch))
              (shiftCh c₁.rounds ch) (i - c₁.rounds)), ch i))
          = h₁.honestTr x w (cutCh c₁.rounds ch) := by
        unfold IOPHonest.honestTr
        refine List.map_congr_left (fun i hi => ?_)
        have hi' := List.mem_range.mp hi
        simp [hi', cutCh]
      rw [e₁]
      convert ha₂ using 2
      funext i
      simp only [Function.comp_apply, shiftCh, show ¬ (c₁.rounds + i < c₁.rounds) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
    · exact Or.inr (Or.inr hr₂')

theorem seq_refuseErr (c₁ : IOPComponent Stmt Msg D) (c₂ : IOPComponent (Stmt × List (Msg × List D)) Msg D)
    (hand : ∀ x τ₁, τ₁.length = c₁.rounds → c₂.state (x, τ₁) [] → c₁.state x τ₁)
    (h₁ : IOPHonest c₁ Wit Θ) (h₂ : IOPHonest c₂ Wit₂ Θ) (hθ : h₂.param = h₁.param)
    (pass : Stmt → Wit → (ℕ → List D) → Wit₂)
    (passes : ∀ x w ch, h₁.rel x w → c₁.accepts x (h₁.honestTr x w ch)
      → h₂.rel (x, h₁.honestTr x w ch) (pass x w ch)) (θ : Θ) :
    (IOPHonest.seq c₁ c₂ hand h₁ h₂ hθ pass passes).refuseErr θ = h₁.refuseErr θ + h₂.refuseErr θ := rfl

end Seq

/-! ## Witnesses: a component that refuses a zero draw -/

section Witness

/-- **A one-round component with one Boolean challenge** for the claim `lang`; its state is the claim (round error
`0`); its verifier asks the claim and rejects the draw `false` (the code's "zero draw" refusal class). -/
def zeroDrawIOP {Stmt : Type} (lang : Stmt → Prop) : IOPComponent Stmt Unit Bool where
  rounds := 1
  width _ := 1
  width_pos _ := Nat.one_pos
  hasMsg _ := false
  lang := lang
  state x _ := lang x
  err _ := 0
  rbr := ⟨fun _ _ _ _ hns => le_of_eq
    (MeasureTheory.measure_mono_null (fun _ hb => (hns hb).elim) MeasureTheory.measure_empty)⟩
  start _ hx := hx
  accepts x τ := lang x ∧ ∀ r ∈ τ, r.2 ≠ [false]
  final _ _ _ h := h.1

/-- Round `0`'s challenge of a draw of `W ≥ 1` bits per round is the draw's first bit. -/
theorem chOfW_zeroDraw {W : ℕ} (hW : 1 ≤ W) (v : Fin 1 → Fin W → Bool) :
    chOfW 1 (fun _ => 1) W v 0 = [v 0 ⟨0, hW⟩] := by
  unfold chOfW
  rw [dite_eq_left Nat.one_pos]
  have hm : min 1 W = 1 := Nat.min_eq_left hW
  rw [List.ofFn_congr hm]
  rfl

/-- **The honest side of `zeroDrawIOP`**: the prover sends nothing, refuses exactly on the draw `false`, and the
refusal bound is `1/|D|` at `|D| = 2` (`param = 2`). -/
noncomputable def zeroDrawHonest {Stmt : Type} (lang : Stmt → Prop) : IOPHonest (zeroDrawIOP lang) Unit ℕ where
  rel x _ := lang x
  msgs _ _ _ _ := ()
  refuses _ _ ch := ch 0 = [false]
  kind := .challengeOnly
  param := 2
  refuseErr n := (n : ℝ≥0∞)⁻¹
  refuse_le W hW _ _ _ := by
    have hW1 : 1 ≤ W := hW 0 Nat.one_pos
    show (PMF.uniformOfFintype (Fin 1 → Fin W → Bool)).toOuterMeasure
      {v | chOfW 1 (fun _ => 1) W v 0 = [false]} ≤ ((2 : ℕ) : ℝ≥0∞)⁻¹
    have hs : {v : Fin 1 → Fin W → Bool | chOfW 1 (fun _ => 1) W v 0 = [false]}
        = {v : Fin 1 → Fin W → Bool | (fun b : Bool => b = false) (v 0 ⟨0, hW1⟩)} := by
      ext v
      show chOfW 1 (fun _ => 1) W v 0 = [false] ↔ v 0 ⟨0, hW1⟩ = false
      rw [chOfW_zeroDraw hW1, List.cons.injEq]
      simp
    rw [hs, prob_coord (0 : Fin 1) ⟨0, hW1⟩ (fun b : Bool => b = false), ZK60.Sound.prob_uniform_eq_card]
    have hc : (Finset.univ.filter (fun b : Bool => b = false)).card = 1 := by decide
    rw [hc, Fintype.card_bool]
    simp [one_div]
  complete x _ ch hx := by
    by_cases h0 : ch 0 = [false]
    · exact Or.inr h0
    · refine Or.inl ⟨hx, fun r hr => ?_⟩
      have hr' : r = ((), ch 0) := List.mem_singleton.mp hr
      rw [hr']
      exact h0

/-- **`complete_prob` applied**: for a true claim, the honest transcript of `zeroDrawIOP` over a uniform draw of one bit
per round is rejected with probability at most `1/2`. -/
theorem zeroDraw_complete_prob : (PMF.uniformOfFintype (Fin 1 → Fin 1 → Bool)).toOuterMeasure
      {v | ¬ (zeroDrawIOP (fun b : Bool => b = true)).accepts true
        ((zeroDrawHonest (fun b : Bool => b = true)).honestTr true () (chOfW 1 (fun _ => 1) 1 v))}
      ≤ ((2 : ℕ) : ℝ≥0∞)⁻¹ :=
  (zeroDrawHonest (fun b : Bool => b = true)).complete_prob 1 (fun _ _ => le_rfl) (x := true) (w := ()) rfl

/-- The second stage of the witness composition: `zeroDrawIOP` on the first stage's statement and transcript. -/
def zeroDraw₂ : IOPComponent (Bool × List (Unit × List Bool)) Unit Bool :=
  zeroDrawIOP (fun y : Bool × List (Unit × List Bool) => y.1 = true)

theorem zeroDraw_hand : ∀ (x : Bool) (τ₁ : List (Unit × List Bool)),
    τ₁.length = (zeroDrawIOP (fun b : Bool => b = true)).rounds → zeroDraw₂.state (x, τ₁) [] →
      (zeroDrawIOP (fun b : Bool => b = true)).state x τ₁ := fun _ _ _ h => h

/-- **The witness composition**: `zeroDrawIOP` followed by itself, with their honest sides (`IOPHonest.seq`). -/
noncomputable def zeroDrawSeqHonest :
    IOPHonest ((zeroDrawIOP (fun b : Bool => b = true)).seq zeroDraw₂ zeroDraw_hand) Unit ℕ :=
  IOPHonest.seq _ _ zeroDraw_hand (zeroDrawHonest (fun b : Bool => b = true))
    (zeroDrawHonest (fun y : Bool × List (Unit × List Bool) => y.1 = true)) rfl (fun _ _ _ => ())
    (fun _ _ _ hr _ => hr)

/-- **`complete_prob` applied to the composition**: the honest transcript of the two-round composite over a uniform
draw of one bit per round is rejected with probability at most `1/2 + 1/2`. -/
theorem zeroDraw_seq_complete_prob :
    (PMF.uniformOfFintype (Fin ((zeroDrawIOP (fun b : Bool => b = true)).seq zeroDraw₂ zeroDraw_hand).rounds
        → Fin 1 → Bool)).toOuterMeasure
      {v | ¬ ((zeroDrawIOP (fun b : Bool => b = true)).seq zeroDraw₂ zeroDraw_hand).accepts true
        (zeroDrawSeqHonest.honestTr true ()
          (chOfW ((zeroDrawIOP (fun b : Bool => b = true)).seq zeroDraw₂ zeroDraw_hand).rounds
            ((zeroDrawIOP (fun b : Bool => b = true)).seq zeroDraw₂ zeroDraw_hand).width 1 v))}
      ≤ ((2 : ℕ) : ℝ≥0∞)⁻¹ + ((2 : ℕ) : ℝ≥0∞)⁻¹ :=
  zeroDrawSeqHonest.complete_prob 1 (fun i _ => by
    show seqW 1 (fun _ => 1) (fun _ => 1) i ≤ 1
    unfold seqW
    split <;> exact le_rfl) (x := true) (w := ()) rfl

/-- **The two refusal kinds differ.** -/
theorem refuseKind_distinct : RefusalKind.challengeOnly ≠ RefusalKind.dataDependent 0 := by decide

end Witness

/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace Honest

/-- **Premises and honest acceptance of the honest side** (`zeroDrawHonest`): a true instance with its witness and a
draw width `W = 1` at least every round's width (premises of `complete_prob`); the honest transcript at the draw
`true` (the prover does not refuse) is accepted, and `complete_prob` bounds the rejection probability by `1/2`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises x := (zeroDrawHonest (fun b : Bool => b = true)).rel x ()
    ∧ ∀ i, i < (zeroDrawIOP (fun b : Bool => b = true)).rounds → (zeroDrawIOP (fun b : Bool => b = true)).width i ≤ 1
  honestAccepts x := (zeroDrawIOP (fun b : Bool => b = true)).accepts x
      ((zeroDrawHonest (fun b : Bool => b = true)).honestTr x () (chOfW 1 (fun _ => 1) 1 (fun _ _ => true)))
    ∧ (PMF.uniformOfFintype (Fin 1 → Fin 1 → Bool)).toOuterMeasure
      {v | ¬ (zeroDrawIOP (fun b : Bool => b = true)).accepts x
        ((zeroDrawHonest (fun b : Bool => b = true)).honestTr x () (chOfW 1 (fun _ => 1) 1 v))}
        ≤ ((2 : ℕ) : ℝ≥0∞)⁻¹

/-- The fixture `true`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, ⟨rfl, fun _ _ => le_rfl⟩, ⟨rfl, by decide⟩, zeroDraw_complete_prob⟩

end Honest

end ZK60.Lib
