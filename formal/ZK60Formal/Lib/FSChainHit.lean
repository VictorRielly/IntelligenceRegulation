/-
D102 step 3.1 (`ZK60_D102_LEAN_COMPONENTS.md` §1.4, §4 row 3): **the wide-digest hit lemma, stated once.**

The tree has three versions of the wide fresh-hit lemma, each a special case of the next only in one direction:
* `wideHit_prob_le` (`FSWide.lean`): widths read off the query alone, one bound `ε` per position: `T·ε`;
* `wideHit_prob_le_pos` (`FSPathWide.lean`): widths read off the query alone, a bound `f P y` per position, summed
  along the run: `B`;
* `wideHitP_prob_le` (`FSTree.lean`): widths read off the LOG before the query (a tree's branches), one bound `ε`.
Here **`wideHitP_prob_le_pos`** has both: widths and next queries read off the log before the query, and a bound
`f P y` per position whose sum along the run is at most `B` for every oracle. The proof is the swap bijection of
`wideHitP_prob_le` for each log prefix, with the charge of `wideHit_prob_le_pos` read prefix by prefix and the
prefixes summed back oracle by oracle (`Finset.sum_fiberwise_of_maps_to`).

The three old statements are its one-line corollaries (`wideHit_prob_le`, `wideHit_prob_le_pos`, `wideHitP_prob_le`
in namespace `ZK60.Lib.FSCompat`, each with the exact statement of the original).

**Error term** (D103): `B`, any bound on `Σ_{t < T} gpos f (log) t`; with a constant charge `ε` it is `T·ε`
(`gposSum_const_le`).

**Non-vacuity**: `nonVacuity` (the standard witness: a one-query computation, the bad set "the digest is `true`", the
charge `1/2`; the premises hold and the hit happens under the oracle answering `true`), `hitFixture` (the lemma applied
to it: probability at most `1/2 < 1`), and `hit_happens` (the event is not empty).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.FSTree
import ZK60Formal.FSPathWide
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open Finset ZK60.Sound

section HitPos

variable {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]

/-- **The wide-digest lemma, widths read off the log, with a position-dependent bound.** For a computation making at
most `T` queries, widths `wd P y` and next queries `nx P y` read off the log `P` before the query, and a set `Bad`
whose probability under a uniform vector of that width is at most `f P y`: if the charges along the run sum to at most
`B` for every oracle, a wide fresh hit has probability at most `B`. -/
theorem wideHitP_prob_le_pos {α : Type} (A : OC Q D α) (T : ℕ) (hA : A.Bounded T)
    (wd : List (Q × D) → Q → ℕ) (nx : List (Q × D) → Q → ℕ → D → Q)
    (hinj : ∀ P y (b : Fin (wd P y) → D), Function.Injective (widePts y (nx P y) b))
    (Bad : List (Q × D) → Q → List D → Prop) (f : List (Q × D) → Q → ℝ≥0∞)
    (hBad : ∀ P y, (PMF.uniformOfFintype (Fin (wd P y) → D)).toOuterMeasure {b | Bad P y (List.ofFn b)} ≤ f P y)
    (B : ℝ≥0∞) (hB : ∀ H, ∑ t ∈ range T, gpos f (A.runLog H).2 t ≤ B) :
    prH (fun H => WideHitP wd nx Bad H (A.runLog H).2) ≤ B := by
  classical
  set μ := (PMF.uniformOfFintype (Q → D)).toOuterMeasure
  let G : ℕ → Q → (Q → D) → Prop := fun t y H =>
    ∃ e, (A.runLog H).2[t]? = some e ∧ e.1 = y ∧ y ∉ ((A.runLog H).2.take t).map Prod.fst
  -- the event at position `t`, query `y` and log prefix `P₀`
  let W : ℕ → (y : Q) → (P₀ : List (Q × D)) → (Q → D) → (Fin (wd P₀ y) → D) → Prop := fun t y P₀ H b =>
    (G t y H ∧ (A.runLog H).2.take t = P₀) ∧ (∀ j, widePts y (nx P₀ y) b j ∉ P₀.map Prod.fst)
      ∧ Bad P₀ y (List.ofFn b)
  let E : ℕ → (Q → D) → Prop := fun t H => ∃ y, W t y ((A.runLog H).2.take t) H
    (wideVals H y (nx ((A.runLog H).2.take t) y) (wd ((A.runLog H).2.take t) y))
  have hsub : {H | WideHitP wd nx Bad H (A.runLog H).2} ⊆ ⋃ t ∈ range T, {H | E t H} := by
    intro H hH
    obtain ⟨t, e, h1, h2, h3, h4⟩ := hH
    have ht : t < (A.runLog H).2.length := (List.getElem?_eq_some_iff.mp h1).1
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_range]
    exact ⟨t, lt_of_lt_of_le ht (OC.runLog_length_le H A T hA), e.1, ⟨⟨e, h1, rfl, h2⟩, rfl⟩, h3, h4⟩
  -- one position, one query, one log prefix: the bijection, at the prefix's charge
  have hcount : ∀ t y P₀, ((univ.filter (fun H => W t y P₀ H (wideVals H y (nx P₀ y) (wd P₀ y)))).card : ℝ≥0∞)
      ≤ f P₀ y * (univ.filter (fun H => G t y H ∧ (A.runLog H).2.take t = P₀)).card := by
    intro t y P₀
    have hD0 : ((Fintype.card D ^ wd P₀ y : ℕ) : ℝ≥0∞) ≠ 0 := by
      have : Fintype.card D ^ wd P₀ y ≠ 0 := pow_ne_zero _ Fintype.card_ne_zero
      exact_mod_cast this
    have hDt : ((Fintype.card D ^ wd P₀ y : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hinv : ∀ H, W t y P₀ H (wideVals H y (nx P₀ y) (wd P₀ y)) → ∀ e,
        W t y P₀ (Function.extend (widePts y (nx P₀ y) (wideVals H y (nx P₀ y) (wd P₀ y))) e H)
          (wideVals H y (nx P₀ y) (wd P₀ y)) := by
      intro H hW e
      obtain ⟨⟨⟨e₀, h1, h2, h3⟩, hP⟩, hpts, hbad⟩ := hW
      set H' := Function.extend (widePts y (nx P₀ y) (wideVals H y (nx P₀ y) (wd P₀ y))) e H
      have hagree : ∀ e' ∈ (A.runLog H).2.take t, H' e'.1 = H e'.1 := by
        intro e' he'
        refine Function.extend_apply' _ _ _ ?_
        rintro ⟨a, ha⟩
        have hmem : e'.1 ∈ P₀.map Prod.fst := by
          rw [← hP]
          exact List.mem_map_of_mem he'
        exact hpts a (ha ▸ hmem)
      have hag := OC.runLog_take_agree H H' A t hagree
      refine ⟨⟨?_, by rw [hag.1]; exact hP⟩, hpts, hbad⟩
      have hq : ((A.runLog H').2[t]?).map Prod.fst = some y := by
        rw [hag.2, h1]
        simp [h2]
      obtain ⟨e', he', he'1⟩ := Option.map_eq_some_iff.mp hq
      exact ⟨e', he', he'1, by rw [hag.1]; exact h3⟩
    have hA1 := wide_card_le y (nx P₀ y) (wd P₀ y) (hinj P₀ y) (W t y P₀) hinv
    have hslice : ∀ H, ((univ.filter (fun b : Fin (wd P₀ y) → D => W t y P₀ H b)).card : ℝ≥0∞)
        ≤ (if G t y H ∧ (A.runLog H).2.take t = P₀ then f P₀ y * ((Fintype.card D ^ wd P₀ y : ℕ) : ℝ≥0∞)
          else 0) := by
      intro H
      split_ifs with hG
      · have hb := hBad P₀ y
        rw [prob_uniform_eq_card (fun b : Fin (wd P₀ y) → D => Bad P₀ y (List.ofFn b)),
          ENNReal.div_le_iff (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)] at hb
        refine le_trans ?_ (le_of_eq_of_le rfl (hb.trans (le_of_eq ?_)))
        · exact_mod_cast card_le_card (fun b hb' => by
            simp only [mem_filter, mem_univ, true_and] at hb' ⊢
            exact hb'.2.2)
        · rw [Fintype.card_fun, Fintype.card_fin]
      · have : univ.filter (fun b : Fin (wd P₀ y) → D => W t y P₀ H b) = ∅ :=
          filter_eq_empty_iff.mpr (fun b _ hb => hG hb.1)
        simp [this]
    have hB' : ((univ.filter (fun p : (Q → D) × (Fin (wd P₀ y) → D) => W t y P₀ p.1 p.2)).card : ℝ≥0∞)
        ≤ f P₀ y * ((Fintype.card D ^ wd P₀ y : ℕ) : ℝ≥0∞)
          * (univ.filter (fun H => G t y H ∧ (A.runLog H).2.take t = P₀)).card := by
      rw [card_filter_prod (fun p : (Q → D) × (Fin (wd P₀ y) → D) => W t y P₀ p.1 p.2), Nat.cast_sum]
      calc ∑ H : Q → D, ((univ.filter (fun b : Fin (wd P₀ y) → D => W t y P₀ H b)).card : ℝ≥0∞)
          ≤ ∑ H : Q → D, (if G t y H ∧ (A.runLog H).2.take t = P₀
              then f P₀ y * ((Fintype.card D ^ wd P₀ y : ℕ) : ℝ≥0∞) else 0) :=
            sum_le_sum (fun H _ => hslice H)
        _ = f P₀ y * ((Fintype.card D ^ wd P₀ y : ℕ) : ℝ≥0∞)
              * (univ.filter (fun H => G t y H ∧ (A.runLog H).2.take t = P₀)).card := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have h2 : ((univ.filter (fun H => W t y P₀ H (wideVals H y (nx P₀ y) (wd P₀ y)))).card : ℝ≥0∞)
        * ((Fintype.card D ^ wd P₀ y : ℕ) : ℝ≥0∞)
        ≤ f P₀ y * (univ.filter (fun H => G t y H ∧ (A.runLog H).2.take t = P₀)).card
          * ((Fintype.card D ^ wd P₀ y : ℕ) : ℝ≥0∞) := by
      calc _ ≤ ((univ.filter (fun p : (Q → D) × (Fin (wd P₀ y) → D) => W t y P₀ p.1 p.2)).card : ℝ≥0∞) := by
            exact_mod_cast hA1
        _ ≤ _ := hB'
        _ = _ := by ring
    exact (ENNReal.mul_le_mul_iff_left hD0 hDt).mp h2
  -- one position, one query: the log prefixes summed back, oracle by oracle
  have hfib : ∀ t y, ((univ.filter (fun H => W t y ((A.runLog H).2.take t) H
        (wideVals H y (nx ((A.runLog H).2.take t) y) (wd ((A.runLog H).2.take t) y)))).card : ℝ≥0∞)
      ≤ ∑ H : Q → D, (if G t y H then f ((A.runLog H).2.take t) y else 0) := by
    intro t y
    set img := univ.image (fun H : Q → D => (A.runLog H).2.take t) with himg
    have hsub2 : univ.filter (fun H => W t y ((A.runLog H).2.take t) H
          (wideVals H y (nx ((A.runLog H).2.take t) y) (wd ((A.runLog H).2.take t) y)))
        ⊆ img.biUnion (fun P₀ => univ.filter (fun H => W t y P₀ H (wideVals H y (nx P₀ y) (wd P₀ y)))) := by
      intro H hH
      refine mem_biUnion.mpr ⟨(A.runLog H).2.take t, mem_image_of_mem _ (mem_univ H), ?_⟩
      simp only [mem_filter, mem_univ, true_and] at hH ⊢
      exact hH
    have hfiber : ∀ P₀ ∈ img, f P₀ y * ((univ.filter (fun H => G t y H ∧ (A.runLog H).2.take t = P₀)).card : ℝ≥0∞)
        = ∑ H ∈ (univ.filter (fun H => G t y H)).filter (fun H => (A.runLog H).2.take t = P₀),
            f ((A.runLog H).2.take t) y := by
      intro P₀ _
      rw [filter_filter, sum_congr rfl (fun H hH => by rw [(mem_filter.mp hH).2.2]), sum_const, nsmul_eq_mul,
        mul_comm]
    calc ((univ.filter (fun H => W t y ((A.runLog H).2.take t) H
          (wideVals H y (nx ((A.runLog H).2.take t) y) (wd ((A.runLog H).2.take t) y)))).card : ℝ≥0∞)
        ≤ ∑ P₀ ∈ img, ((univ.filter (fun H => W t y P₀ H (wideVals H y (nx P₀ y) (wd P₀ y)))).card : ℝ≥0∞) := by
          exact_mod_cast (card_le_card hsub2).trans card_biUnion_le
      _ ≤ ∑ P₀ ∈ img, f P₀ y * ((univ.filter (fun H => G t y H ∧ (A.runLog H).2.take t = P₀)).card : ℝ≥0∞) :=
          sum_le_sum (fun P₀ _ => hcount t y P₀)
      _ = ∑ P₀ ∈ img, ∑ H ∈ (univ.filter (fun H => G t y H)).filter (fun H => (A.runLog H).2.take t = P₀),
            f ((A.runLog H).2.take t) y := sum_congr rfl hfiber
      _ = ∑ H ∈ univ.filter (fun H => G t y H), f ((A.runLog H).2.take t) y :=
          sum_fiberwise_of_maps_to (fun H _ => mem_image_of_mem _ (mem_univ H)) _
      _ = ∑ H : Q → D, (if G t y H then f ((A.runLog H).2.take t) y else 0) := sum_filter _ _
  -- one position: only the query actually asked there is named
  have hone : ∀ t H, ∑ y, (if G t y H then f ((A.runLog H).2.take t) y else 0) ≤ gpos f (A.runLog H).2 t := by
    intro t H
    by_cases hex : ∃ y, G t y H
    · obtain ⟨y₀, e₀, h1, h2, -⟩ := hex
      have hsum : ∑ y, (if G t y H then f ((A.runLog H).2.take t) y else 0)
          ≤ f ((A.runLog H).2.take t) y₀ := by
        rw [Finset.sum_eq_single y₀]
        · split_ifs <;> simp
        · intro y _ hy
          refine ite_eq_right ?_
          rintro ⟨e', h1', h2', -⟩
          rw [h1, Option.some.injEq] at h1'
          subst h1'
          exact hy (h2'.symm.trans h2)
        · intro h
          exact absurd (mem_univ _) h
      refine hsum.trans (le_of_eq ?_)
      simp only [gpos, h1, h2]
    · simp only [not_exists] at hex
      have h0 : ∀ y, (if G t y H then f ((A.runLog H).2.take t) y else 0) = 0 := fun y => ite_eq_right (hex y)
      simp only [h0, sum_const_zero]
      exact zero_le
  have hpos : ∀ t, μ {H | E t H} ≤ (∑ H : Q → D, gpos f (A.runLog H).2 t) / Fintype.card (Q → D) := by
    intro t
    rw [prob_uniform_eq_card (E t)]
    refine ENNReal.div_le_div_right ?_ _
    have hU : univ.filter (E t) ⊆ univ.biUnion (fun y => univ.filter (fun H => W t y ((A.runLog H).2.take t) H
        (wideVals H y (nx ((A.runLog H).2.take t) y) (wd ((A.runLog H).2.take t) y)))) := by
      intro H hH
      simp only [mem_filter, mem_univ, true_and] at hH
      obtain ⟨y, hy⟩ := hH
      exact mem_biUnion.mpr ⟨y, mem_univ _, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
    calc ((univ.filter (E t)).card : ℝ≥0∞)
        ≤ ∑ y, ((univ.filter (fun H => W t y ((A.runLog H).2.take t) H
            (wideVals H y (nx ((A.runLog H).2.take t) y) (wd ((A.runLog H).2.take t) y)))).card : ℝ≥0∞) := by
          exact_mod_cast (card_le_card hU).trans card_biUnion_le
      _ ≤ ∑ y, ∑ H : Q → D, (if G t y H then f ((A.runLog H).2.take t) y else 0) :=
          sum_le_sum (fun y _ => hfib t y)
      _ = ∑ H : Q → D, ∑ y, (if G t y H then f ((A.runLog H).2.take t) y else 0) := sum_comm
      _ ≤ ∑ H : Q → D, gpos f (A.runLog H).2 t := sum_le_sum (fun H _ => hone t H)
  have hΩ0 : (Fintype.card (Q → D) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hΩt : (Fintype.card (Q → D) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc prH (fun H => WideHitP wd nx Bad H (A.runLog H).2)
      ≤ μ (⋃ t ∈ range T, {H | E t H}) := MeasureTheory.measure_mono hsub
    _ ≤ ∑ t ∈ range T, μ {H | E t H} := MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ range T, (∑ H : Q → D, gpos f (A.runLog H).2 t) / Fintype.card (Q → D) :=
        sum_le_sum (fun t _ => hpos t)
    _ = (∑ H : Q → D, ∑ t ∈ range T, gpos f (A.runLog H).2 t) / Fintype.card (Q → D) := by
        simp only [div_eq_mul_inv, ← sum_mul]
        rw [sum_comm]
    _ ≤ (∑ _H : Q → D, B) / Fintype.card (Q → D) :=
        ENNReal.div_le_div_right (sum_le_sum (fun H _ => hB H)) _
    _ = B := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, ENNReal.mul_div_cancel_right hΩ0 hΩt]

omit [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] in
/-- **A constant charge sums to at most `T·ε`** along any log. -/
theorem gposSum_const_le (ε : ℝ≥0∞) (L : List (Q × D)) (T : ℕ) :
    ∑ t ∈ range T, gpos (fun (_ : List (Q × D)) (_ : Q) => ε) L t ≤ (T : ℝ≥0∞) * ε := by
  calc ∑ t ∈ range T, gpos (fun (_ : List (Q × D)) (_ : Q) => ε) L t ≤ ∑ _t ∈ range T, ε := by
        refine sum_le_sum (fun t _ => ?_)
        unfold gpos
        split
        · exact le_rfl
        · exact zero_le
    _ = (T : ℝ≥0∞) * ε := by rw [sum_const, card_range, nsmul_eq_mul]

end HitPos

/-! ## The three earlier hit lemmas, as corollaries (exact statements) -/

namespace FSCompat

variable {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]

/-- `FSWide.lean`'s `wideHit_prob_le`, from `wideHitP_prob_le_pos` (widths read off the query, constant charge). -/
theorem wideHit_prob_le {α : Type} (A : OC Q D α) (T : ℕ) (hA : A.Bounded T) (wd : Q → ℕ)
    (nx : Q → ℕ → D → Q) (hinj : ∀ y (b : Fin (wd y) → D), Function.Injective (widePts y (nx y) b))
    (Bad : List (Q × D) → Q → List D → Prop) (ε : ℝ≥0∞)
    (hBad : ∀ P y, (PMF.uniformOfFintype (Fin (wd y) → D)).toOuterMeasure {b | Bad P y (List.ofFn b)} ≤ ε) :
    prH (fun H => WideHit wd nx Bad H (A.runLog H).2) ≤ (T : ℝ≥0∞) * ε :=
  wideHitP_prob_le_pos A T hA (fun _ => wd) (fun _ => nx) (fun _ => hinj) Bad (fun _ _ => ε) hBad _
    (fun _ => gposSum_const_le ε _ T)

/-- `FSPathWide.lean`'s `wideHit_prob_le_pos`, from `wideHitP_prob_le_pos` (widths read off the query). -/
theorem wideHit_prob_le_pos {α : Type} (A : OC Q D α) (T : ℕ) (hA : A.Bounded T) (wd : Q → ℕ)
    (nx : Q → ℕ → D → Q) (hinj : ∀ y (b : Fin (wd y) → D), Function.Injective (widePts y (nx y) b))
    (Bad : List (Q × D) → Q → List D → Prop) (f : List (Q × D) → Q → ℝ≥0∞)
    (hBad : ∀ P y, (PMF.uniformOfFintype (Fin (wd y) → D)).toOuterMeasure {b | Bad P y (List.ofFn b)} ≤ f P y)
    (B : ℝ≥0∞) (hB : ∀ H, ∑ t ∈ range T, gpos f (A.runLog H).2 t ≤ B) :
    prH (fun H => WideHit wd nx Bad H (A.runLog H).2) ≤ B :=
  wideHitP_prob_le_pos A T hA (fun _ => wd) (fun _ => nx) (fun _ => hinj) Bad f hBad B hB

/-- `FSTree.lean`'s `wideHitP_prob_le`, from `wideHitP_prob_le_pos` (constant charge). -/
theorem wideHitP_prob_le {α : Type} (A : OC Q D α) (T : ℕ) (hA : A.Bounded T)
    (wd : List (Q × D) → Q → ℕ) (nx : List (Q × D) → Q → ℕ → D → Q)
    (hinj : ∀ P y (b : Fin (wd P y) → D), Function.Injective (widePts y (nx P y) b))
    (Bad : List (Q × D) → Q → List D → Prop) (ε : ℝ≥0∞)
    (hBad : ∀ P y, (PMF.uniformOfFintype (Fin (wd P y) → D)).toOuterMeasure {b | Bad P y (List.ofFn b)} ≤ ε) :
    prH (fun H => WideHitP wd nx Bad H (A.runLog H).2) ≤ (T : ℝ≥0∞) * ε :=
  wideHitP_prob_le_pos A T hA wd nx hinj Bad (fun _ _ => ε) hBad _ (fun _ => gposSum_const_le ε _ T)

end FSCompat

/-! ## Non-vacuity -/

namespace FSChainHit

/-- The one-query computation: ask `()` once. -/
def askOnce : OC Unit Bool Bool := .ask () (fun d => .ret d)

theorem askOnce_bounded : askOnce.Bounded 1 := fun _ => trivial

/-- The bad set: the one digest is `true`. -/
def hitBad : List (Unit × Bool) → Unit → List Bool → Prop := fun _ _ ds => ds = [true]

/-- The bad set has probability `1/2` under a uniform one-digest vector. -/
theorem hitBad_prob (P : List (Unit × Bool)) (y : Unit) :
    (PMF.uniformOfFintype (Fin ((fun _ _ => 1 : List (Unit × Bool) → Unit → ℕ) P y) → Bool)).toOuterMeasure
      {b | hitBad P y (List.ofFn b)} ≤ 1 / 2 := by
  classical
  show (PMF.uniformOfFintype (Fin 1 → Bool)).toOuterMeasure {b | List.ofFn b = [true]} ≤ 1 / 2
  rw [prob_uniform_eq_card (fun b : Fin 1 → Bool => List.ofFn b = [true])]
  have hc : (univ.filter (fun b : Fin 1 → Bool => List.ofFn b = [true])).card = 1 := by decide
  rw [hc, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num

/-- The widths and next queries of the fixture: one digest, no next query. -/
theorem hit_inj (P : List (Unit × Bool)) (y : Unit) (b : Fin ((fun _ _ => 1 : List (Unit × Bool) → Unit → ℕ) P y) → Bool) :
    Function.Injective (widePts y ((fun _ _ _ _ => () : List (Unit × Bool) → Unit → ℕ → Bool → Unit) P y) b) := by
  intro i j _
  exact Subsingleton.elim (α := Fin 1) i j

/-- **Premises and honest acceptance of `wideHitP_prob_le_pos`.** The fixture is an oracle. The premises are the
lemma's for `askOnce` (`T = 1`), widths `1`, the bad set "the digest is `true`", the charge `1/2` and `B = 1/2`;
honest acceptance: the wide hit happens in the run's log under the fixture oracle. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit → Bool
  premises _ := askOnce.Bounded 1
    ∧ (∀ P y, (PMF.uniformOfFintype (Fin 1 → Bool)).toOuterMeasure {b | hitBad P y (List.ofFn b)} ≤ 1 / 2)
    ∧ ∀ H, ∑ t ∈ range 1, gpos (fun (_ : List (Unit × Bool)) (_ : Unit) => (1 / 2 : ℝ≥0∞)) (askOnce.runLog H).2 t
      ≤ 1 / 2
  honestAccepts H := WideHitP (fun _ _ => 1) (fun _ _ _ _ => ()) hitBad H (askOnce.runLog H).2

/-- The hit happens under the oracle answering `true`. -/
theorem hit_happens : WideHitP (fun _ _ => 1) (fun _ _ _ _ => ()) hitBad (fun _ => true) (askOnce.runLog (fun _ => true)).2 := by
  refine ⟨0, ((), true), rfl, by simp, fun j => by simp, ?_⟩
  rfl

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => true, ⟨askOnce_bounded, fun P y => hitBad_prob P y,
    fun H => (gposSum_const_le _ _ 1).trans (by simp)⟩, hit_happens⟩

/-- **`wideHitP_prob_le_pos` applied to the fixture**: the hit has probability at most `1/2`. -/
theorem hitFixture :
    prH (fun H => WideHitP (fun _ _ => 1) (fun _ _ _ _ => ()) hitBad H (askOnce.runLog H).2) ≤ 1 / 2 :=
  wideHitP_prob_le_pos askOnce 1 askOnce_bounded (fun _ _ => 1) (fun _ _ _ _ => ()) hit_inj hitBad
    (fun _ _ => 1 / 2) hitBad_prob (1 / 2) (fun H => (gposSum_const_le _ _ 1).trans (by simp))

/-- The evaluated bound is below `1`. -/
theorem hitFixture_lt_one : (1 / 2 : ℝ≥0∞) < 1 := by norm_num

end FSChainHit

end ZK60.Lib
