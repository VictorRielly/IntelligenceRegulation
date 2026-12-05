/-
D102 step 7, lane J7 closure (coordinator ruling on FINDING 15, option (a)): **the shape of the replay listing `rep`
and its charge split window by window**, so that `FinJ4F.jrun_JH4F`'s `Bv` is the sum of per-window budgets.

* **`repJ`**: the run chain `(cR, hR)` first, then per block `k < nb` its tower chain `(cT, hT k)` (TailRepG.HListG),
  its outer-anchor chain `(cA, hA k)` and its tower-plan chain `(cP, hP k)` (TermPos: `anchorOps`, `ctxOps`); the
  membership lemmas `repJ_memR`, `repJ_memT`, `repJ_memA`, `repJ_memP`. Closure B lists `chs` from these chains.
* the split (generic): `eRW` (window `w`'s part of `RunFS.eR`), **`eR_eq_sum`**, `vSumFrom_sum` (the verifier's sum
  is additive in the charge), `vTotW` (window `w`'s part of `RunFS.vTotF`), **`vTotF_eq_sumW`**;
* the per-chain charge without the repeat rule `cW` and **`vTotW_le`** (the repeat rule only lowers a window's
  part); `cW_off` (a chain on another root is not charged by `w`);
* **`vTotF_le_win`**: `vTotF … [] l ≤ ∑ w, Bw w` from per-window budgets on the listing's chains; **`sum_repJ`**
  (the listing's per-window sum, chain by chain) and **`hBR_repJ`**: at `repJ`, with no window rooted at `cA` or `cP`,
  the bound from a budget for the run chain and one per tower chain.

No premise carries a conclusion: the budgets are the windows' round counts times their caps, the window lanes' facts.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `BvJ`'s one-window fixture (charge `1` per step) the one-item chain
listed once is charged `1` by the window's part (`fxW_one`, through `vTotF_eq_sumW`), and its per-chain charge is `1`
(`fxCW_one`); failure fixture `fxCW_off`: on a root no window uses (`Bool` roots, the window on `true`) the per-chain
charge is `0`, so the root clause of `cW` is load-bearing. No probability bound here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BvJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ

open ZK60.Sound
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins eF eR vTotF ChainEncF)
open scoped ENNReal

/-! ## 1. The shape -/

section Shape

variable {ι It : Type}

/-- **The replay listing's shape**: the run chain, then per block its tower chain, outer-anchor chain and tower-plan
chain. -/
def repJ (cR cT cA cP : ι) (hR : List It) (hT hA hP : ℕ → List It) (nb : ℕ) : List (ι × List It) :=
  (cR, hR) :: (List.range nb).flatMap (fun k => [(cT, hT k), (cA, hA k), (cP, hP k)])

variable (cR cT cA cP : ι) (hR : List It) (hT hA hP : ℕ → List It) (nb : ℕ)

theorem repJ_memR : (cR, hR) ∈ repJ cR cT cA cP hR hT hA hP nb := List.mem_cons_self

theorem repJ_memT {k : ℕ} (hk : k < nb) : (cT, hT k) ∈ repJ cR cT cA cP hR hT hA hP nb :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, by simp⟩)

theorem repJ_memA {k : ℕ} (hk : k < nb) : (cA, hA k) ∈ repJ cR cT cA cP hR hT hA hP nb :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, by simp⟩)

theorem repJ_memP {k : ℕ} (hk : k < nb) : (cP, hP k) ∈ repJ cR cT cA cP hR hT hA hP nb :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, by simp⟩)

end Shape

/-! ## 2. The charge, window by window -/

section Win

variable {W ι It Q D α : Type} [Fintype W]

open Classical in
/-- **Window `w`'s part of the charge of a step** (`RunFS.eR` restricted to `w`). -/
noncomputable def eRW (S : Steps It) (Wd : Wins W ι It Q D α) (prev : List (ι × List It)) (c : ι) (w : W)
    (τ : List (It × D)) (it : It) : ℝ≥0∞ :=
  if ∃ q ∈ prev, q.1 = c ∧ τ.map Prod.fst ++ [it] <+: q.2.flatMap S.items then 0
  else if Wd.root w = c ∧ Wd.inW w (τ.map Prod.fst) then Wd.e w τ it else 0

/-- **A step's charge is the sum of the windows' parts.** -/
theorem eR_eq_sum (S : Steps It) (Wd : Wins W ι It Q D α) (prev : List (ι × List It)) (c : ι)
    (τ : List (It × D)) (it : It) : eR S Wd prev c τ it = ∑ w, eRW S Wd prev c w τ it := by
  unfold eR eRW eF
  by_cases h : ∃ q ∈ prev, q.1 = c ∧ τ.map Prod.fst ++ [it] <+: q.2.flatMap S.items
  · simp only [h, ↓reduceIte, Finset.sum_const_zero]
  · simp only [h, ↓reduceIte]

/-- The verifier's sum is additive in the charge. -/
theorem vSumFrom_sum (E : ChainEnc It Q D) (f : W → List (It × D) → It → ℝ≥0∞) (H : Q → D) :
    ∀ (τ : List (It × D)) (its : List It),
      E.vSumFrom (fun τ it => ∑ w, f w τ it) H τ its = ∑ w, E.vSumFrom (f w) H τ its
  | _, [] => by simp only [ChainEnc.vSumFrom, Finset.sum_const_zero]
  | τ, it :: its => by
    simp only [ChainEnc.vSumFrom]
    rw [vSumFrom_sum E f H _ its, Finset.sum_add_distrib]

/-- The verifier's sum is monotone in the charge. -/
theorem vSumFrom_mono (E : ChainEnc It Q D) (e e' : List (It × D) → It → ℝ≥0∞) (H : Q → D)
    (h : ∀ τ it, e τ it ≤ e' τ it) :
    ∀ (τ : List (It × D)) (its : List It), E.vSumFrom e H τ its ≤ E.vSumFrom e' H τ its
  | _, [] => le_refl _
  | τ, it :: its => by
    simp only [ChainEnc.vSumFrom]
    exact add_le_add (h τ it) (vSumFrom_mono E e e' H h _ its)

/-- A zero charge sums to zero. -/
theorem vSumFrom_zeroW (E : ChainEnc It Q D) (e : List (It × D) → It → ℝ≥0∞) (H : Q → D) (h : ∀ τ it, e τ it = 0) :
    ∀ (τ : List (It × D)) (its : List It), E.vSumFrom e H τ its = 0
  | _, [] => rfl
  | τ, it :: its => by
    simp only [ChainEnc.vSumFrom]
    rw [h τ it, vSumFrom_zeroW E e H h _ its, zero_add]

/-- **Window `w`'s part of the verifier's total charge.** -/
noncomputable def vTotW (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D) (w : W) :
    List (ι × List It) → List (ι × List It) → ℝ≥0∞
  | _, [] => 0
  | prev, p :: rest => (C.toEnc p.1).vSumFrom (eRW S Wd prev p.1 w) H [] (p.2.flatMap S.items)
      + vTotW C S Wd H w (prev ++ [p]) rest

/-- **The total charge is the sum of the windows' parts.** -/
theorem vTotF_eq_sumW (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D) :
    ∀ (prev l : List (ι × List It)), vTotF C S Wd H prev l = ∑ w, vTotW C S Wd H w prev l
  | _, [] => by simp only [vTotF, vTotW, Finset.sum_const_zero]
  | prev, p :: rest => by
    simp only [vTotF, vTotW]
    rw [Finset.sum_add_distrib, vTotF_eq_sumW C S Wd H _ rest, ← vSumFrom_sum]
    congr 1
    congr 1
    funext τ it
    exact eR_eq_sum S Wd prev p.1 τ it

open Classical in
/-- **Window `w`'s charge of one chain, without the repeat rule.** -/
noncomputable def cW (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D) (w : W)
    (p : ι × List It) : ℝ≥0∞ :=
  (C.toEnc p.1).vSumFrom (fun τ it => if Wd.root w = p.1 ∧ Wd.inW w (τ.map Prod.fst) then Wd.e w τ it else 0) H []
    (p.2.flatMap S.items)

/-- **The repeat rule only lowers a window's part.** -/
theorem vTotW_le (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D) (w : W) :
    ∀ (prev l : List (ι × List It)), vTotW C S Wd H w prev l ≤ (l.map (cW C S Wd H w)).sum
  | _, [] => le_refl _
  | prev, p :: rest => by
    simp only [vTotW, List.map_cons, List.sum_cons]
    refine add_le_add (vSumFrom_mono _ _ _ H (fun τ it => ?_) _ _) (vTotW_le C S Wd H w _ rest)
    unfold eRW
    split_ifs <;> simp_all

/-- A chain on a root no part of `w` uses is not charged by `w`. -/
theorem cW_off (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D) (w : W)
    (p : ι × List It) (h : Wd.root w ≠ p.1) : cW C S Wd H w p = 0 := by
  unfold cW
  refine vSumFrom_zeroW _ _ H (fun τ it => ?_) _ _
  split_ifs with h'
  · exact absurd h'.1 h
  · rfl

/-- **The total charge from per-window budgets on the listing's chains.** -/
theorem vTotF_le_win (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D)
    (l : List (ι × List It)) (Bw : W → ℝ≥0∞) (h : ∀ w, (l.map (cW C S Wd H w)).sum ≤ Bw w) :
    vTotF C S Wd H [] l ≤ ∑ w, Bw w := by
  rw [vTotF_eq_sumW]
  exact Finset.sum_le_sum (fun w _ => (vTotW_le C S Wd H w [] l).trans (h w))

/-- The per-block part of `repJ`, chain by chain. -/
theorem sum_repJ_blocks (f : ι × List It → ℝ≥0∞) (cT cA cP : ι) (hT hA hP : ℕ → List It) :
    ∀ nb : ℕ, (((List.range nb).flatMap (fun k => [(cT, hT k), (cA, hA k), (cP, hP k)])).map f).sum
      = ∑ k ∈ Finset.range nb, (f (cT, hT k) + f (cA, hA k) + f (cP, hP k))
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, sum_repJ_blocks f cT cA cP hT hA hP n,
      Finset.sum_range_succ]
    simp [add_assoc]

/-- **The per-window sum over `repJ`, chain by chain.** -/
theorem sum_repJ (f : ι × List It → ℝ≥0∞) (cR cT cA cP : ι) (hR : List It) (hT hA hP : ℕ → List It) (nb : ℕ) :
    ((repJ cR cT cA cP hR hT hA hP nb).map f).sum
      = f (cR, hR) + ∑ k ∈ Finset.range nb, (f (cT, hT k) + f (cA, hA k) + f (cP, hP k)) := by
  rw [repJ, List.map_cons, List.sum_cons, sum_repJ_blocks]

/-- **`hBR` AT `repJ`**: with no window rooted at the anchor or plan roots, a budget `bR w` for the run chain and
`bT w k` for block `k`'s tower chain bound the replay listing's charge by `∑ w, (bR w + ∑_{k<nb} bT w k)`. -/
theorem hBR_repJ (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D)
    (cR cT cA cP : ι) (hR : List It) (hT hA hP : ℕ → List It) (nb : ℕ)
    (hA0 : ∀ w, Wd.root w ≠ cA) (hP0 : ∀ w, Wd.root w ≠ cP) (bR : W → ℝ≥0∞) (bT : W → ℕ → ℝ≥0∞)
    (hRw : ∀ w, cW C S Wd H w (cR, hR) ≤ bR w) (hTw : ∀ w k, k < nb → cW C S Wd H w (cT, hT k) ≤ bT w k) :
    vTotF C S Wd H [] (repJ cR cT cA cP hR hT hA hP nb) ≤ ∑ w, (bR w + ∑ k ∈ Finset.range nb, bT w k) := by
  refine vTotF_le_win C S Wd H _ _ (fun w => ?_)
  rw [sum_repJ]
  refine add_le_add (hRw w) (Finset.sum_le_sum (fun k hk => ?_))
  rw [cW_off C S Wd H w (cA, hA k) (hA0 w), cW_off C S Wd H w (cP, hP k) (hP0 w), add_zero, add_zero]
  exact hTw w k (Finset.mem_range.mp hk)

end Win

/-! ## Non-vacuity -/

section NonVac

open ZK60 ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF fxForest)
open ZK60.Lib (oneSteps oneSteps_items)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (fxItV)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BvJ (fxWdB fxBv_one)

/-- **Witness**: the one-window fixture's part of the one-item listing's charge is `1` (through `vTotF_eq_sumW`). -/
theorem fxW_one (H : QB 64 → Dig) : ∑ w, vTotW fxForest (oneSteps _) fxWdB H w [] [((), [fxItV])] = 1 := by
  rw [← vTotF_eq_sumW]
  exact fxBv_one H

/-- **Witness**: the one-window fixture charges the one-item chain `1`. -/
theorem fxCW_one (H : QB 64 → Dig) : cW fxForest (oneSteps _) fxWdB H () ((), [fxItV]) = 1 := by
  classical
  unfold cW
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, oneSteps_items, ChainEnc.vSumFrom, ChainEnc.vSumFrom,
    add_zero]
  simp [fxWdB]

/-- The fixture's window family on `Bool` roots: one window on `true`, charge `1`. -/
def fxWdR : Wins Unit Bool (ItF (fun _ => false) (· = none) 64) (QB 64) Dig Unit where
  root _ := true
  inW _ _ := True
  St _ _ _ := True
  s _ := 0
  heads _ _ := []
  e _ _ _ := 1

/-- **Failure fixture**: a chain on the root `false` is charged `0` by the window on `true`. -/
theorem fxCW_off (C : ChainEncF Bool (ItF (fun _ => false) (· = none) 64) (QB 64) Dig) (H : QB 64 → Dig) :
    cW C (oneSteps _) fxWdR H () (false, [fxItV]) = 0 :=
  cW_off C (oneSteps _) fxWdR H () _ (by decide)

/-- The component's non-vacuity (gate convention): the window's part of a listing's charge and its per-chain charge
are `1` at the fixture, and a chain on another root is charged `0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 64 → Dig
  premises _ := True
  honestAccepts H := ∑ w, vTotW fxForest (oneSteps _) fxWdB H w [] [((), [fxItV])] = 1
    ∧ cW fxForest (oneSteps _) fxWdB H () ((), [fxItV]) = 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, trivial, fxW_one _, fxCW_one _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ
