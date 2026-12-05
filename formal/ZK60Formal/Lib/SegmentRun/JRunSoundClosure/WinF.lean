/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W4: **the per-root `hF` sums** of
`WinRun.run_chain_sound_F` (Neon's ruling 07:11:30Z, option (A), stage (A1): on each root the windows' caps are
summed, e.g. per block root `ε_M + ε_Sc + nR·ε_Rel + ε_Lk + ε_IO`). Nothing here reads a step structure: the lemmas
are about `RunFS.eF` (the error of a traced step) only.

* **`eF_le_root`**: a traced step on root `c` is charged at most the sum of the caps of the windows ON `c`;
* **`hF_of_root`**: `hF` from per-root cap sums at most `εmax`;
* **`hF_of_kinds`**: the (A1) shape: each window has a KIND (`κf`), at most one window of each kind on a root
  (`hinj`), and its error is capped by its root's cap of its kind (`he`); if every root's caps sum to at most `εmax`
  (`hsum`), then `hF` holds at `εmax`;
* `BK nR` (a block root's kinds: `M`, `Sc`, `Lk`, `IO`, and `nR` relation layers), `bkCap`, **`sum_bkCap`**:
  `Σ_j bkCap j = ε_M + ε_Sc + ε_Lk + ε_IO + nR·ε_Rel`, the (A1) per-block cap.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `WinRun.wvW` (two OVERLAPPING windows on root `false` of `RunFS.tf`,
`hdisj` fails: `WinRun.wv_not_disj`), kinds `id`, cap `1/64` each: `hF_of_kinds` gives `hF` at `2/64` (`wk_hF`), and
`run_chain_sound_F` at that `εmax` (`wkFixture`, every premise discharged) bounds an event with a member at `RunFS.tfH`
(`WinRun.wv_event`) by the evaluated `20/64 < 1` (`wk_bound_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinRun

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinF

open ZK60.Sound
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun
open ZK60.Lib (oneSteps)
open scoped ENNReal
open Finset

/-! ## 1. Per-root sums -/

section Root

variable {W ι It Q D α : Type} [Fintype W] [DecidableEq ι]

/-- **`eF` on a root**: at most the sum of the caps of the windows on that root. -/
theorem eF_le_root (Wd : Wins W ι It Q D α) (ε : W → ℝ≥0∞) (he : ∀ w τ it, Wd.e w τ it ≤ ε w) (c : ι)
    (τ : List (It × D)) (it : It) :
    eF Wd c τ it ≤ ∑ w ∈ univ.filter (fun w => Wd.root w = c), ε w := by
  classical
  unfold eF
  rw [Finset.sum_filter]
  refine sum_le_sum (fun w _ => ?_)
  by_cases h1 : Wd.root w = c ∧ Wd.inW w (τ.map Prod.fst)
  · rw [ite_eq_left h1, ite_eq_left h1.1]
    exact he _ _ _
  · rw [ite_eq_right h1]
    exact zero_le

/-- **`hF` from per-root cap sums**. -/
theorem hF_of_root (Wd : Wins W ι It Q D α) (ε : W → ℝ≥0∞) (he : ∀ w τ it, Wd.e w τ it ≤ ε w) (εmax : ℝ≥0∞)
    (hroot : ∀ c, ∑ w ∈ univ.filter (fun w => Wd.root w = c), ε w ≤ εmax) :
    ∀ c τ it, eF Wd c τ it ≤ εmax :=
  fun c τ it => (eF_le_root Wd ε he c τ it).trans (hroot c)

/-- **`hF` from window kinds (stage (A1))**: at most one window of each kind on a root, each window's error capped by
its root's cap of its kind, and every root's caps summing to at most `εmax`. -/
theorem hF_of_kinds {κ : Type} [Fintype κ] (Wd : Wins W ι It Q D α) (κf : W → κ)
    (hinj : ∀ w w', Wd.root w = Wd.root w' → κf w = κf w' → w = w') (cap : ι → κ → ℝ≥0∞)
    (he : ∀ w τ it, Wd.e w τ it ≤ cap (Wd.root w) (κf w)) (εmax : ℝ≥0∞) (hsum : ∀ c, ∑ j, cap c j ≤ εmax) :
    ∀ c τ it, eF Wd c τ it ≤ εmax := by
  classical
  refine hF_of_root Wd (fun w => cap (Wd.root w) (κf w)) he εmax (fun c => ?_)
  have hcongr : ∑ w ∈ univ.filter (fun w => Wd.root w = c), cap (Wd.root w) (κf w)
      = ∑ w ∈ univ.filter (fun w => Wd.root w = c), cap c (κf w) :=
    sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2])
  rw [hcongr, ← Finset.sum_image (g := κf) (f := cap c) (fun w hw w' hw' h =>
    hinj w w' (((Finset.mem_filter.mp hw).2).trans (Finset.mem_filter.mp hw').2.symm) h)]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (hsum c)

end Root

/-! ## 2. A block root's kinds (A1) -/

section Block

/-- **A block root's window kinds**: `M`, `Sc`, `Lk`, `IO` (`Fin 4`, in that order), and the `nR` relation layers. -/
abbrev BK (nR : ℕ) : Type := Fin 4 ⊕ Fin nR

/-- **A block root's caps**: `ε_M`, `ε_Sc`, `ε_Lk`, `ε_IO`, and `ε_Rel` for each layer. -/
def bkCap (nR : ℕ) (εM εSc εLk εIO εRel : ℝ≥0∞) : BK nR → ℝ≥0∞
  | .inl j => ![εM, εSc, εLk, εIO] j
  | .inr _ => εRel

/-- **The (A1) per-block cap**: the caps of a block root sum to `ε_M + ε_Sc + ε_Lk + ε_IO + nR·ε_Rel`. -/
theorem sum_bkCap (nR : ℕ) (εM εSc εLk εIO εRel : ℝ≥0∞) :
    ∑ j, bkCap nR εM εSc εLk εIO εRel j = εM + εSc + εLk + εIO + (nR : ℝ≥0∞) * εRel := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_four]
  simp only [bkCap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

end Block

/-! ## 3. Fixtures: the two overlapping windows of `WinRun` -/

section Fix

/-- **`hF` at `2/64` from kinds**: `WinRun.wvW`'s windows have distinct kinds (`id`), each capped by `1/64`. -/
theorem wk_hF : ∀ c τ it, eF wvW c τ it ≤ tfE + tfE := by
  refine hF_of_kinds wvW id (fun w w' _ h => h) (fun _ _ => tfE) (fun w τ it => ?_) (tfE + tfE) (fun _ => ?_)
  · simp only [wvW]
    split_ifs <;> first | exact le_rfl | exact zero_le
  · rw [Fintype.sum_bool]

/-- **`run_chain_sound_F` with `hF` from `hF_of_kinds`** on `WinRun.wvW` (every premise discharged, `hdisj` not
available): the bound `1·(2/64) + 2/64 + collBound 4 + collBound 5`. -/
theorem wkFixture :
    prH (fun H => ∃ w, ¬ wvW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog H).2
          ((tf.toEnc (wvW.root w)).chainFrom H [] (((wvW.heads w (tfA.run H)).take (wvW.s w)).flatMap
            (oneSteps Bool).items))
        ∧ wvW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog H).2
          ((tf.toEnc (wvW.root w)).chainFrom H [] ((wvW.heads w (tfA.run H)).flatMap (oneSteps Bool).items)))
      ≤ ((1 : ℕ) : ℝ≥0∞) * (tfE + tfE) + (tfE + tfE) + collBound (1 + 3) (Fin 64)
        + collBound (1 + 3 + 1) (Fin 64) :=
  run_chain_sound_F tf (oneSteps Bool) wvW (tfE + tfE) wk_hF
    (fun w P τ it _ _ hns => wv_round w P τ it hns)
    (fun _ _ _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, fun _ _ => Iff.rfl⟩) wv_hcov tfChs wv_hwin 2 tf_hℓ 3 tf_hnV
    (tfE + tfE) wv_hB 1 tfA tfA_bounded

/-- **The evaluated bound is `20/64 < 1`**. -/
theorem wk_bound_lt_one :
    ((1 : ℕ) : ℝ≥0∞) * (tfE + tfE) + (tfE + tfE) + collBound (1 + 3) (Fin 64) + collBound (1 + 3 + 1) (Fin 64)
      < 1 := by
  rw [collBound, collBound, Fintype.card_fin, Nat.cast_one, one_mul, tfE, ENNReal.div_add_div_same,
    ENNReal.div_add_div_same, ENNReal.div_add_div_same, ENNReal.div_add_div_same]
  simp only [← Nat.cast_add]
  refine ENNReal.div_lt_of_lt_mul ?_
  rw [one_mul]
  exact Nat.cast_lt.mpr (by decide)

/-- The component's non-vacuity (gate convention): on `WinRun.wvW` (overlapping windows, `hdisj` fails), `hF` from
`hF_of_kinds` holds at `2/64`, the event bounded by `wkFixture` has a member at `RunFS.tfH`, and the evaluated bound
is `20/64 < 1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool ⊕ (Fin 64 × Bool) → Fin 64
  premises _ := (¬ ∀ w w', wvW.root w = wvW.root w' → ∀ its, wvW.inW w its → wvW.inW w' its → w = w')
    ∧ ∀ c τ it, eF wvW c τ it ≤ tfE + tfE
  honestAccepts H := (∃ w, ¬ wvW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog H).2
      ((tf.toEnc (wvW.root w)).chainFrom H [] (((wvW.heads w (tfA.run H)).take (wvW.s w)).flatMap
        (oneSteps Bool).items))
    ∧ wvW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog H).2
      ((tf.toEnc (wvW.root w)).chainFrom H [] ((wvW.heads w (tfA.run H)).flatMap (oneSteps Bool).items)))
    ∧ ((1 : ℕ) : ℝ≥0∞) * (tfE + tfE) + (tfE + tfE) + collBound (1 + 3) (Fin 64) + collBound (1 + 3 + 1) (Fin 64)
      < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨tfH, ⟨wv_not_disj, wk_hF⟩, wv_event, wk_bound_lt_one⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinF
