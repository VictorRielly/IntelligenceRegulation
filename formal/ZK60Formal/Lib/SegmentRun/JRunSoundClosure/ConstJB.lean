/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108; the coordinator's ruling on FINDING 16, option (b)): **the run
constant generic in the per-window replay budget**.

`ConstJ.budN` fixes every window's replay budget; FINDING 16 showed one entry too small (IN-C's LogUp window has `15`
rounds, `RbudJ.budNC`). Here the budget is a parameter `bud : JWin5 → ℕ` with `Σ bud ≤ Bd`, and the tower kinds'
entries at `ConstJ.budB` (the `1x` per block `c_T` charging reads them):

* **`hBRL_J_CTB`**: `CBSegL.hBRL_J_CT` at `bud` (`hbT`: the first and later rungs' entries are `budB`'s);
* **`runCB Bd`** `= 56·runQ + Bd + 1 + 1 + sideN + 1`; **`rhsJ_unitsB`**: `ConstJT.rhsJ_units` at `Σ bud ≤ Bd`;
* **`totCB Bd`** `= runCB Bd + fjC + (bLJ + 18)`, **`εJB Bd q`** `= q·totQ·uJ + totCB Bd·uJ`; **`totJB_le`**,
  **`εJB_le_d105`** (`εJB Bd q ≤ q·2^-100 + 2^-95` when `totCB Bd ≤ 2^33`);
* at the corrected budget: **`hbT_NC`**, **`totCB_NC`** (`totCB 3909225842 = 7034763766`, about `2^-95.2877`; margin
  under `2^33`: `1555170826` units), **`εJB_NC_le_d105`**; `εJB_old` (`εJB 3902934374 = ConstJT.εJT`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the corrected budget's constant and margin; failure fixture
`totCB_fail`: at twice the corrected budget the constant is over `2^33`, so the comparison is load-bearing. No new
probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RbudJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5 JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ onT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB sumSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (eSupJ hBRL_repJ_CT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ cW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB budB budN εJ sideN collJ_le u33 u28 sum_budN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (runQ runC totQ totC totQ_eq εJT capLJ bLJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4F (sumSg_εJ_cR_le)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC)
open ZK60.Lib.SegmentRun.JTowerSound.RunFSLog (vTotFL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RbudJ (budNC sum_budNC)
open scoped ENNReal
open Finset

/-! ## 1. The replay listing's budget at any per-window budget -/

section RepConst

variable {ι It Q D α : Type} [DecidableEq ι]

open Classical in
/-- **`CBSegL.hBRL_J_CT` AT A PER-WINDOW BUDGET `bud`** whose first and later rung entries are `budB`'s. -/
theorem hBRL_J_CTB (C : ChainEncF ι It Q D) (S : Steps It) (Wd : RunFS.Wins JWin5 ι It Q D α)
    (H : Q → D) (cR cT cA cP : ι) (hR : List It) (hT hA hP : ℕ → List It) (nb : ℕ)
    (hnb : nb ≤ ZK60.J.blocks)
    (hRT : cR ≠ cT) (hAR : cA ≠ cR) (hAT : cA ≠ cT) (hPR : cP ≠ cR) (hPT : cP ≠ cT)
    (hroot : ∀ w, Wd.root w = rtJ cR cT w)
    (eFst eLat : List (It × D) → It → ℝ≥0∞)
    (heFst : ∀ (k : Fin ZK60.J.blocks) τ it,
      (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFst τ it)
    (heLat : ∀ (k : Fin ZK60.J.blocks) τ it,
      (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLat τ it)
    (bR : JWin5 → ℝ≥0∞)
    (hRw : ∀ w, Wd.root w = cR → cW C S Wd H w (cR, hR) ≤ bR w)
    (bud : JWin5 → ℕ)
    (hbT : ∀ k : Fin ZK60.J.blocks, bud (.inr (k, .first)) = budB .first ∧ bud (.inr (k, .later)) = budB .later)
    (hRbud : ∀ w, Wd.root w = cR → bR w ≤ (bud w : ℝ≥0∞) * uJ)
    (hTwF : ∀ k < nb, (C.toEnc cT).vSumFrom eFst H [] ((hT k).flatMap S.items) ≤ (budB .first : ℝ≥0∞) * uJ)
    (hTwL : ∀ k < nb, (C.toEnc cT).vSumFrom eLat H [] ((hT k).flatMap S.items) ≤ (budB .later : ℝ≥0∞) * uJ) :
    vTotFL C S (eSupJ Wd cR cT) H [] (repJ cR cT cA cP hR hT hA hP nb)
      ≤ ∑ w : JWin5, (bud w : ℝ≥0∞) * uJ := by
  have h1 := hBRL_repJ_CT C S Wd H cR cT cA cP hR hT hA hP nb hRT hAR hAT hPR hPT hroot eFst eLat
    heFst heLat bR (fun _ => (budB .first : ℝ≥0∞) * uJ) (fun _ => (budB .later : ℝ≥0∞) * uJ)
    hRw hTwF hTwL
  refine h1.trans ?_
  have hRsum : (∑ w : JWin5, if Wd.root w = cR then bR w else 0)
      ≤ ∑ w : JWin5, if rtJ cR cT w = cR then (bud w : ℝ≥0∞) * uJ else 0 := by
    refine Finset.sum_le_sum (fun w _ => ?_)
    rw [hroot w]
    split_ifs with hr
    · exact hRbud w ((hroot w).trans hr)
    · exact le_rfl
  have hTsum : ∑ _k ∈ range nb, ((budB .first : ℝ≥0∞) * uJ + (budB .later : ℝ≥0∞) * uJ)
      ≤ ∑ w : JWin5, if rtJ cR cT w = cT then (bud w : ℝ≥0∞) * uJ else 0 := by
    rw [Finset.sum_const, card_range, nsmul_eq_mul]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hs0 : (∑ s : CBStW.JStW4, if rtJ cR cT (.inl s) = cT then (bud (.inl s) : ℝ≥0∞) * uJ else 0) = 0 :=
      Finset.sum_eq_zero (fun s _ => by simp [rtJ, hRT])
    rw [hs0, zero_add]
    have hblk : ∀ k : Fin ZK60.J.blocks,
        (∑ j : JBW8, if rtJ cR cT (.inr (k, j)) = cT then (bud (.inr (k, j)) : ℝ≥0∞) * uJ else 0)
        = (budB .first : ℝ≥0∞) * uJ + (budB .later : ℝ≥0∞) * uJ := by
      intro k
      have hother : ∀ j : JBW8, j ≠ .first → j ≠ .later →
          (if rtJ cR cT (.inr (k, j)) = cT then (bud (.inr (k, j)) : ℝ≥0∞) * uJ else 0) = 0 := by
        intro j hj1 hj2
        cases j <;> simp [rtJ, onT, hRT] at hj1 hj2 ⊢
      rw [Finset.sum_eq_add (.first) (.later) (by decide) (fun j _ ⟨hj1, hj2⟩ => hother j hj1 hj2)]
      · simp [rtJ, onT, (hbT k).1, (hbT k).2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl (fun k _ => hblk k), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul' (by exact_mod_cast hnb) le_rfl
  calc (∑ w : JWin5, if Wd.root w = cR then bR w else 0)
        + ∑ _k ∈ range nb, ((budB .first : ℝ≥0∞) * uJ + (budB .later : ℝ≥0∞) * uJ)
      ≤ (∑ w : JWin5, if rtJ cR cT w = cR then (bud w : ℝ≥0∞) * uJ else 0)
          + ∑ w : JWin5, if rtJ cR cT w = cT then (bud w : ℝ≥0∞) * uJ else 0 :=
        add_le_add hRsum hTsum
    _ = ∑ w : JWin5, ((if rtJ cR cT w = cR then (bud w : ℝ≥0∞) * uJ else 0)
          + if rtJ cR cT w = cT then (bud w : ℝ≥0∞) * uJ else 0) :=
        Finset.sum_add_distrib.symm
    _ = ∑ w : JWin5, (bud w : ℝ≥0∞) * uJ := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rcases w with s | ⟨k, j⟩
        · simp [rtJ, hRT]
        · cases h : onT j <;> simp [rtJ, h, hRT, hRT.symm]

end RepConst

/-! ## 2. The run's right-hand side at budget `Bd` -/

/-- The run's constant in units of `2^-128` at total replay budget `Bd`. -/
def runCB (Bd : ℕ) : ℕ := 56 * 41545237 + Bd + 1 + 1 + sideN + 1

theorem runCB_old : runCB 3902934374 = runC := rfl

/-- **The run's right-hand side at J in units, at any per-window budget with `Σ bud ≤ Bd`.** -/
theorem rhsJ_unitsB (bud : JWin5 → ℕ) (Bd : ℕ) (hbud : ∑ w, bud w ≤ Bd) {ι : Type} [DecidableEq ι] (cR cT : ι)
    (hRT : cR ≠ cT) (qa bV nV : ℕ) (hq : qa + bV + nV + 1 ≤ 2 ^ 64) (Bv : ℝ≥0∞)
    (hBv : Bv ≤ ∑ w, (bud w : ℝ≥0∞) * uJ) (Sx : ℝ≥0∞) (hSx : Sx ≤ (sideN : ℝ≥0∞) * uJ)
    (εXg : ℝ≥0∞) (hXg : εXg ≤ uJ) :
    (qa : ℝ≥0∞) * max (sumSg (rtJ cR cT) sgJB εJ cR) ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
        + ((56 : ℕ) : ℝ≥0∞) * max (sumSg (rtJ cR cT) sgJB εJ cR)
          ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ) + Bv
        + collBound (qa + bV + nV) Dig + collBound (qa + bV + nV + 1) Dig + Sx + εXg
      ≤ (qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runCB Bd : ℕ) : ℝ≥0∞) * uJ := by
  have hemax : max (sumSg (rtJ cR cT) sgJB εJ cR) ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      ≤ ((41545237 : ℕ) : ℝ≥0∞) * uJ := by
    refine max_le (sumSg_εJ_cR_le cR cT hRT) ?_
    have h1 : (capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ = ((2359298 : ℕ) : ℝ≥0∞) * uJ := by
      simp only [capB]; norm_num; rw [← add_mul]; norm_cast
    rw [h1]
    exact mul_le_mul_left (Nat.cast_le.mpr (by decide)) uJ
  have hBv' : Bv ≤ ((Bd : ℕ) : ℝ≥0∞) * uJ := by
    refine hBv.trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact mul_le_mul_left (Nat.cast_le.mpr hbud) uJ
  have hc1 := collJ_le ((Nat.le_succ (qa + bV + nV)).trans hq)
  have hc2 := collJ_le hq
  have hXg' : εXg ≤ ((1 : ℕ) : ℝ≥0∞) * uJ := by simpa using hXg
  calc _ ≤ (qa : ℝ≥0∞) * (((41545237 : ℕ) : ℝ≥0∞) * uJ) + ((56 : ℕ) : ℝ≥0∞) * (((41545237 : ℕ) : ℝ≥0∞) * uJ)
          + ((Bd : ℕ) : ℝ≥0∞) * uJ + ((1 : ℕ) : ℝ≥0∞) * uJ + ((1 : ℕ) : ℝ≥0∞) * uJ
          + (sideN : ℝ≥0∞) * uJ + ((1 : ℕ) : ℝ≥0∞) * uJ :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul_right hemax _) (mul_le_mul_right hemax _)) hBv') hc1) hc2) hSx) hXg'
    _ = (qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runCB Bd : ℕ) : ℝ≥0∞) * uJ := by
        simp only [runQ, runCB]
        push_cast
        ring

/-! ## 3. The total at budget `Bd` -/

/-- The constant of J7's run soundness with the census at total replay budget `Bd`, in units of `2^-128`. -/
def totCB (Bd : ℕ) : ℕ := runCB Bd + fjC + (bLJ + 18)

/-- **J7's soundness error at J at total replay budget `Bd`**: `q·totQ·2^-128 + totCB Bd·2^-128`. -/
noncomputable def εJB (Bd q : ℕ) : ℝ≥0∞ := (q : ℝ≥0∞) * ((totQ : ℕ) : ℝ≥0∞) * uJ + ((totCB Bd : ℕ) : ℝ≥0∞) * uJ

theorem εJB_old (q : ℕ) : εJB 3902934374 q = εJT q := rfl

/-- **The three parts add up to `εJB Bd` plus the later rungs' side event**, for `qaL ≤ qa`. -/
theorem totJB_le (Bd qa qaL : ℕ) (hqL : qaL ≤ qa) (εXo : ℝ≥0∞) :
    ((qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runCB Bd : ℕ) : ℝ≥0∞) * uJ)
      + (((qa : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
        + ((qaL : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + εXo))
      ≤ εJB Bd qa + εXo := by
  have hL : (qaL : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ ≤ (qa : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ :=
    mul_le_mul_left (mul_le_mul_left (Nat.cast_le.mpr hqL) _) _
  calc _ ≤ ((qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runCB Bd : ℕ) : ℝ≥0∞) * uJ)
      + (((qa : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
        + ((qa : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + εXo)) :=
        add_le_add le_rfl (add_le_add le_rfl (add_le_add (add_le_add hL le_rfl) le_rfl))
    _ = εJB Bd qa + εXo := by
        unfold εJB totQ totCB
        push_cast
        ring

/-- **`εJB Bd` is in D105's form** when its constant fits `2^33` units: `εJB Bd q ≤ q·2^-100 + 2^-95`. -/
theorem εJB_le_d105 (Bd : ℕ) (hC : totCB Bd ≤ 2 ^ 33) (q : ℕ) :
    εJB Bd q ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  unfold εJB
  rw [← u28, ← u33, mul_assoc]
  refine add_le_add (mul_le_mul_right (mul_le_mul_left (Nat.cast_le.mpr ?_) _) _)
    (mul_le_mul_left (Nat.cast_le.mpr hC) _)
  rw [totQ_eq]; norm_num

/-! ## 4. At the corrected budget -/

theorem hbT_NC : ∀ k : Fin ZK60.J.blocks,
    budNC (.inr (k, .first)) = budB .first ∧ budNC (.inr (k, .later)) = budB .later :=
  fun _ => ⟨rfl, rfl⟩

theorem hbud_NC : ∑ w, budNC w ≤ 3909225842 := le_of_eq sum_budNC

/-- **The corrected constant**: `7034763766` units (about `2^-95.2877`). -/
theorem totCB_NC : totCB 3909225842 = 7034763766 := by decide

/-- **Its margin under `2^-95`**: `1555170826` units. -/
theorem totCB_NC_margin : 2 ^ 33 - totCB 3909225842 = 1555170826 := by decide

theorem εJB_NC_le_d105 (q : ℕ) :
    εJB 3909225842 q ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 :=
  εJB_le_d105 3909225842 (by rw [totCB_NC]; norm_num) q

/-! ## Non-vacuity -/

/-- **Failure fixture**: at twice the corrected budget the constant is over `2^33` units. -/
theorem totCB_fail : ¬ (totCB (2 * 3909225842) ≤ 2 ^ 33) := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := totCB 3909225842 = 7034763766 ∧ 2 ^ 33 - totCB 3909225842 = 1555170826
  honestAccepts _ := totCB 3909225842 ≤ 2 ^ 33 ∧ ¬ (totCB (2 * 3909225842) ≤ 2 ^ 33)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨totCB_NC, totCB_NC_margin⟩, by rw [totCB_NC]; norm_num, totCB_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB
