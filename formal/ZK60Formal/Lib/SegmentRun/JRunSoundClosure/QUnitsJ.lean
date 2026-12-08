/-
Profile J (`w16b6j-dev-v1`): **J7's soundness constant, census included, for every `qa < 2^100`**, in units of
`uJ = 2^-128`.

`ConstJT` evaluates the three parts of J7's error (the run, the joint first rung, the joint later rungs) under
`qa ≤ 2^64`-type limits. Here every part is evaluated for every `qa < 2^100`, with only verifier-side limits
(`bV + nV + 1 ≤ 2^63` for the run, `nVL + 1 ≤ 2^63` and `TV ≤ qa + 2^63` for the later rungs):

* `rhsJ_units_q100`: the run part is at most `qa·runQ·u + runC·u + 3·qa·u` (`QRangeJ`'s split: below `2^64` total
  queries `ConstJT.rhsJ_units`; above, `qa > 2^63` and each quadratic term is at most `qa·u`);
* `jointFirst_tight_le_q100`: the joint first rung is at most `qa·fjQ·u + fjC·u`, unchanged (`5T² ≤ 20·2^100·qa + 2^57`);
* `laterJ_units_q100`: the later rungs are at most `qaL·capLJ·u + (bLJ + 18)·u + qa·u + εXo`;
* `εJTq q = q·(totQ + 4)·u + totC·u` (per query `43425172` units, constant `7028472298` units), `totJTq_le` (the three
  parts add up to `εJTq qa + εXo`), and **`εJTq_le_d105`**: `εJTq q ≤ q·2^-100 + 2^-95`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `q = 2^70` (beyond the old `2^64` limit) `εJTq` is strictly below `1`;
failure fixture `εJTq_q100_ge`: at `q = 2^100` the D105 bound is at least `1`, so `qa < 2^100` is the honest range.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.QRangeJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.QUnitsJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB sumSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB budN εJ sideN budJ_eq collJ_le u33 u28)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4F (sumSg_εJ_cR_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (runQ runC rhsJ_units laterJ_units capLJ bLJ totQ totC totQ_eq
  totC_eq uJ_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QRangeJ (digDiv_le_units sq_le_units_q100)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC εBind_le_u εFirst_le_u)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (εBind εFirst sum_range_two_mul_add_one)
open scoped ENNReal

/-! ## 1. Quadratic terms -/

/-- **A collision term above `2^64` queries**: `collBound n ≤ qa·u` for `n ≤ 2·qa`, `qa < 2^100`. -/
theorem coll_le_q100 {n qa : ℕ} (hn : n ≤ 2 * qa) (hqa : qa < 2 ^ 100) :
    collBound n Dig ≤ (qa : ℝ≥0∞) * uJ := by
  unfold collBound
  refine digDiv_le_units ?_
  refine (Nat.div_le_self _ _).trans ((Nat.mul_le_mul (le_refl _) (Nat.sub_le _ 1)).trans ?_)
  exact sq_le_units_q100 hn hqa

/-! ## 2. The run part -/

/-- **The run's right-hand side for every `qa < 2^100`, in units**: `qa·runQ·u + runC·u + 3·qa·u`, with the guess
term in `FirstCtOrd.guessJ_prob_le`'s form. -/
theorem rhsJ_units_q100 {ι : Type} [DecidableEq ι] (cR cT : ι) (hRT : cR ≠ cT)
    (qa bV nV : ℕ) (hqa : qa < 2 ^ 100) (hV : bV + nV + 1 ≤ 2 ^ 63) (Bv : ℝ≥0∞)
    (hBv : Bv ≤ ∑ w, (budN w : ℝ≥0∞) * uJ) (Sx : ℝ≥0∞) (hSx : Sx ≤ (sideN : ℝ≥0∞) * uJ)
    (εXg : ℝ≥0∞)
    (hXg : εXg ≤ (((qa + bV + nV) * (qa + bV + nV + 1) : ℕ) : ℝ≥0∞) / Fintype.card Dig) :
    (qa : ℝ≥0∞) * max (sumSg (rtJ cR cT) sgJB εJ cR) ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
        + ((56 : ℕ) : ℝ≥0∞) * max (sumSg (rtJ cR cT) sgJB εJ cR)
          ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ) + Bv
        + collBound (qa + bV + nV) Dig + collBound (qa + bV + nV + 1) Dig + Sx + εXg
      ≤ (qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runC : ℕ) : ℝ≥0∞) * uJ + ((3 * qa : ℕ) : ℝ≥0∞) * uJ := by
  by_cases hsmall : qa + bV + nV + 1 ≤ 2 ^ 64
  · have hXgU : εXg ≤ uJ := by
      have hT : qa + bV + nV ≤ 2 ^ 64 := by omega
      refine hXg.trans ((digDiv_le_units (k := 1) ?_).trans (le_of_eq (by rw [Nat.cast_one, one_mul])))
      calc (qa + bV + nV) * (qa + bV + nV + 1) ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul hT hsmall
        _ = 1 * 2 ^ 128 := by norm_num
    exact (rhsJ_units cR cT hRT qa bV nV hsmall Bv hBv Sx hSx εXg hXgU).trans le_self_add
  · have h64 : (2 : ℕ) ^ 64 = 2 ^ 63 + 2 ^ 63 := by norm_num
    have hT2 : qa + bV + nV + 1 ≤ 2 * qa := by omega
    have hemax : max (sumSg (rtJ cR cT) sgJB εJ cR) ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
        ≤ ((41545237 : ℕ) : ℝ≥0∞) * uJ := by
      refine max_le (sumSg_εJ_cR_le cR cT hRT) ?_
      have h1 : (capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ = ((2359298 : ℕ) : ℝ≥0∞) * uJ := by
        simp only [capB]; norm_num; rw [← add_mul]; norm_cast
      rw [h1]
      exact mul_le_mul_left (Nat.cast_le.mpr (by decide)) uJ
    rw [budJ_eq] at hBv
    have hc1 : collBound (qa + bV + nV) Dig ≤ (qa : ℝ≥0∞) * uJ := coll_le_q100 (by omega) hqa
    have hc2 : collBound (qa + bV + nV + 1) Dig ≤ (qa : ℝ≥0∞) * uJ := coll_le_q100 hT2 hqa
    have hXg' : εXg ≤ (qa : ℝ≥0∞) * uJ := by
      refine hXg.trans (digDiv_le_units ?_)
      exact (Nat.mul_le_mul (Nat.le_succ _) (le_refl _)).trans (sq_le_units_q100 hT2 hqa)
    calc _ ≤ (qa : ℝ≥0∞) * (((41545237 : ℕ) : ℝ≥0∞) * uJ) + ((56 : ℕ) : ℝ≥0∞) * (((41545237 : ℕ) : ℝ≥0∞) * uJ)
            + ((3902934374 : ℕ) : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ + (sideN : ℝ≥0∞) * uJ
            + (qa : ℝ≥0∞) * uJ :=
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
            (mul_le_mul_right hemax _) (mul_le_mul_right hemax _)) hBv) hc1) hc2) hSx) hXg'
      _ = ((qa * 41545237 + (56 * 41545237 + 3902934374 + sideN) + 3 * qa : ℕ) : ℝ≥0∞) * uJ := by
          push_cast
          ring
      _ ≤ ((qa * runQ + runC + 3 * qa : ℕ) : ℝ≥0∞) * uJ := by
          refine mul_le_mul_left (Nat.cast_le.mpr ?_) uJ
          simp only [runQ, runC, sideN]
          omega
      _ = (qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runC : ℕ) : ℝ≥0∞) * uJ + ((3 * qa : ℕ) : ℝ≥0∞) * uJ := by
          push_cast
          ring

/-! ## 3. The joint first rung -/

/-- **`ev_joint_prob_le`'s right-hand side at J for every `qa < 2^100`**: `qa·fjQ·2^-128 + fjC·2^-128`, as at
`qa ≤ 2^64` (`FirstJointJT.jointFirst_tight_le`). -/
theorem jointFirst_tight_le_q100 (K : Type) [Fintype K] (hcardK : Fintype.card K = gP ^ 2)
    (qa qPre : ℕ) (hqa : qa < 2 ^ 100) (hqPre : qPre ≤ 2 ^ 25) :
    let T := qa + qPre + 8700
    ((qa + 680 : ℕ) : ENNReal) * εBind K +
      ((qa + 680 : ℕ) : ENNReal) * εFirst K +
      ((T * (T - 1) / 2 : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
      ((∑ t ∈ Finset.range T, (2 * t + 1) : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
      (collBound T Dig + ((2 * T * T + 2 * T : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal)) ≤
      (qa : ENNReal) * ((fjQ : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128
        + ((fjC : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128 := by
  intro T
  have hsum_eq : ∑ t ∈ Finset.range T, (2 * t + 1) = T * T := sum_range_two_mul_add_one T
  have hdig : Fintype.card Dig = 2 ^ 256 := by rw [card_dig]; simp
  have hcb_eq : collBound T Dig = ((T * (T - 1) / 2 : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) := rfl
  have hnum_nat :
      T * (T - 1) / 2 + T * T + T * (T - 1) / 2 + (2 * T * T + 2 * T) ≤ 5 * T * T := by
    have hT : 2 ≤ T := by dsimp only [T]; exact le_trans (by decide : 2 ≤ 8700) (Nat.le_add_left _ _)
    have h2T : 2 * T ≤ T * T := Nat.mul_le_mul_right T hT
    have hpair : T * (T - 1) / 2 + T * (T - 1) / 2 ≤ T * T := by
      have hm : 2 * (T * (T - 1) / 2) ≤ T * (T - 1) := Nat.mul_div_le _ 2
      have hsub : T * (T - 1) ≤ T * T := Nat.mul_le_mul_left T (Nat.sub_le T 1)
      have h2eq : T * (T - 1) / 2 + T * (T - 1) / 2 = 2 * (T * (T - 1) / 2) := by ring
      exact h2eq ▸ le_trans hm hsub
    have h2eq : 2 * T * T = 2 * (T * T) := by ring
    have h5eq : 5 * T * T = T * T + T * T + 2 * (T * T) + T * T := by ring
    rw [h2eq, h5eq]
    calc T * (T - 1) / 2 + T * T + T * (T - 1) / 2 + (2 * (T * T) + 2 * T)
        = (T * (T - 1) / 2 + T * (T - 1) / 2) + T * T + 2 * (T * T) + 2 * T := by ring
      _ ≤ T * T + T * T + 2 * (T * T) + T * T :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hpair (le_refl _)) (le_refl _)) h2T
  have h5T : 5 * T * T ≤ 20 * 2 ^ 100 * qa + 2 ^ 57 := by
    have hT_le : T ≤ qa + 2 ^ 26 := by
      dsimp only [T]
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (le_trans (Nat.add_le_add_right hqPre 8700) (by norm_num)) qa
    have hsq : T * T ≤ 4 * (qa * qa) + 4 * (2 ^ 26 * 2 ^ 26) := by
      rcases le_total qa (2 ^ 26) with hle | hge
      · have hle2 : T ≤ 2 * 2 ^ 26 := by
          calc T ≤ qa + 2 ^ 26 := hT_le
            _ ≤ 2 ^ 26 + 2 ^ 26 := Nat.add_le_add_right hle _
            _ = 2 * 2 ^ 26 := (two_mul _).symm
        calc T * T ≤ (2 * 2 ^ 26) * (2 * 2 ^ 26) := Nat.mul_le_mul hle2 hle2
          _ = 4 * (2 ^ 26 * 2 ^ 26) := by ring
          _ ≤ 4 * (qa * qa) + 4 * (2 ^ 26 * 2 ^ 26) := Nat.le_add_left _ _
      · have hle2 : T ≤ 2 * qa := by
          calc T ≤ qa + 2 ^ 26 := hT_le
            _ ≤ qa + qa := Nat.add_le_add_left hge _
            _ = 2 * qa := (two_mul _).symm
        calc T * T ≤ (2 * qa) * (2 * qa) := Nat.mul_le_mul hle2 hle2
          _ = 4 * (qa * qa) := by ring
          _ ≤ 4 * (qa * qa) + 4 * (2 ^ 26 * 2 ^ 26) := Nat.le_add_right _ _
    have hq2 : qa * qa ≤ 2 ^ 100 * qa := Nat.mul_le_mul_right qa hqa.le
    calc 5 * T * T = 5 * (T * T) := by ring
      _ ≤ 5 * (4 * (2 ^ 100 * qa) + 4 * (2 ^ 26 * 2 ^ 26)) :=
        Nat.mul_le_mul_left 5 (le_trans hsq (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hq2) _))
      _ = 20 * 2 ^ 100 * qa + 20 * (2 ^ 26 * 2 ^ 26) := by ring
      _ ≤ 20 * 2 ^ 100 * qa + 2 ^ 57 := Nat.add_le_add_left (by decide) _
  have htail :
      ((T * (T - 1) / 2 : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
        ((∑ t ∈ Finset.range T, (2 * t + 1) : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
        (collBound T Dig + ((2 * T * T + 2 * T : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal)) ≤
      (qa : ENNReal) * (2⁻¹ : ENNReal) ^ 128 + (2⁻¹ : ENNReal) ^ 128 := by
    rw [hsum_eq, hcb_eq, hdig]
    have hcomb :
        ((T * (T - 1) / 2 : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) +
          ((T * T : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) +
          (((T * (T - 1) / 2 : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) +
            ((2 * T * T + 2 * T : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal)) =
          ((T * (T - 1) / 2 + T * T + T * (T - 1) / 2 + (2 * T * T + 2 * T) : ℕ) : ENNReal) /
            ((2 ^ 256 : ℕ) : ENNReal) := by
      simp only [← ENNReal.add_div, ← Nat.cast_add, add_assoc]
    rw [hcomb]
    have hsplit_div :
        ((20 * 2 ^ 100 * qa + 2 ^ 57 : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) =
          ((20 * 2 ^ 100 * qa : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) +
            ((2 ^ 57 : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) := by
      rw [Nat.cast_add, ENNReal.add_div]
    refine le_trans (ENNReal.div_le_div_right (Nat.cast_le.mpr (le_trans hnum_nat h5T)) _) ?_
    rw [hsplit_div]
    refine add_le_add ?_ ?_
    · rw [inv_two_pow_eq, Nat.cast_one, mul_one_div]
      refine natCast_div_le_div (by positivity) (by positivity) ?_
      calc (20 * 2 ^ 100 * qa) * 2 ^ 128 = qa * (20 * 2 ^ 100 * 2 ^ 128) := by ring
        _ ≤ qa * 2 ^ 256 := Nat.mul_le_mul_left qa (by norm_num)
    · rw [inv_two_pow_eq]
      exact natCast_div_le_div (by positivity) (by positivity) (by norm_num)
  have h1' : ((qa + 680 : ℕ) : ENNReal) * εBind K
      ≤ ((qa + 680 : ℕ) : ENNReal) * (((2 : ℕ) : ℝ≥0∞) * (2⁻¹ : ENNReal) ^ 128) :=
    mul_le_mul_of_nonneg_left (εBind_le_u K hcardK) bot_le
  have h2' : ((qa + 680 : ℕ) : ENNReal) * εFirst K
      ≤ ((qa + 680 : ℕ) : ENNReal) * (((2 ^ 20 + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ENNReal) ^ 128) :=
    mul_le_mul_of_nonneg_left (εFirst_le_u K hcardK) bot_le
  calc ((qa + 680 : ℕ) : ENNReal) * εBind K + ((qa + 680 : ℕ) : ENNReal) * εFirst K +
        ((T * (T - 1) / 2 : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
        ((∑ t ∈ Finset.range T, (2 * t + 1) : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
        (collBound T Dig + ((2 * T * T + 2 * T : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal))
      = ((qa + 680 : ℕ) : ENNReal) * εBind K + ((qa + 680 : ℕ) : ENNReal) * εFirst K +
          (((T * (T - 1) / 2 : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
            ((∑ t ∈ Finset.range T, (2 * t + 1) : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
            (collBound T Dig + ((2 * T * T + 2 * T : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal))) := by
        simp only [add_assoc]
    _ ≤ ((qa + 680 : ℕ) : ENNReal) * (((2 : ℕ) : ℝ≥0∞) * (2⁻¹ : ENNReal) ^ 128) +
          ((qa + 680 : ℕ) : ENNReal) * (((2 ^ 20 + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ENNReal) ^ 128) +
          ((qa : ENNReal) * (2⁻¹ : ENNReal) ^ 128 + (2⁻¹ : ENNReal) ^ 128) :=
        add_le_add (add_le_add h1' h2') htail
    _ = (qa : ENNReal) * ((fjQ : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128
          + ((fjC : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128 := by
        simp only [fjQ, fjC]
        push_cast
        ring

/-! ## 4. The joint later rungs -/

/-- Four fractions over `|Dig|` as one. -/
theorem frac4 (a b c d : ℕ) :
    (a : ℝ≥0∞) / Fintype.card Dig + (b : ℝ≥0∞) / Fintype.card Dig
        + 4 * ((c : ℝ≥0∞) / Fintype.card Dig + (d : ℝ≥0∞) / Fintype.card Dig)
      = ((a + b + 4 * (c + d) : ℕ) : ℝ≥0∞) / Fintype.card Dig := by
  push_cast
  rw [ENNReal.add_div, ENNReal.add_div, mul_div_assoc, ENNReal.add_div]


/-- **The later rungs' part for every `qa < 2^100`**: `qaL·capLJ·u + (bLJ + 18)·u + qa·u + εXo`, for `qaL ≤ qa`,
`nVL + 1 ≤ 2^63` and `TV ≤ qa + 2^63` (below `2^64` in both counts: `ConstJT.laterJ_units`; above, `qa > 2^63` and the
quadratic terms are at most `qa·u` in total). -/
theorem laterJ_units_q100 (qa qaL nVL TV : ℕ) (hqa : qa < 2 ^ 100) (hqL : qaL ≤ qa) (hnVL : nVL + 1 ≤ 2 ^ 63)
    (hTV : TV ≤ qa + 2 ^ 63)
    (εmax B εXo : ℝ≥0∞) (hcap : εmax ≤ ((capLJ : ℕ) : ℝ≥0∞) * uJ) (hB : B ≤ ((bLJ : ℕ) : ℝ≥0∞) * uJ) :
    ((qaL : ℝ≥0∞) * εmax + B + collBound (qaL + nVL) Dig + collBound (qaL + nVL + 1) Dig)
        + (εXo + 4 * (collBound TV Dig + ((2 * TV * TV + (1 + 1) * TV : ℕ) : ℝ≥0∞) / Fintype.card Dig))
      ≤ (qaL : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ + εXo := by
  by_cases hsmall : qaL + nVL + 1 ≤ 2 ^ 64 ∧ TV ≤ 2 ^ 64
  · refine (laterJ_units qaL nVL TV hsmall.1 hsmall.2 εmax B εXo hcap hB).trans ?_
    exact add_le_add le_self_add le_rfl
  · have hbig : 2 ^ 63 < qa := by
      rcases not_and_or.mp hsmall with h | h <;> omega
    have hD : Fintype.card Dig = 2 ^ 256 := by rw [card_dig]; simp
    -- the four quadratic terms, as one fraction over `|Dig|`
    have hn1 : qaL + nVL + 1 ≤ 2 * qa := by omega
    have hTV2 : TV ≤ 2 * qa := by omega
    have hsqT : TV * TV ≤ 4 * (qa * qa) := by
      calc TV * TV ≤ (2 * qa) * (2 * qa) := Nat.mul_le_mul hTV2 hTV2
        _ = 4 * (qa * qa) := by ring
    have hsq1 : (qaL + nVL + 1) * (qaL + nVL + 1) ≤ 4 * (qa * qa) := by
      calc (qaL + nVL + 1) * (qaL + nVL + 1) ≤ (2 * qa) * (2 * qa) := Nat.mul_le_mul hn1 hn1
        _ = 4 * (qa * qa) := by ring
    have hqq : 64 * (qa * qa) ≤ qa * 2 ^ 128 := by
      calc 64 * (qa * qa) = qa * (64 * qa) := by ring
        _ ≤ qa * 2 ^ 128 := Nat.mul_le_mul_left qa (by omega)
    have hcolT : collBound TV Dig = ((TV * (TV - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Dig := rfl
    have hcol1 : collBound (qaL + nVL) Dig = (((qaL + nVL) * (qaL + nVL - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Dig :=
      rfl
    have hcol2 : collBound (qaL + nVL + 1) Dig
        = (((qaL + nVL + 1) * (qaL + nVL + 1 - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Dig := rfl
    have hquad : collBound (qaL + nVL) Dig + collBound (qaL + nVL + 1) Dig
        + 4 * (collBound TV Dig + ((2 * TV * TV + (1 + 1) * TV : ℕ) : ℝ≥0∞) / Fintype.card Dig)
        ≤ (qa : ℝ≥0∞) * uJ := by
      rw [hcolT, hcol1, hcol2, frac4]
      refine digDiv_le_units ?_
      have ha : (qaL + nVL) * (qaL + nVL - 1) / 2 ≤ 4 * (qa * qa) :=
        (Nat.div_le_self _ _).trans ((Nat.mul_le_mul (Nat.le_succ _) ((Nat.sub_le _ 1).trans (Nat.le_succ _))).trans
          hsq1)
      have hb : (qaL + nVL + 1) * (qaL + nVL + 1 - 1) / 2 ≤ 4 * (qa * qa) :=
        (Nat.div_le_self _ _).trans ((Nat.mul_le_mul (le_refl _) (Nat.sub_le _ 1)).trans hsq1)
      have hc : TV * (TV - 1) / 2 ≤ 4 * (qa * qa) :=
        (Nat.div_le_self _ _).trans ((Nat.mul_le_mul (le_refl _) (Nat.sub_le _ 1)).trans hsqT)
      have hTVq : 2 * TV ≤ 4 * (qa * qa) := by
        have h1 : 1 ≤ qa := by omega
        calc 2 * TV ≤ 2 * (2 * qa) := Nat.mul_le_mul_left 2 hTV2
          _ = 4 * (qa * 1) := by ring
          _ ≤ 4 * (qa * qa) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left qa h1)
      have hd : 2 * TV * TV + (1 + 1) * TV ≤ 3 * (4 * (qa * qa)) + 4 * (qa * qa) := by
        nlinarith [hsqT, hTVq]
      calc (qaL + nVL) * (qaL + nVL - 1) / 2 + (qaL + nVL + 1) * (qaL + nVL + 1 - 1) / 2
            + 4 * (TV * (TV - 1) / 2 + (2 * TV * TV + (1 + 1) * TV))
          ≤ 4 * (qa * qa) + 4 * (qa * qa) + 4 * (4 * (qa * qa) + (3 * (4 * (qa * qa)) + 4 * (qa * qa))) :=
            Nat.add_le_add (Nat.add_le_add ha hb) (Nat.mul_le_mul_left 4 (Nat.add_le_add hc hd))
        _ = 88 * (qa * qa) := by ring
        _ ≤ qa * 2 ^ 128 := by
            calc 88 * (qa * qa) = qa * (88 * qa) := by ring
              _ ≤ qa * 2 ^ 128 := Nat.mul_le_mul_left qa (by omega)
    have hlin : (qaL : ℝ≥0∞) * εmax + B ≤ (qaL : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ := by
      rw [mul_assoc]
      refine add_le_add (mul_le_mul_right hcap _) (hB.trans (mul_le_mul_left (Nat.cast_le.mpr (by omega)) _))
    calc ((qaL : ℝ≥0∞) * εmax + B + collBound (qaL + nVL) Dig + collBound (qaL + nVL + 1) Dig)
          + (εXo + 4 * (collBound TV Dig + ((2 * TV * TV + (1 + 1) * TV : ℕ) : ℝ≥0∞) / Fintype.card Dig))
        = ((qaL : ℝ≥0∞) * εmax + B) + (collBound (qaL + nVL) Dig + collBound (qaL + nVL + 1) Dig
          + 4 * (collBound TV Dig + ((2 * TV * TV + (1 + 1) * TV : ℕ) : ℝ≥0∞) / Fintype.card Dig)) + εXo := by
          ring
      _ ≤ ((qaL : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ) + (qa : ℝ≥0∞) * uJ + εXo :=
          add_le_add (add_le_add hlin hquad) le_rfl

/-! ## 5. The total for every `qa < 2^100` -/

/-- **J7's soundness error at J, census included, on the full query range**: `q·(totQ + 4)·u + totC·u`. -/
noncomputable def εJTq (q : ℕ) : ℝ≥0∞ :=
  (q : ℝ≥0∞) * ((totQ + 4 : ℕ) : ℝ≥0∞) * uJ + ((totC : ℕ) : ℝ≥0∞) * uJ

/-- **The three parts add up to `εJTq` plus the later rungs' side event**, for `qaL ≤ qa`. -/
theorem totJTq_le (qa qaL : ℕ) (hqL : qaL ≤ qa) (εXo : ℝ≥0∞) :
    ((qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runC : ℕ) : ℝ≥0∞) * uJ + ((3 * qa : ℕ) : ℝ≥0∞) * uJ)
      + (((qa : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
        + ((qaL : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ + εXo))
      ≤ εJTq qa + εXo := by
  have hL : (qaL : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ ≤ (qa : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ :=
    mul_le_mul_left (mul_le_mul_left (Nat.cast_le.mpr hqL) _) _
  calc _ ≤ ((qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runC : ℕ) : ℝ≥0∞) * uJ + ((3 * qa : ℕ) : ℝ≥0∞) * uJ)
      + (((qa : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
        + ((qa : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ + εXo)) :=
        add_le_add le_rfl (add_le_add le_rfl (add_le_add (add_le_add (add_le_add hL le_rfl) le_rfl) le_rfl))
    _ = εJTq qa + εXo := by
        unfold εJTq totQ totC
        push_cast
        ring

/-- **`εJTq` is in D105's form**: `εJTq q ≤ q·2^-100 + 2^-95`. -/
theorem εJTq_le_d105 (q : ℕ) : εJTq q ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  unfold εJTq
  rw [← u28, ← u33, mul_assoc]
  refine add_le_add (mul_le_mul_right (mul_le_mul_left (Nat.cast_le.mpr ?_) _) _)
    (mul_le_mul_left (Nat.cast_le.mpr ?_) _)
  · rw [totQ_eq]; norm_num
  · rw [totC_eq]; norm_num

/-! ## Non-vacuity -/

/-- **Non-vacuity**: at `q = 2^70`, beyond the old `2^64` limit, `εJTq` is strictly below `1`. -/
theorem εJTq_q70_lt_one : εJTq QRangeJ.fxQa < 1 :=
  (εJTq_le_d105 _).trans_lt QRangeJ.fx_bound_lt_one

/-- **Failure fixture**: at `q = 2^100` the D105 bound is at least `1`, so `qa < 2^100` is the honest range. -/
theorem εJTq_q100_ge : 1 ≤ ((2 ^ 100 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 :=
  QRangeJ.fx_q100_tight

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := 2 ^ 64 < q ∧ q < 2 ^ 100
  honestAccepts q := εJTq q < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨QRangeJ.fxQa, ⟨by norm_num [QRangeJ.fxQa], by norm_num [QRangeJ.fxQa]⟩, εJTq_q70_lt_one⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.QUnitsJ
