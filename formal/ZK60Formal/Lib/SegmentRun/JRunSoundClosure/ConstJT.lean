/-
Profile J (`w16b6j-dev-v1`), lane J7 instance, the constant (D108): **the J7 run soundness constant at J's numbers,
census included**, in units of `uJ = 2^-128`.

* `rhsJ_units`: `FinJ4F`'s run right-hand side under `CBSegL` 1x `c_T` charging (`rhsJ_CBSegL_le`'s left-hand side) is
  at most `qa·runQ·uJ + runC·uJ` with `runQ = 41545237` and `runC = 56·41545237 + 3902934374 + 1 + 1 + sideN + 1 =
  6281884127`;
* the joint tower's later rungs at J (`OutWire.shield3bOutJointGeo`: W2 `2^18`, W3 `2^14`, BASE `2^15`, 120 checks each,
  unique-decoding radii `ljRad`): `ljCapL_J_le`, the per-query cap is at most `capLJ = 831351` units (W3's positions
  `((2^14 − 7621)/2^14)^120`); W2's are `388855`, BASE's `554685`, the fold lines `2^18 + 1`;
* `laterJ_units`: `LaterJointJ.hLaterJ_inst`'s right-hand side at `εmax := capLJ·uJ`, a later-window charge
  `B ≤ bLJ·uJ` (`bLJ = 2^25`), `qaL + nVL + 1 ≤ 2^64`, `TV ≤ 2^64` is at most `qaL·capLJ·uJ + (bLJ + 18)·uJ + εXo`;
* `totJT_le`: run + joint first rung + later rungs fit `q·totQ·uJ + totC·uJ + εXo` with `totQ = 43425168`
  (`< 2^28`, the per-query term fits `q·2^-100`) and `totC = 7028472298` (`≈ 2^-95.289 < 2^-95`);
* `εJT q = q·totQ·uJ + totC·uJ` and `εJT_le_d105`: `εJT q ≤ q·2^-100 + 2^-95` (D105's form).

The later-window charge `bLJ` is an allowance, like `ConstJ`'s: the honest count is about `3.5·10^6` units (W2 9
rounds, W3 8, BASE 2 at their own errors) or `19·capLJ ≈ 1.6·10^7` at the uniform cap.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `εJT 0 < 1` and `εJT 0 < 2^-95`; failure fixture `totC_fail`: with the
census added at its former cap `2^-95` (`2^33` units) the constant is over `2^33`, so the evaluation is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJ4F
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTower (lbaseErr)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB sumSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB budN εJ sideN budJ_eq collJ_le u33 u28)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4F (sumSg_εJ_cR_le)
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (small_u fp2Bias_eq fjQ fjC)
open scoped ENNReal

/-! ## 1. The run's right-hand side in units -/

/-- The run's per-query coefficient in units of `2^-128`. -/
def runQ : ℕ := 41545237

/-- The run's constant in units of `2^-128`: `56·runQ + Σ budN + 1 + 1 + sideN + 1`. -/
def runC : ℕ := 56 * 41545237 + 3902934374 + 1 + 1 + sideN + 1

theorem runC_eq : runC = 6281884127 := by decide

theorem uJ_eq : uJ = (2⁻¹ : ℝ≥0∞) ^ 128 := rfl

/-- **The run's right-hand side at J in units** (`FinJ4F.rhsJ_CBSegL_le`'s left-hand side, evaluated). -/
theorem rhsJ_units {ι : Type} [DecidableEq ι] (cR cT : ι) (hRT : cR ≠ cT)
    (qa bV nV : ℕ) (hq : qa + bV + nV + 1 ≤ 2 ^ 64) (Bv : ℝ≥0∞)
    (hBv : Bv ≤ ∑ w, (budN w : ℝ≥0∞) * uJ) (Sx : ℝ≥0∞) (hSx : Sx ≤ (sideN : ℝ≥0∞) * uJ)
    (εXg : ℝ≥0∞) (hXg : εXg ≤ uJ) :
    (qa : ℝ≥0∞) * max (sumSg (rtJ cR cT) sgJB εJ cR) ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
        + ((56 : ℕ) : ℝ≥0∞) * max (sumSg (rtJ cR cT) sgJB εJ cR)
          ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ) + Bv
        + collBound (qa + bV + nV) Dig + collBound (qa + bV + nV + 1) Dig + Sx + εXg
      ≤ (qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runC : ℕ) : ℝ≥0∞) * uJ := by
  have hemax : max (sumSg (rtJ cR cT) sgJB εJ cR) ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      ≤ ((41545237 : ℕ) : ℝ≥0∞) * uJ := by
    refine max_le (sumSg_εJ_cR_le cR cT hRT) ?_
    have h1 : (capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ = ((2359298 : ℕ) : ℝ≥0∞) * uJ := by
      simp only [capB]; norm_num; rw [← add_mul]; norm_cast
    rw [h1]
    exact mul_le_mul_left (Nat.cast_le.mpr (by decide)) uJ
  rw [budJ_eq] at hBv
  have hc1 := collJ_le ((Nat.le_succ (qa + bV + nV)).trans hq)
  have hc2 := collJ_le hq
  have hXg' : εXg ≤ ((1 : ℕ) : ℝ≥0∞) * uJ := by simpa using hXg
  calc _ ≤ (qa : ℝ≥0∞) * (((41545237 : ℕ) : ℝ≥0∞) * uJ) + ((56 : ℕ) : ℝ≥0∞) * (((41545237 : ℕ) : ℝ≥0∞) * uJ)
          + ((3902934374 : ℕ) : ℝ≥0∞) * uJ + ((1 : ℕ) : ℝ≥0∞) * uJ + ((1 : ℕ) : ℝ≥0∞) * uJ
          + (sideN : ℝ≥0∞) * uJ + ((1 : ℕ) : ℝ≥0∞) * uJ :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul_right hemax _) (mul_le_mul_right hemax _)) hBv) hc1) hc2) hSx) hXg'
    _ = (qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runC : ℕ) : ℝ≥0∞) * uJ := by
        simp only [runQ, runC]
        push_cast
        ring

/-! ## 2. The joint tower's later rungs at J -/

/-- A later rung's unique-decoding radius: `(2^codeLog − (width + pads))/2`. -/
def ljRad (s : Shp) : ℕ := (2 ^ s.codeLog - (s.width + s.pads)) / 2

theorem ljRad_s2J : ljRad s2J = 122820 := by decide
theorem ljRad_s3J : ljRad s3J = 7620 := by decide
theorem ljRad_sBJ : ljRad sBJ = 15300 := by decide

/-- The later rungs' per-query cap at J, in units of `2^-128`. -/
def capLJ : ℕ := 831351

/-- A positions term in units: `((N − (e + 1))/N)^t ≤ c·2^-128`. -/
theorem col_u (N e t c : ℕ) (hN : 0 < N) (h : (N - (e + 1)) ^ t * 2 ^ 128 ≤ c * N ^ t) :
    ((((Fintype.card (Fin N) - (e + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin N)) ^ t * 1)
      ≤ (c : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 := by
  rw [mul_one, Fintype.card_fin, natCast_div_pow, inv_two_pow_eq, Nat.cast_one, mul_one_div]
  exact natCast_div_le_div (by positivity) (by positivity) h

/-- A fold line `N/p²` times the bias squared, in units, for `N ≤ 2^18`. -/
theorem foldL_u {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {N : ℕ} (hN : N ≤ 2 ^ 18) :
    ((max N 2 : ℕ) : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ 2 ≤ ((capLJ : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 := by
  rw [fp2Bias_eq, natCast_div_pow, hF, natCast_div_mul_div, inv_two_pow_eq, Nat.cast_one, mul_one_div]
  refine natCast_div_le_div (by norm_num [gP]) (by norm_num) ?_
  have hm : max N 2 ≤ 2 ^ 18 := max_le hN (by norm_num)
  calc max N 2 * (2 ^ 128 + gP) ^ 2 * 2 ^ 128 ≤ 2 ^ 18 * (2 ^ 128 + gP) ^ 2 * 2 ^ 128 := by gcongr
    _ ≤ capLJ * (gP ^ 2 * (2 ^ 128) ^ 2) := by norm_num [gP, capLJ]

set_option exponentiation.threshold 300 in
/-- **The joint tower's later-rung cap at J**: `ljCapL` at the RS codes' unique-decoding radii, `B = N` (the
mutual-agreement count of `mca_rsCode`) and BASE's `A = N` is at most `capLJ·2^-128`. -/
theorem ljCapL_J_le (K : Type) [Fintype K] (hcardK : Fintype.card K = gP ^ 2) :
    ljCapL K s2J s3J sBJ (2 ^ s2J.codeLog) (2 ^ s3J.codeLog) (ljRad s2J) (ljRad s3J) (2 ^ sBJ.codeLog) (ljRad sBJ)
      ≤ ((capLJ : ℕ) : ℝ≥0∞) * uJ := by
  rw [uJ_eq]
  unfold ljCapL rungErr lbaseErr
  refine max_le (max_le ?_ ?_) ?_
  · refine max_le (small_u hcardK (by norm_num [gP, capLJ]) (by norm_num))
      (max_le (foldL_u hcardK (by decide)) (max_le ?_ ?_))
    · refine col_u _ _ _ _ (by positivity) ?_
      rw [ljRad_s2J]
      show (2 ^ 18 - (122820 + 1)) ^ 120 * 2 ^ 128 ≤ capLJ * (2 ^ 18) ^ 120
      norm_num [capLJ]
    · have h := small_u hcardK (a := 1) (j := 2 * (1 + 2 * s2J.checks)) (c := capLJ) (by norm_num [gP, capLJ])
        (by decide)
      rwa [Nat.cast_one] at h
  · refine max_le (small_u hcardK (by norm_num [gP, capLJ]) (by norm_num))
      (max_le (foldL_u hcardK (by decide)) (max_le ?_ ?_))
    · refine col_u _ _ _ _ (by positivity) ?_
      rw [ljRad_s3J]
      show (2 ^ 14 - (7620 + 1)) ^ 120 * 2 ^ 128 ≤ capLJ * (2 ^ 14) ^ 120
      norm_num [capLJ]
    · have h := small_u hcardK (a := 1) (j := 2 * (1 + 2 * s3J.checks)) (c := capLJ) (by norm_num [gP, capLJ])
        (by decide)
      rwa [Nat.cast_one] at h
  · refine max_le ?_ ?_
    · have h := foldL_u hcardK (N := 2 ^ sBJ.codeLog) (by decide)
      rwa [show max (2 ^ sBJ.codeLog) 2 = 2 ^ sBJ.codeLog by decide] at h
    · refine col_u _ _ _ _ (by positivity) ?_
      rw [ljRad_sBJ]
      show (2 ^ 15 - (15300 + 1)) ^ 120 * 2 ^ 128 ≤ capLJ * (2 ^ 15) ^ 120
      norm_num [capLJ]

/-! ## 3. The later rungs' right-hand side in units -/

/-- The later window's charge allowance, in units of `2^-128`. -/
def bLJ : ℕ := 2 ^ 25

/-- **`LaterJointJ.hLaterJ_inst`'s right-hand side at J**: at most `qaL·capLJ·uJ + (bLJ + 18)·uJ + εXo`. -/
theorem laterJ_units (qaL nVL TV : ℕ) (hq : qaL + nVL + 1 ≤ 2 ^ 64) (hTV : TV ≤ 2 ^ 64)
    (εmax B εXo : ℝ≥0∞) (hcap : εmax ≤ ((capLJ : ℕ) : ℝ≥0∞) * uJ) (hB : B ≤ ((bLJ : ℕ) : ℝ≥0∞) * uJ) :
    ((qaL : ℝ≥0∞) * εmax + B + collBound (qaL + nVL) Dig + collBound (qaL + nVL + 1) Dig)
        + (εXo + 4 * (collBound TV Dig + ((2 * TV * TV + (1 + 1) * TV : ℕ) : ℝ≥0∞) / Fintype.card Dig))
      ≤ (qaL : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + εXo := by
  have hc1 := collJ_le ((Nat.le_succ (qaL + nVL)).trans hq)
  have hc2 := collJ_le hq
  have hc3 := collJ_le hTV
  have hD : Fintype.card Dig = 2 ^ 256 := by rw [card_dig]; simp
  have hsq : ((2 * TV * TV + (1 + 1) * TV : ℕ) : ℝ≥0∞) / Fintype.card Dig ≤ ((3 : ℕ) : ℝ≥0∞) * uJ := by
    rw [hD, uJ_eq, inv_two_pow_eq, Nat.cast_one, mul_one_div]
    refine natCast_div_le_div (by positivity) (by positivity) ?_
    calc (2 * TV * TV + (1 + 1) * TV) * 2 ^ 128 ≤ (2 * 2 ^ 64 * 2 ^ 64 + (1 + 1) * 2 ^ 64) * 2 ^ 128 := by gcongr
      _ ≤ 3 * 2 ^ 256 := by norm_num
  calc _ ≤ ((qaL : ℝ≥0∞) * (((capLJ : ℕ) : ℝ≥0∞) * uJ) + ((bLJ : ℕ) : ℝ≥0∞) * uJ + ((1 : ℕ) : ℝ≥0∞) * uJ
          + ((1 : ℕ) : ℝ≥0∞) * uJ)
        + (εXo + 4 * (((1 : ℕ) : ℝ≥0∞) * uJ + ((3 : ℕ) : ℝ≥0∞) * uJ)) :=
        add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_right hcap _) hB) hc1) hc2)
          (add_le_add le_rfl (mul_le_mul_right (add_le_add hc3 hsq) _))
    _ = (qaL : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + εXo := by
        push_cast
        ring

/-! ## 4. The total -/

/-- The per-query coefficient of J7's run soundness with the census, in units of `2^-128`. -/
def totQ : ℕ := runQ + fjQ + capLJ

/-- The constant of J7's run soundness with the census, in units of `2^-128`. -/
def totC : ℕ := runC + fjC + (bLJ + 18)

theorem totQ_eq : totQ = 43425168 := by decide
theorem totC_eq : totC = 7028472298 := by decide

/-- **J7's soundness error at J, census included**: `q·totQ·2^-128 + totC·2^-128`. -/
noncomputable def εJT (q : ℕ) : ℝ≥0∞ := (q : ℝ≥0∞) * ((totQ : ℕ) : ℝ≥0∞) * uJ + ((totC : ℕ) : ℝ≥0∞) * uJ

/-- **The three parts add up to `εJT` plus the later rungs' side event**, for `qaL ≤ qa`. -/
theorem totJT_le (qa qaL : ℕ) (hqL : qaL ≤ qa) (εXo : ℝ≥0∞) :
    ((qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runC : ℕ) : ℝ≥0∞) * uJ)
      + (((qa : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
        + ((qaL : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + εXo))
      ≤ εJT qa + εXo := by
  have hL : (qaL : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ ≤ (qa : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ :=
    mul_le_mul_left (mul_le_mul_left (Nat.cast_le.mpr hqL) _) _
  calc _ ≤ ((qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runC : ℕ) : ℝ≥0∞) * uJ)
      + (((qa : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
        + ((qa : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + εXo)) :=
        add_le_add le_rfl (add_le_add le_rfl (add_le_add (add_le_add hL le_rfl) le_rfl))
    _ = εJT qa + εXo := by
        unfold εJT totQ totC
        push_cast
        ring

/-- **`εJT` is in D105's form**: `εJT q ≤ q·2^-100 + 2^-95`. -/
theorem εJT_le_d105 (q : ℕ) : εJT q ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  unfold εJT
  rw [← u28, ← u33, mul_assoc]
  refine add_le_add (mul_le_mul_right (mul_le_mul_left (Nat.cast_le.mpr ?_) _) _)
    (mul_le_mul_left (Nat.cast_le.mpr ?_) _)
  · rw [totQ_eq]; norm_num
  · rw [totC_eq]; norm_num

/-! ## Non-vacuity -/

theorem εJT_zero_lt : εJT 0 < (2⁻¹ : ℝ≥0∞) ^ 95 := by
  unfold εJT
  rw [Nat.cast_zero, zero_mul, zero_mul, zero_add, uJ_eq]
  rw [inv_two_pow_eq, inv_two_pow_eq, Nat.cast_one, mul_one_div]
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  rw [← ENNReal.mul_div_right_comm, ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_cast

theorem εJT_zero_lt_one : εJT 0 < 1 :=
  εJT_zero_lt.trans (by
    rw [inv_two_pow_eq, Nat.cast_one]
    exact (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num))

/-- **Failure fixture**: with the census at its former cap `2^33` units instead of its evaluation, the constant is over
`2^33` (the former `2^-94`). -/
theorem totC_fail : ¬ (runC + 2 ^ 33 ≤ 2 ^ 33) := by
  rw [runC_eq]; norm_num

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := totC = 7028472298 ∧ totQ = 43425168
  honestAccepts _ := εJT 0 < 1 ∧ εJT 0 < (2⁻¹ : ℝ≥0∞) ^ 95 ∧ ¬ (runC + 2 ^ 33 ≤ 2 ^ 33)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨totC_eq, totQ_eq⟩, εJT_zero_lt_one, εJT_zero_lt, totC_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT
