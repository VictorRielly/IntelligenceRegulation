/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the window family at J: **the block first rung's and the
bind's per-step caps at J's block first-rung geometry**, against `ConstJ.capB .first = 2^21 + 1` and
`ConstJ.capB .bind = 2`, in units of `2^-128`.

J's block first rung (`B6bTowerGeom.firstRungV2`, the A and H source shapes `JBlockInst.shpAV2`, `shpHV2`): width
`2^20`, `275` pads and checks, code `2^21`, unique-decoding radius `(2^21 − (2^20 + 275))/2 = 524150`.

* `fold21_u`: the fold line `max N 2 / p²` times the bias squared is at most `(2^21 + 1)·2^-128` for `N ≤ 2^21`;
* **`errR_le_first`**: a first rung (`JTower.JFirst`) over a field of `p²` elements with `p = gP`, code `2^21`,
  `275` checks, `B ≤ 2^21` and radius at least `524150` has `errR ≤ εJ (.inr (k, .first))` (the positions term
  `(1573001/2^21)^275` is about `2^-114.1`; the fold line binds);
* **`errB_le_bind`**: its bind (`wT ≤ 2^60` squeezes) has `errB ≤ εJ (.inr (k, .bind))` (`1/p²·bias^(2 wT)`, below
  `2·2^-128`);
* `errR_jfJL_le`, `errB_jfJL_le`: the same at `FirstJ.jfJL` (the first rung `CBTw.winOK_bindJ` and `winOK_ct` take),
  on a shape with code `2^21` and `275` checks; `shpAV2_geo`, `shpHV2_geo`: J's two source shapes are such shapes and
  their radius is `524150`.

So `CBTw.winOK_ct`'s `hε` and `winOK_bindJ`'s `hε` hold at `εmax := εJ (.inr (k, .first))` and
`εJ (.inr (k, .bind))`; `ConstJ`'s caps for these kinds stand.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): J's source shapes meet the geometry premises (`shpAV2_geo`); failure
fixture `fxFb_fail`: at radius `0` the positions term is above the cap `2^21 + 1`, so the radius premise is
load-bearing. No new probability bound (caps only).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdTwJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJ
import ZK60Formal.JBlockInst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CapFbJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTower (JFirst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB capN εJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (small_u fp2Bias_eq)
open scoped ENNReal

/-! ## 1. The fold line -/

/-- **The block first rung's fold line**: `max N 2 / p² · bias² ≤ (2^21 + 1)·2^-128` for `N ≤ 2^21`. -/
theorem fold21_u {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {N : ℕ} (hN : N ≤ 2 ^ 21) :
    ((max N 2 : ℕ) : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ 2
      ≤ ((2 ^ 21 + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 := by
  rw [fp2Bias_eq, natCast_div_pow, hF, natCast_div_mul_div, inv_two_pow_eq, Nat.cast_one, mul_one_div]
  refine natCast_div_le_div (by norm_num [gP]) (by norm_num) ?_
  have hm : max N 2 ≤ 2 ^ 21 := max_le hN (by norm_num)
  calc max N 2 * (2 ^ 128 + gP) ^ 2 * 2 ^ 128 ≤ 2 ^ 21 * (2 ^ 128 + gP) ^ 2 * 2 ^ 128 := by gcongr
    _ ≤ (2 ^ 21 + 1) * (gP ^ 2 * (2 ^ 128) ^ 2) := by norm_num [gP]

/-! ## 2. The caps of a first rung at J's block geometry -/

section Caps

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]

/-- `εJ` at a block's first-rung window, as a natural multiple of `2^-128`. -/
theorem εJ_first_eq (k : Fin ZK60.J.blocks) :
    εJ (.inr (k, .first)) = ((2 ^ 21 + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 := rfl

/-- `εJ` at a block's bind window. -/
theorem εJ_bind_eq (k : Fin ZK60.J.blocks) :
    εJ (.inr (k, .bind)) = ((2 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 := rfl

set_option exponentiation.threshold 300 in
/-- **The block first rung's per-round error at J**: `errR ≤ (2^21 + 1)·2^-128`. -/
theorem errR_le_first (J : JFirst F μ ν Qc M₁ M₂ Sx Q) (hp : J.p = gP) (hF : Fintype.card F = gP ^ 2)
    (hh : J.h = 21) (ht : J.t = 275) (hB : J.B ≤ 2 ^ 21) (he : 524150 ≤ J.e) (k : Fin ZK60.J.blocks) :
    J.errR ≤ εJ (.inr (k, .first)) := by
  rw [εJ_first_eq]
  unfold JFirst.errR rungErr
  rw [hp, ht]
  refine max_le ?_ (max_le (fold21_u hF hB) (max_le ?_ ?_))
  · exact small_u hF (by norm_num [gP]) (by norm_num)
  · rw [mul_one, Fintype.card_fin, hh, natCast_div_pow, inv_two_pow_eq, Nat.cast_one, mul_one_div]
    refine natCast_div_le_div (by positivity) (by positivity) ?_
    calc (2 ^ 21 - (J.e + 1)) ^ 275 * 2 ^ 128 ≤ (2 ^ 21 - (524150 + 1)) ^ 275 * 2 ^ 128 := by
          gcongr
      _ ≤ (2 ^ 21 + 1) * (2 ^ 21) ^ 275 := by norm_num
  · have h := small_u hF (a := 1) (j := 2 * (1 + 2 * 275)) (c := 2 ^ 21 + 1) (by norm_num [gP]) (by norm_num)
    rwa [Nat.cast_one] at h

/-- **The block bind's per-round error at J**: `errB ≤ 2·2^-128` for `wT ≤ 2^60`. -/
theorem errB_le_bind (J : JFirst F μ ν Qc M₁ M₂ Sx Q) (hp : J.p = gP) (hF : Fintype.card F = gP ^ 2)
    (hw : J.wT ≤ 2 ^ 60) (k : Fin ZK60.J.blocks) :
    J.errB ≤ εJ (.inr (k, .bind)) := by
  rw [εJ_bind_eq]
  unfold JFirst.errB
  rw [hp]
  have h := small_u hF (a := 1) (j := 2 * J.wT) (c := 2) (by norm_num [gP]) (by omega)
  rwa [Nat.cast_one] at h

end Caps

/-! ## 3. At `FirstJ.jfJL` and J's source shapes -/

section Jf

open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJL)

/-- **J's block source shapes**: code `2^21`, `275` checks, radius `524150`. -/
theorem shpAV2_geo : ZK60.J.Blk.shpAV2.codeLog = 21 ∧ ZK60.J.Blk.shpAV2.checks = 275
    ∧ ljRad ZK60.J.Blk.shpAV2 = 524150 := by decide

theorem shpHV2_geo : ZK60.J.Blk.shpHV2.codeLog = 21 ∧ ZK60.J.Blk.shpHV2.checks = 275
    ∧ ljRad ZK60.J.Blk.shpHV2 = 524150 := by decide

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) {L : ℕ}
  (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ ZK60.Lib.SegmentRun.JTower.idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig)
  (xOf : List (TItem × Dig) → ZK60.Lib.SegmentRun.JTower.SxJ)
  (tags : Role → MTag) (h64 : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig)
  (nA dA dH : ℕ) (pos : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ)
  (coef : ZK60.Exec.Block.Cm → Block.ZClaim → (Fin kr → Bool) → Fin (s.width + s.pads) → K)
  (P : ZK60.Exec.Block.BlockParams) (xW2 : List (QB L × Dig) → Dig → ℕ → K)

/-- **`errR` at `jfJL`** on a shape with code `2^21` and `275` checks, `B ≤ 2^21`, radius at least `524150`. -/
theorem errR_jfJL_le (hK : Fintype.card K = gP ^ 2) (hc : s.codeLog = 21) (ht : s.checks = 275)
    (hB : B ≤ 2 ^ 21) (he : 524150 ≤ e) (k : Fin ZK60.J.blocks) :
    (jfJL U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64 A absOf nA dA dH pos rows coef P xW2).errR
      ≤ εJ (.inr (k, .first)) :=
  errR_le_first _ rfl hK hc ht hB he k

/-- **`errB` at `jfJL`** for `wT ≤ 2^60`. -/
theorem errB_jfJL_le (hK : Fintype.card K = gP ^ 2) (hw : wT ≤ 2 ^ 60) (k : Fin ZK60.J.blocks) :
    (jfJL U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64 A absOf nA dA dH pos rows coef P xW2).errB
      ≤ εJ (.inr (k, .bind)) :=
  errB_le_bind _ rfl hK hw k

end Jf

/-! ## Non-vacuity -/

section NonVac

set_option exponentiation.threshold 300 in
/-- **Failure fixture**: at radius `0` the positions term is above the cap `2^21 + 1`. -/
theorem fxFb_fail : ¬ ((2 ^ 21 - (0 + 1)) ^ 275 * 2 ^ 128 ≤ (2 ^ 21 + 1) * (2 ^ 21) ^ 275) := by
  norm_num

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ZK60.J.Blk.shpAV2.codeLog = 21 ∧ ZK60.J.Blk.shpAV2.checks = 275
    ∧ ljRad ZK60.J.Blk.shpAV2 = 524150
  honestAccepts _ := ¬ ((2 ^ 21 - (0 + 1)) ^ 275 * 2 ^ 128 ≤ (2 ^ 21 + 1) * (2 ^ 21) ^ 275)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), shpAV2_geo, fxFb_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CapFbJ
