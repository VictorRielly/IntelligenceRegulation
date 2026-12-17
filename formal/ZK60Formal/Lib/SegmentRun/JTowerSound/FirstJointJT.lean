/-
Profile J (`w16b6j-dev-v1`), lane J7 instance, the constant (D108): **the joint opening's first rung at J's numbers**,
in units of `2^-128`. `FirstJointJCov.jointFirst_d105_le` caps the bound of `ev_joint_prob_le` by
`qa·2^-100 + 2^-95`; here the same right-hand side is evaluated.

* `small_u`: `a/p² · (1 + p/2^128)^j ≤ c·2^-128` when `3·a·2^128 ≤ 2·c·p²` and `j ≤ 2^61`;
* `fold_u`: the source rung's fold line `2^20/p²` times the bias squared is at most `(2^20 + 1)·2^-128`;
* `εBind_le_u`: `εBind K ≤ 2·2^-128`; `εFirst_le_u`: `εFirst K ≤ (2^20 + 1)·2^-128` (`ε` and the BAT draws at most
  `2·2^-128`, the positions' `(786569/2^20)^275 ≤ 2^-114`);
* `jointFirst_tight_le`: the right-hand side of `ev_joint_prob_le` is at most `qa·fjQ·2^-128 + fjC·2^-128` with
  `fjQ = 2^20 + 4` and `fjC = 680·(2^20 + 3) + 1 = 713033721` (about `2^-98.59`);
* `hFirstJ_inst_tight`: `FirstJointJCov.hFirstJ_inst` with that bound in place of `qa·2^-100 + 2^-95` (same premises).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the evaluated bound at `qa = 0` is strictly below `1` and strictly below
the former cap `2^-95`; the positive-probability member `LaterJointJ.fxJEvent` (`0 < prH < 1`). Failure fixture
`fjC_fail`: with the fold line counted at `2^19` units per query the constant is below the true count, so the
evaluated numbers are load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterJointJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF ldecF)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol (xLat xLatU)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (s2J W2GoodJ hFirstJ_of_cover)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (εBind εFirst Ev_joint ev_joint_prob_le jointFirstBad_sub_ev_joint
  noCollB traceBindAbs traceFirstFromSq forestJ1 jointSrcV jointSrcFlat sum_range_two_mul_add_one R_J Ks_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.ProtocolClassify (RtInc RtPart ClsHdrW ClsStmt)
open scoped ENNReal
open Finset

/-! ## 1. Per-query errors in units of `2^-128` -/

section Units

/-- `a/p²` times the bias, in units of `2^-128`. -/
theorem small_u {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {a j c : ℕ}
    (hac : a * 3 * 2 ^ 128 ≤ c * (gP ^ 2 * 2)) (hj : j ≤ 2 ^ 61) :
    (a : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ j ≤ (c : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 := by
  rw [inv_two_pow_eq, Nat.cast_one, mul_one_div, hF]
  calc (a : ℝ≥0∞) / ((gP ^ 2 : ℕ) : ℝ≥0∞) * fp2Bias gP ^ j
      ≤ (a : ℝ≥0∞) / ((gP ^ 2 : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞)) :=
        mul_le_mul' le_rfl (bias_pow_le_three_halves (by norm_num [gP]) hj)
    _ = ((a * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞) := natCast_div_mul_div _ _ _ _
    _ ≤ _ := natCast_div_le_div (by norm_num [gP]) (by norm_num) hac

/-- The bias as a fraction of naturals. -/
theorem fp2Bias_eq : fp2Bias gP = ((2 ^ 128 + gP : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
  unfold fp2Bias
  exact one_add_div_eq gP (2 ^ 128) (by norm_num)

/-- **The source rung's fold line**: `max (2^20) 2 / p² · (1 + p/2^128)^2 ≤ (2^20 + 1)·2^-128`. -/
theorem fold_u {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) :
    ((max (2 ^ 20) 2 : ℕ) : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ 2
      ≤ ((2 ^ 20 + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 := by
  rw [fp2Bias_eq, natCast_div_pow, hF, natCast_div_mul_div, inv_two_pow_eq, Nat.cast_one, mul_one_div]
  exact natCast_div_le_div (by norm_num [gP]) (by norm_num) (by norm_num [gP])

/-- **The bind's per-query error at J**: `εBind K ≤ 2·2^-128`. -/
theorem εBind_le_u (K : Type) [Fintype K] (hcardK : Fintype.card K = gP ^ 2) :
    εBind K ≤ ((2 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 := by
  unfold εBind
  have h := small_u hcardK (a := 1) (j := 2 * 54) (c := 2) (by norm_num [gP]) (by norm_num)
  rwa [Nat.cast_one] at h

set_option exponentiation.threshold 300 in
/-- **The joint source rung's per-query error at J**: `εFirst K ≤ (2^20 + 1)·2^-128`. -/
theorem εFirst_le_u (K : Type) [Fintype K] (hcardK : Fintype.card K = gP ^ 2) :
    εFirst K ≤ ((2 ^ 20 + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 := by
  unfold εFirst rungErr
  refine max_le ?_ (max_le (fold_u hcardK) (max_le ?_ ?_))
  · exact small_u hcardK (by norm_num [gP]) (by norm_num)
  · rw [mul_one, Fintype.card_fin, natCast_div_pow, inv_two_pow_eq, Nat.cast_one, mul_one_div]
    refine natCast_div_le_div (by positivity) (by positivity) ?_
    rw [show ZK60.J.sourceRung.radius = 262006 by decide]
    norm_num
  · have h := small_u hcardK (a := 1) (j := 2 * (1 + 2 * 275)) (c := 2 ^ 20 + 1) (by norm_num [gP])
      (by norm_num)
    rwa [Nat.cast_one] at h

end Units

/-! ## 2. The evaluated joint-first bound -/

section Tight

/-- The per-query coefficient of the joint-first bound, in units of `2^-128`. -/
def fjQ : ℕ := 2 ^ 20 + 4

/-- The constant of the joint-first bound, in units of `2^-128`: `680·(2^20 + 3) + 1`. -/
def fjC : ℕ := 680 * (2 ^ 20 + 3) + 1

theorem fjC_eq : fjC = 713033721 := by decide

/-- **`ev_joint_prob_le`'s right-hand side at J**: at most `qa·fjQ·2^-128 + fjC·2^-128` for `qa ≤ 2^64`,
`qPre ≤ 2^25`. -/
theorem jointFirst_tight_le (K : Type) [Fintype K] (hcardK : Fintype.card K = gP ^ 2)
    (qa qPre : ℕ) (hqa : qa ≤ 2 ^ 64) (hqPre : qPre ≤ 2 ^ 25) :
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
  have h5T : 5 * T * T ≤ 20 * 2 ^ 64 * qa + 2 ^ 57 := by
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
    have hq2 : qa * qa ≤ 2 ^ 64 * qa := Nat.mul_le_mul_right qa hqa
    calc 5 * T * T = 5 * (T * T) := by ring
      _ ≤ 5 * (4 * (2 ^ 64 * qa) + 4 * (2 ^ 26 * 2 ^ 26)) :=
        Nat.mul_le_mul_left 5 (le_trans hsq (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hq2) _))
      _ = 20 * 2 ^ 64 * qa + 20 * (2 ^ 26 * 2 ^ 26) := by ring
      _ ≤ 20 * 2 ^ 64 * qa + 2 ^ 57 := Nat.add_le_add_left (by decide) _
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
        ((20 * 2 ^ 64 * qa + 2 ^ 57 : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) =
          ((20 * 2 ^ 64 * qa : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) +
            ((2 ^ 57 : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) := by
      rw [Nat.cast_add, ENNReal.add_div]
    refine le_trans (ENNReal.div_le_div_right (Nat.cast_le.mpr (le_trans hnum_nat h5T)) _) ?_
    rw [hsplit_div]
    refine add_le_add ?_ ?_
    · rw [inv_two_pow_eq, Nat.cast_one, mul_one_div]
      refine natCast_div_le_div (by positivity) (by positivity) ?_
      calc (20 * 2 ^ 64 * qa) * 2 ^ 128 = qa * (20 * 2 ^ 64 * 2 ^ 128) := by ring
        _ ≤ qa * 2 ^ 256 := Nat.mul_le_mul_left qa (by decide)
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

end Tight

/-! ## 3. `hFirstJ_inst` at the evaluated bound -/

section Inst

/-- **`FirstJointJCov.hFirstJ_inst` with the evaluated bound**: same premises; the probability that the run accepts,
`W2GoodJ` holds and a wide site is false is at most `qa·fjQ·2^-128 + fjC·2^-128`. -/
theorem hFirstJ_inst_tight {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (hcardK : Fintype.card K = gP ^ 2)
    (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL384 : 384 ≤ L)
    (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (key : Option Dig) (domain : List UInt8) (V : PublicInstance PB)
    (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa) (hqa : qa ≤ 2 ^ 64)
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre) (hqPre : qPre ≤ 2 ^ 25)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceBindAbs (forestJ1 (L := L) V.jointKey hLJ) (P ++ ((PreOC segs).runLog G).2.take t)
        ((PreOC segs).runLog G).2[t].1 = none ∧
      traceFirstFromSq V.jointKey (forestJ1 (L := L) V.jointKey hLJ) (P ++ ((PreOC segs).runLog G).2.take t)
        ((PreOC segs).runLog G).2[t].1 = none)
    (hPre_match : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
        (iBT V G) (iJT V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      (PreOC (Adv.run G)).run G = some (T.tr2, T.root, T.wc, fr))
    (hPre_w2 : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
        (iBT V G) (iJT V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows ((Adv.bind PreOC).runLog G).2 fr.nextRoot =
        Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows (Adv.runLog G).2 fr.nextRoot)
    (e2J : ℕ) :
    let A_xev := Adv.bind PreOC
    let r_xev : Option (Tr × Dig × List SiteJ × LaterP) → Dig :=
      fun res => match res with | some (_, root, _, _) => root | none => zeroDig
    let X : (QB L → Dig) → ℕ → K := fun G =>
      jointSrcFlat U (jointSrcV V.tags L (by omega) U
        (cutAt absAny (r_xev (A_xev.run G)) (A_xev.runLog G).2)
        (r_xev (A_xev.run G)))
    prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G
      ∧ W2GoodJ U (by omega) key domain V base hw s Ic Adv e2J G
      ∧ ¬ ∀ T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
            (iBT V G) (iJT V G) blocks (Adv.run G), WideTrue U jcsEv (X G) T.wc) ≤
      (qa : ENNReal) * ((fjQ : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128
        + ((fjC : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128 := by
  intro A_xev r_xev X
  let C := forestJ1 (L := L) V.jointKey hLJ
  have hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q := fun _ => rfl
  have hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1 :=
    fun _ _ => ⟨rfl, rfl⟩
  have hC_start : C.start () = (some V.jointKey, ⟨startMsg (ascii jointOpening), hLJ⟩) := rfl
  exact hFirstJ_of_cover U (by omega) key domain V base hw s Ic Adv e2J jcsEv X
    (Ev_joint U hbij (by omega) (by omega) V.tags V.jointKey e2J V.nttLog C Adv PreOC)
    ((qa : ENNReal) * ((fjQ : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128 + ((fjC : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128)
    (fun G => jointFirstBad_sub_ev_joint U hU hbij hL384 key domain V base hw s Ic Adv PreOC hPre_match hPre_w2 e2J
      C hC_link () hLJ hC_start G)
    (le_trans
      (ev_joint_prob_le U hbij (by omega) (by omega) (by omega) V.tags V.jointKey e2J V.nttLog C hC hC_link
        Adv qa hAdv PreOC qPre hPre hPre_no_trace)
      (jointFirst_tight_le K hcardK qa qPre hqa hqPre))

end Inst

/-! ## 4. Non-vacuity and failure fixture -/

section NonVac

/-- The evaluated constant is strictly below `1`. -/
theorem fjC_lt_one : ((fjC : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128 < 1 := by
  rw [inv_two_pow_eq, Nat.cast_one, mul_one_div]
  exact (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num [fjC])

/-- The evaluated constant is strictly below the former cap `2^-95`. -/
theorem fjC_lt_cap : ((fjC : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128 < (2⁻¹ : ENNReal) ^ 95 := by
  rw [inv_two_pow_eq, inv_two_pow_eq, Nat.cast_one, mul_one_div]
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  rw [← ENNReal.mul_div_right_comm, ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_cast

/-- **Failure fixture**: counting the fold line at `2^19` units per query (half its true size) gives a constant below
`fjC`, so the evaluated count is load-bearing. -/
theorem fjC_fail : 680 * (2 ^ 19 + 3) + 1 < fjC := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := fjC = 713033721
  honestAccepts _ := ((fjC : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128 < 1
    ∧ ((fjC : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128 < (2⁻¹ : ENNReal) ^ 95
    ∧ 680 * (2 ^ 19 + 3) + 1 < fjC
    ∧ (0 : ENNReal) < prH LaterJointJ.fxJEvent ∧ prH LaterJointJ.fxJEvent < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fjC_eq, fjC_lt_one, fjC_lt_cap, fjC_fail, LaterJointJ.fxJEvent_pos, LaterJointJ.fxJEvent_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT
