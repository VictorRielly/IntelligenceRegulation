/-
Profile J v2 (D109), the reduction lane, item 5's unit lemmas: **the side terms `epsInS`, `epsOutS` and the prediction
term of ruling red-W (a) in units of `uJ = 2^-128`**, the form `FinalCSJ3.badSU_leS` / `SideFitS3` add.

* **`bndB_units`** (generic): a kind with `εmax ≤ 2^-j`, `B ≤ n·2^-j` (`k + j = 128`) and a chain of at most `2^21`
  items has `bndB K qa qR nX ≤ ((qa + nX)·2^k + n·2^k)·uJ + u126 (qa + qR) 2`, for `qa + qR + 1 ≤ 2^102`;
* **`epsOutS_units`**: OUT-C's (C) bound `≤ (qa·4,456,500 + 327,378,116)·uJ` (`opB` `PowForm 1 126`, `M` `PowForm 3 106`,
  `opA` `PowForm 1 110`; three extraction terms and six collision terms at `qa + qROS`): `SideFitS3`'s `εO`,
  `qa·(4,456,484 + 16)` and `12,845,060 + 56·4,456,452 + (qROS + 1)·48`;
* **`epsInS_units`**: IN-C's (C) bound `≤ (qa·4,456,508 + 12,845,060 + 2·4,456,452 + (qRIS + 1)·56)·uJ`: `SideFitS3`'s
  `εI`;
* **`predW_units`**: the prediction term `(qa + qp)·(2·qa)/2^256 ≤ qa·uJ` for `qa + qp ≤ 2^127` (one unit per query, the
  per-query part `52,347,024 → 52,347,025`).

No premise carries a conclusion (the kinds' forms and chain lengths are their definitions'; `hq` is the query-count
condition the bounds already carry). No constant moves.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `qa = 1`, `qp = 1` the prediction term is at most one unit and the
OUT-C unit total is positive; failure control: the prediction term's nat bound fails at `qa + qp = 2^128`, `qa = 1`
(`2^129 > 2^128`), so the query-count condition is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnOutBS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnInBS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpenCSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PredW
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.EpsUnS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (OutcV IncV StageSeg OutcPub OutcGeo outcAGroups outcHGroups outcLay)
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds2 (jsoKB2 jsoKA2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpXCSJ (RkPcsAtL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutF (JcsOpenOutOkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOS (jcsOpenEvOutG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnXS (XOpS xOpS_u126 xokS_AH xokS_M RhXOkS RhXMOkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (MaskOkL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnClOS (jsoDOS jso_DOS_valid jso_coverOS jso_clmOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnAlOS (jso_outc_opAS jso_outc_opHS jso_outc_MS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOXS (sOutRepTXS sOutRepTXS_bounded sOutRepTXS_trace bindXO_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOLg (logO_eqS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnInBS (rcPcsAtR_stage runAcc_aF_of)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS oPubS pAG pHG pOS pO_eqG h15S hOutS stagePub_outCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS hqS TrS W0S w0S_len w0S_sq w0S_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (sOutRepS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndOutS (qROS bndOutS hlS_const hqS_const)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS (atStmt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomK (bndB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS icsDS iRL_pos iRL_state iRL_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS decOutS_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj aProj_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (ApSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS rtSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace (jst_opsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar (jpS_hM jpS_hgeom sRS_hdecS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSdS (vd_clsHdr)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutBS (epsOutS KBO KMO KAO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnInBS (epsInS KBS KMS KAS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS (qRIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FoldGenJ (u126_units)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarTightJ (coll_le_u126_1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpenCSJ (ocs_pow_units)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomK (bndB)


/-! ## 1. A kind's bound in units -/

/-- **A kind's stage-prover bound in units.** -/
theorem bndB_units {L : ℕ} {β : Type} (Kd : FirstKind L β) (n k j qa qR nX : ℕ) (hkj : k + j = 128)
    (hq : qa + qR + 1 ≤ 2 ^ 102) (hℓ : Kd.ℓ ≤ 2 ^ 21) (hε : Kd.εmax ≤ (2⁻¹ : ℝ≥0∞) ^ j)
    (hB : Kd.B ≤ (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ j) :
    bndB Kd qa qR nX ≤ (((qa + nX) * 2 ^ k + n * 2 ^ k : ℕ) : ℝ≥0∞) * uJ + u126 (qa + qR) 2 := by
  unfold bndB
  have h22 : Kd.ℓ + 2 ≤ 2 ^ 22 := by
    have : (2 : ℕ) ^ 22 = 2 * 2 ^ 21 := by norm_num
    omega
  have h1 := coll_le_u126_1 (qa + qR) (qa + qR + Kd.ℓ + 1) hq (by omega)
  have h2 := coll_le_u126_1 (qa + qR) (qa + qR + Kd.ℓ + 1 + 1) hq (by omega)
  have hlin : ((qa + nX : ℕ) : ℝ≥0∞) * Kd.εmax + Kd.B
      ≤ (((qa + nX) * 2 ^ k + n * 2 ^ k : ℕ) : ℝ≥0∞) * uJ := by
    calc ((qa + nX : ℕ) : ℝ≥0∞) * Kd.εmax + Kd.B
        ≤ ((qa + nX : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ j + (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ j :=
          add_le_add (mul_le_mul' le_rfl hε) hB
      _ = (((qa + nX) * 2 ^ k + n * 2 ^ k : ℕ) : ℝ≥0∞) * uJ := by
          rw [ocs_pow_units k j hkj]
          push_cast
          ring
  calc _ ≤ (((qa + nX) * 2 ^ k + n * 2 ^ k : ℕ) : ℝ≥0∞) * uJ + u126 (qa + qR) 1 + u126 (qa + qR) 1 :=
        add_le_add (add_le_add hlin h1) h2
    _ = (((qa + nX) * 2 ^ k + n * 2 ^ k : ℕ) : ℝ≥0∞) * uJ + u126 (qa + qR) 2 := by rw [add_assoc, u126_add]

/-! ## 2. The prediction term in units -/

/-- **The prediction term of ruling red-W (a) is at most one unit per query.** -/
theorem predW_units (qa qp : ℕ) (h : qa + qp ≤ 2 ^ 127) :
    (((qa + qp) * (2 * qa) : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤ (qa : ℝ≥0∞) * uJ := by
  have hn : (qa + qp) * (2 * qa) ≤ qa * 2 ^ 128 := by
    have h2 : 2 * (qa + qp) ≤ 2 ^ 128 := by
      have := Nat.mul_le_mul_left 2 h
      rwa [← pow_succ'] at this
    calc (qa + qp) * (2 * qa) = qa * (2 * (qa + qp)) := by ring
      _ ≤ qa * 2 ^ 128 := Nat.mul_le_mul_left _ h2
  have he : ((qa * 2 ^ 128 : ℕ) : ℝ≥0∞) / 2 ^ 256 = (qa : ℝ≥0∞) * uJ := by
    unfold uJ
    rw [ENNReal.div_eq_inv_mul, ← ENNReal.inv_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ≥0∞) ^ 256 = 2 ^ 128 * 2 ^ 128 by rw [← pow_add], ENNReal.mul_inv (by simp) (by simp)]
    have h1 : ((2 : ℝ≥0∞) ^ 128)⁻¹ * 2 ^ 128 = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
    calc ((2 : ℝ≥0∞) ^ 128)⁻¹ * ((2 : ℝ≥0∞) ^ 128)⁻¹ * ((qa : ℝ≥0∞) * 2 ^ 128)
        = (qa : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ * (((2 : ℝ≥0∞) ^ 128)⁻¹ * 2 ^ 128) := by ring
      _ = (qa : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by rw [h1, mul_one]
  rw [← he]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hn) _

/-! ## 3. OUT-C's and IN-C's (C) bounds in units -/

section Out

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **OUT-C's (C) bound in units**: `(qa·4,456,500 + 327,378,116)·uJ` (`SideFitS3`'s `εO`). -/
theorem epsOutS_units (hL64 : Lq < 2 ^ 64) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hK : Fintype.card K = gP ^ 2) (sJ0 : ClsStmt Hdr) (hv : (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg)).Valid)
    (qa : ℕ) (hq : qa + qROS + 1 ≤ 2 ^ 102) :
    epsOutS Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv qa ≤ ((qa * 4456500 + 327378116 : ℕ) : ℝ≥0∞) * uJ := by
  have kB := bndB_units (KBO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).toFirstKind 1 2 126 qa qROS 56 rfl hq le_rfl
    le_rfl le_rfl
  have kM := bndB_units (KMO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).toFirstKind 3 22 106 qa qROS 56 rfl hq le_rfl
    le_rfl le_rfl
  have kA := bndB_units (KAO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).toFirstKind 1 18 110 qa qROS 56 rfl hq le_rfl
    le_rfl le_rfl
  unfold epsOutS
  refine le_trans (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (add_le_add kB (add_le_add kM kA)))))
    (le_of_eq ?_)
  simp only [u126_units, qROS]
  push_cast
  ring

end Out

section In

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **IN-C's (C) bound in units**: `(qa·4,456,508 + 12,845,060 + 2·4,456,452 + (qRIS + 1)·56)·uJ` (`SideFitS3`'s
`εI`). -/
theorem epsInS_units (hL64 : Lq < 2 ^ 64) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hK : Fintype.card K = gP ^ 2) (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (sJ0 : ClsStmt Hdr) (qa : ℕ)
    (hq : qa + qRIS cfg + 1 ≤ 2 ^ 102) :
    epsInS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 qa
      ≤ ((qa * 4456508 + (12845060 + 2 * 4456452 + (qRIS cfg + 1) * 56) : ℕ) : ℝ≥0∞) * uJ := by
  have kB := bndB_units (KBS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).toFirstKind 1 2 126 qa (qRIS cfg) 2 rfl hq
    le_rfl le_rfl le_rfl
  have kM := bndB_units (KMS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).toFirstKind 3 22 106 qa (qRIS cfg) 2 rfl hq
    le_rfl le_rfl le_rfl
  have kA := bndB_units (KAS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).toFirstKind 1 18 110 qa (qRIS cfg) 2 rfl hq
    le_rfl le_rfl le_rfl
  unfold epsInS
  refine le_trans (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
    (add_le_add kB (add_le_add kM kA)))))) (le_of_eq ?_)
  simp only [u126_units]
  push_cast
  ring

end In

/-! ## Non-vacuity -/

section NonVac

/-- Premises (failure control): the prediction term's nat bound fails at `qa = 1`, `qa + qp = 2^128`. Honest: at
`qa = qp = 1` the prediction term is at most one unit. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ ((2 ^ 128) * (2 * 1) ≤ 1 * 2 ^ 128)
  honestAccepts _ := (((1 + 1) * (2 * 1) : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤ ((1 : ℕ) : ℝ≥0∞) * uJ

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), show ¬ ((2 : ℕ) ^ 128 * (2 * 1) ≤ 1 * 2 ^ 128) by norm_num, predW_units 1 1 (by norm_num)⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.EpsUnS
