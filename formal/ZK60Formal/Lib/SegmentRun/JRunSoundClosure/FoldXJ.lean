/-
Profile J (`w16b6j-dev-v1`): **the extraction term folds into D105's margin**.

* `εA_fold`: if `εX q ≤ q·xQ·u + xC·u` (`u = 2^-128`) for every `q < 2^100`, with `totQ + 4 + xQ ≤ 2^28` and
  `totC + xC ≤ 2^33`, then `AdaptDeployedJ.εA εC εX q ≤ q·2^-100 + 2^-95` for EVERY `q` (census at its evaluated
  parts, `hC`). The margins at J: `xQ ≤ 2^28 - 43425172 = 225010284` units per query (`2^-102.63` used of `2^-100`)
  and `xC ≤ 2^33 - 7028472298 = 1561462294` units (`2^-95.289` used of `2^-95`).
* `sqDig_le_units`: a collision term `k·q²/|Dig|` is at most `q·k·u` for `q < 2^100`, so it costs `k` of the
  per-query units and none of the constant. `fx_fold_coll`: a collision-type `εX` (`k·q²/|Dig|`, `k ≤ 225010284`)
  meets `εA_fold`'s hypotheses.
* **`jDeployed_knowledgeSound_AR_d105`**: `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocol …)` at EXACTLY
  `q·2^-100 + 2^-95`, from `AdaptDataJR`'s per-prover data and the extraction term in that form.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the hypotheses hold at a positive collision weight (`k = 1`) and the
final bound at `q = 2^70` is below `1`; failure fixture: a per-query weight of `2^28` breaks `hxQ`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AdaptDataJR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.QUnitsJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FoldXJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End (jcX4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.End4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4NH (jcBlkJH jcQbJH jcBlkJH_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstH (jcInst_blkRepH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_canon_in)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcsRepO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenBndIn JcsOpenBndOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InstJ (jcsViJ jcsVoJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJ (jcsEpsInJ jcsEpsOutJ jrun_knowledge_stagesJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI (jsoEpsIn jsoEpsIn_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndIH (jso_bndIH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.CanX (jso_canonX_in)
open ZK60.Lib.SegmentRun.JHonest.OutWire (decodeJointOutBytes jOutStageGeom)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role JointGeo)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndO (jso_bndO jsoEpsOut jsoEpsOut_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfO (JsoPcsA JsoPcsH jsoPO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.SqO (jso_preSq26)
open ZK60.Lib.SegmentRun.JHonest.OutWire (decodeJointOutBytes_some)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJO (jcsPJ jcsGsJ jcsIcJ jrun_knowledge_stagesJO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcspo_canon_out jcspo_dec_shape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InstJ (jcsj_outGeom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBrM4H (jcInst_blkCountH jcInst_hfitBH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo (jcInst_hPm jcCnt_sums w16shield_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrRep (jcInst_blkSq)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ (aE aR aB aI aBT aJT aSegs aAcc aRunAcc_of_acc jrun_rel_genL
  hacc5_gen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (runQ runC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (XpOf hpos_of_posN)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin_hEv)
open ZK60.B6b ZK60.B6b.TowerExec
open Code (MinDist MCA CAOn)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (verifyReceiptH entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At jb4Base JcCsIO4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (bVJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (vOCJsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB budB εJ budN sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ cW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB sumSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT eSupJ hBL_pfx hBRL_J_CT ctInW_wdCT_disj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (JcBrH jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf HdShape)
open ZK60.Lib.SegmentRun.JTowerSound.RunFSLog (WinsL vTotFL ctInW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (runF forestOC_bounded)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ guessJ_prob_le)
open ZK60.Lib.SegmentRun.JTower (JFirst idxCnt)
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW (LaterFactsE)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J hqBJ
  W2GoodJ hLaterJ_inst)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol (xLat xLatU xPair0)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ (ljEncB)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (hFirstJ_inst noCollB traceBindAbs traceFirstFromSq
  forestJ1 jointSrcV jointSrcFlat)
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRunJ (vA vAs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRunJR (jrun_closed_q100_AR)
open ZK60.Lib.SegmentRun.JTowerSound.CtInWR (ctInWR)
open ZK60.D76 ZK60.HonestShield ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig jDeployedShieldProtocol)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstR (prH_orR_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (runQ runC capLJ bLJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ (aE aR aB aI aBT aJT aSegs aAcc)
open ZK60.Lib.SegmentRun.JPrivacy.JExtractX (JRelX JRunSoundX jDeployed_knowledgeSound_of_runSoundX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (stmtFrames aProj eAt aProj_run aAcc_of_verify εA εA_le
  prH_le_oneA)


open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (totQ totC totQ_eq totC_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (u28 u33)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QUnitsJ (εJTq totJTq_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDataJR (JAdaptDeployedDataR jDeployed_runSoundX_AR)

/-! ## 1. The fold -/

/-- **THE FOLD**: an extraction term within the D105 margin keeps the total at `q·2^-100 + 2^-95`. -/
theorem εA_fold (εC εX : ℕ → ℝ≥0∞)
    (hC : ∀ q, εC q ≤ ((q : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
      + ((q : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (q : ℝ≥0∞) * uJ))
    (xQ xC : ℕ) (hX : ∀ q, q < 2 ^ 100 → εX q ≤ (q : ℝ≥0∞) * (xQ : ℝ≥0∞) * uJ + (xC : ℝ≥0∞) * uJ)
    (hxQ : totQ + 4 + xQ ≤ 2 ^ 28) (hxC : totC + xC ≤ 2 ^ 33) (q : ℕ) :
    εA εC εX q ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  by_cases hq : q < 2 ^ 100
  · rw [εA, if_pos hq]
    have hrun : (q : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runC : ℕ) : ℝ≥0∞) * uJ + ((3 * q : ℕ) : ℝ≥0∞) * uJ
        + εC q ≤ εJTq q := by
      calc (q : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runC : ℕ) : ℝ≥0∞) * uJ + ((3 * q : ℕ) : ℝ≥0∞) * uJ + εC q
          ≤ ((q : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runC : ℕ) : ℝ≥0∞) * uJ + ((3 * q : ℕ) : ℝ≥0∞) * uJ)
            + (((q : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
              + ((q : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (q : ℝ≥0∞) * uJ + 0)) := by
            rw [add_zero]
            exact add_le_add le_rfl (hC q)
        _ ≤ εJTq q + 0 := totJTq_le q q le_rfl 0
        _ = εJTq q := add_zero _
    refine (add_le_add hrun (hX q hq)).trans ?_
    unfold εJTq
    rw [← u28, ← u33]
    have hsum : (q : ℝ≥0∞) * ((totQ + 4 : ℕ) : ℝ≥0∞) * uJ + ((totC : ℕ) : ℝ≥0∞) * uJ
        + ((q : ℝ≥0∞) * (xQ : ℝ≥0∞) * uJ + (xC : ℝ≥0∞) * uJ)
        = (q : ℝ≥0∞) * (((totQ + 4 + xQ : ℕ) : ℝ≥0∞) * uJ) + ((totC + xC : ℕ) : ℝ≥0∞) * uJ := by
      push_cast
      ring
    rw [hsum]
    exact add_le_add (mul_le_mul_right (mul_le_mul_left (Nat.cast_le.mpr hxQ) _) _)
      (mul_le_mul_left (Nat.cast_le.mpr hxC) _)
  · rw [εA, if_neg hq]
    have hq' : 2 ^ 100 ≤ q := Nat.le_of_not_lt hq
    have h1 : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 := by
      calc (1 : ℝ≥0∞) = ((2 ^ 100 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
              one_pow]
        _ ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 := mul_le_mul_left (Nat.cast_le.mpr hq') _
    exact h1.trans le_self_add

/-- **A collision term in units**: `k·q²/|Dig| ≤ q·k·2^-128` for `q < 2^100`. -/
theorem sqDig_le_units (k q : ℕ) (hq : q < 2 ^ 100) :
    ((k * q * q : ℕ) : ℝ≥0∞) / (Fintype.card Dig : ℝ≥0∞) ≤ (q : ℝ≥0∞) * (k : ℝ≥0∞) * uJ := by
  have hle : k * q * q ≤ (q * k) * 2 ^ 128 := by
    calc k * q * q = (q * k) * q := by ring
      _ ≤ (q * k) * 2 ^ 128 := Nat.mul_le_mul_left _ (hq.le.trans (by norm_num))
  refine (QRangeJ.digDiv_le_units hle).trans_eq ?_
  push_cast
  ring

/-- **A collision-type extraction term meets the fold's hypotheses** (`xQ = k`, `xC = 0`) for `k ≤ 225010284`. -/
theorem fx_fold_coll (k : ℕ) (hk : k ≤ 225010284) :
    (∀ q, q < 2 ^ 100 → ((k * q * q : ℕ) : ℝ≥0∞) / (Fintype.card Dig : ℝ≥0∞)
        ≤ (q : ℝ≥0∞) * (k : ℝ≥0∞) * uJ + ((0 : ℕ) : ℝ≥0∞) * uJ)
      ∧ totQ + 4 + k ≤ 2 ^ 28 ∧ totC + 0 ≤ 2 ^ 33 := by
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · rw [Nat.cast_zero, zero_mul, add_zero]
    exact sqDig_le_units k q hq
  · rw [totQ_eq]; omega
  · rw [totC_eq]; norm_num

/-! ## 2. The deployed theorem at exactly D105's error -/

section DeployedD105

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

open Classical in
/-- **DEPLOYED J KNOWLEDGE SOUNDNESS AT AN ADAPTIVELY CHOSEN STATEMENT, AT EXACTLY D105'S ERROR**
`q·2^-100 + 2^-95`: `AdaptDataJR.jDeployed_runSoundX_AR` and `εA_fold`. -/
theorem jDeployed_knowledgeSound_AR_d105
    (E : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (s0 : ClsStmt Hdr) (εC εX : ℕ → ℝ≥0∞)
    (hC : ∀ q, εC q ≤ ((q : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
      + ((q : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (q : ℝ≥0∞) * uJ))
    (xQ xC : ℕ) (hX : ∀ q, q < 2 ^ 100 → εX q ≤ (q : ℝ≥0∞) * (xQ : ℝ≥0∞) * uJ + (xC : ℝ≥0∞) * uJ)
    (hxQ : totQ + 4 + xQ ≤ 2 ^ 28) (hxC : totC + xC ≤ 2 ^ 33)
    (hData : ∀ q (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)), A.Bounded q → q < 2 ^ 100 →
      JAdaptDeployedDataR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 A q (εC q) (εX q)) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (fun q => (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95) :=
  jDeployed_knowledgeSound_of_runSoundX Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel _
    (fun q A hA => (jDeployed_runSoundX_AR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB E Jrel s0 εC εX
      hData q A hA).trans (εA_fold εC εX hC xQ xC hX hxQ hxC q))

end DeployedD105

/-! ## Non-vacuity -/

/-- The fold's hypotheses hold at a positive collision weight (`k = 1`, the extraction event has positive weight),
the final bound at `q = 2^70` is below `1`, and a per-query weight of `2^28` breaks `hxQ` (failure fixture). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ (totQ + 4 + 2 ^ 28 ≤ 2 ^ 28)
  honestAccepts _ := (totQ + 4 + 1 ≤ 2 ^ 28 ∧ totC + 0 ≤ 2 ^ 33)
    ∧ ((QRangeJ.fxQa : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), ?_, ⟨(fx_fold_coll 1 (by norm_num)).2, QRangeJ.fx_bound_lt_one⟩⟩
  show ¬ (totQ + 4 + 2 ^ 28 ≤ 2 ^ 28)
  rw [totQ_eq]
  norm_num

end ZK60.Lib.SegmentRun.JRunSoundClosure.FoldXJ
