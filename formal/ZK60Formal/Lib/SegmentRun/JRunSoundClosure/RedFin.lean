/-
Profile J v2 (D109), the reduction lane's punch-list items in the final dry run (the coordinator's template:
`SWRepS.dry4_badSUV`): **`kc := kcS`**, **`ff`**, and **O's `hU bV hv nV hnV hA hV`**, with `hs`, `hL` read off the
public run-domain pin `hdom`.

* `hVS`: `bVE2S + Σ_w (NRS + 1) + 1 ≤ 2^63` (`213` windows, `CBBind.jwin5_card`);
* **`dry5_badSUV`**: `dry4_badSUV` at `hs := hs_of_domS hdom`, `hL := hL_of_domS hdom hL20`,
  `kc := KcS.kcS Lq cfg (XsS Lq cfg) (RpS Lq hL20 cfg) (BpS Lq cfg)` (the continuation NoTraceC at S is proved for,
  `RedDcI.noTraceC_S`), `ff := FarDepSJ.farFactsS_pin … hdom hp (HcanS.hcanS Lq cfg)`, and
  `O := RedOq.J7OthQ.toP O hU bVE2S hvS (aProj_bounded s0 hA0) hVS` (`hvS` from `RDLn.vOCSE2S_bounded` at OUT-C's
  decoder bound `DecOutS.decOutS_bounded`). A definition whose type is the theorem; its binder list is the punch list,
  `hdom` first, `ff` gone, `O` a `J7OthQ`.

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the window count `213` gives `hVS`; failure control: at `2^63` windows
of `NRS + 1` items the budget fails.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRepS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedOq
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedDcI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HcanS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.DecOutS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedFin

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Exec.StageV (StageSeg IncV)
open ZK60.B6b.TowerExec (BlockSrc Role Shp)
open ZK60.Lib.SegmentRun.JHonest
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS JHdrPinS hhf_of_pinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA InSatA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2 (ApSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsI (opsIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd (gOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS tlWS twS offS_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (pOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnI (XinSdG lkInG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnO (lkOutG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnW (XoutSdFVG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWFitO (opsGS)
open ZK60.J (blocks)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5 JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWXw (XwS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SideFitS3 (sQ3 sF3)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdS (xFS xLS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS MS NOS h64cS hLwS hSide_SE2B)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVl (VB rWB r3fB rBfB rMfB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatPin (GfS hLaS hLhS absOfS AfS rAS rHS VfS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSGnI (wInSdG wInLkG isInSd_G isInLk_G hcInLk_G)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSGnO (wOutSdG wOutLkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnE (hAl_SE2 hAr_SE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg FarFactsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj aProj_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (XfS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (PreOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSat (OutSatVS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BundleSG (J7DataTQS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDryO (J7OthS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcPbJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTTS (jcIxJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4Base)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSUX (extSU)
open ZK60.Lib.SegmentRun.JPrivacy.JExtractX (JRelX)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V (jDeployedShieldProtocolSUV)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (totQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (totCB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunG (εCenJ)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (evWin_bndW)

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry (XwFin hkeyF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDryW (J7OthW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWVdE (J7WinSE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWVdF (vdFin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWCenZ (cenSU_leZ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (fHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (xJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ (fit64S fitRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (tgS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (XE4Sk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoE (hcIO_SE2F)
open ZK60.Exec.Block (Cuts3 RootsO)

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOthP (J7OthP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry3 (hW_S dry3_badSUV)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (hRSE2 hTSE2 hrep_SE2 hlr_SE2 hpfx_SE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (towerDom anchorDom planDom towerDom_len anchorDom_len planDom_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (chsW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ropsS vOCSE)

/-! ## 1. O's budget -/

/-- **O's `hV` at S**: the final pass's bound and the listing's items, `213` windows of at most `NRS` items each. -/
theorem hVS : RDLn.bVE2S + ∑ _w : CBBind.JWin5, (RDLn.NRS + 1) + 1 ≤ 2 ^ 63 := by
  rw [Finset.sum_const, Finset.card_univ, CBBind.jwin5_card, smul_eq_mul, RDLn.bVE2S_eq, RDLn.NRS_eq]
  norm_num

/-! ## 2. The dry run with the reduction lane's items -/

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr)
  (A : AdvS Hdr Lq) (nI : ℕ)
variable (hR : ShieldU1Run R) {krD : ℕ} {μ ιD : Type} [Fintype μ] [DecidableEq μ] [Fintype ιD]
  (RD : JcRD Lq krD μ ιD) (RmB : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)
  (qa : ℕ)

include hp hU hbij hK hL64 in
/-- **THE DRY RUN WITH THE REDUCTION LANE'S ITEMS AT S**: `SWRepS.dry4_badSUV` with `hs`, `hL` from the domain pin,
`kc := kcS …`, `ff` discharged, and O's seven reduction fields supplied (`RedOq.J7OthQ.toP`). A definition whose
type is the theorem; its binder list is the punch list. -/
noncomputable def dry5_badSUV :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB h1 hqa (hA0 : A.Bounded qa) hd0 hPV hVV hEF hPv hnI gS gB hgI hgL hgO hgK O hcR hcT hcA hcP hS hSi hB
    hBi hBT hposN =>
  SWRepS.dry4_badSUV Lq hL20 R cfg hp (FarDepSJ.hs_of_domS hdom) (FarDepSJ.hL_of_domS hdom hL20) hL64 h64 U hU hbij
    hK sJ0 d0 o0 s0 A nI
    (KcS.kcS Lq cfg (XsS.XsS Lq cfg) (KcS.RpS Lq hL20 cfg) (KcS.BpS Lq cfg)) hR RD RmB msX hL2 e2 qa
    hWeights hIn hOut dBase rJ tJ rB tB h1 hdom
    (FarDepSJ.farFactsS_pin Lq hL20 hL64 R cfg hdom hp (HcanS.hcanS Lq cfg)) hqa hA0 hd0 hPV hVV hEF hPv hnI gS gB
    hgI hgL hgO hgK
    (RedOq.J7OthQ.toP O hU RDLn.bVE2S
      (fun b => RDLn.vOCSE2S_bounded Lq cfg sJ0 (DecOutS.decOutS Lq cfg) d0 o0 cfg.P₀.blockKey ForestJT.towerDom
        ForestJT.anchorDom ForestJT.planDom (fun b' r x y => DecOutS.decOutS_bounded Lq cfg b' r x y) b)
      (AdaptDeployedJ.aProj_bounded s0 hA0) hVS)
    hcR hcT hcA hcP hS hSi hB hBi hBT hposN

end Final

/-! ## Non-vacuity -/

/-- Premise: a window count `n`; honest: `bVE2S + n·(NRS + 1) + 1 ≤ 2^63` at `n = 213`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 213
  honestAccepts n := RDLn.bVE2S + n * (RDLn.NRS + 1) + 1 ≤ 2 ^ 63

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(213 : ℕ), (rfl : (213 : ℕ) = 213), show RDLn.bVE2S + 213 * (RDLn.NRS + 1) + 1 ≤ 2 ^ 63 by
    rw [RDLn.bVE2S_eq, RDLn.NRS_eq]; norm_num⟩

theorem nonVacuity_fail : ¬ RDLn.bVE2S + 2 ^ 63 * (RDLn.NRS + 1) + 1 ≤ 2 ^ 63 := by
  rw [RDLn.bVE2S_eq, RDLn.NRS_eq]; norm_num

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedFin
