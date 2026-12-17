/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers): **`hcOutSd` AT S, AT THE EXTENDED RUN PROVER `ApSE`, WITH
EVERY WINDOW INPUT DISCHARGED** (`SWOutSE.hcOutSd_SE` instantiated at S's window system).

* **`hcOutSd_SW`**: `hcOutSd_SE` at S's forest (`KsT cfg.key kO`, `stT`), offsets `offS kO cIn gO`, run rule
  `WfS cIn gO kr m2 wB lat`, OUT-C's decoder `decOutS`, the bundle family `wdJT gS gB` whose `.outSd` component is
  `WinSOutE.wOutSdSE`, the guarded reader `SWFitO.opsGS` (`f := id`) and the window constants `hdrO = hlS cfg sJ0 + 2`,
  `sI = hdrO + 8`, `sB = hlS cfg sJ0`, `sH = hlS cfg sJ0 + 10 - 6890`, `sL = hdrO + 1`,
  `N = hlS cfg sJ0 + |OUT-C's part|`. Discharged: `hdecO` (`SWDecO.hdecO_S`), `hwd` (`WinSOutE.isOutSd_SE`), `hws`,
  `hwk` (`WinStJ.stDef_ws` / `stDef_wk`), `hopsO` (`SWFitO.hopsO_GS`), `hfit`, `hnr`, `hN` (`SWFitO.hfit_GS`,
  `hnr_GS`, `hN_GS`), `hsH` (`PfVS.hlS_eq`: `hlS = 40,990`).

Remaining premises, all public and satisfiable: `Lq < 2^64`, `64 ≤ Lq`, the run key `cfg.key ≠ some kO`, `hPv`, the
default source lengths `hd0` (`SBHs2.d0F`), `cIn = (jIncPart (pDS cfg)).sq`, `(jIncPart (pOS cfg)).sq ≤ gO`,
`cIn + 28366 + gO < 2^64`, the read-back prefix `6 < n0 ≤ hdrO + 8`, the run rule's positivity / 64-bit bounds, and
`hgS` (the bundle's choice of its `.outSd` component). None carries a conclusion; no probability bound; the constant
does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S's counts (`hlS = 40,990`) the window constants meet every window
bound of `hcOutSd_SE` (`sB ≤ sI ≤ hdrO + 9`, `sL ≤ hdrO + 9`, `sH + 6890 = hlS + (sI - sB)`); failure control: the start
`hdrO + 9` does not precede the first define window.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSOutE
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWFitO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWDecO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PfVS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutW

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekeyShaped)
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF forestOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStS
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStL
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc (scEps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBRun
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (bR_start)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOpen (CbOutX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd heads_lp_pfx)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open scoped ENNReal
open Classical in
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBRun
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (bR_start)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOut
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh jBlockTowerG)
open private runF_nil_runLog w1_le64 proverLog_bind_ret_eq everSt_from_aux out_w1_to_wRunJ out_ok_head_len from ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBOut
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace (MaskOps JTraceG jBlkOpsG preOpsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutC
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutF
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutRd (HOvO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutCv (stOutSDCoverT)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOutS (out_head_len_s)

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (IsStSDWin EvStLkJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (wRunJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW cbW_runLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (cxS sshΦICG stgFstICG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam (jcsi_ΛIG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWStg (CbInXG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWEp (epUxVS endpointClaimS endpointClaimS_spec endpointClaimS_loc
  hXIS_at_pre0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLog (closeIn_win zeroIn_win tokA_win)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkSU (ZeroInJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (CloseInJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS jRtIVL pubAt_inputS decOS iRL_decodeIn iRL_pos)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA tokA ZA ClA InSatA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ (fit64S fitRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (XfS tgS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (xJB PreOCS hX_XfS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (pre0T)
open ZK60.Exec.StageV (StageSeg)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (RtSS ApSS xJSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS oPubS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOutS (cbOutLk_coverS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (EvStLkJ)

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutFF
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutXSF (CbOutXF cbOutXF_nil cbOutSd_coverSF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutRd (HOvO preOpsG_bindPre)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSat (OutSatVS not_outSatVS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutLS (lkOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWNumO
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (jcXW_congr runAcc_aF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar (jpS_hM jpS_hgeom sRS_hdecS sRS_hfitB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBBr (firstS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStg (cbX_ret)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (OutSatA)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (laterChainR)
open ZK60.J.Blk (jCfgV2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace (JTraceG preOpsG)

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSdS (TrOS XoutSdF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdStgJ (wOutSD wOutSD_is wOutLk wOutLk_is isOutSDWin_wdOf isOutLkWin_wdOf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (gJ wdJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT stT KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsOutRel)

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSOk (wOutSdS_ok)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSOut (wOutSdS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSIn (wInSdS wInSdS_ok)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRbrB (ssh_outc_rbrG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRbrI (ssh_inc_rbrCG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWNum (P0S hlt_S hlw8_S stgSame_bp)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWNumO (P0OS hP_O hlt_O)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (epSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcso_ioDeg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InC (jcsi_ioDeg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (stT_inj stT_hst)

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStJ (stDef_ws stDef_wk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (offS_key twS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ApSE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSE (lkOutSE XoutSdFE hcOutSd_SE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSOutE (wOutSdSE isOutSd_SE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWFitO (opsGS hopsO_GS hfit_GS hnr_GS hN_GS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDecO (hdecO_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (pOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PfVS (hlS_eq)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (kO : Dig) (cIn gO kr m2 wB : ℕ) (lat : List ℕ) (hW : ∀ k, 0 < WfS cIn gO kr m2 wB lat k)
  (hW64 : ∀ k, WfS cIn gO kr m2 wB lat k ≤ 2 ^ 64)
variable (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ)
  (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
    OC (QB Lq) Dig (Tr × List ZK60.B6b.TowerExec.SiteJ × ZK60.B6b.TowerExec.LaterP))
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

include hhf hU in
/-- **`hcOutSd` AT S, AT `ApSE`, EVERY WINDOW INPUT DISCHARGED** (S's window system, the guarded reader `opsGS`). -/
theorem hcOutSd_SW (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (hkey : cfg.key ≠ some kO)
    (hPv : cfg.P₀.statement.out.Valid) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (hcIn : cIn = (jIncPart (pDS cfg)).sq) (hgO : (jIncPart (pOS cfg)).sq ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (n0 rH S e emax : ℕ) (h6 : 6 < n0) (hn0 : n0 ≤ hlS cfg sJ0 + 2 + 8)
    (gS : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (gB : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (hgS : gS .outSd = wOutSdSE Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 (Or.inl rfl) U hbij sJ0
      (decOutS Lq cfg) d0 o0 nE s0 A id
      (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
        (hlS cfg sJ0 + (jIncPart (pOS cfg)).len))
      n0 rH S (hlS cfg sJ0 + 2) (hlS cfg sJ0 + 10 - 6890) (hlS cfg sJ0 + 2 + 8)
      (hlS cfg sJ0 + (jIncPart (pOS cfg)).len) emax)
    (chs : OutS → List (JRootT × List (ItF (fun _ => false) (KsT cfg.key kO) Lq))) :
    ∀ G : QB Lq → Dig,
      RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G →
      CensusOK (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) U jcsEv
        (XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A) G →
      ¬ OutSatVS Lq R (Exec.Block.Join.W16.piB K) s0 A (XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A) G →
      ¬ lkOutSE Lq hL20 R cfg hs hL U sJ0 (decOutS Lq cfg) d0 o0 nE s0 A (hlS cfg sJ0 + 2) e (hlS cfg sJ0 + 2 + 1) id
        (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
          (hlS cfg sJ0 + (jIncPart (pOS cfg)).len)) G →
      evWin (forestJ (fun _ => false) (KsT cfg.key kO) Lq (stT cfg.key cfg.domain hL kO h64)
          (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs))
          (stepsF (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (wRunJ cIn (List.replicate gO 1 ++ twS kr m2 wB lat))
            hW hW64)
          (wdJT gS gB) (ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A) chs (.inl .outSd) G
        ∨ XoutSdFE Lq hL20 R cfg hhf hs hL U sJ0 (decOutS Lq cfg) d0 o0 nE s0 A n0 rH S (hlS cfg sJ0 + 2) id
          (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
            (hlS cfg sJ0 + (jIncPart (pOS cfg)).len)) G := by
  have hl := hlS_eq cfg sJ0
  exact hcOutSd_SE (Wd := wdJT gS gB) Lq hL20 R cfg hhf hs hL hL64 U hbij hU sJ0 (decOutS Lq cfg) d0 o0 nE kc s0 A hPv
    (hdecO_S Lq hL20 cfg) n0 rH S e h6 (KsT cfg.key kO) (stT cfg.key cfg.domain hL kO h64)
    (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs) (Or.inl rfl)
    (offS kO cIn gO) (offS_key (kO := kO) (cIn := cIn) (gO := gO) cfg.key hkey) cIn gO (twS kr m2 wB lat) hW hW64
    h64c (hlS cfg sJ0 + 2) (hlS cfg sJ0 + 10 - 6890) (hlS cfg sJ0 + 2 + 8) (hlS cfg sJ0) (hlS cfg sJ0 + 2 + 1)
    (hlS cfg sJ0 + (jIncPart (pOS cfg)).len) emax (by omega) (by omega) (by omega) hn0
    (stDef_ws _ 2 _ _ _ _ _ (by omega)) (stDef_wk _ 2 _ _ (by omega)) id
    (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
      (hlS cfg sJ0 + (jIncPart (pOS cfg)).len)) (Sum.inl JStW4.outSd)
    (isOutSd_SE Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 (Or.inl rfl) U hbij sJ0 (decOutS Lq cfg) d0 o0 nE
      s0 A id _ h64 n0 rH S (hlS cfg sJ0 + 2) (hlS cfg sJ0 + 10 - 6890) (hlS cfg sJ0 + 2 + 8)
      (hlS cfg sJ0 + (jIncPart (pOS cfg)).len) emax gS gB hgS)
    chs
    (fun G T => hopsO_GS Lq hL20 R cfg hhf (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64
      (Or.inl rfl) sJ0 d0 o0 s0 A nE hd0 (offS_key (kO := kO) (cIn := cIn) (gO := gO) cfg.key hkey)
      (hlS cfg sJ0 + 2) (hlS cfg sJ0) (hlS cfg sJ0 + 10 - 6890) (hlS cfg sJ0 + 2 + 8) hcIn hgO h64c rfl rfl
      (by omega) (hlS cfg sJ0 + (jIncPart (pOS cfg)).len) le_rfl G T)
    (fun G => hfit_GS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl) _ _)
    (fun G => hnr_GS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl) _ _)
    (fun G => hN_GS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl) _ _)

end AtS

/-! ## Non-vacuity -/

/-- Premises: at S's header count `hlS = 40,990` the window constants `hdrO = 40,992`, `sI = 41,000`, `sB = 40,990`,
`sH = 34,110`, `sL = 40,993` meet `hcOutSd_SE`'s bounds. Failure control: the start `hdrO + 9` does not precede the
first define window. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises hl := hl + 2 + 8 ≤ hl + 2 + (7 + 2) ∧ hl + 2 + 1 ≤ hl + 2 + (7 + 2) ∧ hl ≤ hl + 2 + 8
    ∧ hl + 10 - 6890 + 6890 = hl + (hl + 2 + 8 - hl)
  honestAccepts hl := ¬ (hl + 2 + 9 < hl + 2 + (7 + 2))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(40990 : ℕ), by dsimp only [nonVacuitySpec]; omega, by dsimp only [nonVacuitySpec]; omega⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutW
