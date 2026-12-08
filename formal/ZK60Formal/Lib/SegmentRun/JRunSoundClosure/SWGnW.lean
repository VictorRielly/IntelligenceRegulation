/-
Profile J v2 (D109), the S bundle's OUT-C cover with every window input discharged, the bundle's OUT-C side event and
its bound, AT A GENERIC WINDOW PROVER (the coordinator's ruling on J7-rep1: restate the `SWPassE.ApSE` pieces once at a
window prover `Ap`, instantiate at `ApSE` and at `OpnOutE2.ApSE2`): `SWOutW` and `SWBndO` at `Ap`.

The prover facts (each met at both final provers, `SWGnE`):
* `hAl`: `Ap`'s log is `ApSS`'s followed by something; `hAk`: the same with the tail off the stage tag's leaf and node
  keys (`OkOApp.KeyOff`; `OpnOutW.hlogE_SE`, `OpnOutE2.hlogE_SE2`);
* `hAr`: `Ap`'s output is `ApSE`'s, so the guarded reader's `hopsO` transfers (`SWGnI.bindRet_run_of`).

* **`hcOutSd_SWG`**: `SWOutW.hcOutSd_SW` at `Ap` (window `WinSGnO.wOutSdG`, `hwd` by `WinSGnO.isOutSd_G`, `hopsO` by
  `SWFitO.hopsO_GS` through `hAr`, `hfit` / `hnr` / `hN` by `SWFitO`'s every-output facts);
* **`XoutSdFVG`**: THE BUNDLE'S `Xw (.inl .outSd)` at `Ap` (`SWGnO.XoutSdFG` at `rH = 38`, `S = 8`,
  `hdrO = hlS cfg sJ0 + 2`, `f := id`, the guarded reader `SWFitO.opsGS`, verdict at most `1`);
* **`xoutSdFVG_bound`**: `Pr[XoutSdFVG] ≤ OpnOutBS.epsOutS … qa` via `OpnOutW.jcsOpenBndOutW` at `Ap.bind (ret ∘ id)`
  (constant unchanged);
* **`hcOutSd_SVG`**: the cover with `XoutSdFVG`.

Remaining premises: those of `SWOutW.hcOutSd_SW` / `SWBndO.xoutSdFV_bound` / `SWBndO.hcOutSd_SV` (public), plus the
prover facts. None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): verdicts `0` and `1` meet the verdict guard; failure control: `2` does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWBndO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWGnO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSGnO
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnW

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnO (lkOutG XoutSdFG hcOutSd_G)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnI (bindRet_run_of)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSOutE (wOutSdSE isOutSd_SE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSGnO (wOutSdG isOutSd_G)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWFitO (opsGS hopsO_GS hfit_GS hnr_GS hN_GS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDecO (hdecO_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (pOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PfVS (hlS_eq)

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (offS_key twS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ApSE ropsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSE (lkOutSE XoutSdFE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSOutE (wOutSdSE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWFitO (opsGS opsGd_of fitO_trace run_bind_id hopsO_GS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (stT_inj stT_hst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTruO (xoutSdF_mem)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (pOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PfVS (hlS_eq hvOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutW (JOvW jcsOpenBndOutW hlogE_SE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutBS (epsOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndOutS (qROS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOS (cbOutF_open_boundP)

open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OkOApp (KeyOff)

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
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (Ap : OC (QB Lq) Dig OutS)

include hhf hU in
/-- **`hcOutSd` AT S, AT A WINDOW PROVER `Ap` (log `hAl`, run `hAr`), EVERY WINDOW INPUT DISCHARGED** (S's window system, the guarded reader `opsGS`). -/
theorem hcOutSd_SWG (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (hkey : cfg.key ≠ some kO)
    (hAl : ∀ G : QB Lq → Dig, ∃ V, (Ap.runLog G).2 = ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).runLog G).2 ++ V)
    (hAr : ∀ G : QB Lq → Dig, Ap.run G = (ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).run G)
    (hPv : cfg.P₀.statement.out.Valid) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (hcIn : cIn = (jIncPart (pDS cfg)).sq) (hgO : (jIncPart (pOS cfg)).sq ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (n0 rH S e emax : ℕ) (h6 : 6 < n0) (hn0 : n0 ≤ hlS cfg sJ0 + 2 + 8)
    (gS : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (gB : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (hgS : gS .outSd = wOutSdG Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 (Or.inl rfl) U hbij Ap id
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
      ¬ lkOutG Lq hL20 R cfg hs hL U s0 A Ap (hlS cfg sJ0 + 2) e (hlS cfg sJ0 + 2 + 1) id
        (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
          (hlS cfg sJ0 + (jIncPart (pOS cfg)).len)) G →
      evWin (forestJ (fun _ => false) (KsT cfg.key kO) Lq (stT cfg.key cfg.domain hL kO h64)
          (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs))
          (stepsF (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (wRunJ cIn (List.replicate gO 1 ++ twS kr m2 wB lat))
            hW hW64)
          (wdJT gS gB) Ap chs (.inl .outSd) G
        ∨ XoutSdFG Lq hL20 R cfg hhf hs hL U s0 A Ap n0 rH S (hlS cfg sJ0 + 2) id
          (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
            (hlS cfg sJ0 + (jIncPart (pOS cfg)).len)) G := by
  have hl := hlS_eq cfg sJ0
  exact hcOutSd_G (Wd := wdJT gS gB) Lq hL20 R cfg hhf hs hL hL64 U hbij hU sJ0 (decOutS Lq cfg) d0 o0 kc s0 A Ap hAl hPv
    (hdecO_S Lq hL20 cfg) n0 rH S e h6 (KsT cfg.key kO) (stT cfg.key cfg.domain hL kO h64)
    (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs) (Or.inl rfl)
    (offS kO cIn gO) (offS_key (kO := kO) (cIn := cIn) (gO := gO) cfg.key hkey) cIn gO (twS kr m2 wB lat) hW hW64
    h64c (hlS cfg sJ0 + 2) (hlS cfg sJ0 + 10 - 6890) (hlS cfg sJ0 + 2 + 8) (hlS cfg sJ0) (hlS cfg sJ0 + 2 + 1)
    (hlS cfg sJ0 + (jIncPart (pOS cfg)).len) emax (by omega) (by omega) (by omega) hn0
    (stDef_ws _ 2 _ _ _ _ _ (by omega)) (stDef_wk _ 2 _ _ (by omega)) id
    (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
      (hlS cfg sJ0 + (jIncPart (pOS cfg)).len)) (Sum.inl JStW4.outSd)
    (isOutSd_G Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 (Or.inl rfl) U hbij Ap id _ h64 n0 rH S (hlS cfg sJ0 + 2) (hlS cfg sJ0 + 10 - 6890) (hlS cfg sJ0 + 2 + 8)
      (hlS cfg sJ0 + (jIncPart (pOS cfg)).len) emax gS gB hgS)
    chs
    (fun G T => by
      rw [bindRet_run_of Ap _ hAr id G]
      exact hopsO_GS Lq hL20 R cfg hhf (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64
        (Or.inl rfl) sJ0 d0 o0 s0 A nE hd0 (offS_key (kO := kO) (cIn := cIn) (gO := gO) cfg.key hkey)
        (hlS cfg sJ0 + 2) (hlS cfg sJ0) (hlS cfg sJ0 + 10 - 6890) (hlS cfg sJ0 + 2 + 8) hcIn hgO h64c rfl rfl
        (by omega) (hlS cfg sJ0 + (jIncPart (pOS cfg)).len) le_rfl G T)
    (fun G => hfit_GS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl) _ _)
    (fun G => hnr_GS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl) _ _)
    (fun G => hN_GS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl) _ _)

end AtS

section AtSB

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (kO : Dig) (cIn gO kr m2 wB : ℕ) (lat : List ℕ) (hW : ∀ k, 0 < WfS cIn gO kr m2 wB lat k)
  (hW64 : ∀ k, WfS cIn gO kr m2 wB lat k ≤ 2 ^ 64)
variable (U : K) (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ)
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (Ap : OC (QB Lq) Dig OutS)

/-- **The bundle's OUT-C side event at S** (`Xw (.inl .outSd)`): `XoutSdFE` at S's window system and the guarded reader,
where the statement's verdict is at most `1`. -/
def XoutSdFVG (n0 N : ℕ) : (QB Lq → Dig) → Prop := fun G =>
  XoutSdFG Lq hL20 R cfg hhf hs hL U s0 A Ap n0 38 8 (hlS cfg sJ0 + 2) id
    (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl) N) G
  ∧ (sOfA Lq s0 A G).verdict ≤ 1

include hhf in
/-- **`Pr[XoutSdFV] ≤ epsOutS`** (from (C) at the same window prover and reader; constant unchanged). -/
theorem xoutSdFVG_bound (hL64 : Lq < 2 ^ 64) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
    (hkey : cfg.key ≠ some kO)
    (hAk : ∀ G : QB Lq → Dig, ∃ V, (Ap.runLog G).2 = ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).runLog G).2 ++ V
      ∧ KeyOff cfg.P₀.stageTag Lq V)
    (hAr : ∀ G : QB Lq → Dig, Ap.run G = (ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).run G)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (hcIn : cIn = (jIncPart (pDS cfg)).sq) (hgO : (jIncPart (pOS cfg)).sq ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (n0 : ℕ) (h6 : 6 < n0) (N : ℕ) (hN0 : hlS cfg sJ0 + (jIncPart (pOS cfg)).len ≤ N)
    (qa : ℕ) (hA : A.Bounded qa) (hq : qa + qROS + 1 ≤ 2 ^ 102) :
    prH (XoutSdFVG Lq hL20 R cfg hhf hs hL kO cIn gO kr m2 wB lat hW hW64 U sJ0 s0 A Ap n0 N)
      ≤ epsOutS Lq hL20 cfg hs hL hL64 U hbij hK sJ0 (hvOS cfg sJ0) qa := by
  have hl := hlS_eq cfg sJ0
  have hoff := offS_key (kO := kO) (cIn := cIn) (gO := gO) cfg.key hkey
  refine cbOutF_open_boundP _ _ _ (fun G hG => ?_)
    (jcsOpenBndOutW Lq hL20 cfg hhf hs hL hL64 U hU hbij hK sJ0 (hvOS cfg sJ0) d0 o0 s0 A
      (SWDecO.hdecO_S Lq hL20 cfg) (Ap.bind (fun a => OC.ret (id a)))
      (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl) N)
      (fun G => by
        obtain ⟨V, hV, hk⟩ := hAk G
        exact ⟨V, by rw [runLog_bindRet]; exact hV, hk⟩)
      (fun G T => ?_) qa hA hq)
  · obtain ⟨hX, hb⟩ := hG
    refine ⟨by omega, ?_⟩
    refine xoutSdF_mem Lq hL20 R cfg hhf hs hL U hU s0 A n0 38 8 (hlS cfg sJ0 + 2) h6 _ _ G (by omega)
      (fun T => ?_) hX
    obtain ⟨_, _, rest, h1, -, -, -, -, h6', -, -, h9, -⟩ := hopsO_GS Lq hL20 R cfg hhf (KsT cfg.key kO)
      (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl) sJ0 d0 o0 s0 A nE hd0 hoff
      (hlS cfg sJ0 + 2) (hlS cfg sJ0) (hlS cfg sJ0 - 6890) (hlS cfg sJ0) hcIn hgO h64c rfl rfl (by omega) N hN0 G T
    exact ⟨rest, h1, h6', by rw [bindRet_run_of Ap _ hAr id G]; exact h9⟩
  · rw [bindRet_run_of Ap _ hAr id G]
    obtain ⟨rest, h⟩ := SWOpsO.hopsO_SE Lq hL20 R cfg hhf sJ0 d0 o0 s0 A nE G T
    refine ⟨rest, Eq.trans ?_ h⟩
    unfold opsGS
    rw [run_bind_id Lq R cfg sJ0 d0 o0 s0 A (decOutS Lq cfg) nE G]
    exact opsGd_of (KsT cfg.key kO) Lq (offS kO cIn gO) _ hW hW64 cfg.key (Or.inl rfl) N _
      (fitO_trace Lq hL20 R cfg hhf (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
        sJ0 d0 o0 s0 A nE hd0 hoff hcIn hgO h64c N hN0 G T)

end AtSB

section CoverB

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
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (Ap : OC (QB Lq) Dig OutS)

include hhf hU in
/-- **`hcOutSd` AT S WITH THE BUNDLE'S OUT-C SIDE EVENT `XoutSdFV`** (`hcOutSd_SW` at `rH = 38`, `S = 8`; a refused
`OutSatVS` has verdict at most `1`). -/
theorem hcOutSd_SVG (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (hkey : cfg.key ≠ some kO)
    (hAl : ∀ G : QB Lq → Dig, ∃ V, (Ap.runLog G).2 = ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).runLog G).2 ++ V)
    (hAr : ∀ G : QB Lq → Dig, Ap.run G = (ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).run G)
    (hPv : cfg.P₀.statement.out.Valid) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (hcIn : cIn = (jIncPart (pDS cfg)).sq) (hgO : (jIncPart (pOS cfg)).sq ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (n0 e emax : ℕ) (h6 : 6 < n0) (hn0 : n0 ≤ hlS cfg sJ0 + 2 + 8)
    (gS : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (gB : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (hgS : gS .outSd = wOutSdG Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 (Or.inl rfl) U hbij Ap id
      (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
        (hlS cfg sJ0 + (jIncPart (pOS cfg)).len))
      n0 38 8 (hlS cfg sJ0 + 2) (hlS cfg sJ0 + 10 - 6890) (hlS cfg sJ0 + 2 + 8)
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
      ¬ lkOutG Lq hL20 R cfg hs hL U s0 A Ap (hlS cfg sJ0 + 2) e (hlS cfg sJ0 + 2 + 1) id
        (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
          (hlS cfg sJ0 + (jIncPart (pOS cfg)).len)) G →
      evWin (forestJ (fun _ => false) (KsT cfg.key kO) Lq (stT cfg.key cfg.domain hL kO h64)
          (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs))
          (stepsF (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (wRunJ cIn (List.replicate gO 1 ++ twS kr m2 wB lat))
            hW hW64)
          (wdJT gS gB) Ap chs (.inl .outSd) G
        ∨ XoutSdFVG Lq hL20 R cfg hhf hs hL kO cIn gO kr m2 wB lat hW hW64 U sJ0 s0 A Ap n0
          (hlS cfg sJ0 + (jIncPart (pOS cfg)).len) G := by
  intro G hacc hcen hO hlk
  rcases hcOutSd_SWG Lq hL20 R cfg hhf hs hL kO cIn gO kr m2 wB lat hW hW64 U hbij hU sJ0 d0 o0 nE kc s0 A Ap hL64 h64
    hkey hAl hAr hPv hd0 hcIn hgO h64c n0 38 8 e emax h6 hn0 gS gB hgS chs G hacc hcen hO hlk with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, (not_outSatVS Lq R (Exec.Block.Join.W16.piB K) s0 A _ G hO).1⟩

end CoverB

/-! ## Non-vacuity -/

/-- Premises: verdicts `0` and `1` are at most `1` and below `256`. Failure control: verdict `2` is not at most `1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises v := v ≤ 1 ∧ v < 256
  honestAccepts v := ¬ (v + 2 ≤ 1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), by dsimp only [nonVacuitySpec]; omega, by dsimp only [nonVacuitySpec]; omega⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnW
