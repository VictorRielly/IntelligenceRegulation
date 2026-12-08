/-
Profile J v2 (D109), the S bundle's `hcOutLk` AT THE GUARDED OUT-C READER `SWFitO.opsGS` (the bundle interface: the
OUT-C reader is `opsGS` in `lkOut`, `Xw (.inl .outSd)` and `hcOutLk`) AT A GENERIC WINDOW PROVER `Ap` (instantiated at
`OpnOutE2.ApSE2` in `SWGnE`'s way: `hAr` from `OpnOutE2.apSE2_run`).

* **`hcOutLk_SWG`**: on every ACCEPTED run (the bundle's `hcOutLk` is conditioned on `RunAcc`), OUT-C's LogUp event
  `SWGnO.lkOutG` at the guarded reader gives the OUT-C LogUp window's event at the bundle family `wdJT gS gB` whose
  `.outLk` component is `WinSGnO.wOutLkG` (start `sL = hdrO + 1`, `hdrO = hlS cfg sJ0 + 2`). No side event, so the
  bundle's `Xw (.inl .outLk)` may be empty.

`SWOutLS.hcOutLk_S` asks the operations' split at EVERY oracle; the guarded reader only has it on traces, so the split
is taken on the accepted run's trace (`ZK60.J.accept_trace`, `SWFitO.hopsO_GS` through `hAr`): prefix of `cIn`
squeezes, 26 block shapes `BsJ`, then OUT-C's frame, root and slot operations and a tail of at most `gO` squeezes,
`sB = hlS cfg sJ0`, head count `sH = hlS cfg sJ0 + 3 - 6890` (`PfVS.hlS_eq`: `hlS = 40,990`). `hfit` / `hnr` / `hN` hold
at every output (`SWFitO.hfit_GS`, `hnr_GS`, `hN_GS`).

Remaining premises, all public: `Lq < 2^64`, `64 ≤ Lq`, `cfg.key ≠ some kO`, `hAr`, `hd0`, `cIn = (jIncPart (pDS
cfg)).sq`, `(jIncPart (pOS cfg)).sq ≤ gO`, `cIn + 28366 + gO < 2^64`, the run rule's positivity / 64-bit bounds and
`hgS` (the bundle's choice of its `.outLk` component). None carries a conclusion; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `hlS = 40,990` the LogUp start meets `sB ≤ sL < hdrO + 4` and the head
count; failure control: a start below `sB` does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWGnW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutLS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWLkG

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

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSGnO (wOutLkG isOutLk_G)

section AtS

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

include hhf in
/-- **`hcOutLk` AT S, AT THE GUARDED READER, AT `Ap`**: on every accepted run, OUT-C's LogUp event gives the OUT-C
LogUp window's event. -/
theorem hcOutLk_SWG (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (hkey : cfg.key ≠ some kO)
    (hAr : ∀ G : QB Lq → Dig, Ap.run G = (ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).run G)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (hcIn : cIn = (jIncPart (pDS cfg)).sq) (hgO : (jIncPart (pOS cfg)).sq ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (e emax : ℕ)
    (gS : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (gB : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (hgS : gS .outLk = wOutLkG Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 (Or.inl rfl) U Ap id
      (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
        (hlS cfg sJ0 + (jIncPart (pOS cfg)).len))
      (hlS cfg sJ0 + 2) e (hlS cfg sJ0 + 3 - 6890) (hlS cfg sJ0 + 2 + 1)
      (hlS cfg sJ0 + (jIncPart (pOS cfg)).len) emax)
    (chs : OutS → List (JRootT × List (ItF (fun _ => false) (KsT cfg.key kO) Lq))) :
    ∀ G : QB Lq → Dig,
      RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G →
      lkOutG Lq hL20 R cfg hs hL U s0 A Ap (hlS cfg sJ0 + 2) e (hlS cfg sJ0 + 2 + 1) id
        (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
          (hlS cfg sJ0 + (jIncPart (pOS cfg)).len)) G →
      evWin (forestJ (fun _ => false) (KsT cfg.key kO) Lq (stT cfg.key cfg.domain hL kO h64)
          (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs))
          (stepsF (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (wRunJ cIn (List.replicate gO 1 ++ twS kr m2 wB lat))
            hW hW64)
          (wdJT gS gB) Ap chs (.inl .outLk) G := by
  intro G hacc hlk
  have hl := hlS_eq cfg sJ0
  have hacc' := runAcc_aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (sRS cfg (icsDS hL20 cfg))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg)
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A) blocks
    (aSg (aProj s0 A)) G hacc
  obtain ⟨T⟩ : Nonempty (TrOS Lq hL20 R cfg s0 A G) := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc'
  obtain ⟨P0, bs, rest, -, hP0, hP0sq, hbsLen, hbs, -, hsB, hsH, hops, hpostSq⟩ :=
    hopsO_GS Lq hL20 R cfg hhf (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64
      (Or.inl rfl) sJ0 d0 o0 s0 A nE hd0 (offS_key (kO := kO) (cIn := cIn) (gO := gO) cfg.key hkey)
      (hlS cfg sJ0 + 2) (hlS cfg sJ0) (hlS cfg sJ0 + 3 - 6890) (hlS cfg sJ0 + 2 + 1) hcIn hgO h64c rfl rfl
      (by omega) (hlS cfg sJ0 + (jIncPart (pOS cfg)).len) le_rfl G T
  have hopsEq : opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
      (hlS cfg sJ0 + (jIncPart (pOS cfg)).len) (id (OC.run G Ap))
      = P0 ++ bs.flatMap (BSh.ops 23)
        ++ (rtOutcFrame (voS cfg (sOfA Lq s0 A G).verdict).stageIndex
              (voS cfg (sOfA Lq s0 A G).verdict).pub.wDigest
            ++ StageFS.stageRootOps (voS cfg (sOfA Lq s0 A G).verdict).bp T.outSeg.core 2
            ++ Block.fullOps (voS cfg (sOfA Lq s0 A G).verdict).bp 0 T.outSeg.core.slots ++ rest) := by
    have h1 : OC.run G ((Ap.bind fun a => OC.ret (id a))) = id (OC.run G Ap) := by
      rw [OC.run_bind]
      rfl
    rw [← h1, bindRet_run_of Ap _ hAr id G, hops, hP0]
    simp only [List.append_assoc]
  exact (cbOutLk_coverS hL64 U (fun _ => false) (KsT cfg.key kO) (stT cfg.key cfg.domain hL kO h64)
    (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs) cfg.key (Or.inl rfl)
    cfg.domain hs hL (offS kO cIn gO) (offS_key (kO := kO) (cIn := cIn) (gO := gO) cfg.key hkey) cIn gO
    (twS kr m2 wB lat) hW hW64
    (fun _ => (voS cfg (sOfA Lq s0 A G).verdict).bp) 2 (hlS cfg sJ0 + 2) OutcV.bga e
    (shd_ΛOG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (oPubS cfg) (hlS cfg sJ0 + 2))
    (hlS cfg sJ0 + 3 - 6890) (hlS cfg sJ0 + 2 + 1) (hlS cfg sJ0) (hlS cfg sJ0 + (jIncPart (pOS cfg)).len) emax
    (by omega) Ap id
    (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
      (hlS cfg sJ0 + (jIncPart (pOS cfg)).len)) (Sum.inl JStW4.outLk)
    (isOutLk_G Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 (Or.inl rfl) U Ap id _ h64 (hlS cfg sJ0 + 2) e
      (hlS cfg sJ0 + 3 - 6890) (hlS cfg sJ0 + 2 + 1) (hlS cfg sJ0 + (jIncPart (pOS cfg)).len) emax gS gB hgS)
    chs (fun _ => False) G P0 bs _ hP0sq hbsLen hbs hpostSq h64c hsB (by omega) hsH hopsEq
    (hfit_GS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl) _ _)
    (hnr_GS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl) _ _)
    (hN_GS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl) _ _)
    hlk).resolve_right id

end AtS

/-! ## Non-vacuity -/

/-- Premises: at `hlS = 40,990` (`hdrO = hlS + 2`, `sL = hdrO + 1`, `sB = hlS`) the LogUp start meets `sB ≤ sL`,
`sL < hdrO + 4` and the head count `(hlS + 3 - 6890) + 6890 = hlS + (sL - sB)`. Failure control: a start `sB - 1` is
below `sB`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises hl := hl ≤ hl + 2 + 1 ∧ hl + 2 + 1 < hl + 2 + 4 ∧ hl + 3 - 6890 + 6890 = hl + (hl + 2 + 1 - hl)
  honestAccepts hl := ¬ (hl ≤ hl - 1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(40990 : ℕ), by dsimp only [nonVacuitySpec]; omega, by dsimp only [nonVacuitySpec]; omega⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWLkG
