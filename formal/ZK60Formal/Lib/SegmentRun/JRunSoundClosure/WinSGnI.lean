/-
Profile J v2 (D109), the S bundle's IN-C stage windows AT A GENERIC WINDOW PROVER (the coordinator's ruling on J7-rep1:
the final pass is `RDSe2.vOCSE2`, so every window and cover built at `SWInCS.ApSS` is restated once at a window prover
`Ap`; here `WinSIn`'s IN-C windows and `SWInCL`'s LogUp cover, for the integration dry run `SWDry`).

* **`wInSdG`**, **`wInLkG`**: `WinSIn.wInSdS` / `wInLkS` with the window prover `Ap`;
* **`isInSd_G`**, **`isInLk_G`**: the bundle family `wdJT gS gB` is `IsStSDWin` / `IsStLkWin` at `.inl .inSd` /
  `.inl .inLk` when its stage components there are these (the `hwd` of `SWGnI.hcInSd_G` and the `hwl` of
  `hcInLk_G`);
* **`wInSdG_ok`** (cap `2·scEps 4`, start `32`), **`wInLkG_ok`** (cap `scEps 2^19`, start `13`): `WinOK` (the window
  facts read no prover; same inputs as `WinSIn`'s);
* **`hcInLk_G`**: `SWInCL.hcInLk_S` at `Ap` (the LogUp event `SWGnI.lkInG` at `Ap` is the LogUp window's event).

No premise carries a conclusion; no premise on `Ap`. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `WinSIn`'s (the starts `32` / `13` meet every locality and window
bound; failure control: the start `34` is not below the first define window).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSIn
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWGnI
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinSGnI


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

open ZK60.Lib.SegmentRun.JRunSoundClosure.WdStgJ (wStSD wStSD_is wStSD_ok wStLk wStLk_is wStLk_ok
  isStSDWin_wdOf isStLkWin_wdOf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStJ (stLk_ws stDef_ws stDef_wk stInSD_he)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (stT_inj stT_hst stT_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (offS_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA (vwLoc_stgCsvG vwLoc_stgRvG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRun (jcsf_vwLoc_dataKG jcsf_vwLoc_ΦICG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam (jcsi_ΛIG jcsi_lu_rbrG jcsiDataKG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWNum (P0S P0S_same)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (epSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd (gOps)

/-! ## 1. Locality, generic in the extractor -/


open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSIn (vwLoc_ΛIG hdI_S hΦI_S hFI_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (IsStLkWin stLkPlug_ev)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnI (lkInG)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (kO : Dig) (cIn gO kr m2 wB : ℕ) (lat : List ℕ) (hW : ∀ k, 0 < WfS cIn gO kr m2 wB lat k)
  (hW64 : ∀ k, WfS cIn gO kr m2 wB lat k ≤ 2 ^ 64) (hk : KsT cfg.key kO cfg.key)
variable (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (Ap : OC (QB Lq) Dig OutS)
  {β' : Type} (f : OutS → β') (ops : β' → List Op)

/-- **IN-C's slots/define window at S, at `Ap`** (statement-free; stage header `12`, at the guarded operations). -/
noncomputable def wInSdG (N n0 rH S s1 emax : ℕ) :
    Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS :=
  wStSD U (fun _ => false) (KsT cfg.key kO) cfg.key hk cfg.domain hs hL (offS kO cIn gO) 0
    (WfS cIn gO kr m2 wB lat) JRootT.run Ap f
    (gOps (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64 cfg.key hk N ops)
    (P0S cfg) 15 12 stgHostIn
    (sshΦICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (viDS cfg) n0 12 15 ogStage.lc
      ogStage.h ogStage.Q ogStage.e 41 rH (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
    sshDgI
    (stgFstICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (vdWin (viDS cfg)) n0 12 15
      ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S
      (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
    s1 emax

/-- **IN-C's LogUp window at S, at `Ap`** (stage header `12`, at the guarded operations). -/
noncomputable def wInLkG (N eI s2 emax : ℕ) :
    Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS :=
  wStLk U (fun _ => false) (KsT cfg.key kO) cfg.key hk cfg.domain hs hL (offS kO cIn gO) 0
    (WfS cIn gO kr m2 wB lat) JRootT.run Ap f
    (gOps (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64 cfg.key hk N ops)
    15 12 eI
    (jcsi_ΛIG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.P₀.statement.inp (viDS cfg).pub
      (shdEpad cfg.P₀.statement.inp) 12 (xJSS Lq hL20 R cfg U) 9) s2 emax

/-- **The bundle family is IN-C's slots/define window at `.inl .inSd`, at `Ap`**, when its stage component there is
`wInSdG` (the `hwd` of `SWGnI.hcInSd_G` at `Wd := wdJT gS gB` and the guarded operations). -/
theorem isInSd_G (h64 : 64 ≤ Lq) (N n0 rH S s1 emax : ℕ)
    (gS : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (gB : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (hgS : gS .inSd = wInSdG Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U hbij Ap f ops N n0 rH S s1
      emax) :
    IsStSDWin U (fun _ => false) (KsT cfg.key kO) (stT cfg.key cfg.domain hL kO h64) cfg.key hk cfg.domain hs hL
      (offS kO cIn gO) 0 (WfS cIn gO kr m2 wB lat) (P0S cfg) 15 12 stgHostIn
      (sshΦICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (viDS cfg) n0 12 15 ogStage.lc
        ogStage.h ogStage.Q ogStage.e 41 rH (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
      sshDgI
      (stgFstICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (vdWin (viDS cfg)) n0 12 15
        ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S
        (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
      s1 emax (wdJT gS gB) Ap f
      (gOps (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64 cfg.key hk N ops)
      (.inl .inSd) := by
  refine isStSDWin_wdOf (gJ gS gB) (.inl .inSd) ?_
  rw [show gJ gS gB (.inl .inSd) = gS .inSd from rfl, hgS]
  exact wStSD_is (st := stT cfg.key cfg.domain hL kO h64) (hc := rfl) ..

/-- **The bundle family is IN-C's LogUp window at `.inl .inLk`, at `Ap`**, when its stage component there is
`wInLkG` (the `hwl` of `hcInLk_G` at `Wd := wdJT gS gB` and the guarded operations). -/
theorem isInLk_G (h64 : 64 ≤ Lq) (N eI s2 emax : ℕ)
    (gS : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (gB : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (hgS : gS .inLk = wInLkG Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U Ap f ops N eI s2 emax) :
    IsStLkWin U (fun _ => false) (KsT cfg.key kO) (stT cfg.key cfg.domain hL kO h64) cfg.key hk cfg.domain hs hL
      (offS kO cIn gO) 0 (WfS cIn gO kr m2 wB lat) 15 12 eI
      (jcsi_ΛIG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.P₀.statement.inp (viDS cfg).pub
        (shdEpad cfg.P₀.statement.inp) 12 (xJSS Lq hL20 R cfg U) 9) s2 emax (wdJT gS gB) Ap f
      (gOps (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64 cfg.key hk N ops)
      (.inl .inLk) := by
  refine isStLkWin_wdOf (gJ gS gB) (.inl .inLk) ?_
  rw [show gJ gS gB (.inl .inLk) = gS .inLk from rfl, hgS]
  exact wStLk_is (st := stT cfg.key cfg.domain hL kO h64) (hc := rfl) ..

include hbij in
/-- **IN-C's LogUp window at S, at `Ap`, is `WinOK`** at cap `scEps 2^19` (start `13`, `e = shdP_eI`). -/
theorem wInLkG_ok (h64 : 64 ≤ Lq) (hkey : cfg.key ≠ some kO) (hV : cfg.P₀.statement.inp.V ≤ 2 ^ 17) (N : ℕ) :
    WinOK (forestJ (fun _ => false) (KsT cfg.key kO) Lq (stT cfg.key cfg.domain hL kO h64)
        (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs))
      (stepsF (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64)
      (wInLkG Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U Ap f ops N shdP_eI 13 (2 ^ 19))
      (scEps (2 ^ 19)) N () :=
  wStLk_ok U (fun _ => false) (KsT cfg.key kO) cfg.key hk cfg.domain hs hL (offS kO cIn gO) 0
    (WfS cIn gO kr m2 wB lat) hW hW64 JRootT.run Ap f ops 15 12 shdP_eI
    (jcsi_ΛIG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.P₀.statement.inp (viDS cfg).pub
      (shdEpad cfg.P₀.statement.inp) 12 (xJSS Lq hL20 R cfg U) 9) 13 (2 ^ 19) N
    (stT cfg.key cfg.domain hL kO h64) _ _ (stT_run cfg.key cfg.domain hL kO h64) hbij
    (jcsi_lu_rbrG U _ _ _ _ _ _ _ 12 _ hV) le_rfl (offS_key (kO := kO) (cIn := cIn) (gO := gO) cfg.key hkey)
    (vwLoc_ΛIG U _ _ _ _ 12 _ 9 13 (by omega) (by omega)) (stLk_ws 12)

/-- **IN-C's slots/define window at S, at `Ap`, is `WinOK`** at cap `2·scEps 4` (start `32`, `emax = 4`); the define
runs' round-by-round soundness `hR` is the one input left (`SWRbrI.ssh_inc_rbrCG` at `cxS`, closed in `WinSRb`). -/
theorem wInSdG_ok (h64 : 64 ≤ Lq) (hkey : cfg.key ≠ some kO) (N n0 rH S : ℕ) (hn0 : n0 ≤ 32)
    (hR : ∀ sx ∈ stgDefsV (P0S cfg) 15 12 (Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
      (sshΦICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (viDS cfg) n0 12 15 ogStage.lc
        ogStage.h ogStage.Q ogStage.e 41 rH (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
      sshDgI, sx.Rbr) :
    WinOK (forestJ (fun _ => false) (KsT cfg.key kO) Lq (stT cfg.key cfg.domain hL kO h64)
        (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs))
      (stepsF (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64)
      (wInSdG Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U hbij Ap f ops N n0 rH S 32 4)
      (((2 : ℕ) : ℝ≥0∞) * scEps 4) N () :=
  wStSD_ok U (fun _ => false) (KsT cfg.key kO) cfg.key hk cfg.domain hs hL (offS kO cIn gO) 0
    (WfS cIn gO kr m2 wB lat) hW hW64 JRootT.run Ap f ops (P0S cfg) 15 12
    stgHostIn
    (sshΦICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (viDS cfg) n0 12 15 ogStage.lc
      ogStage.h ogStage.Q ogStage.e 41 rH (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
    sshDgI
    (stgFstICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (vdWin (viDS cfg)) n0 12 15
      ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S
      (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
    32 4 N (stT cfg.key cfg.domain hL kO h64) _ _ (stT_run cfg.key cfg.domain hL kO h64) hbij hR
    (stInSD_he _ 12 _ _) (hdI_S cfg) (offS_key (kO := kO) (cIn := cIn) (gO := gO) cfg.key hkey)
    (hΦI_S Lq hL20 R cfg hs hL U hbij n0 rH hn0) (hFI_S Lq hL20 R cfg hs hL U hbij n0 rH S)
    (stDef_ws _ 15 12 _ _ _ 32 (by omega)) (stDef_wk _ 15 12 32 (by omega))

end AtS

/-! ## The LogUp cover at `Ap` -/

section Lk

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **`hcInLk` AT S, AT A WINDOW PROVER `Ap`**: IN-C's LogUp event `SWGnI.lkInG` at `Ap` gives the LogUp window's
event (`SWInCL.hcInLk_S`'s proof at `Ap`; no side event). -/
theorem hcInLk_G (hL64 : Lq < 2 ^ 64) (U : K) (Ap : OC (QB Lq) Dig OutS)
    (Ks : Option Dig → Prop) [DecidablePred Ks] {ι : Type} (st : ι → QB Lq) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (hk : Ks cfg.key) (off : Option Dig → UInt64)
    (hoff : off cfg.key = 0) (cIn : ℕ) (tl : List ℕ)
    (hW : ∀ k, 0 < wRunJ cIn tl k) (hW64 : ∀ k, wRunJ cIn tl k ≤ 2 ^ 64)
    (eI s2 emax : ℕ) (hs2 : s2 < 16)
    {W β' : Type} {Wd : Wins W ι (ItF (fun _ => false) Ks Lq) (QB Lq) Dig OutS} (f : OutS → β')
    (ops : β' → List Op) (w : W)
    (hwl : IsStLkWin U (fun _ => false) Ks st cfg.key hk cfg.domain hs hL off 0 (wRunJ cIn tl) 15 12 eI
      (jcsi_ΛIG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.P₀.statement.inp (viDS cfg).pub
        (shdEpad cfg.P₀.statement.inp) 12 (xJSS Lq hL20 R cfg U) 9) s2 emax Wd Ap f ops w)
    (chs : OutS → List (ι × List (ItF (fun _ => false) Ks Lq))) :
    ∀ G : QB Lq → Dig, lkInG Lq hL20 R cfg hs hL U Ap cIn tl eI s2 f ops G →
      evWin (forestJ (fun _ => false) Ks Lq st hinj hst) (stepsF (fun _ => false) Ks Lq off (wRunJ cIn tl) hW hW64)
        Wd Ap chs w G := by
  intro G hlk
  unfold evWin
  exact stLkPlug_ev (hinj := hinj) (hst := hst) (hW := hW) (hW64 := hW64) hL64 hoff (by omega) hwl chs G hlk

end Lk

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.WinSIn.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.WinSIn.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinSGnI
