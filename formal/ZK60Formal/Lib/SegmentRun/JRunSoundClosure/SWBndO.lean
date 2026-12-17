/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers): **`Pr[XoutSdFE]` at the guarded reader, from (C)**, and
`hcOutSd` with the bundle's OUT-C side event taken where the verdict is at most `1`.

* **`XoutSdFV`**: `SWOutSE.XoutSdFE` at S's window system (`rH = 38`, `S = 8`, header `hlS cfg sJ0 + 2`, the guarded
  reader `SWFitO.opsGS`, `f := id`, decoder `decOutS`) where the statement's verdict is at most `1`: the bundle's
  `Xw (.inl .outSd)`.
* **`hcOutSd_SV`**: `SWOutW.hcOutSd_SW` concluding the window event or `XoutSdFV` (a refused `OutSatVS` has verdict at
  most `1`, `SWOutSat.not_outSatVS`).
* **`xoutSdFV_bound`**: `Pr[XoutSdFV] ≤ OpnOutBS.epsOutS … qa` (constant unchanged): every member is in the reduction
  lane's opening event `OpnOutW.JOvW` at the same window prover and reader (`SWTruO.xoutSdF_mem`, through
  `SWFitO.hopsO_GS`), and `Pr[JOvW] ≤ epsOutS` (`OpnOutW.jcsOpenBndOutW` with `hlogE` by `OpnOutW.hlogE_SE` and its
  `hopsO` at `opsGS` by `SWOpsO.hopsO_SE` and the guard `SWFitO.fitO_trace` / `opsGd_of`).

Remaining premises, all public: those of `hcOutSd_SW`, `Fintype.card K = p^2`, `A.Bounded qa`,
`qa + qROS + 1 ≤ 2^102`. None carries a conclusion; no new probability term; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): verdicts `0` and `1` meet the side event's verdict bound and read back
below `256`; failure control: verdict `2` does not meet it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTruO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnOutW
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWBndO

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

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (offS_key twS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ApSE ropsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSE (lkOutSE XoutSdFE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSOutE (wOutSdSE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWFitO (opsGS opsGd_of fitO_trace run_bind_id hopsO_GS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutW (hcOutSd_SW)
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
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

/-- **The bundle's OUT-C side event at S** (`Xw (.inl .outSd)`): `XoutSdFE` at S's window system and the guarded reader,
where the statement's verdict is at most `1`. -/
def XoutSdFV (n0 N : ℕ) : (QB Lq → Dig) → Prop := fun G =>
  XoutSdFE Lq hL20 R cfg hhf hs hL U sJ0 (decOutS Lq cfg) d0 o0 nE s0 A n0 38 8 (hlS cfg sJ0 + 2) id
    (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl) N) G
  ∧ (sOfA Lq s0 A G).verdict ≤ 1

include hhf in
/-- **`Pr[XoutSdFV] ≤ epsOutS`** (from (C) at the same window prover and reader; constant unchanged). -/
theorem xoutSdFV_bound (hL64 : Lq < 2 ^ 64) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
    (hkey : cfg.key ≠ some kO) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (hcIn : cIn = (jIncPart (pDS cfg)).sq) (hgO : (jIncPart (pOS cfg)).sq ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (n0 : ℕ) (h6 : 6 < n0) (N : ℕ) (hN0 : hlS cfg sJ0 + (jIncPart (pOS cfg)).len ≤ N)
    (qa : ℕ) (hA : A.Bounded qa) (hq : qa + qROS + 1 ≤ 2 ^ 102) :
    prH (XoutSdFV Lq hL20 R cfg hhf hs hL kO cIn gO kr m2 wB lat hW hW64 U sJ0 d0 o0 nE s0 A n0 N)
      ≤ epsOutS Lq hL20 cfg hs hL hL64 U hbij hK sJ0 (hvOS cfg sJ0) qa := by
  have hl := hlS_eq cfg sJ0
  have hoff := offS_key (kO := kO) (cIn := cIn) (gO := gO) cfg.key hkey
  refine cbOutF_open_boundP _ _ _ (fun G hG => ?_)
    (jcsOpenBndOutW Lq hL20 cfg hhf hs hL hL64 U hU hbij hK sJ0 (hvOS cfg sJ0) d0 o0 s0 A
      (SWDecO.hdecO_S Lq hL20 cfg) _
      (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl) N)
      (hlogE_SE Lq cfg sJ0 d0 o0 nE s0 A) (fun G T => ?_) qa hA hq)
  · obtain ⟨hX, hb⟩ := hG
    refine ⟨by omega, ?_⟩
    refine xoutSdF_mem Lq hL20 R cfg hhf hs hL U hU s0 A n0 38 8 (hlS cfg sJ0 + 2) h6 _ _ G (by omega)
      (fun T => ?_) hX
    obtain ⟨_, _, rest, h1, -, -, -, -, h6', -, -, h9, -⟩ := hopsO_GS Lq hL20 R cfg hhf (KsT cfg.key kO)
      (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl) sJ0 d0 o0 s0 A nE hd0 hoff
      (hlS cfg sJ0 + 2) (hlS cfg sJ0) (hlS cfg sJ0 - 6890) (hlS cfg sJ0) hcIn hgO h64c rfl rfl (by omega) N hN0 G T
    exact ⟨rest, h1, h6', h9⟩
  · obtain ⟨rest, h⟩ := SWOpsO.hopsO_SE Lq hL20 R cfg hhf sJ0 d0 o0 s0 A nE G T
    refine ⟨rest, Eq.trans ?_ h⟩
    unfold opsGS
    rw [run_bind_id Lq R cfg sJ0 d0 o0 s0 A (decOutS Lq cfg) nE G]
    exact opsGd_of (KsT cfg.key kO) Lq (offS kO cIn gO) _ hW hW64 cfg.key (Or.inl rfl) N _
      (fitO_trace Lq hL20 R cfg hhf (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
        sJ0 d0 o0 s0 A nE hd0 hoff hcIn hgO h64c N hN0 G T)

end AtS

section Cover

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
/-- **`hcOutSd` AT S WITH THE BUNDLE'S OUT-C SIDE EVENT `XoutSdFV`** (`hcOutSd_SW` at `rH = 38`, `S = 8`; a refused
`OutSatVS` has verdict at most `1`). -/
theorem hcOutSd_SV (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (hkey : cfg.key ≠ some kO)
    (hPv : cfg.P₀.statement.out.Valid) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (hcIn : cIn = (jIncPart (pDS cfg)).sq) (hgO : (jIncPart (pOS cfg)).sq ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (n0 e emax : ℕ) (h6 : 6 < n0) (hn0 : n0 ≤ hlS cfg sJ0 + 2 + 8)
    (gS : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (gB : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (hgS : gS .outSd = wOutSdSE Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 (Or.inl rfl) U hbij sJ0
      (decOutS Lq cfg) d0 o0 nE s0 A id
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
      ¬ lkOutSE Lq hL20 R cfg hs hL U sJ0 (decOutS Lq cfg) d0 o0 nE s0 A (hlS cfg sJ0 + 2) e (hlS cfg sJ0 + 2 + 1) id
        (opsGS Lq R cfg (KsT cfg.key kO) (offS kO cIn gO) cIn gO (twS kr m2 wB lat) hW hW64 (Or.inl rfl)
          (hlS cfg sJ0 + (jIncPart (pOS cfg)).len)) G →
      evWin (forestJ (fun _ => false) (KsT cfg.key kO) Lq (stT cfg.key cfg.domain hL kO h64)
          (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs))
          (stepsF (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (wRunJ cIn (List.replicate gO 1 ++ twS kr m2 wB lat))
            hW hW64)
          (wdJT gS gB) (ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A) chs (.inl .outSd) G
        ∨ XoutSdFV Lq hL20 R cfg hhf hs hL kO cIn gO kr m2 wB lat hW hW64 U sJ0 d0 o0 nE s0 A n0
          (hlS cfg sJ0 + (jIncPart (pOS cfg)).len) G := by
  intro G hacc hcen hO hlk
  rcases hcOutSd_SW Lq hL20 R cfg hhf hs hL kO cIn gO kr m2 wB lat hW hW64 U hbij hU sJ0 d0 o0 nE kc s0 A hL64 h64
    hkey hPv hd0 hcIn hgO h64c n0 38 8 e emax h6 hn0 gS gB hgS chs G hacc hcen hO hlk with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, (not_outSatVS Lq R (Exec.Block.Join.W16.piB K) s0 A _ G hO).1⟩

end Cover

/-! ## Non-vacuity -/

/-- Premises: verdicts `0` and `1` are at most `1` and below `256`. Failure control: verdict `2` is not at most `1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises v := v ≤ 1 ∧ v < 256
  honestAccepts v := ¬ (v + 2 ≤ 1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), by dsimp only [nonVacuitySpec]; omega, by dsimp only [nonVacuitySpec]; omega⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWBndO
