/-
Profile J v2 (D109), the S bundle's stage windows, part 7: **the define runs' round-by-round soundness at S, and both
slots/define windows `WinOK` with it** (closing `WinSOk.wOutSdS_ok`'s and `WinSIn.wInSdS_ok`'s input `hR`).

* **`hRO_S`**: OUT-C's define draws at `sshΦOG … cxS … (voS cfg)` are round-by-round sound (`SWRbrB.ssh_outc_rbrG`;
  `SWNumO.hP_O`, `hlt_O`; the IO degrees `Stages.OutC.jcso_ioDeg` at J's matrix reading `xJSS`);
* **`hRI_S`**: IN-C's at `sshΦICG … cxS … (viDS cfg)` (`SWRbrI.ssh_inc_rbrCG`; `SWNum.stgSame_bp`, `hlt_S`,
  `hlw8_S`; the IO degrees `Stages.InC.jcsi_ioDeg` at S's endpoint `epSS` through `SWEp.endpointClaimS_spec`);
* **`wOutSdS_okR`**, **`wInSdS_okR`**: the two windows `WinOK` at caps `2·scEps 12` and `2·scEps 4`, the only
  premises left the run key `cfg.key ≠ some kO` (`J7`'s `hkey`), `2 ≤ hdrO` and `n0 ≤ 32` (instance arithmetic).

No premise carries a conclusion. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the escape bounds `12` / `4` give caps
`2·12 ≤ 25` and `2·4 ≤ 9` units (`WdStgJ.capOutSd_J`, `capInSd_J`); failure control: `2·4 > 1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSOk
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSIn
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRbrB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRbrI
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinSRb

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

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **OUT-C'S DEFINE DRAWS AT S ARE ROUND-BY-ROUND SOUND** (`SWRbrB.ssh_outc_rbrG` at `cxS`, the verifier family
`voS cfg`; the IO degrees by `Stages.OutC.jcso_ioDeg`, generic in J's matrix reading). -/
theorem hRO_S (n0 hdrO rH : ℕ) (absOf : QB Lq → Option (List UInt8)) :
    ∀ sx ∈ stgDefsV (P0OS cfg) 2 hdrO absOf
      (sshΦOG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0OS cfg) (voS cfg) n0 hdrO ogStage.lc
        ogStage.h ogStage.Q ogStage.e 76 rH (jCsIOO U jcsEv (xJSS Lq hL20 R cfg U) 9)) sshDgO, sx.Rbr := by
  intro sx hsx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsx
  exact ssh_outc_rbrG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) hU (P0OS cfg) (voS cfg) n0 hdrO
    ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH (jCsIOO U jcsEv (xJSS Lq hL20 R cfg U) 9) absOf
    (hP_O cfg) (hlt_O cfg)
    (fun b => jcso_ioDeg U hbij hU (xJSS Lq hL20 R cfg U) 9 (voS cfg b).geo.bLogN (OutcPrivIO (voS cfg b).pub)) k

include hU in
/-- **IN-C'S DEFINE DRAWS AT S ARE ROUND-BY-ROUND SOUND** (`SWRbrI.ssh_inc_rbrCG` at `cxS`; the IO degrees by
`Stages.InC.jcsi_ioDeg` at S's input endpoint `epSS`, whose semantics is `claimSem` at `6` rows, `lc = 8`, `Q = 256`
(`SWEp.endpointClaimS_spec`)). -/
theorem hRI_S (n0 rH : ℕ) (absOf : QB Lq → Option (List UInt8)) :
    ∀ sx ∈ stgDefsV (P0S cfg) 15 12 absOf
      (sshΦICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (viDS cfg) n0 12 15 ogStage.lc
        ogStage.h ogStage.Q ogStage.e 41 rH (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
      sshDgI, sx.Rbr := by
  have hIO0 : StgCsIODeg U hbij (viDS cfg).pub.epLogN (IncPrivIO0 (viDS cfg).pub)
      (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)) :=
    jcsi_ioDeg U hbij hU (xJSS Lq hL20 R cfg U) 9 (viDS cfg).pub.epLogN _ 6 8 256 _
      (endpointClaimS_spec _ _ _ _ _ _ _ _ U) (IncPrivIO0 (viDS cfg).pub)
      (fun p hp _ => le_trans (min_le_left _ _) (le_of_eq (hp.2.trans (hlw8_S cfg))))
  have hIO1 : StgCsIODeg U hbij (viDS cfg).geo.bLogN (IncPrivIO1 (viDS cfg).pub)
      (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)) :=
    jcsi_ioDeg U hbij hU (xJSS Lq hL20 R cfg U) 9 (viDS cfg).geo.bLogN _ 6 8 256 _
      (endpointClaimS_spec _ _ _ _ _ _ _ _ U) (IncPrivIO1 (viDS cfg).pub)
      (fun p hp hcm => absurd (hp.1.symm.trans hcm) (by decide))
  intro sx hsx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsx
  exact ssh_inc_rbrCG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) hU (P0S cfg) (viDS cfg) n0 12 15
    ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH _ absOf (fun cx => stgSame_bp (viDS cfg) rcCx0 cx) (hlt_S cfg)
    hIO0 hIO1 k

variable (kO : Dig) (cIn gO kr m2 wB : ℕ) (lat : List ℕ) (hW : ∀ k, 0 < WfS cIn gO kr m2 wB lat k)
  (hW64 : ∀ k, WfS cIn gO kr m2 wB lat k ≤ 2 ^ 64) (hk : KsT cfg.key kO cfg.key)
variable (sJ0 : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  {β' : Type} (f : OutS → β') (ops : β' → List Op)

include hU in
/-- **OUT-C's slots/define window at S is `WinOK`** (cap `2·scEps 12`), every premise discharged but the run key
`cfg.key ≠ some kO` and the header bound `2 ≤ hdrO`. -/
theorem wOutSdS_okR (h64 : 64 ≤ Lq) (hkey : cfg.key ≠ some kO) (n0 rH S hdrO sH N : ℕ) (h2 : 2 ≤ hdrO) :
    WinOK (forestJ (fun _ => false) (KsT cfg.key kO) Lq (stT cfg.key cfg.domain hL kO h64)
        (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs))
      (stepsF (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64)
      (wOutSdS Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U hbij sJ0 decOut d0 o0 s0 A f ops
        n0 rH S hdrO sH (hdrO + 8) N 12)
      (2 * scEps 12) N () :=
  wOutSdS_ok Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U hbij sJ0 decOut d0 o0 s0 A f ops h64 hkey
    n0 rH S hdrO sH N h2 (hRO_S Lq hL20 R cfg U hbij hU n0 hdrO rH _)

include hU in
/-- **IN-C's slots/define window at S is `WinOK`** (cap `2·scEps 4`), every premise discharged but the run key and the
schedule bound `n0 ≤ 32`. -/
theorem wInSdS_okR (h64 : 64 ≤ Lq) (hkey : cfg.key ≠ some kO) (N n0 rH S : ℕ) (hn0 : n0 ≤ 32) :
    WinOK (forestJ (fun _ => false) (KsT cfg.key kO) Lq (stT cfg.key cfg.domain hL kO h64)
        (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs))
      (stepsF (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64)
      (wInSdS Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U hbij sJ0 decOut d0 o0 s0 A f ops
        N n0 rH S 32 4)
      (((2 : ℕ) : ℝ≥0∞) * scEps 4) N () :=
  wInSdS_ok Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U hbij sJ0 decOut d0 o0 s0 A f ops h64 hkey
    N n0 rH S hn0 (hRI_S Lq hL20 R cfg hs hL U hbij hU n0 rH _)

end AtS

/-! ## Non-vacuity -/

/-- Premises: the stage window caps at S: OUT-C slots/define `2·scEps 12 ≤ 25·uJ`, IN-C `2·scEps 4 ≤ 9·uJ` (the
`WinOK` caps above meet the bundle's `ConstJ` allowances). Failure control: the IN-C cap is not below `1·uJ`'s `scEps`
count `1`, i.e. `2·4 > 1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises p := p = (12, 4)
  honestAccepts p := 2 * p.1 ≤ 25 ∧ 2 * p.2 ≤ 9 ∧ ¬ (2 * p.2 ≤ 1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((12, 4) : ℕ × ℕ), rfl, by dsimp only [nonVacuitySpec]; omega⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinSRb
