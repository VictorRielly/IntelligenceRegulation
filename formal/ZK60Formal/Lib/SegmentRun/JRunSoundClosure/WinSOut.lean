/-
Profile J v2 (D109), the S bundle's stage windows, part 1: **OUT-C's two stage windows at S** (the window components
the bundle's family `WdAsmJ.wdJT gS gB` takes at `.inl .outLk` and `.inl .outSd`), on S's forest (`BatWS.fS`: roots
`ForestJT.stT`, keys `KsT key kO`) under the run rule `WinSWf.WfS` and offsets `WinSWf.offS`.

* **`wOutSdS`**: `WdStgJ.wOutSD` at S's statement-free objects: schedule `SWNumO.P0OS cfg`, `m = 2`, header `hdrO`, hosts
  `stgHostOut`, define polynomial `SWOutA.sshΦOG … (voS cfg) …` (FINDING J7c-6: the verdict is read from the view),
  slot polynomial `SWOutC.stgFstOG … (vdWout (voS cfg)) …`, root position `9`, root `.run`;
* **`wOutLkS`**: `WdStgJ.wOutLk` at the LogUp predicate `SWOutA.shd_ΛOG` at `cxS` and `oPubS cfg`;
* **`isOutSd_S`**, **`isOutLk_S`**: the bundle family is `IsOutSDWin` / `IsOutLkWin` at `.inl .outSd` / `.inl .outLk`
  whenever its stage components are these (`WdStgJ.wOutSD_is`, `isOutSDWin_wdOf`), exactly the `hwd` / `hw` that
  `SWOutSdS.hcOutSd_S` and `SWOutLS.hcOutLk_S` take (with `Wf := WfS …`, `off := offS kO cIn gO`, `o := 0`).

`WinOK` of these components (`hSok` of `BatWS`) needs the static window facts (`hR`, `he`, `hd`, the readers' locality,
`hws`, `hwk`) at S's numbers: the next part.

No premise carries a conclusion. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the run root of S's forest is the run's
key and start message; failure control: the tower root is not (different keys at `key ≠ some kO`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutSdS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdStgJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdAsmJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSWf
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ForestJT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBStW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBBind
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinSOut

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

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (kO : Dig) (cIn gO kr m2 wB : ℕ) (lat : List ℕ) (hW : ∀ k, 0 < WfS cIn gO kr m2 wB lat k)
  (hW64 : ∀ k, WfS cIn gO kr m2 wB lat k ≤ 2 ^ 64) (hk : KsT cfg.key kO cfg.key)
variable (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (sJ0 : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  {β' : Type} (f : OutS → β') (ops : β' → List Op)

/-- **OUT-C's slots/define window at S** (statement-free; FINDING J7c-6). -/
noncomputable def wOutSdS (n0 rH S hdrO sH sI N emax : ℕ) :
    Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS :=
  wOutSD U (fun _ => false) (KsT cfg.key kO) cfg.key hk cfg.domain hs hL (offS kO cIn gO) 0
    (WfS cIn gO kr m2 wB lat) hW hW64 JRootT.run (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f ops (P0OS cfg) 2 hdrO
    (stgHostOut (P0OS cfg))
    (sshΦOG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0OS cfg) (voS cfg) n0 hdrO ogStage.lc
      ogStage.h ogStage.Q ogStage.e 76 rH (jCsIOO U jcsEv (xJSS Lq hL20 R cfg U) 9))
    sshDgO
    (stgFstOG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0OS cfg) (vdWout (voS cfg)) n0 hdrO
      ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv (xJSS Lq hL20 R cfg U) 9))
    sH sI N emax

/-- **OUT-C's LogUp window at S** (verdict-free). -/
noncomputable def wOutLkS (hdrO e sH sL N emax : ℕ) :
    Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS :=
  wOutLk U (fun _ => false) (KsT cfg.key kO) cfg.key hk cfg.domain hs hL (offS kO cIn gO) 0
    (WfS cIn gO kr m2 wB lat) hW hW64 JRootT.run (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f ops 2 hdrO e
    (shd_ΛOG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (oPubS cfg) hdrO) sH sL N emax

/-- **The bundle family is OUT-C's slots/define window at `.inl .outSd`** when its stage component there is
`wOutSdS` (the `hwd` of `SWOutSdS.hcOutSd_S` at `Wd := wdJT gS gB`). -/
theorem isOutSd_S (h64 : 64 ≤ Lq) (n0 rH S hdrO sH sI N emax : ℕ)
    (gS : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (gB : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (hgS : gS .outSd = wOutSdS Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U hbij sJ0 decOut d0 o0 s0 A f
      ops n0 rH S hdrO sH sI N emax) :
    IsOutSDWin U (fun _ => false) (KsT cfg.key kO) (stT cfg.key cfg.domain hL kO h64) cfg.key hk cfg.domain hs hL
      (offS kO cIn gO) 0 (WfS cIn gO kr m2 wB lat) hW hW64 (P0OS cfg) 2 hdrO (stgHostOut (P0OS cfg))
      (sshΦOG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0OS cfg) (voS cfg) n0 hdrO ogStage.lc
        ogStage.h ogStage.Q ogStage.e 76 rH (jCsIOO U jcsEv (xJSS Lq hL20 R cfg U) 9))
      sshDgO
      (stgFstOG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0OS cfg) (vdWout (voS cfg)) n0 hdrO
        ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv (xJSS Lq hL20 R cfg U) 9))
      sH sI N emax (wdJT gS gB) (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f ops (.inl .outSd) := by
  refine isOutSDWin_wdOf (gJ gS gB) (.inl .outSd) ?_
  rw [show gJ gS gB (.inl .outSd) = gS .outSd from rfl, hgS]
  exact wOutSD_is _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (stT cfg.key cfg.domain hL kO h64) rfl

/-- **The bundle family is OUT-C's LogUp window at `.inl .outLk`** when its stage component there is `wOutLkS` (the
`hw` of `SWOutLS.hcOutLk_S` at `Wd := wdJT gS gB`). -/
theorem isOutLk_S (h64 : 64 ≤ Lq) (hdrO e sH sL N emax : ℕ)
    (gS : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (gB : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (hgS : gS .outLk = wOutLkS Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U sJ0 decOut d0 o0 s0 A f ops
      hdrO e sH sL N emax) :
    IsOutLkWin U (fun _ => false) (KsT cfg.key kO) (stT cfg.key cfg.domain hL kO h64) cfg.key hk cfg.domain hs hL
      (offS kO cIn gO) 0 (WfS cIn gO kr m2 wB lat) hW hW64 2 hdrO e
      (shd_ΛOG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (oPubS cfg) hdrO) sH sL N emax (wdJT gS gB)
      (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f ops (.inl .outLk) := by
  refine isOutLkWin_wdOf (gJ gS gB) (.inl .outLk) ?_
  rw [show gJ gS gB (.inl .outLk) = gS .outLk from rfl, hgS]
  exact wOutLk_is _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (stT cfg.key cfg.domain hL kO h64) rfl

end AtS

/-! ## Non-vacuity -/

/-- Premises (failure control): at `key ≠ some kO` the tower root of S's forest is not the run's key. Honest: the run
root is the run's key and start message (the `hc` of `wOutSD_is` / `wOutLk_is`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises kO := (none : Option Dig) ≠ some kO
  honestAccepts kO := ∀ (domain : List UInt8) (hL : (startMsg domain).length ≤ 2 ^ 20),
    stT (none : Option Dig) domain hL kO (by norm_num) JRootT.run = (none, ⟨startMsg domain, hL⟩)
      ∧ (stT (none : Option Dig) domain hL kO (by norm_num) JRootT.tower).1 ≠ none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zeroDig, (by show (none : Option Dig) ≠ some zeroDig; intro h; cases h),
    (by intro domain hL; exact ⟨rfl, Option.some_ne_none zeroDig⟩)⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinSOut
