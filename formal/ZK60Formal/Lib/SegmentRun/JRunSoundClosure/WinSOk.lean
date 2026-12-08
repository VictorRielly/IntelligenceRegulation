/-
Profile J v2 (D109), the S bundle's stage windows, part 2: **OUT-C's window components at S are `WinOK`** (J7's
`hSok` for `.outLk` / `.outSd`), the start question of the coordinator's session-11 item 2 settled.

* Locality, generic in the column extractor `xE`: **`vwLoc_ΛOG`** (OUT-C's LogUp predicate `shd_ΛOG … iA` reads the view
  below any `n > iA`), **`vwLoc_ΦOG_at`** (the define polynomial `sshΦOG` at a verdict family `F` reads the view below any
  `n > hdrLen + 6`, for EVERY schedule window `n0`: the family reads only the verdict byte `6`), **`vwLoc_FstOG_at`**
  (the slot polynomial `stgFstOG … (vdWout F)` likewise; `M`'s root at `hdrLen + 3`).
* THE START: the slots/define window starts at `hdrO + 8`. The polynomials read the view at `hdrO` (`A`), `hdrO + 3`
  (`M`), `hdrO + 6` (`H`), byte `6` (verdict) and J's root `9`, all below `hdrO + 8` once `2 ≤ hdrO` (S's `hdrO` is the
  run prefix's length `+ 2`); every define window starts at `stgDefPos … ≥ hdrO + 9` (`WinStJ.stDef_ws`), so `hdrO + 8`
  is the only start meeting both (`hdrO + 9` fails `hws`; `vwLoc_sshΦOG`'s bound `hdrO + 9` was not sharp).
* At S (`P0OS cfg`, `voS cfg`, `cxS`, `xJSS`, root `9`): **`hΦO_S`**, **`hFO_S`** (`VwLoc (hdrO + 8)`), **`hdO_S`**
  (slot degrees `≤ 5 < p`, `≤ 12`, through `SWNumO.P0OS_same` and `shdP_P0out_slots`), **`hRLkO_S`** (OUT-C's LogUp
  run at `cxS` is round-by-round sound: `stgLkOut_rbr`, generic in the plane readers).
* **`wOutLkS_ok`**: `WinSOut.wOutLkS` at `e = shdP_eO`, start `hdrO + 1` is `WinOK` at cap `scEps 2^16` with no premise
  beyond the run key `cfg.key ≠ some kO`.
* **`wOutSdS_ok`**: `WinSOut.wOutSdS` at start `hdrO + 8`, `emax = 12` is `WinOK` at cap `2·scEps 12`; its one
  remaining input is the define runs' round-by-round soundness `hR` at `sshΦOG … cxS` (the twin of W16R2's
  `ssh_outc_rbr` at the salted extractor, owed by the next file; no conclusion).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the start `hdrO + 8` meets both bounds at `hdrO = 2` (`9 < 10`,
`10 < 11`); failure control: the start `hdrO + 9` does not precede the first define window (`11 < 11` fails).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSOut
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinStJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutE
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWNumO
import ZK60Formal.RunStgShieldLu
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinSOk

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

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSOut (wOutSdS wOutLkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdStgJ (wOutSD_ok wOutLk_ok)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStJ (stLk_ws stDef_ws stDef_wk stOutSD_he)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (stT_inj stT_hst stT_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (offS_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA (vwLoc_stgCsvG vwLoc_stgRvG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutE (vwLoc_stgPlBG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam (stgPlBG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWNumO (P0OS P0OS_same)

/-! ## 1. Locality, generic in the extractor -/

section Loc

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **OUT-C's LogUp predicate reads the view below any `n > iA`** (twin of `RunFSO.jcsf_vwLoc_ΛO`). -/
theorem vwLoc_ΛOG [DecidableEq K] (O : OutcPub) (iA n : ℕ) (hA : iA < n) : VwLoc n (shd_ΛOG U xE O iA) := by
  intro v v' h1 h2
  have e1 : shdOutcLimbG U xE O iA v = shdOutcLimbG U xE O iA v' :=
    vwLoc_stgPlBG U xE _ _ _ _ _ iA _ _ n hA v v' h1 h2
  have e2 : shdOutcPlG U xE O iA v = shdOutcPlG U xE O iA v' := by
    funext p
    exact vwLoc_stgPlBG U xE _ _ _ _ _ iA _ _ n hA v v' h1 h2
  have e3 : shdOutcMultG U xE O iA v = shdOutcMultG U xE O iA v' := by
    funext j
    have hp : stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_MULT) 12 v
        = stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_MULT) 12 v' :=
      vwLoc_stgPlBG U xE _ _ _ _ _ iA _ _ n hA v v' h1 h2
    unfold shdOutcMultG
    rw [hp]
  funext τ
  show stgLkOut (shdOutcLimbG U xE O iA) (shdOutcPlG U xE O iA) (shdOutcMultG U xE O iA) v τ
    = stgLkOut (shdOutcLimbG U xE O iA) (shdOutcPlG U xE O iA) (shdOutcMultG U xE O iA) v' τ
  unfold stgLkOut
  rw [e1, e2, e3]

/-- **`sshΦOG` reads the view below any `n > hdrLen + 6`**, for every schedule window `n0` (the verdict family reads
byte `6` only). -/
theorem vwLoc_ΦOG_at (P0 : Block.BlockParams) (F : ℕ → OutcV) (n0 hdrLen lc h Q e rA rH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (n : ℕ) (hIOl : VwLoc n csIO) (hH : hdrLen + 4 + 2 < n)
    (k : ℕ) (hh : List Fp2 × List (List Fp2)) :
    VwLoc n (fun v => sshΦOG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO v k hh) := by
  intro v v' h1 h2
  have hc := vwLoc_stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) n (by omega) hH csIO hIOl v v' h1 h2
  have hw : (vdWout F (v.2.take n0)).bp = (vdWout F (v'.2.take n0)).bp :=
    congrFun (vwLoc_vdWout (L := Lq) F n0 n (by omega) v v' h1 h2) hh.1
  show stgΦR U hbij P0 (fun v _ => (vdWout F (v.2.take n0)).bp) OutcV.bga
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) v k hh
    = stgΦR U hbij P0 (fun v _ => (vdWout F (v.2.take n0)).bp) OutcV.bga
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) v' k hh
  unfold stgΦR
  beta_reduce
  rw [hc, hw]

/-- **`stgFstOG … (vdWout F)` reads the view below any `n > hdrLen + 6`**, for every schedule window `n0`. -/
theorem vwLoc_FstOG_at (P0 : Block.BlockParams) (F : ℕ → OutcV) (n0 hdrLen lc h Q e rA rH S : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (n : ℕ) (hIOl : VwLoc n csIO) (hH : hdrLen + 4 + 2 < n)
    (k : ℕ) (sn : StageFS.SeenS) :
    VwLoc n (fun v => stgFstOG U hbij xE P0 (vdWout F) n0 hdrLen lc h Q e rA rH S csIO v k sn) := by
  intro v v' h1 h2
  have hc := vwLoc_stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) n (by omega) hH csIO hIOl v v' h1 h2
  have hR := vwLoc_stgRvG U xE S (hdrLen + 3) n (by omega) v v' h1 h2
  have hw : (vdWout F (v.2.take n0)).bp = (vdWout F (v'.2.take n0)).bp :=
    congrFun (vwLoc_vdWout (L := Lq) F n0 n (by omega) v v' h1 h2) sn.1
  show stgFR U hbij P0 (fun v _ => (vdWout F (v.2.take n0)).bp) OutcV.bga
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgRvG U xE S (hdrLen + 3)) v k sn
    = stgFR U hbij P0 (fun v _ => (vdWout F (v.2.take n0)).bp) OutcV.bga
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgRvG U xE S (hdrLen + 3)) v' k sn
  unfold stgFR
  beta_reduce
  rw [hc, hR, hw]

end Loc

/-! ## 2. The window facts at S -/

section Num

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **OUT-C's slot degrees at `P0OS` are `≤ 5`, so below `p` and `≤ 12`** (`hd` of `wOutSD_ok`). -/
theorem hdO_S : ∀ k < (P0OS cfg).geom.slots.length,
    (Block.slotShape (P0OS cfg) k).2.2 < gP ∧ (Block.slotShape (P0OS cfg) k).2.2 ≤ 12 := by
  have hsl := shdP_P0out_slots cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.weightsDigest cfg.P₀.outRow
  have h5 : ∀ k < (P0OS cfg).geom.slots.length, (Block.slotShape (P0OS cfg) k).2.2 ≤ 5 := by
    intro k hk
    rw [stg_slotShape (P0OS_same cfg)]
    rw [(P0OS_same cfg).2, hsl] at hk
    simp only [Block.slotShape, hsl]
    revert k hk
    decide
  intro k hk
  exact ⟨lt_of_le_of_lt (h5 k hk) (by norm_num [gP]), le_trans (h5 k hk) (by norm_num)⟩

end Num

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

/-- **OUT-C's define polynomials at S read the view below the start `hdrO + 8`.** -/
theorem hΦO_S (n0 hdrO rH : ℕ) (h2 : 2 ≤ hdrO) :
    ∀ k hh, VwLoc (hdrO + 8) (fun v => sshΦOG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0OS cfg)
      (voS cfg) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH (jCsIOO U jcsEv (xJSS Lq hL20 R cfg U) 9)
      v k hh) :=
  fun k hh => vwLoc_ΦOG_at U hbij _ _ _ n0 hdrO _ _ _ _ _ rH _ (hdrO + 8)
    (vwLoc_jCsIOO U jcsEv _ 9 (hdrO + 8) (by omega)) (by omega) k hh

/-- **OUT-C's slot polynomials at S read the view below the start `hdrO + 8`.** -/
theorem hFO_S (n0 hdrO rH S : ℕ) (h2 : 2 ≤ hdrO) :
    ∀ k sn, VwLoc (hdrO + 8) (fun v => stgFstOG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0OS cfg)
      (vdWout (voS cfg)) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S
      (jCsIOO U jcsEv (xJSS Lq hL20 R cfg U) 9) v k sn) :=
  fun k sn => vwLoc_FstOG_at U hbij _ _ _ n0 hdrO _ _ _ _ _ rH S _ (hdrO + 8)
    (vwLoc_jCsIOO U jcsEv _ 9 (hdrO + 8) (by omega)) (by omega) k sn

/-- **OUT-C's LogUp run at S is round-by-round sound** (`stgLkOut_rbr`, generic in the plane readers). -/
theorem hRLkO_S (hdrO : ℕ) (absOf : QB Lq → Option (List UInt8)) :
    (stgLkSqV (K := K) 2 hdrO shdP_eO absOf
      (shd_ΛOG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (oPubS cfg) hdrO)).Rbr :=
  stgLkOut_rbr hdrO absOf _ _ _

include hbij in
/-- **OUT-C's LogUp window at S is `WinOK`** at cap `scEps 2^16` (start `hdrO + 1`, `e = shdP_eO`). -/
theorem wOutLkS_ok (h64 : 64 ≤ Lq) (hkey : cfg.key ≠ some kO) (hdrO sH N : ℕ) :
    WinOK (forestJ (fun _ => false) (KsT cfg.key kO) Lq (stT cfg.key cfg.domain hL kO h64)
        (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs))
      (stepsF (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64)
      (wOutLkS Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U sJ0 decOut d0 o0 s0 A f ops
        hdrO shdP_eO sH (hdrO + 1) N (2 ^ 16))
      (scEps (2 ^ 16)) N () :=
  wOutLk_ok U (fun _ => false) (KsT cfg.key kO) cfg.key hk cfg.domain hs hL (offS kO cIn gO) 0
    (WfS cIn gO kr m2 wB lat) hW hW64 JRootT.run (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f ops 2 hdrO shdP_eO
    (shd_ΛOG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (oPubS cfg) hdrO) sH (hdrO + 1) N (2 ^ 16)
    (stT cfg.key cfg.domain hL kO h64) _ _ (stT_run cfg.key cfg.domain hL kO h64) hbij
    (hRLkO_S Lq hL20 R cfg U hdrO _) le_rfl (offS_key (kO := kO) (cIn := cIn) (gO := gO) cfg.key hkey)
    (vwLoc_ΛOG U _ (oPubS cfg) hdrO (hdrO + 1) (by omega)) (stLk_ws hdrO)

/-- **OUT-C's slots/define window at S is `WinOK`** at cap `2·scEps 12` (start `hdrO + 8`, `emax = 12`); the define
runs' round-by-round soundness `hR` is the one input left (no conclusion; the next file's `ssh_outc_rbr` twin). -/
theorem wOutSdS_ok (h64 : 64 ≤ Lq) (hkey : cfg.key ≠ some kO) (n0 rH S hdrO sH N : ℕ) (h2 : 2 ≤ hdrO)
    (hR : ∀ sx ∈ stgDefsV (P0OS cfg) 2 hdrO (Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
      (sshΦOG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0OS cfg) (voS cfg) n0 hdrO ogStage.lc
        ogStage.h ogStage.Q ogStage.e 76 rH (jCsIOO U jcsEv (xJSS Lq hL20 R cfg U) 9)) sshDgO, sx.Rbr) :
    WinOK (forestJ (fun _ => false) (KsT cfg.key kO) Lq (stT cfg.key cfg.domain hL kO h64)
        (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs))
      (stepsF (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64)
      (wOutSdS Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U hbij sJ0 decOut d0 o0 s0 A f ops
        n0 rH S hdrO sH (hdrO + 8) N 12)
      (2 * scEps 12) N () :=
  wOutSD_ok U (fun _ => false) (KsT cfg.key kO) cfg.key hk cfg.domain hs hL (offS kO cIn gO) 0
    (WfS cIn gO kr m2 wB lat) hW hW64 JRootT.run (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f ops (P0OS cfg) 2 hdrO
    (stgHostOut (P0OS cfg))
    (sshΦOG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0OS cfg) (voS cfg) n0 hdrO ogStage.lc
      ogStage.h ogStage.Q ogStage.e 76 rH (jCsIOO U jcsEv (xJSS Lq hL20 R cfg U) 9))
    sshDgO
    (stgFstOG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0OS cfg) (vdWout (voS cfg)) n0 hdrO
      ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv (xJSS Lq hL20 R cfg U) 9))
    sH (hdrO + 8) N 12 (stT cfg.key cfg.domain hL kO h64) _ _ (stT_run cfg.key cfg.domain hL kO h64) hbij hR
    (stOutSD_he _ hdrO _ _) (hdO_S cfg) (offS_key (kO := kO) (cIn := cIn) (gO := gO) cfg.key hkey)
    (hΦO_S Lq hL20 R cfg U hbij n0 hdrO rH h2) (hFO_S Lq hL20 R cfg U hbij n0 hdrO rH S h2)
    (stDef_ws _ 2 hdrO _ _ _ (hdrO + 8) (by omega)) (stDef_wk _ 2 hdrO (hdrO + 8) (by omega))

end AtS

/-! ## Non-vacuity -/

/-- Premises: the slots/define window's start `hdrO + 8` is above every view position its polynomials read (`9` and
`hdrO + 6`) and below the first define window (`hdrO + 9`), at `hdrO = 2`. Failure control: the start `hdrO + 9` is not
below the first define window. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises hdrO := 9 < hdrO + 8 ∧ hdrO + 6 < hdrO + 8 ∧ hdrO + 8 < hdrO + (7 + 2)
  honestAccepts hdrO := ¬ (hdrO + 9 < hdrO + (7 + 2))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 : ℕ), by dsimp only [nonVacuitySpec]; omega, by dsimp only [nonVacuitySpec]; omega⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinSOk
