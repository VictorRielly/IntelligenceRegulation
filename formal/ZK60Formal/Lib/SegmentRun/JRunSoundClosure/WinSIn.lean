/-
Profile J v2 (D109), the S bundle's stage windows, part 6: **IN-C's window components at S** (`WinSIn`, the coordinator's
session-11 item 3, window half): the bundle's stage components `.inSd` / `.inLk` at S's objects, their identification
with `SWInCS.hcInSd_S`'s `hwd` and `SWInCL.hcInLk_S`'s `hwl`, and their `WinOK` (J7's `hSok`).

* Locality, generic in the extractor: **`vwLoc_ΛIG`** (twin of `RunFSJ.jcsf_vwLoc_ΛI`), **`vwLoc_FstICG_at`** (twin of
  `WinStJ.vwLoc_FstIC_at`).
* **`wInSdS`** (`WdStgJ.wStSD` at `P0S cfg`, `m = 15`, stage header `12`, `stgHostIn`, `sshΦICG … cxS … (jCsIOI …
  xJSS … 9 epSS)`, `stgFstICG … (vdWin (viDS cfg))`, at the guarded operations `CBGrd.gOps … N ops`), **`wInLkS`**
  (`wStLk` at `jcsi_ΛIG … cxS … 12 xJSS 9`); **`isInSd_S`**, **`isInLk_S`** (the bundle family `wdJT gS gB` meets the
  covers' window premises when `gS .inSd` / `gS .inLk` are these).
* At S: **`hdI_S`** (slot degrees `≤ 4`), **`hΦI_S`**, **`hFI_S`** (`VwLoc 32`, the v1 start `H + 20` at `H = 12`).
* **`wInLkS_ok`**: `WinOK` at cap `scEps 2^19` (start `13`, `e = shdP_eI`), from the deployed vocabulary bound
  `V ≤ 2^17` (public: `hVV`); **`wInSdS_ok`**: `WinOK` at cap `2·scEps 4` (start `32`, `emax = 4`), its one remaining
  input the define runs' `hR` at `sshΦICG … cxS` (`SWRbrI.ssh_inc_rbrCG`, closed in `WinSRb`; no conclusion).

The covers' operation facts `hopsA` / `hsqA` at the guarded operations are not in this file.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the starts `32` / `13` meet every locality and window bound; failure
control: the start `34` is not below the first define window.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSOut
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinStJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRun
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWNum
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBGrd
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinSIn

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

section Loc

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **IN-C's LogUp predicate reads the view below any `n` above its `A_in` root and J's root** (twin of
`RunFSJ.jcsf_vwLoc_ΛI`). -/
theorem vwLoc_ΛIG (P : InPublic shieldS0) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF) (iA : ℕ)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos n : ℕ) (hA : iA < n) (hp : pos < n) :
    VwLoc n (jcsi_ΛIG U xE P I Epad iA xJ pos) := by
  intro v v' h1 h2
  funext τ
  show stgLkInG (RingHom.id K) (jcsiDataKG U xE P I Epad iA xJ pos) v τ
    = stgLkInG (RingHom.id K) (jcsiDataKG U xE P I Epad iA xJ pos) v' τ
  unfold stgLkInG
  rw [jcsf_vwLoc_dataKG U xE P I Epad iA xJ pos n hA hp v v' h1 h2]

/-- **`stgFstICG … (vdWin Vi)` reads the view below any `n > hdrLen + 19`** (twin of `WinStJ.vwLoc_FstIC_at`). -/
theorem vwLoc_FstICG_at (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen lc h Q e rA rH S : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (n : ℕ) (hn : hdrLen + 4 + 15 < n) (hIOl : VwLoc n csIO)
    (k : ℕ) (sn : StageFS.SeenS) :
    VwLoc n (fun v => stgFstICG U hbij xE P0 (vdWin Vi) n0 hdrLen 15 lc h Q e rA rH S csIO v k sn) := by
  intro v v' h1 h2
  have hc := vwLoc_stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 15) n (by omega) hn csIO hIOl v v' h1 h2
  have hR := vwLoc_stgRvG U xE S (hdrLen + 3) n (by omega) v v' h1 h2
  show stgFRC U hbij P0 (fun _ ch => Vi.bp (incCtx Vi.pub ch)) (fun _ k => incElog Vi.pub Vi.geo.bLogN k)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO)
      (stgRvG U xE S (hdrLen + 3)) v k sn
    = stgFRC U hbij P0 (fun _ ch => Vi.bp (incCtx Vi.pub ch)) (fun _ k => incElog Vi.pub Vi.geo.bLogN k)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO)
      (stgRvG U xE S (hdrLen + 3)) v' k sn
  unfold stgFRC
  beta_reduce
  rw [hc, hR]

end Loc

/-! ## 2. The window facts at S -/

section Num

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **IN-C's slot degrees at `P0S` are `≤ 4 < p`** (`hd` of `wStSD_ok`, through `SWNum.P0S_same`). -/
theorem hdI_S : ∀ k < (P0S cfg).geom.slots.length,
    (Block.slotShape (P0S cfg) k).2.2 < gP ∧ (Block.slotShape (P0S cfg) k).2.2 ≤ 4 := by
  have hsl := shdP_P0in_slots cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold
    cfg.P₀.inRow
  have h4 : ∀ k < (P0S cfg).geom.slots.length, (Block.slotShape (P0S cfg) k).2.2 ≤ 4 := by
    intro k hk
    rw [stg_slotShape (P0S_same cfg)]
    rw [(P0S_same cfg).2, hsl] at hk
    simp only [Block.slotShape, hsl]
    revert k hk
    decide
  intro k hk
  exact ⟨lt_of_le_of_lt (h4 k hk) (by norm_num [gP]), h4 k hk⟩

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

/-- **IN-C's slots/define window at S** (statement-free; stage header `12`, at the guarded operations). -/
noncomputable def wInSdS (N n0 rH S s1 emax : ℕ) :
    Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS :=
  wStSD U (fun _ => false) (KsT cfg.key kO) cfg.key hk cfg.domain hs hL (offS kO cIn gO) 0
    (WfS cIn gO kr m2 wB lat) JRootT.run (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f
    (gOps (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64 cfg.key hk N ops)
    (P0S cfg) 15 12 stgHostIn
    (sshΦICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (viDS cfg) n0 12 15 ogStage.lc
      ogStage.h ogStage.Q ogStage.e 41 rH (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
    sshDgI
    (stgFstICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (vdWin (viDS cfg)) n0 12 15
      ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S
      (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
    s1 emax

/-- **IN-C's LogUp window at S** (stage header `12`, at the guarded operations). -/
noncomputable def wInLkS (N eI s2 emax : ℕ) :
    Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS :=
  wStLk U (fun _ => false) (KsT cfg.key kO) cfg.key hk cfg.domain hs hL (offS kO cIn gO) 0
    (WfS cIn gO kr m2 wB lat) JRootT.run (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f
    (gOps (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64 cfg.key hk N ops)
    15 12 eI
    (jcsi_ΛIG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.P₀.statement.inp (viDS cfg).pub
      (shdEpad cfg.P₀.statement.inp) 12 (xJSS Lq hL20 R cfg U) 9) s2 emax

/-- **The bundle family is IN-C's slots/define window at `.inl .inSd`** when its stage component there is `wInSdS`
(the `hwd` of `SWInCS.hcInSd_S` at `Wd := wdJT gS gB` and the guarded operations). -/
theorem isInSd_S (h64 : 64 ≤ Lq) (N n0 rH S s1 emax : ℕ)
    (gS : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (gB : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (hgS : gS .inSd = wInSdS Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U hbij sJ0 decOut d0 o0 s0 A f
      ops N n0 rH S s1 emax) :
    IsStSDWin U (fun _ => false) (KsT cfg.key kO) (stT cfg.key cfg.domain hL kO h64) cfg.key hk cfg.domain hs hL
      (offS kO cIn gO) 0 (WfS cIn gO kr m2 wB lat) (P0S cfg) 15 12 stgHostIn
      (sshΦICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (viDS cfg) n0 12 15 ogStage.lc
        ogStage.h ogStage.Q ogStage.e 41 rH (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
      sshDgI
      (stgFstICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (vdWin (viDS cfg)) n0 12 15
        ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S
        (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
      s1 emax (wdJT gS gB) (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f
      (gOps (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64 cfg.key hk N ops)
      (.inl .inSd) := by
  refine isStSDWin_wdOf (gJ gS gB) (.inl .inSd) ?_
  rw [show gJ gS gB (.inl .inSd) = gS .inSd from rfl, hgS]
  exact wStSD_is (st := stT cfg.key cfg.domain hL kO h64) (hc := rfl) ..

/-- **The bundle family is IN-C's LogUp window at `.inl .inLk`** when its stage component there is `wInLkS` (the
`hwl` of `SWInCL`'s `hcInLk_S` at `Wd := wdJT gS gB` and the guarded operations). -/
theorem isInLk_S (h64 : 64 ≤ Lq) (N eI s2 emax : ℕ)
    (gS : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (gB : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key kO) Lq) (QB Lq) Dig OutS)
    (hgS : gS .inLk = wInLkS Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U sJ0 decOut d0 o0 s0 A f ops
      N eI s2 emax) :
    IsStLkWin U (fun _ => false) (KsT cfg.key kO) (stT cfg.key cfg.domain hL kO h64) cfg.key hk cfg.domain hs hL
      (offS kO cIn gO) 0 (WfS cIn gO kr m2 wB lat) 15 12 eI
      (jcsi_ΛIG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.P₀.statement.inp (viDS cfg).pub
        (shdEpad cfg.P₀.statement.inp) 12 (xJSS Lq hL20 R cfg U) 9) s2 emax (wdJT gS gB)
      (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f
      (gOps (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64 cfg.key hk N ops)
      (.inl .inLk) := by
  refine isStLkWin_wdOf (gJ gS gB) (.inl .inLk) ?_
  rw [show gJ gS gB (.inl .inLk) = gS .inLk from rfl, hgS]
  exact wStLk_is (st := stT cfg.key cfg.domain hL kO h64) (hc := rfl) ..

/-- **IN-C's define polynomials at S read the view below the start `32`** (`n0 ≤ 32`). -/
theorem hΦI_S (n0 rH : ℕ) (hn0 : n0 ≤ 32) :
    ∀ k hh, VwLoc 32 (fun v => sshΦICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (viDS cfg) n0
      12 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
      (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)) v k hh) :=
  fun k hh => jcsf_vwLoc_ΦICG U _ hbij _ _ n0 12 15 _ _ _ _ _ rH _ 32
    (vwLoc_jCsIOI U jcsEv _ 9 32 (by omega) _ (endpointClaimS_loc _ _ _ _ _ _ _ _ U (by omega)))
    (by omega) hn0 k hh

/-- **IN-C's slot polynomials at S read the view below the start `32`.** -/
theorem hFI_S (n0 rH S : ℕ) :
    ∀ k sn, VwLoc 32 (fun v => stgFstICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg)
      (vdWin (viDS cfg)) n0 12 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S
      (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)) v k sn) :=
  fun k sn => vwLoc_FstICG_at U hbij _ _ _ n0 12 _ _ _ _ _ rH S _ 32 (by omega)
    (vwLoc_jCsIOI U jcsEv _ 9 32 (by omega) _ (endpointClaimS_loc _ _ _ _ _ _ _ _ U (by omega))) k sn

include hbij in
/-- **IN-C's LogUp window at S is `WinOK`** at cap `scEps 2^19` (start `13`, `e = shdP_eI`; the input's vocabulary
`V ≤ 2^17` is the deployed configuration's, `hVV`). -/
theorem wInLkS_ok (h64 : 64 ≤ Lq) (hkey : cfg.key ≠ some kO) (hV : cfg.P₀.statement.inp.V ≤ 2 ^ 17) (N : ℕ) :
    WinOK (forestJ (fun _ => false) (KsT cfg.key kO) Lq (stT cfg.key cfg.domain hL kO h64)
        (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs))
      (stepsF (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64)
      (wInLkS Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U sJ0 decOut d0 o0 s0 A f ops
        N shdP_eI 13 (2 ^ 19))
      (scEps (2 ^ 19)) N () :=
  wStLk_ok U (fun _ => false) (KsT cfg.key kO) cfg.key hk cfg.domain hs hL (offS kO cIn gO) 0
    (WfS cIn gO kr m2 wB lat) hW hW64 JRootT.run (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f ops 15 12 shdP_eI
    (jcsi_ΛIG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.P₀.statement.inp (viDS cfg).pub
      (shdEpad cfg.P₀.statement.inp) 12 (xJSS Lq hL20 R cfg U) 9) 13 (2 ^ 19) N
    (stT cfg.key cfg.domain hL kO h64) _ _ (stT_run cfg.key cfg.domain hL kO h64) hbij
    (jcsi_lu_rbrG U _ _ _ _ _ _ _ 12 _ hV) le_rfl (offS_key (kO := kO) (cIn := cIn) (gO := gO) cfg.key hkey)
    (vwLoc_ΛIG U _ _ _ _ 12 _ 9 13 (by omega) (by omega)) (stLk_ws 12)

/-- **IN-C's slots/define window at S is `WinOK`** at cap `2·scEps 4` (start `32`, `emax = 4`); the define runs'
round-by-round soundness `hR` is the one input left (no conclusion; `SWRbrI.ssh_inc_rbrCG` at `cxS`). -/
theorem wInSdS_ok (h64 : 64 ≤ Lq) (hkey : cfg.key ≠ some kO) (N n0 rH S : ℕ) (hn0 : n0 ≤ 32)
    (hR : ∀ sx ∈ stgDefsV (P0S cfg) 15 12 (Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
      (sshΦICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (viDS cfg) n0 12 15 ogStage.lc
        ogStage.h ogStage.Q ogStage.e 41 rH (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
      sshDgI, sx.Rbr) :
    WinOK (forestJ (fun _ => false) (KsT cfg.key kO) Lq (stT cfg.key cfg.domain hL kO h64)
        (stT_inj cfg.key cfg.domain hL kO h64 hkey) (stT_hst cfg.key cfg.domain hL kO h64 hs))
      (stepsF (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64)
      (wInSdS Lq hL20 R cfg hs hL kO cIn gO kr m2 wB lat hW hW64 hk U hbij sJ0 decOut d0 o0 s0 A f ops
        N n0 rH S 32 4)
      (((2 : ℕ) : ℝ≥0∞) * scEps 4) N () :=
  wStSD_ok U (fun _ => false) (KsT cfg.key kO) cfg.key hk cfg.domain hs hL (offS kO cIn gO) 0
    (WfS cIn gO kr m2 wB lat) hW hW64 JRootT.run (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f ops (P0S cfg) 15 12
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

/-! ## Non-vacuity -/

/-- Premises: IN-C's slots/define start `32` is above every position its polynomials read (`A` root `12`, `M` root `15`,
`H` root `31`, J's root `9`) and below the first define window (`34`); the LogUp start `13` is above its `A` root `12`
and J's root `9` and below the LogUp window bound `16`. Failure control: the start `34` is not below the first define
window. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises p := 12 + 4 + 15 < p.1 ∧ 9 < p.1 ∧ p.1 < 12 + (7 + 15) ∧ 12 < p.2 ∧ 9 < p.2 ∧ p.2 < 12 + 4
  honestAccepts p := p = (32, 13) ∧ ¬ (34 < 12 + (7 + 15))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((32, 13) : ℕ × ℕ), by dsimp only [nonVacuitySpec]; omega, rfl, by omega⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinSIn
