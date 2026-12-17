/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers) AT THE EXTENDED RUN PROVER (FINDING J7c-7 option (a): the
final instance's pass is `SWPassE.vOCSE`, its window prover `SWPassE.ApSE`): **`hcInSd` AT `ApSE`**, with the
bundle's side event `XinSdSE` and LogUp event `lkInSE` read at `ApSE`.

`ApSE`'s log is `ApSS`'s followed by the replay's (`SWPassE.apSE_log`), so every reader of the window prover's log
that `SWInCS.hcInSd_S` uses transfers:
* generic: **`jcXW_ext`** (J's matrix is read at the log cut at the decoded root; once the shorter log absorbs the
  root, a longer log reads the same matrix, `ExtractW16Chain.cutAt_append`);
* at S: **`vOCS_rootMem`** (on every accepted run the recording pass's log absorbs the decoded root: `SBX.inPreD_split`
  and `SBX.vOCS_eqD`), **`hX_XfSE`** (the bundle's matrix `XfS … (PreOCS kc)` is J's matrix read at `ApSE`'s log:
  `SBX.hX_XfS` and `jcXW_ext`); **`win_log_SE`** (`ApSE`'s log extends the common log), **`closeIn_winE`**,
  **`zeroIn_winE`**, **`jOpsS_winE`**, **`tokA_winE`** (the input closeness, zero condition, salted extraction and
  token words at `ApSE`'s log are the bundle's, `OwnLogSJ`); **`wLog_ApSE`**;
* **`lkInSE`**, **`XinSdSE`**, **`hcInSd_SE`**: `SWInCS.lkInS`, `XinSdS`, `hcInSd_S` with the window prover `ApSE`
  (the proof is `hcInSd_S`'s, through the transfers above).

Named inputs, none a conclusion: those of `SWInCS.hcInSd_S` at `ApSE` (public facts; `hcan`; the window system's
`hwd`, `hopsA` (`SWOpsI.hopsA_SE` supplies it at the IN-C reader), `hsqA` (`SWOpsI.hsqA_SE`)). No probability bound;
the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the cut transfer on a concrete log (a log absorbing `1` cuts the same with
any tail); failure control: without the absorb the tail moves the cut.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWInCS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWPassE
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWInSE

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCP (cbInSd_coverTP cbInSd_coverZSP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWNum
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLog (win_log_S h143S zD zT decNone advSg advSg_log)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkSU (jOpsS ZeroInJS)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkU (jEpW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (CloseInJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogSJ (own_closeInJS own_zeroInJS own_epxOpsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (jcLg4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS jRtIVL pubAt_inputS decOS iRL_decodeIn iRL_pos
  keySepS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA tokA ZA ClA InSatA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ (fit64S fitRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (XfS tgS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS OutS rtSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (xJB PreOCS hX_XfS inPreD_split vOCS_eqD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (pre0T)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (RtSS RtSS_hdr ApSS xJSS epSS jcXr_wLog_bind jcXW_congr runAcc_aF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ApSE apSE_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Exec.StageV (StageSeg)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)

/-! ## 1. Generic: J's matrix at a longer log -/

section Gen

variable {K : Type} {L : ℕ} {SrcC Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **J's matrix at a longer log**: once the shorter log absorbs the decoded root, a log extending it reads the same
matrix (both cut at the root's first absorb). -/
theorem jcXW_ext (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    {α α' : Type} (W : OC (QB L) Dig α) (W' : OC (QB L) Dig α')
    (E : (QB L → Dig) → ZK60.J.Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → ZK60.J.RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (segs : (QB L → Dig) → List Bytes) (G : QB L → Dig) (ext : List (QB L × Dig))
    (hlog : (W'.runLog G).2 = (W.runLog G).2 ++ ext)
    (hmem : ∃ e ∈ (W.runLog G).2, absOf e.1 = some (jcRoot (E G) (R G) (segs G) zeroDig).toList) :
    jcXW xJ absOf W' E R segs G = jcXW xJ absOf W E R segs G := by
  simp only [jcXW, jcXr, CBIO.jcLgW, Block.cutO]
  rw [hlog, cutAt_append _ _ _ _ hmem]

end Gen

/-! ## 2. At S: the transfers to `ApSE` -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

include hhf in
/-- **On every accepted run the recording pass's log absorbs the decoded root** (in `bind_root`, inside the common
prefix of `SBX.inPreD_split`). -/
theorem vOCS_rootMem (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
    (G : QB Lq → Dig)
    (hacc : RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) blocks
        (aSg P) G) :
    ∃ e ∈ ((P.bind (vOCS Lq cfg sJ0 decOut d0 o0)).runLog G).2,
      Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL) e.1
        = some (jcRoot ((aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) G) ((aF (sRS cfg (icsDS hL20 cfg)) P) G)
          (aSg P G) zeroDig).toList := by
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  have h99 : 99 ≤ Lq := le_trans (by norm_num) hL20
  have htr0 : T.tr0 = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw (P.run G).1) :=
    (rtSJ Lq hL20 cfg hhf (P.run G).1).hstart G T.tr0 T.htr0
  have hdec : (decOS Lq cfg (P.run G).1 T.raw0 (Tr.state T.tr0) ((posOC T.tr0).run G)).run G
      = some (T.inSeg, T.root, T.end0) := by
    have e1 := iRL_decodeIn lrV2OC (cfg.pubAt (P.run G).1) (icsDS hL20 cfg (P.run G).1) G T.raw0 (Tr.state T.tr0)
      ((posOC T.tr0).run G)
    have e2 := iRL_pos (cfg.pubAt (P.run G).1) (icsDS hL20 cfg (P.run G).1) G T.tr0
    have h := T.hdecIn
    exact (e1.symm.trans (by rw [← e2]; exact h))
  rw [htr0] at hdec
  have hraw : (P.run G).2[0]? = some T.raw0 := T.hraw0
  obtain ⟨C, x, ⟨e, heC, habs⟩, hsp⟩ := inPreD_split cfg.key cfg.domain hs hL h99 (clsHdrOf cfg.hw (P.run G).1)
    (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len (cfg.pubAt (P.run G).1).stmtDigest Tr.state posOC
    (decOS Lq cfg (P.run G).1) (P.run G).2 G T.raw0 hraw _ hdec
  obtain ⟨dV, cV, hV⟩ := vOCS_eqD Lq cfg sJ0 decOut d0 o0 (P.run G)
  have hvv := hsp _ dV cV
  refine ⟨e, ?_, ?_⟩
  · rw [OC.runLog_bind, hV, hvv.1]
    exact List.mem_append_right _ (List.mem_append_left _ heC)
  · rw [← jcRoot_trace T zeroDig]
    exact habs

include hhf in
/-- **`hX` AT `ApSE`**: on every accepted run the bundle's matrix `XfS … (PreOCS kc)` is J's matrix read at the
extended window prover's log. -/
theorem hX_XfSE (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ)
    (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
      OC (QB Lq) Dig (Tr × List ZK60.B6b.TowerExec.SiteJ × ZK60.B6b.TowerExec.LaterP))
    (U : K) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (G : QB Lq → Dig)
    (hacc : RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G) :
    XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A G
      = jcXW (xJB U (tgS cfg) (fit64S hL20) (fitRS hL20)) (Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
          (ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A) (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
          (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A)) (aSg (aProj s0 A)) G := by
  rw [hX_XfS Lq hL20 cfg sJ0 decOut d0 o0 hhf kc U s0 A hs hL G hacc]
  exact (jcXW_ext _ _ _ _ _ _ _ G _ (apSE_log Lq cfg sJ0 decOut d0 o0 nE s0 A G)
    (vOCS_rootMem Lq hL20 R cfg hhf hs hL sJ0 decOut d0 o0 (aProj s0 A) G hacc)).symm

/-- **`ApSE`'s log extends the common log** at the prover's statement's header. -/
theorem win_log_SE (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (G : QB Lq → Dig) :
    ∃ Rx : List (QB Lq × Dig),
      ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).runLog G).2
        = jcLg4 cfg.domain cfg.key (clsHdrOf cfg.hw (sOfA Lq s0 A G)) zD zT zT decNone (advSg Lq s0 A) G ++ Rx := by
  obtain ⟨Rx, hRx⟩ := win_log_S Lq R cfg sJ0 decOut d0 o0 s0 A G
  exact ⟨Rx ++ _, by rw [apSE_log, hRx, List.append_assoc]⟩

/-- **`CloseInJS` AT `ApSE`'S LOG IS `ClA`.** -/
theorem closeIn_winE (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (G : QB Lq → Dig) :
    CloseInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
        cfg.domain hs hL (sOfA Lq s0 A G) ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).runLog G).2
      ↔ ClA Lq hL20 R cfg hs hL s0 A G := by
  obtain ⟨Rx, hRx⟩ := win_log_SE Lq R cfg sJ0 decOut d0 o0 nE s0 A G
  have h := own_closeInJS cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL (keySepS cfg)
    (h143S Lq hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.hw (sOfA Lq s0 A G) zD zT zT decNone
    (advSg Lq s0 A) G _ Rx hRx
  rw [advSg_log] at h
  exact h

/-- **`ZeroInJS` AT `ApSE`'S LOG IS `ZA`.** -/
theorem zeroIn_winE (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (G : QB Lq → Dig) :
    ZeroInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
        cfg.domain hs hL (sOfA Lq s0 A G) ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).runLog G).2
      ↔ ZA Lq hL20 R cfg hs hL s0 A G := by
  obtain ⟨Rx, hRx⟩ := win_log_SE Lq R cfg sJ0 decOut d0 o0 nE s0 A G
  have h := own_zeroInJS cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL (keySepS cfg)
    (h143S Lq hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.hw (sOfA Lq s0 A G) zD zT zT decNone
    (advSg Lq s0 A) G _ Rx hRx
  rw [advSg_log] at h
  exact h

/-- **The salted extraction at `ApSE`'s log is the one at the prover's own log.** -/
theorem jOpsS_winE (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (G : QB Lq → Dig) :
    jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
        cfg.domain hs hL ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).runLog G).2 (sOfA Lq s0 A G)
      = jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
        cfg.domain hs hL (A.runLog G).2 (sOfA Lq s0 A G) := by
  obtain ⟨Rx, hRx⟩ := win_log_SE Lq R cfg sJ0 decOut d0 o0 nE s0 A G
  have h := own_epxOpsS cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL (keySepS cfg)
    (h143S Lq hL20) cfg.hw (sOfA Lq s0 A G) zD zT zT decNone (advSg Lq s0 A) G _ Rx hRx 11 6 (2 ^ 11)
    (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)
  rw [advSg_log] at h
  exact h

/-- **The token words at `ApSE`'s log are `tokA`.** -/
theorem tokA_winE (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (G : QB Lq → Dig) (t : shieldS0.Tok) :
    jEpW (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
        (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key cfg.domain hs hL
        ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).runLog G).2 (sOfA Lq s0 A G)) t
      = tokA Lq hL20 R cfg hs hL s0 A G t := by
  rw [jOpsS_winE Lq hL20 R cfg hs hL sJ0 decOut d0 o0 nE s0 A G]
  rfl

/-- **IN-C's LogUp event at S, at `ApSE`** (the bundle's `lkIn`): `WinStL.EvStLkJ` at S's verifier, stage header `12`, the LogUp
predicate `SWLam.jcsi_ΛIG` at S's extractor and J's matrix reading, root position `9`, at the window prover. -/
def lkInSE (U : K) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (cIn : ℕ) (tl : List ℕ) (eI s2 : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op) :
    (QB Lq → Dig) → Prop := fun G =>
  EvStLkJ U (fun _ => false) cfg.key cfg.domain hs hL 0 (wRunJ cIn tl)
    (fun ch => (viDS cfg).bp (incCtx (viDS cfg).pub ch)) 15 12 (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) eI
    (jcsi_ΛIG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.P₀.statement.inp (viDS cfg).pub
      (shdEpad cfg.P₀.statement.inp) 12 (xJSS Lq hL20 R cfg U) 9) s2
    ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).bind (fun a => OC.ret (f a))) ops G

/-- **IN-C's union window's side event at S, at `ApSE`** (the bundle's `Xw (.inl .inSd)`): `SWStg.CbInXG` at S's extractor,
endpoint, closeness `ClA`, verifier and families at the prover's statement, S's schedule there. -/
def XinSdSE (U : K) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (n0 rH S : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op) : (QB Lq → Dig) → Prop := fun G =>
  CbInXG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key cfg.domain hs hL
    (ClA Lq hL20 R cfg hs hL s0 A) (viDS cfg) (pDS cfg) n0 41 rH S (xJSS Lq hL20 R cfg U)
    (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
    (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G))
    ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).bind (fun a => OC.ret (f a))) ops G

/-- The window prover's projected log is its own. -/
theorem wLog_ApSE (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) {β' : Type}
    (f : OutS → β') (G : QB Lq → Dig) :
    wLog ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).bind (fun a => OC.ret (f a))) G
      = ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).runLog G).2 :=
  cbW_runLog _ f G

include hhf in
/-- **`hcInSd` AT S, AT THE EXTENDED RUN PROVER `ApSE`.** At every oracle: an accepted run at S's families read at the prover's statement, the census
true of the bundle's matrix `XfS … (PreOCS kc)`, IN-C's relation `InSatA` refused and no IN-C LogUp event give the
union window's event at the window prover or the side event `XinSdS`. -/
theorem hcInSd_SE (hL64 : Lq < 2 ^ 64) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ)
    (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
      OC (QB Lq) Dig (Tr × List ZK60.B6b.TowerExec.SiteJ × ZK60.B6b.TowerExec.LaterP))
    (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    -- public facts
    (hPV : cfg.P₀.statement.inp.Valid) (hVV : cfg.P₀.statement.inp.V = 131072)
    (hEF : cfg.P₀.embeddingFold = embFoldL cfg.P₀.statement.inp)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core)
    -- parameters
    (n0 rH S eI : ℕ) (hn0 : n0 ≤ 32)
    -- the window system's
    (Ks : Option Dig → Prop) [DecidablePred Ks] {ι : Type} (st : ι → QB Lq) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (hk : Ks cfg.key) (off : Option Dig → UInt64)
    (hoff : off cfg.key = 0) (cIn : ℕ) (tl : List ℕ) (h64c : cIn + 1091 < 2 ^ 64)
    (hW : ∀ k, 0 < wRunJ cIn tl k) (hW64 : ∀ k, wRunJ cIn tl k ≤ 2 ^ 64)
    (s1 s2 emax : ℕ) (hs1 : s1 < 34) (h2 : s2 ≤ 34)
    {W β' : Type} {Wd : Wins W ι (ItF (fun _ => false) Ks Lq) (QB Lq) Dig OutS} (f : OutS → β')
    (ops : β' → List Op) (w : W)
    (hwd : IsStSDWin U (fun _ => false) Ks st cfg.key hk cfg.domain hs hL off 0 (wRunJ cIn tl) (P0S cfg) 15 12
      stgHostIn
      (sshΦICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (viDS cfg) n0 12 15 ogStage.lc
        ogStage.h ogStage.Q ogStage.e 41 rH (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
      sshDgI
      (stgFstICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (vdWin (viDS cfg)) n0 12 15
        ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S
        (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
      s1 emax Wd (ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A) f ops w)
    (chs : OutS → List (ι × List (ItF (fun _ => false) Ks Lq)))
    (hopsA : ∀ (G : QB Lq → Dig)
      (T : ZK60.J.RunTrace (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G) (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G) blocks (aSg (aProj s0 A) G)),
      ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops (((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).bind (fun a => OC.ret (f a))).run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest)
    (hsqA : ∀ G : QB Lq → Dig,
      sqN (ops (((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).bind (fun a => OC.ret (f a))).run G)) ≤ cIn + 822) :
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
      ¬ InSatA Lq hL20 R cfg hs hL (Exec.Block.Join.W16.piB K) s0 A (XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A) G →
      ¬ lkInSE Lq hL20 R cfg hs hL U sJ0 decOut d0 o0 nE s0 A cIn tl eI s2 f ops G →
      evWin (forestJ (fun _ => false) Ks Lq st hinj hst) (stepsF (fun _ => false) Ks Lq off (wRunJ cIn tl) hW hW64)
          Wd (ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A) chs w G
        ∨ XinSdSE Lq hL20 R cfg hhf hs hL U sJ0 decOut d0 o0 nE s0 A n0 rH S f ops G := by
  intro G hacc hcen hIn hlk
  have hcl : ClA Lq hL20 R cfg hs hL s0 A G := by
    by_contra h
    exact hIn (Or.inr h)
  -- the census at the covers' form (J7c-4: `SBX.hX_XfS`)
  have hX := hX_XfSE Lq hL20 R cfg hhf hs hL sJ0 decOut d0 o0 nE kc U s0 A G hacc
  have hcen' : CensusOK (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G)) (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A)) U jcsEv
      (jcXW (xJSS Lq hL20 R cfg U) (Exec.Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
        (ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A) (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
        (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G)) (aSg (aProj s0 A))) G := by
    intro T
    have h := hcen T
    rw [hX, jcXW_congr _ _ _ (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
      (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G)) _ G rfl rfl] at h
    exact h
  -- the decoded IN-C core is canonical (`hcan` at S's decoder)
  have hcanT : ∀ T : ZK60.J.RunTrace (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
      (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G) (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G) blocks (aSg (aProj s0 A) G),
      Block.CoreCanon T.inSeg.1.core := by
    intro T
    have e1 := iRL_decodeIn lrV2OC (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G T.raw0
      ((sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G).state T.tr0) ((sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G).pos T.tr0)
    exact hcan (sOfA Lq s0 A G) G _ _ _ _ (e1.symm.trans T.hdecIn)
  have h8 := RtSS_hdr Lq hL20 R cfg hhf (sOfA Lq s0 A G)
  have hacc' := runAcc_aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (sRS cfg (icsDS hL20 cfg))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg)
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A) blocks
    (aSg (aProj s0 A)) G hacc
  by_cases hrel : jcsInRel R (Exec.Block.Join.W16.piB K) jcsPix0 (tokA Lq hL20 R cfg hs hL s0 A)
      (XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A) G
  · -- the zero branch
    have hZ : ¬ ZA Lq hL20 R cfg hs hL s0 A G := fun h => hIn (Or.inl ⟨hrel, h⟩)
    have hZw : ¬ ZeroInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)
        cfg.key cfg.domain hs hL (sOfA Lq s0 A G)
        (wLog ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).bind (fun a => OC.ret (f a))) G) := by
      rw [wLog_ApSE]
      exact fun h => hZ ((zeroIn_winE Lq hL20 R cfg hs hL sJ0 decOut d0 o0 nE s0 A G).1 h)
    exact cbInSd_coverZSP (key := cfg.key) (domain := cfg.domain) (hs := hs) (hL := hL) (hL20 := hL20)
      (hL64 := hL64) (U := U) (hbij := hbij) (hU := hU) (tag := cfg.P₀.stageTag) (h64 := le64_of_le20S hL20)
      (hrS := shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) (xE := cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20))
      (Rp := cfg.P₀.statement) (P0 := P0S cfg) (Vi := viDS cfg) (p := pDS cfg) (cx0 := rcCx0)
      (Epad := shdEpad cfg.P₀.statement.inp) (n0 := n0) (rA := 41) (rH := rH) (S := S) (hrA := rfl)
      (xJ := xJSS Lq hL20 R cfg U)
      (E := sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (R := sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
      (B := sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (I := sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (BT := sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (JT := sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (l := blocks) (segs := aSg (aProj s0 A))
      (G := G) (hIv := SWTr.hIv_cfgS cfg (sOfA Lq s0 A G)) (Rt := RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G))
      (hw := cfg.hw) (s := sOfA Lq s0 A G) (hhdr := rfl) (hin := fun _ => rfl)
      (hm := hmI_S cfg) (hP := hP_S cfg) (hgt := hgt_S cfg hL20) (hgeomS := hgeomS_S cfg hL20) (hhost := hhost_S cfg)
      (h3 := h3_S cfg) (hd1 := hd1_S cfg) (hd2 := hd2_S cfg) (hN := hN_S cfg) (hN64 := hN64_S cfg)
      (hti := hti_S cfg) (hvoc := hvoc_S cfg) (htB := htB_S cfg) (hbIn := hbIn_S cfg) (hGb := hGb_S cfg)
      (hlt := hlt_S cfg) (hlt12 := hlt12_S cfg) (hlc := hlc_S cfg) (hbos := hbos_S cfg hPV) (hkap := hkap_S cfg hPV)
      (hns := hns_S cfg) (hVV := hVV) (hEmb := hEmb_S cfg U hU hPV hEF) (hvP := hvP_S cfg hVV) (hV := hV_S cfg hVV)
      (htok := htok_S cfg) (hcq := hcq_S cfg) (hep := hep_S cfg) (hpow := hpow_S cfg) (hlw8 := hlw8_S cfg)
      (hn0 := by rw [h8]; omega) (eI := eI) (Rk := fun _ => false) (Ks := Ks) (st := st) (hinj := hinj) (hst := hst)
      (hk := hk) (off := off) (hoff := hoff) (cIn := cIn) (tl := tl) (h64c := h64c) (hW := hW) (hW64 := hW64)
      (s1 := s1) (s2 := s2) (emax := emax) (hs1 := by rw [h8]; omega) (h2 := by rw [h8]; omega)
      (Cl := ClA Lq hL20 R cfg hs hL s0 A) (Ap := ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A) (f := f) (ops := ops) (w := w)
      (hwd := hwd) (chs := chs) (hcanT := hcanT) (hopsA := hopsA G) (hsqA := hsqA G) (hlabA := fun _ _ _ => rfl)
      hcl hacc' hcen' hZw hlk
  · -- the relation branch
    have hnot : ¬ jcsInRel cfg.P₀.statement (Exec.Block.Join.W16.piB K) jcsPix0 (tokA Lq hL20 R cfg hs hL s0 A)
        (jcXr (xJSS Lq hL20 R cfg U) (Exec.Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
          (wLog ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).bind (fun a => OC.ret (f a))))
          (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
          (aSg (aProj s0 A))) G := by
      intro h
      apply hrel
      unfold jcsInRel at h ⊢
      rw [cfg.hStmt₀, jcXr_wLog_bind] at h
      rw [hX, jcXW_congr _ _ _ (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G)) _ G rfl rfl]
      exact h
    exact cbInSd_coverTP (key := cfg.key) (domain := cfg.domain) (hs := hs) (hL := hL) (hL20 := hL20)
      (hL64 := hL64) (U := U) (hbij := hbij) (hU := hU) (xE := cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20))
      (Rp := cfg.P₀.statement) (hPV := hPV) (P0 := P0S cfg) (Vi := viDS cfg) (p := pDS cfg) (cx0 := rcCx0)
      (Epad := shdEpad cfg.P₀.statement.inp) (hE := shdEpad_hE cfg.P₀.statement.inp) (n0 := n0) (rA := 41)
      (rH := rH) (S := S) (hrA := rfl) (xJ := xJSS Lq hL20 R cfg U)
      (E := sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (R := sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
      (B := sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (I := sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (BT := sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (JT := sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (l := blocks) (segs := aSg (aProj s0 A))
      (G := G) (hIv := SWTr.hIv_cfgS cfg (sOfA Lq s0 A G)) (Rt := RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G))
      (hin := fun _ => rfl)
      (hm := hmI_S cfg) (hP := hP_S cfg) (hgt := hgt_S cfg hL20) (hgeomS := hgeomS_S cfg hL20) (hhost := hhost_S cfg)
      (h3 := h3_S cfg) (hd0 := hd0_S cfg) (hd1 := hd1_S cfg) (hd2 := hd2_S cfg) (hN := hN_S cfg) (hN64 := hN64_S cfg)
      (hti := hti_S cfg) (hvoc := hvoc_S cfg) (htB := htB_S cfg) (hbIn := hbIn_S cfg) (hGb := hGb_S cfg)
      (hlt := hlt_S cfg) (hlt12 := hlt12_S cfg) (hlc := hlc_S cfg) (hbos := hbos_S cfg hPV) (hkap := hkap_S cfg hPV)
      (hns := hns_S cfg) (hVV := hVV) (hEmb := hEmb_S cfg U hU hPV hEF) (hvP := hvP_S cfg hVV) (hV := hV_S cfg hVV)
      (htok := htok_S cfg) (hcq := hcq_S cfg) (hbosP := hbosP_S cfg) (hTP := hTP_S cfg) (hkP := hkP_S cfg)
      (hep := hep_S cfg) (hpow := hpow_S cfg) (hlw8 := hlw8_S cfg)
      (hn0 := by rw [h8]; omega) (eI := eI) (Rk := fun _ => false) (Ks := Ks) (st := st) (hinj := hinj) (hst := hst)
      (hk := hk) (off := off) (hoff := hoff) (cIn := cIn) (tl := tl) (h64c := h64c) (hW := hW) (hW64 := hW64)
      (s1 := s1) (s2 := s2) (emax := emax) (hs1 := by rw [h8]; omega) (h2 := by rw [h8]; omega)
      (epX := epSS Lq hL20 R cfg hs hL U)
      (XI := epUxVS (K := K) cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL 6
        (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20))
      (hepX := endpointClaimS_spec cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL
        (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) U)
      (hepL := fun _ hn => endpointClaimS_loc cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL
        (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) U hn)
      (tokX := tokA Lq hL20 R cfg hs hL s0 A) (Cl := ClA Lq hL20 R cfg hs hL s0 A)
      (Ap := ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A) (f := f) (ops := ops) (w := w)
      (hXIp := fun T rest hclG t hr hc => by
        rw [wLog_ApSE]
        exact (hXIS_at_pre0 (K := K) (tag := cfg.P₀.stageTag) (L := Lq) (h64 := le64_of_le20S hL20) (key := cfg.key)
          (domain := cfg.domain) (hs := hs) (hL := hL) (hrS := shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)
          (hw := cfg.hw) (s := sOfA Lq s0 A G) (lg := ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).runLog G).2)
          (Rt := RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (hhdr := rfl) (tailOps := rest) (G := G) (T := T)
          (hcl := (closeIn_winE Lq hL20 R cfg hs hL sJ0 decOut d0 o0 nE s0 A G).2 hclG) t hr hc).trans
          (congrArg (algebraMap GF K) (tokA_winE Lq hL20 R cfg hs hL sJ0 decOut d0 o0 nE s0 A G t)))
      (hwd := hwd) (chs := chs) (hcanT := hcanT) (hopsA := hopsA G) (hsqA := hsqA G) (hlabA := fun _ _ _ => rfl)
      hcl hacc' hcen' hnot hlk

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The absorb reader of the fixture: `1` reads as an absorb of `1`. -/
def nvAbs : ℕ → Option ℕ := fun y => if y = 1 then some 1 else none

/-- Premises (failure control): without an absorb of `1`, a tail absorbing `1` moves the cut (the shorter log's
absorb is load-bearing in `jcXW_ext`). Honest: a log absorbing `1` cuts the same with any tail. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ)
  premises _ := cutAt nvAbs 1 ([(0, 0)] ++ [(2, 0), (1, 0)]) ≠ cutAt nvAbs 1 [(0, 0)]
  honestAccepts t := cutAt nvAbs 1 ([(1, 0)] ++ t) = cutAt nvAbs 1 [(1, 0)]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[(1, 0)], by show cutAt nvAbs 1 ([(0, 0)] ++ [(2, 0), (1, 0)]) ≠ cutAt nvAbs 1 [(0, 0)]; decide, cutAt_append nvAbs 1 [(1, 0)] _ ⟨(1, 0), List.mem_singleton_self _, rfl⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWInSE
