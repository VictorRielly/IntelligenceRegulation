/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers), part 41: **`hcOutSd` AT S** (FINDING J7c-5 ruling (b):
the bundle's `OutSat := SWOutSat.OutSatVS`; FINDING J7c-6 option (a): the window at S's verifier family `voS cfg`).

* **`vd_clsHdr`**: on a transcript that starts with the code's header (`RunAbsHdr.clsHdrOps`), the reader `vdWout F` at
  any prefix longer than `6` is `F v` (absorb `6` is the one-byte verdict, `v < 256`);
* **`TrOS`**: S's run trace at the prover's statement, at the generic block tower (`laterChainR lrV2`, S's first rung
  `SBBr.firstS`, block parameters `SBInst.jpS`);
* **`XoutSdF`** (the bundle's `Xw (.inl .outSd)`, superseding `SWOutLS.XoutSdS`): `SWOutXSF.CbOutXF` at S's extractor
  `cxS`, verifier family `voS cfg` and the statement's verifier, S's families at the prover's statement;
* **`hcOutSd_S`**: an accepted run whose census holds at the bundle's matrix `XfS`, a refused `OutSatVS` and no OUT-C
  LogUp event `lkOutS` give the `.outSd` window's event or `XoutSdF` (`SWOutXSF.cbOutSd_coverSF` at S: the numbers
  from `SWNumO`, `hM`/`hgeom`/`hdecS`/`hfitB` from `SBPar`, `HOvO` from `OutShS.stagePub_outCS`, the read-back from the
  header, the refused relation through `SBX.hX_XfS` and `CBStg.cbX_ret`, the trace from `ZK60.J.accept_trace`).

Named inputs, none a conclusion: `hPv` (public: the statement's output data are valid), `hdecO` (S's OUT-C decoder
returns a canonical core of the stage's slot shape, the analog of `SWInCS.hcInSd_S`'s `hcan`), and the window system's
(`hwd : IsOutSDWin` at the statement-free objects, `hws`, `hwk`, per oracle and trace the operations' split `hopsO`,
`hfit`, `hnr`, `hN`), which the stage-window files (`WinS*`) supply.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the deployed fixture's verdict `1` the read-back at the code's header
is the statement's OUT-C verifier; failure control: the empty prefix reads verdict `0`, not `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutXSF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutLS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutSat
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWNumO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPar
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBBr
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBInst
import ZK60Formal.RunVerdictW
import ZK60Formal.JRunTrace
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSdS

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

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (RtSS_hdr)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsOutRel)

/-! ## 1. The verdict read-back at the code's header -/

section Vd

/-- **The read-back at a transcript that starts with the code's header**: absorb `6` is the one-byte verdict, so the
reader `vdWout F` at any prefix longer than `6` is `F v` (`v < 256`). -/
theorem vd_clsHdr (H : HIn → Dig) (t0 : Tr) (w : ClsHdrW) (r : Dig) (v : ℕ) (rest : List Op) (n0 : ℕ)
    (h6 : 6 < n0) (hv : v < 256) (F : ℕ → OutcV) :
    vdWout F ((opTrace H t0 (clsHdrOps w r v ++ rest)).take n0) = F v := by
  unfold vdWout
  have habs : Block.absAt ((opTrace H t0 (clsHdrOps w r v ++ rest)).take n0) 6 = some [UInt8.ofNat v] := by
    rw [ZK60.Exec.Link.absAt_take _ _ _ h6, Block.opTrace_append,
      ZK60.Exec.Link.absAt_append_left _ _ _ (by rw [Block.opTrace_length, clsHdrOps_length]; decide)]
    exact rs_absAt_opTrace H t0 _ 6 abLabVer [UInt8.ofNat v] rfl
  rw [vdByte_eq _ v habs hv]

end Vd

/-! ## 2. The side event and `hcOutSd` at S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **S's run trace at the prover's statement**, at the generic block tower (`laterChainR lrV2`, S's first rung). -/
abbrev TrOS (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (G : QB Lq → Dig) : Type :=
  JTraceG (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
    (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (jpS cfg (sOfA Lq s0 A G)) (laterChainR lrV2) (cfg.pubAt (sOfA Lq s0 A G)).tags
    (jCfgV2 (cfg.pubAt (sOfA Lq s0 A G)).blockKey (cfg.pubAt (sOfA Lq s0 A G)).nttLog)
    (fun H => firstS lrV2 H (cfg.pubAt (sOfA Lq s0 A G))) blocks (aSg (aProj s0 A)) G

/-- **OUT-C's union window side event at S** (the bundle's `Xw (.inl .outSd)`, FINDING J7c-6): `CbOutXF` at S's
extractor, S's verifier family `voS cfg` and the statement's verifier, S's families at the prover's statement. -/
def XoutSdF (U : K) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (n0 rH S hdrO : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op) : (QB Lq → Dig) → Prop := fun G =>
  CbOutXF U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.key cfg.domain hs hL (viDS cfg) (pDS cfg)
    (voS cfg) (voS cfg (sOfA Lq s0 A G).verdict) n0 76 rH S hdrO (xJSS Lq hL20 R cfg U)
    (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
    (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G))
    ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))) ops G

/-- **`hcOutSd` AT S** (FINDING J7c-5 ruling (b), FINDING J7c-6 option (a)): on every accepted run at the prover's
statement whose census holds at the bundle's matrix, a refused `OutSatVS` without OUT-C's LogUp event `lkOutS` gives the
`.outSd` window's event or the side event `XoutSdF`. The window (`hwd`, `hws`, `hwk`) is statement-free: define
polynomial `sshΦOG … (voS cfg) …`, slot polynomial `stgFstOG … (vdWout (voS cfg)) …`, root position `9`. -/
theorem hcOutSd_S (hL64 : Lq < 2 ^ 64) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
    (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
      OC (QB Lq) Dig (Tr × List ZK60.B6b.TowerExec.SiteJ × ZK60.B6b.TowerExec.LaterP))
    (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    -- public facts
    (hPv : cfg.P₀.statement.out.Valid)
    (hdecO : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) (raw : List UInt8) (a c : Dig) (y : StageSeg × List UInt8 × Dig),
      (sRS cfg (icsDS hL20 cfg) s G).decodeOut raw a c = some y →
        Block.CoreCanon y.1.core ∧ StageFS.SlotsShape (voS cfg s.verdict).bp.geom y.1.core)
    -- parameters
    (n0 rH S e : ℕ) (h6 : 6 < n0)
    -- the window system's
    (Ks : Option Dig → Prop) [DecidablePred Ks] {ι : Type} (st : ι → QB Lq) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (hk : Ks cfg.key) (off : Option Dig → UInt64)
    (hoff : off cfg.key = 0) (cIn gO : ℕ) (tl : List ℕ)
    (hW : ∀ k, 0 < wRunJ cIn (List.replicate gO 1 ++ tl) k)
    (hW64 : ∀ k, wRunJ cIn (List.replicate gO 1 ++ tl) k ≤ 2 ^ 64) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (hdrO sH sI sB sL N emax : ℕ) (hs1 : sI ≤ hdrO + (7 + 2)) (hs2 : sL ≤ hdrO + (7 + 2)) (hsBI : sB ≤ sI)
    (hn0 : n0 ≤ hdrO + 8)
    (hws : ∀ sx ∈ stgDefsV (P0OS cfg) 2 hdrO (Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
      (sshΦOG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0OS cfg) (voS cfg) n0 hdrO ogStage.lc
        ogStage.h ogStage.Q ogStage.e 76 rH (jCsIOO U jcsEv (xJSS Lq hL20 R cfg U) 9)) sshDgO, sI < sx.a)
    (hwk : ∀ k < (P0OS cfg).geom.slots.length, sI < stgDefPos (P0OS cfg) 2 hdrO k + ((P0OS cfg).draws k + 3))
    {W β' : Type} {Wd : Wins W ι (ItF (fun _ => false) Ks Lq) (QB Lq) Dig OutS} (f : OutS → β')
    (ops : β' → List Op) (w : W)
    (hwd : IsOutSDWin U (fun _ => false) Ks st cfg.key hk cfg.domain hs hL off 0
      (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64 (P0OS cfg) 2 hdrO (stgHostOut (P0OS cfg))
      (sshΦOG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0OS cfg) (voS cfg) n0 hdrO ogStage.lc
        ogStage.h ogStage.Q ogStage.e 76 rH (jCsIOO U jcsEv (xJSS Lq hL20 R cfg U) 9))
      sshDgO
      (stgFstOG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0OS cfg) (vdWout (voS cfg)) n0 hdrO
        ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv (xJSS Lq hL20 R cfg U) 9))
      sH sI N emax Wd (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f ops w)
    (chs : OutS → List (ι × List (ItF (fun _ => false) Ks Lq)))
    -- per oracle and trace: the window prover's operations are the run's through OUT-C, then a tail
    (hopsO : ∀ (G : QB Lq → Dig) (T : TrOS Lq hL20 R cfg s0 A G),
      ∃ (P0ops : List Op) (bs : List BSh) (rest : List Op), (∀ op ∈ rest, op.len ≤ Lq)
        ∧ preOpsG (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T blocks
          = P0ops ++ bs.flatMap (BSh.ops 23)
        ∧ Link.sqN P0ops = cIn ∧ bs.length = 26 ∧ BsJ bs
        ∧ (preOpsG (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T blocks).length + 2 = hdrO
        ∧ sB = (P0ops ++ bs.flatMap (BSh.ops 23)).length ∧ sH = (zhOut P0ops bs).length + (sI - sB)
        ∧ ops (OC.run G ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind fun a => OC.ret (f a)))
          = preOpsG (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T blocks
            ++ rtOutcFrame (voS cfg (sOfA Lq s0 A G).verdict).stageIndex
              (voS cfg (sOfA Lq s0 A G).verdict).pub.wDigest
            ++ StageFS.stageRootOps (voS cfg (sOfA Lq s0 A G).verdict).bp T.outSeg.core 2
            ++ Block.fullOps (voS cfg (sOfA Lq s0 A G).verdict).bp 0 T.outSeg.core.slots ++ rest
        ∧ Link.sqN (rtOutcFrame (voS cfg (sOfA Lq s0 A G).verdict).stageIndex
              (voS cfg (sOfA Lq s0 A G).verdict).pub.wDigest
            ++ StageFS.stageRootOps (voS cfg (sOfA Lq s0 A G).verdict).bp T.outSeg.core 2
            ++ Block.fullOps (voS cfg (sOfA Lq s0 A G).verdict).bp 0 T.outSeg.core.slots ++ rest) ≤ gO)
    (hfit : ∀ G : QB Lq → Dig, ∀ op ∈ ops (f (OC.run G (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A))), op.len ≤ Lq)
    (hnr : ∀ G : QB Lq → Dig, ∀ t ∈ opItems 0 (ops (f (OC.run G (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A)))),
      ¬ rekeyShaped (fun _ => false) t)
    (hN : ∀ G : QB Lq → Dig, ((liftF (fun _ => false) Ks Lq cfg.key hk (Link.stpHeads 0
      (parseR (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0))
        (ops (f (OC.run G (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A))))))).flatMap
        (stepsF (fun _ => false) Ks Lq off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64).items).length ≤ N) :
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
      ¬ lkOutS Lq hL20 R cfg hs hL U sJ0 decOut d0 o0 s0 A hdrO e sL f ops G →
      evWin (forestJ (fun _ => false) Ks Lq st hinj hst)
          (stepsF (fun _ => false) Ks Lq off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64)
          Wd (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) chs w G
        ∨ XoutSdF Lq hL20 R cfg hhf hs hL U sJ0 decOut d0 o0 s0 A n0 rH S hdrO f ops G := by
  intro G hacc hcen hO hlk
  obtain ⟨hb, hnA⟩ := not_outSatVS Lq R (Exec.Block.Join.W16.piB K) s0 A _ G hO
  -- the census at the covers' form (J7c-4: `SBX.hX_XfS`)
  have hX := hX_XfS Lq hL20 cfg sJ0 decOut d0 o0 hhf kc U s0 A hs hL G hacc
  have hcen' : CensusOK (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G)) (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A)) U jcsEv
      (jcXW (xJSS Lq hL20 R cfg U) (Exec.Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
        (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
        (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G)) (aSg (aProj s0 A))) G := by
    intro T
    have h := hcen T
    rw [hX, jcXW_congr _ _ _ (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
      (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G)) _ G rfl rfl] at h
    exact h
  -- the refused relation at the covers' form
  have hnot : ¬ jcsOutRel cfg.P₀.statement (Exec.Block.Join.W16.piB K) jcsPix0 (sOfA Lq s0 A G).verdict
      (jcXr (xJSS Lq hL20 R cfg U) (Exec.Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
        (wLog ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind fun a => OC.ret (f a)))
        (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
        (aSg (aProj s0 A))) G := by
    rw [cbX_ret, cfg.hStmt₀]
    intro h
    apply hnA
    show jcsOutRel R (Exec.Block.Join.W16.piB K) jcsPix0 (sOfA Lq s0 A G).verdict
      (XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A) G
    unfold jcsOutRel at h ⊢
    rw [hX, jcXW_congr _ _ _ (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
      (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G)) _ G rfl rfl]
    exact h
  have hacc' := runAcc_aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (sRS cfg (icsDS hL20 cfg))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg)
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A) blocks
    (aSg (aProj s0 A)) G hacc
  -- a trace of the accepted run at the generic block tower
  obtain ⟨T⟩ : Nonempty (TrOS Lq hL20 R cfg s0 A G) := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc'
  obtain ⟨P0ops, bs, rest, hrest, hP0ops, hP0sq, hbsLen, hbs, hOh, hsB, hsH, hops, hpostSq⟩ := hopsO G T
  obtain ⟨more, hmore⟩ := preOpsG_bindPre (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T blocks
  have h8 := RtSS_hdr Lq hL20 R cfg hhf (sOfA Lq s0 A G)
  have hpl : (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hdr.length
      ≤ (preOpsG (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T blocks).length := by
    rw [hmore]
    simp only [SWTr.bindPreT, List.length_append]
    omega
  have hpos8 : (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).rootPos < hdrO + 8 := by
    unfold JRt.rootPos
    omega
  -- the verdict read back from the window prover's transcript (the header's absorb `6`)
  have hVd : vdWout (voS cfg) ((opTrace (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
      (ops (OC.run G ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind fun a => OC.ret (f a))))).take n0)
      = voS cfg (sOfA Lq s0 A G).verdict := by
    rw [hops, hmore]
    simp only [SWTr.bindPreT, List.append_assoc]
    exact vd_clsHdr (liftH G) _ (cfg.hw (sOfA Lq s0 A G).hdr) (sOfA Lq s0 A G).inRoot (sOfA Lq s0 A G).verdict _ n0
      h6 (by omega) (voS cfg)
  have hdc := hdecO (sOfA Lq s0 A G) G T.rawO _ _ _ T.hdecOut
  exact cbOutSd_coverSF (U := U) (xE := cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (hbij := hbij) (hU := hU)
    (key := cfg.key) (domain := cfg.domain) (hs := hs) (hL := hL) (hL20 := hL20) (hL64 := hL64) (O := oPubS cfg)
    (P0 := P0OS cfg) (Vi := viDS cfg) (p := pDS cfg) (F := voS cfg) (Vo := voS cfg (sOfA Lq s0 A G).verdict)
    (b := (sOfA Lq s0 A G).verdict) (n0 := n0) (rA := 76) (rH := rH) (S := S) (e := e) (xJ := xJSS Lq hL20 R cfg U)
    (hrA := rfl) (hP := hP_O cfg _) (hgt := hgt_O cfg _) (hgeomO := hgeomO_O cfg _) (h7 := h7_O cfg)
    (hN0 := hN0_O cfg) (hN64 := hN64_O cfg) (hhost := hhost_O cfg _) (hGb := hGb_O cfg _) (hOL := hOL_O cfg _)
    (hllo := hllo_O cfg _) (hldo := hldo_O cfg _) (hltab := hltab_O cfg _) (hdB := hdB_O cfg _)
    (hlift := hlift_O cfg _) (htB := htB_O cfg _) (hbo := hbo_O cfg _) (hdPad := hdPad_O cfg _) (hlt := hlt_O cfg _)
    (hlt12 := hlt12_O cfg _) (hlc := hlc_O cfg _) (hOllo := hOllo_O cfg) (hOldo := hOldo_O cfg)
    (hOltab := hOltab_O cfg) (hOlt := hOlt_O cfg) (Rp := cfg.P₀.statement) (hPv := hPv) (hb := hb) (hFb := rfl)
    (hverd := hverd_O cfg _) (hrowR := hrowR_O cfg _) (hcc := hcc_O cfg _) (hlim := hlim_O cfg _)
    (hdd := hdd_O cfg _) (hwl := hwl_O cfg _) (hwD := hwD_O cfg _) (hg0 := hg0_O cfg _) (hcn := hcn_O cfg _)
    (htn := htn_O cfg _) (hceps := hceps_O cfg _)
    (E := sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (R := sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
    (I := sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (JT := sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (J := jpS cfg (sOfA Lq s0 A G))
    (LC := laterChainR lrV2) (tags := (cfg.pubAt (sOfA Lq s0 A G)).tags)
    (cfg := jCfgV2 (cfg.pubAt (sOfA Lq s0 A G)).blockKey (cfg.pubAt (sOfA Lq s0 A G)).nttLog)
    (fH := fun H => firstS lrV2 H (cfg.pubAt (sOfA Lq s0 A G))) (l := blocks) (segs := aSg (aProj s0 A))
    (hOv := fun G' _ _ _ _ _ h => OutShS.stagePub_outCS (H := liftH G') (V := cfg.pubAt (sOfA Lq s0 A G)) h)
    (Rt := RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (mS := fun _ => 23) (hM := jpS_hM cfg (sOfA Lq s0 A G))
    (hgeom := jpS_hgeom cfg (sOfA Lq s0 A G))
    (hdecS := fun G' k raw b' p' fr fin h => sRS_hdecS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) (sOfA Lq s0 A G) G' k
      raw b' p' fr fin h)
    (hgeomL := hgeomL_O cfg hL20 _) (Rk := fun _ => false) (Ks := Ks) (st := st) (hinj := hinj) (hst := hst)
    (hk := hk) (off := off) (hoff := hoff) (cIn := cIn) (gO := gO) (tl := tl) (hW := hW) (hW64 := hW64)
    (hdrO := hdrO) (sH := sH) (sI := sI) (sB := sB) (sL := sL) (N := N) (emax := emax) (hs1 := hs1) (hs2 := hs2)
    (hn0 := hn0) (hpos8 := hpos8) (hws := hws) (hwk := hwk) (Ap := ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) (f := f)
    (ops := ops) (w := w) (hwd := hwd) (chs := chs) (G := G) (T := T)
    (hfitB := fun j hj => sRS_hfitB cfg (icsDS hL20 cfg) hL20 (sOfA Lq s0 A G) (sOfA Lq s0 A G) G _ _ _ _ _
      (T.blk j hj))
    (hcanO := hdc.1) (hshO := hdc.2) (P0ops := P0ops) (bs := bs) (rest := rest) (hP0ops := hP0ops)
    (hP0sq := hP0sq) (hbsLen := hbsLen) (hbs := hbs) (hrest := hrest) (hO := hOh) (hsB := hsB) (hsBI := hsBI)
    (hsH := hsH) (hops := hops) (hVd := hVd) (hpostSq := hpostSq) (h64c := h64c) (hfitAll := hfit G)
    (hlab := fun _ _ _ => rfl) (hnr := hnr G) (hN := hN G) (hacc := hacc') (hcen := hcen') (hnot := hnot)
    (hnl := hlk)

end AtS

/-! ## 3. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)

/-- Premises (failure control): the empty prefix reads verdict `0`, not `1`. Honest: at a statement of verdict below
`256` (the fixture's is `1`), the read-back at the code's header is S's OUT-C verifier at that verdict. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises _ := vdByte ([] : List (TItem × Dig)) ≠ 1
  honestAccepts s := s.verdict < 256 → ∀ (w : ClsHdrW) (r : Dig) (H : HIn → Dig) (t0 : Tr) (rest : List Op),
    vdWout (OutShS.voS fxCfgS) ((opTrace H t0 (clsHdrOps w r s.verdict ++ rest)).take 7)
      = OutShS.voS fxCfgS s.verdict

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 1⟩, by show vdByte ([] : List (TItem × Dig)) ≠ 1; unfold vdByte Block.absAt; simp,
    fun hv w r H t0 rest => vd_clsHdr H t0 w r _ rest 7 (by norm_num) hv _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSdS
