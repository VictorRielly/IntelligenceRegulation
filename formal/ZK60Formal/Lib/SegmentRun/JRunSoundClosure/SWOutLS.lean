/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers), part 39: **`hcOutLk` AT S** and the bundle's OUT-C objects at
S: its LogUp event `lkOut` and the `.outSd` window's side event.

* **`lkOutS`** (the bundle's `lkOut`): `WinStL.EvStLkJ` at the window prover `SWInCS.ApSS`, the statement's OUT-C
  verifier `OutShS.voS cfg s.verdict` (`s := FinalSJ.sOfA … G`, the prover's statement), `m = 2`, stage header `hdrO`,
  the LogUp predicate `SWOutA.shd_ΛOG` at S's extractor `cxS` and the verdict-free public data `OutShS.oPubS cfg`, start
  `sL`;
* **`XoutSdS`** (the bundle's `Xw (.inl .outSd)`): `SWOutX.CbOutXG` at S's extractor, verifiers and families at the
  prover's statement, S's schedule `SWInCS.RtSS` there, and the statement's OUT-C verifier;
* **`hcOutLk_S`**: `lkOutS` gives the OUT-C LogUp window's event (`CBOutS.cbOutLk_coverS`, generic in `Λ`; no side
  event, so `Xw (.inl .outLk)` may be empty).

Named inputs of `hcOutLk_S`, none a conclusion, all the window system's (the window lane's): `hw : CBOut.IsOutLkWin` at
S's objects (`m = 2`, header `hdrO`, `Λ` as above, run rule `wRunJ cIn (1^gO ++ tl)`, offset `0`), its start
`sL < hdrO + 4`, and per oracle the operations' split `hopsO` (prefix of `cIn` squeezes, 26 block shapes `BsJ`, a tail of
at most `gO` squeezes, `sB = |prefix ++ blocks| ≤ sL`, head count `sH = |zhOut| + (sL − sB)`), `hfit`, `hnr`, `hN`.

The LogUp window is verdict-free (its arguments do not read the statement), so FINDING J7c-6 does not touch it.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the start arithmetic (`hdrO + 1` meets `sB ≤ sL < hdrO + 4` and the head
count at `hdrO = sB + 2`), and the side event's core `CbOutXG` is empty at a prover with no operations at S's deployed
configuration and the statement's OUT-C verifier; control: a start before `sB` has no head count.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWInCS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutXS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutShS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutLS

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutX (CbOutXG cbOutXG_nil)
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

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **OUT-C's LogUp event at S** (the bundle's `lkOut`). -/
def lkOutS (U : K) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (hdrO e sL : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op) : (QB Lq → Dig) → Prop := fun G =>
  EvStLkJ U (fun _ => false) cfg.key cfg.domain hs hL 0 W1 (fun _ => (voS cfg (sOfA Lq s0 A G).verdict).bp) 2 hdrO
    OutcV.bga e (shd_ΛOG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (oPubS cfg) hdrO) sL
    ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))) ops G

/-- **OUT-C's union window side event at S** (the bundle's `Xw (.inl .outSd)`). -/
def XoutSdS (U : K) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (n0 rH S hdrO : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op) : (QB Lq → Dig) → Prop := fun G =>
  CbOutXG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.key cfg.domain hs hL (viDS cfg) (pDS cfg)
    (voS cfg (sOfA Lq s0 A G).verdict) n0 76 rH S hdrO (xJSS Lq hL20 R cfg U)
    (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
    (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G))
    ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))) ops G

/-- **`hcOutLk` AT S**: OUT-C's LogUp event at the window prover gives the OUT-C LogUp window's event. -/
theorem hcOutLk_S (hL64 : Lq < 2 ^ 64) (U : K) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (Ks : Option Dig → Prop) [DecidablePred Ks] {ι : Type} (st : ι → QB Lq) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (hk : Ks cfg.key) (off : Option Dig → UInt64)
    (hoff : off cfg.key = 0) (cIn gO : ℕ) (tl : List ℕ)
    (hW : ∀ k, 0 < wRunJ cIn (List.replicate gO 1 ++ tl) k)
    (hW64 : ∀ k, wRunJ cIn (List.replicate gO 1 ++ tl) k ≤ 2 ^ 64) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (hdrO e sH sL sB N emax : ℕ) (hws : sL < hdrO + 4) (hsBI : sB ≤ sL)
    {W β' : Type} {Wd : Wins W ι (ItF (fun _ => false) Ks Lq) (QB Lq) Dig OutS} (f : OutS → β')
    (ops : β' → List Op) (w : W)
    (hw : IsOutLkWin U (fun _ => false) Ks st cfg.key hk cfg.domain hs hL off 0
      (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64 2 hdrO e
      (shd_ΛOG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (oPubS cfg) hdrO) sH sL N emax Wd
      (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f ops w)
    (chs : OutS → List (ι × List (ItF (fun _ => false) Ks Lq)))
    (hopsO : ∀ G : QB Lq → Dig, ∃ (P0 : List Op) (bs : List BSh) (post : List Op),
      Link.sqN P0 = cIn ∧ bs.length = 26 ∧ BsJ bs ∧ Link.sqN post ≤ gO
        ∧ sB = (P0 ++ bs.flatMap (BSh.ops 23)).length ∧ sH = (zhOut P0 bs).length + (sL - sB)
        ∧ ops (f (OC.run G (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A))) = P0 ++ bs.flatMap (BSh.ops 23) ++ post)
    (hfit : ∀ G : QB Lq → Dig, ∀ op ∈ ops (f (OC.run G (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A))), op.len ≤ Lq)
    (hnr : ∀ G : QB Lq → Dig, ∀ t ∈ opItems 0 (ops (f (OC.run G (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A)))),
      ¬ rekeyShaped (fun _ => false) t)
    (hN : ∀ G : QB Lq → Dig, ((liftF (fun _ => false) Ks Lq cfg.key hk (Link.stpHeads 0
      (parseR (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0))
        (ops (f (OC.run G (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A))))))).flatMap
        (stepsF (fun _ => false) Ks Lq off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64).items).length ≤ N) :
    ∀ G : QB Lq → Dig, lkOutS Lq hL20 R cfg hs hL U sJ0 decOut d0 o0 s0 A hdrO e sL f ops G →
      evWin (forestJ (fun _ => false) Ks Lq st hinj hst)
        (stepsF (fun _ => false) Ks Lq off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64)
        Wd (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) chs w G := by
  intro G hlk
  obtain ⟨P0, bs, post, hP0, hbsLen, hbs, hpostSq, hsB, hsH, hopsEq⟩ := hopsO G
  exact (cbOutLk_coverS hL64 U (fun _ => false) Ks st hinj hst cfg.key hk cfg.domain hs hL off hoff cIn gO tl hW hW64
    (fun _ => (voS cfg (sOfA Lq s0 A G).verdict).bp) 2 hdrO OutcV.bga e
    (shd_ΛOG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (oPubS cfg) hdrO) sH sL sB N emax hws
    (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f ops w hw chs (fun _ => False) G P0 bs post hP0 hbsLen hbs hpostSq h64c
    hsB hsBI hsH hopsEq (hfit G) (hnr G) (hN G) hlk).resolve_right id

end AtS

/-! ## Non-vacuity -/

section NonVacS

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)

/-- Premises: the start arithmetic at a header length `hdrO = sB + 2` (the LogUp start `hdrO + 1` meets `sB ≤ sL <
hdrO + 4` and the head count). Honest: at S's salted extractor the side event's core `CbOutXG` is empty at a prover
with no operations, at S's verifiers and the statement's OUT-C verifier; control: a start before `sB` has no head
count. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises _ := ∀ sB hdrO : ℕ, sB + 2 = hdrO → sB ≤ hdrO + 1 ∧ hdrO + 1 < hdrO + 4 ∧ sB + (hdrO + 1 - sB) = hdrO + 1
  honestAccepts s := (∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
      (hL : (startMsg domain).length ≤ 2 ^ 20)
      (E : (QB (2 ^ 20) → Dig) → Entry (jSig Unit (List UInt8) (JInSeg (viDS fxCfgS) (pDS fxCfgS)) StageSeg Unit Unit Unit))
      (R : (QB (2 ^ 20) → Dig) → RunSteps (jSig Unit (List UInt8) (JInSeg (viDS fxCfgS) (pDS fxCfgS)) StageSeg Unit Unit Unit))
      (B : (QB (2 ^ 20) → Dig) → BlockSteps (jSig Unit (List UInt8) (JInSeg (viDS fxCfgS) (pDS fxCfgS)) StageSeg Unit Unit Unit))
      (I : (QB (2 ^ 20) → Dig) → StageSteps (jSig Unit (List UInt8) (JInSeg (viDS fxCfgS) (pDS fxCfgS)) StageSeg Unit Unit Unit))
      (BT : (QB (2 ^ 20) → Dig) → ZK60.B6b.BlockTowerIface Tr (Unit × Dig × List Fp2 × Tr) Dig (Unit × List Fp2 × List Fp2)
        (List UInt8))
      (JT : (QB (2 ^ 20) → Dig) → ZK60.B6b.TowerIface Tr (Unit × Dig × List Fp2 × Tr) Dig Unit Unit)
      (segs : (QB (2 ^ 20) → Dig) → List (List UInt8)) (Rt : JRt none domain (2 ^ 20) E R I) (G : QB (2 ^ 20) → Dig),
      ¬ CbOutXG (0 : GF) (cxS fxCfgS.P₀.stageTag (2 ^ 20) (by norm_num)) none domain hs hL (viDS fxCfgS) (pDS fxCfgS)
        (voS fxCfgS s.verdict) 0 76 0 8 0 (fun _ _ _ => 0) E R B I BT JT 26 segs Rt
        (OC.ret () : OC (QB (2 ^ 20)) Dig Unit) (fun _ => []) G)
    ∧ ¬ ((10 : ℕ) + (8 - 10) = 8)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 1⟩, fun _ _ h => by omega,
    fun domain hs hL E R B I BT JT segs Rt G => cbOutXG_nil _ _ none domain hs hL _ _ _ 0 76 0 8 0 _ E R B I BT JT 26
      segs Rt _ G,
    by decide⟩

end NonVacS

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutLS
