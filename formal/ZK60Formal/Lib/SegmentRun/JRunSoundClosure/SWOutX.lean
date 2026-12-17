/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers), part 36: **OUT-C's side cover under the run rule at the
generic block tower** (`CBOut.cbOutSd_cover`'s twin) and **OUT-C's union window side event at an extractor**
(`CBOpen.CbOutX`'s twin).

* **`CbOutXG`**: the run accepts at the families `E R B I BT JT`, J's census is true of the matrix read from the window
  prover's log, and OUT-C's opening failure `SWOutF.StOutOpenFailG` at the extractor `xE` holds at the prover's log and
  transcript (at S: the bundle's `Xw (.inl .outSd)`, with `xE := cxS`);
* **`cbOutSd_coverT`**: `CBOut.cbOutSd_cover` with `SWOutCv`'s replacements (trace `SBTrace.JTraceG`, `preOpsG`,
  `jBlkOpsG`, `hM : MaskOps J mS`, stage family `I` with `hOv : SWOutRd.HOvO I Vo`, extractor `xE`): a refused
  `jcsOutRel` (verdict `b ≤ 1`, premise `hb`) without OUT-C's LogUp window event gives the `.outSd` window's event or
  `CbOutXG`. The window plumbing is v1's, unchanged (`CBOut.IsOutSDWin`, `outF_ev`, `out_parse_eq`).

OUT-C's LogUp cover needs no twin: `CBOut.cbOutLk_cover` is generic in the LogUp predicate `Λ` (at S
`SWOutA.shd_ΛOG` at `cxS`).

Premises: the original's, with `hOv` added and `hPm` replaced by `hM`; none carries a conclusion. Non-vacuity
(`nonVacuitySpec`, `nonVacuity`): `CbOutXG` is empty at a prover that asks no query and has no operations (OUT-C's
opening facts hold at the empty transcript); failure control: a refusing OUT-C step is no accepted step.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutCv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBOut
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutX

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

/-! ## 1. The side event -/

section Side

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **OUT-C's union window side event at an extractor** (`CBOpen.CbOutX` at `xE` and any run families). -/
def CbOutXG (U : K) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Vi : IncV) (p : RtPart) (Vo : OutcV) (n0 rA rH S hdrO : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (B : (QB L → Dig) → BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2)
      (List UInt8))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8)) (Rt : JRt key domain L E R I)
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) (G : QB L → Dig) : Prop :=
  RunAcc E R B I BT JT l segs G
    ∧ CensusOK E R B I BT JT l segs U jcsEv (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G
    ∧ StOutOpenFailG U xE key domain hs hL Vo n0 hdrO rA rH S (jCsIOO U jcsEv xJ Rt.rootPos) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))

/-- At a prover with no operations OUT-C's opening facts hold at the empty transcript, so the side event is empty. -/
theorem cbOutXG_nil (U : K) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Vi : IncV) (p : RtPart) (Vo : OutcV) (n0 rA rH S hdrO : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (B : (QB L → Dig) → BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2)
      (List UInt8))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8)) (Rt : JRt key domain L E R I)
    {β : Type} (A : OC (QB L) Dig β) (G : QB L → Dig) :
    ¬ CbOutXG U xE key domain hs hL Vi p Vo n0 rA rH S hdrO xJ E R B I BT JT l segs Rt A (fun _ => []) G := by
  rintro ⟨-, -, hf⟩
  apply hf
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> intro hdr core ch rs hrd <;>
    exact absurd hrd (ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv.jcsoe_noRd key domain _ _ _ _ G hdr core ch rs)

end Side

/-! ## 2. The cover -/

section Cover

/-- **`hcOutSd`: OUT-C's slots/define window cover under `wRunJ` (into `.outSd ∨ CbOutXG`).** -/
theorem cbOutSd_coverT {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K]
    {L : ℕ} {SrcC FP Blk WideClaims JointProof : Type}
    (U : K) (xE : ColEx L) (hbij : Function.Bijective (ZK60.Hiding.fp2 U))
    (hU : U ^ 2 = (algebraMap GF K) 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (O : OutcPub) (P0 : BlockParams) (Vi : IncV) (p : RtPart) (Vo : OutcV) (b n0 rA rH S e : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (hrA : rA = 76)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k < Vo.bp.geom.slots.length, 1 ≤ (slotShape Vo.bp k).2.2) (h7 : 7 < P0.geom.slots.length)
    (hN0 : ∀ k < P0.geom.slots.length, 0 < stgN P0 k ∧ stgN P0 k * (slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k < P0.geom.slots.length, stgN P0 k < 64)
    (hhost : ∀ k hist dr df, Vo.bp.define k hist dr = Except.ok df →
      df.hosted = List.map (fun x => (x.1, dr.getD x.2 Fp2.zero)) (stgHostOut P0 k))
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hllo : Vo.pub.llo = 12)
    (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hdB : Vo.pub.dBits = 12) (hlift : Vo.pub.lift = 0)
    (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19) (hdPad : Vo.pub.dPad = 4096)
    (hlt : Vo.pub.lt ≤ Link.ogStage.lc) (hlt12 : Vo.pub.lt = 12) (hlc : 0 < Vo.bp.logCols)
    (hOllo : O.llo = 12) (hOldo : O.ldo = 12) (hOltab : O.ltab = 12) (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (hPv : Rp.out.Valid) (hb : b ≤ 1)
    (hverd : Vo.pub.verdict = b) (hrowR : Vo.pub.verdictRow = ↑Rp.row) (hcc : Vo.pub.c = Rp.out.c)
    (hlim : Vo.pub.limbs = Rp.out.limbs) (hdd : Vo.pub.d = ZK60.RunShape.Shield.shieldS0.d)
    (hwl : ZK60.RunShape.Shield.shieldS0.d ≤ Vo.pub.wDelta.length)
    (hwD : ∀ i : Fin ZK60.RunShape.Shield.shieldS0.d, Vo.pub.wDelta.getD ↑i 0 = Rp.out.wΔ i)
    (hg0 : Rp.out.g0 = Vo.pub.g0) (hcn : Rp.out.cn = Vo.pub.cn) (htn : Rp.out.tn = Vo.pub.tn)
    (hceps : Vo.pub.ceps = Rp.out.ceps)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → ZK60.J.Blk.JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : ZK60.B6b.TowerExec.Role → MTag}
    {cfg : ZK60.B6b.TowerExec.BlockCfg} {fH : (HIn → Dig) → SrcC → ZK60.B6b.TowerExec.FirstBlock FP}
    {l : ℕ} {segs : (QB L → Dig) → List (List UInt8)}
    (hOv : HOvO I Vo) (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (hM : MaskOps J mS)
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ G k raw b' p' fr fin, (R G).decodeFrame k raw b' p' = some (fr, fin) →
      fr.1.slots.length = (J k).P.geom.slots.length ∧
        ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (hgeomL : ∀ k < Vo.bp.geom.slots.length,
      56 + 16 * ((slotShape Vo.bp k).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms Vo.bp k ≤ L)
    (Rk : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {ι : Type}
    (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hk : Ks key) (off : Option Dig → UInt64) (hoff : off key = 0)
    (cIn gO : ℕ) (tl : List ℕ)
    (hW : ∀ k, 0 < wRunJ cIn (List.replicate gO 1 ++ tl) k)
    (hW64 : ∀ k, wRunJ cIn (List.replicate gO 1 ++ tl) k ≤ 2 ^ 64)
    (hdrO sH sI N emax : ℕ) (hs1 : sI ≤ hdrO + (7 + 2))
    (hn0 : n0 ≤ hdrO + 8) (hpos8 : Rt.rootPos < hdrO + 8)
    (hws : ∀ sx ∈ stgDefsV P0 2 hdrO (absOfC (chainEncB key domain hs L hL))
      (sshΦOG U hbij xE P0 (fun _ => Vo) n0 hdrO Link.ogStage.lc Link.ogStage.h Link.ogStage.Q
        Link.ogStage.e rA rH (jCsIOO U Stages.jcsEv xJ Rt.rootPos)) sshDgO, sI < sx.a)
    (hwk : ∀ k < P0.geom.slots.length, sI < stgDefPos P0 2 hdrO k + (P0.draws k + 3))
    {W α β : Type} {Wd : Wins W ι (ItF Rk Ks L) (QB L) Dig α}
    (Ap : OC (QB L) Dig α) (f : α → β) (ops : β → List Op) (w : W)
    (hwd : IsOutSDWin U Rk Ks st key hk domain hs hL off 0 (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64
      P0 2 hdrO (stgHostOut P0)
      (sshΦOG U hbij xE P0 (fun _ => Vo) n0 hdrO Link.ogStage.lc Link.ogStage.h Link.ogStage.Q
        Link.ogStage.e rA rH (jCsIOO U Stages.jcsEv xJ Rt.rootPos))
      sshDgO
      (stgFstOG U hbij xE P0 (vdWout fun _ => Vo) n0 hdrO Link.ogStage.lc Link.ogStage.h Link.ogStage.Q
        Link.ogStage.e rA rH S (jCsIOO U Stages.jcsEv xJ Rt.rootPos))
      sH sI N emax Wd Ap f ops w)
    (chs : α → List (ι × List (ItF Rk Ks L)))
    (G : QB L → Dig)
    (T : JTraceG E R I JT J LC tags cfg fH l segs G)
    (hfitB : ∀ j (hj : j < blocks), ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (hcanO : CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (P0ops : List Op) (bs : List BSh) (rest : List Op)
    (hP0ops : preOpsG Rt mS T blocks = P0ops ++ bs.flatMap (BSh.ops 23))
    (hP0sq : Link.sqN P0ops = cIn) (hbsLen : bs.length = 26) (hbs : BsJ bs)
    (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hO : (preOpsG Rt mS T blocks).length + 2 = hdrO)
    (hsI : sI = (P0ops ++ bs.flatMap (BSh.ops 23)).length)
    (hsH : sH = (zhOut P0ops bs).length)
    (hops : ops (OC.run G (Ap.bind fun a => OC.ret (f a))) =
      preOpsG Rt mS T blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++
        StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)
    (hpostSq : Link.sqN (rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++
      StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ fullOps Vo.bp 0 T.outSeg.core.slots ++ rest) ≤ gO)
    (h64c : cIn + 28366 + gO < 2 ^ 64)
    (hfitAll : ∀ op ∈ ops (f (OC.run G Ap)), op.len ≤ L)
    (hlab : ∀ lb x, Op.absorb lb x ∈ ops (OC.run G (Ap.bind fun a => OC.ret (f a))) → Rk lb = false)
    (hnr : ∀ t ∈ opItems 0 (ops (f (OC.run G Ap))), ¬ rekeyShaped Rk t)
    (hN : ((liftF Rk Ks L key hk (Link.stpHeads 0
      (parseR (fun c => wRunJ cIn (List.replicate gO 1 ++ tl) (c + 0)) (ops (f (OC.run G Ap)))))).flatMap
        (stepsF Rk Ks L off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64).items).length ≤ N)
    (hacc : RunAcc E R (fun G => jBlockSteps (liftH G) J)
      I
      (fun G => jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))) JT l segs G)
    (hcen : CensusOK E R (fun G => jBlockSteps (liftH G) J)
      I
      (fun G => jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))) JT l segs U Stages.jcsEv
      (CBIO.jcXW xJ (absOfC (chainEncB key domain hs L hL)) Ap E R segs) G)
    (hnot : ¬ Stages.jcsOutRel Rp (ZK60.Exec.Block.Join.W16.piB K) Stages.jcsPix0 b
      (jcXr xJ (absOfC (chainEncB key domain hs L hL)) (WinCvSt.wLog (Ap.bind fun a => OC.ret (f a))) E R segs) G)
    (hnl : ¬ EvStLkJ U Rk key domain hs hL 0 W1 (fun _ => Vo.bp) 2 hdrO OutcV.bga e
      (shd_ΛOG U xE O hdrO) sI (Ap.bind fun a => OC.ret (f a)) ops G) :
    evWin (forestJ Rk Ks L st hinj hst)
        (stepsF Rk Ks L off (wRunJ cIn (List.replicate gO 1 ++ tl)) hW hW64) Wd Ap chs w G ∨
      CbOutXG U xE key domain hs hL Vi p Vo n0 rA rH S hdrO xJ E R (fun G => jBlockSteps (liftH G) J) I
        (fun G => jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))) JT l segs Rt
        (Ap.bind fun a => OC.ret (f a)) ops G := by
  have hok1 : Link.StpOK (fun c => W1 (c + 0)) 0
      (Link.opsStps (ops (OC.run G (Ap.bind fun a => OC.ret (f a))))) :=
    Link.stpOK_opsStps _ 0 _ (fun _ _ => rfl)
  have hcov := stOutSDCoverT U xE hbij hU key domain hs hL hL20 O P0 Vi p Vo b n0 rA rH S e
    xJ hrA hP hgt hgeomO h7 hN0 hN64 hGb hOL hllo hldo hltab hdB hlift htB hbo hdPad hlt hlt12 hlc
    hOllo hOldo hOltab hOlt Rp hPv hb hverd hrowR hcc hlim hdd hwl hwD hg0 hcn htn hceps
    hOv Rt mS hM hgeom hdecS hgeomL Rk 0 W1 hdrO sI sI hs1 hs1 (Ap.bind fun a => OC.ret (f a)) ops
    hn0 hpos8 T hfitB hcanO hshO rest hrest hO hops hok1 hlab hnot hnl
  rcases hcov with hsd | hfail
  · refine Or.inl ?_
    let Wf := wRunJ cIn (List.replicate gO 1 ++ tl)
    let RL := (OC.runLog G (runF (forestJ Rk Ks L st hinj hst)
      (stepsF Rk Ks L off Wf hW hW64) Ap chs)).2
    let RL0 := (OC.runLog G Ap).2
    let Φ := sshΦOG U hbij xE P0 (fun _ => Vo) n0 hdrO Link.ogStage.lc Link.ogStage.h Link.ogStage.Q
      Link.ogStage.e rA rH (jCsIOO U Stages.jcsEv xJ Rt.rootPos)
    let Fv := stgFstOG U hbij xE P0 (vdWout fun _ => Vo) n0 hdrO Link.ogStage.lc Link.ogStage.h Link.ogStage.Q
      Link.ogStage.e rA rH S (jCsIOO U Stages.jcsEv xJ Rt.rootPos)
    let Wd1 : Wins W ι (ItF Rk (fun _ => True) L) (QB L) Dig α :=
      { root := fun _ => Wd.root w
        inW := fun _ => csIn sI
        St := fun _ P τ => ∃ i < 2, gSt (RlF Rk (fun _ => True) L key) sI W1
          (stCs U (sdSx key domain hs hL P0 2 hdrO Φ sshDgO i)
            (sdSc key domain hs hL P0 2 hdrO (stgHostOut P0) Fv i) (Ap.bind fun a => OC.ret (f a)))
          (toTF Rk (fun _ => True) L (fun _ => 0) 0) P τ
        s := fun _ => sI
        heads := fun _ a => liftF Rk (fun _ => True) L key trivial (Link.stpHeads 0 (Link.opsStps (ops (f a))))
        e := fun _ τ it => ∑ i ∈ Finset.range 2, csE W1
          (stCsSk U (sdSx key domain hs hL P0 2 hdrO Φ sshDgO i)
            (sdSc key domain hs hL P0 2 hdrO (stgHostOut P0) Fv i))
          (scEps emax) (toTF Rk (fun _ => True) L (fun _ => 0) 0) τ it }
    have haux1 : IsStSDWin U Rk (fun _ => True) st key trivial domain hs hL (fun _ => 0) 0 W1 P0 2 hdrO
        (stgHostOut P0) Φ sshDgO Fv sI emax Wd1 Ap f ops w :=
      ⟨hwd.root_eq, rfl, rfl, rfl, rfl, rfl⟩
    have hev1 := stSDPlug_ev (hinj := hinj) (hst := hst) (hW := fun _ => by simp [W1]) (hW64 := w1_le64)
      hU hL64 (by omega : 81 ≤ L) rfl (fun _ => hP) (fun _ => hgt)
      (fun _ k hk => ⟨hgeomO k hk, hgeomL k hk⟩) (fun _ => hhost) hws hwk haux1 (fun _ => []) G hsd
    rw [runF_nil_runLog] at hev1
    obtain ⟨i, hi2, hgi⟩ := hev1.2
    have hE1 : everSt W1 (stCs U (sdSx key domain hs hL P0 2 hdrO Φ sshDgO i)
        (sdSc key domain hs hL P0 2 hdrO (stgHostOut P0) Fv i) (Ap.bind fun a => OC.ret (f a)) RL0)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (f (OC.run G Ap)))) :=
      everSt_from_aux hL64 st hinj hst key trivial domain hs hL (Wd.root w) hwd.root_eq _ sI
        (ops (f (OC.run G Ap))) G RL0 hfitAll hnr hgi
    have hlog : proverLog (Ap.bind fun a => OC.ret (f a)) RL
        = proverLog (Ap.bind fun a => OC.ret (f a)) RL0 := by
      show proverLog (Ap.bind fun a => OC.ret (f a))
          (OC.runLog G (runF (forestJ Rk Ks L st hinj hst)
            (stepsF Rk Ks L off Wf hW hW64) Ap chs)).2
          = proverLog (Ap.bind fun a => OC.ret (f a)) (OC.runLog G Ap).2
      rw [runF, OC.runLog_bind]
      exact proverLog_bind_ret_eq Ap f G _
    let csI := stCs U (sdSx key domain hs hL P0 2 hdrO Φ sshDgO i)
      (sdSc key domain hs hL P0 2 hdrO (stgHostOut P0) Fv i) (Ap.bind fun a => OC.ret (f a))
    have hRL_eq : csI RL = csI RL0 := by
      simp only [csI, stCs, sqAt, csAt, hlog]
    have hca : ∀ j, ∀ P, ∀ c ∈ stCs U (sdSx key domain hs hL P0 2 hdrO Φ sshDgO j)
        (sdSc key domain hs hL P0 2 hdrO (stgHostOut P0) Fv j) (Ap.bind fun a => OC.ret (f a)) P, sI < c.a := by
      intro j P c hc
      rcases stCs_mem U (sdSx key domain hs hL P0 2 hdrO Φ sshDgO j)
          (sdSc key domain hs hL P0 2 hdrO (stgHostOut P0) Fv j) (Ap.bind fun a => OC.ret (f a)) P c hc with
        ⟨sx, hsx, rfl⟩ | ⟨k, sl, hsl, rfl⟩
      · exact hws sx (sdSx_mem key domain hs hL P0 2 hdrO Φ sshDgO j sx hsx)
      · exact sdSc_win key domain hs hL P0 2 hdrO (stgHostOut P0) Fv sI hwk j k sl hsl
    let post := rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++
      StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ fullOps Vo.bp 0 T.outSeg.core.slots ++ rest
    have hopsEq : ops (f (OC.run G Ap)) = P0ops ++ bs.flatMap (BSh.ops 23) ++ post := by
      have hops' := hops
      rw [OC.run_bind] at hops'
      change ops (f (OC.run G Ap)) = _ at hops'
      simpa [hP0ops, List.append_assoc, post] using hops'
    have hEWf : everSt (fun c => Wf (c + 0)) (csI RL)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (f (OC.run G Ap)))) := by
      rw [hRL_eq, hopsEq]
      rw [hopsEq] at hE1
      exact out_w1_to_wRunJ cIn gO P0ops bs post tl domain key (liftH G) hP0sq hbsLen hbs hpostSq h64c
        _ (fun c hc => by rw [← hsI]; exact (hca i RL0 c hc).le) hE1
    have hp := out_parse_eq cIn gO P0ops bs post tl hP0sq hbsLen hbs hpostSq h64c
    rw [← hopsEq] at hp
    have hokOut : OKOut Rk Ks L off 0 Wf hW hW64 key hk sH sI N (ops (f (OC.run G Ap))) := by
      refine ⟨?_, hfitAll, hnr, ?_, hN⟩
      · rw [hp.2.2]; exact hp.2.1
      · rw [hp.2.2, hsH, hsI]
        exact out_ok_head_len hL64 key hk off hoff Wf hW hW64 cIn gO tl rfl P0ops bs post hP0sq hbsLen hbs
          hpostSq h64c (by rwa [← hopsEq]) (by rwa [← hopsEq])
    have hhd_eq : Wd.heads w (OC.run G Ap)
        = liftF Rk Ks L key hk (Link.stpHeads 0 (parseR (fun c => Wf (c + 0)) (ops (f (OC.run G Ap))))) := by
      rw [hwd.heads_eq]
      dsimp only [Wf] at hokOut ⊢
      simp only [headsOut, hokOut, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [hwd.St_eq, hhd_eq, hwd.s_eq]
      rintro ⟨j, _, hgj⟩
      have htakeLen : (((liftF Rk Ks L key hk (Link.stpHeads 0
          (parseR (fun c => Wf (c + 0)) (ops (f (OC.run G Ap)))))).take sH).flatMap
          (stepsF Rk Ks L off Wf hW hW64).items).length ≤ sI := le_of_eq hokOut.2.2.2.1
      exact bR_start Rk Ks st hinj hst key off 0 Wf hW hW64 _ sI (hca j) (Wd.root w) G RL _ htakeLen hgj
    · rw [hwd.St_eq, hhd_eq, hp.2.2]
      refine ⟨i, hi2, ?_⟩
      have hfitZ : ∀ op ∈ Link.stpsOps (zhOut P0ops bs ++ Link.opsStps post), op.len ≤ L := by
        rw [hp.1]; exact hfitAll
      have hnrZ : ∀ t ∈ opItems 0 (Link.stpsOps (zhOut P0ops bs ++ Link.opsStps post)), ¬ rekeyShaped Rk t := by
        rw [hp.1]; exact hnr
      have hEWfZ : everSt (fun c => Wf (c + 0)) (csI RL)
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
            (Link.stpsOps (zhOut P0ops bs ++ Link.opsStps post))) := by
        rw [hp.1]; exact hEWf
      exact outF_ev Rk Ks hL64 st hinj hst key hk domain hs hL (Wd.root w) hwd.root_eq off 0 hoff Wf hW hW64
        _ sI (zhOut P0ops bs ++ Link.opsStps post) G RL hp.2.1 hfitZ hnrZ hEWfZ
  · refine Or.inr ⟨hacc, ?_, hfail⟩
    simpa [CBStg.cbX_ret] using hcen

end Cover

/-! ## 3. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iI)

/-- Premises (failure control): a refusing OUT-C step (`none`) is no accepted step. Honest: at S's salted extractor the
side event `CbOutXG` is empty at a prover with no operations, at S's verifiers and every run families, and `HOvO` holds
at S's installed stage record. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises _ := ∀ (t' : Tr) (recs : List (Lane × TermClaim)) (ic : List Block.ZClaim),
    (none : Option (Tr × List (Lane × TermClaim) × List Block.ZClaim)) ≠ some (t', recs, ic)
  honestAccepts s := HOvO (L := 2 ^ 20) (iI (Vi := viDS fxCfgS) (p := pDS fxCfgS) (fxCfgS.pubAt s))
      (fxCfgS.pubAt s).output
    ∧ ∀ (Sg : Unit) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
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
        (fxCfgS.pubAt s).output 0 76 0 8 0 (fun _ _ _ => 0) E R B I BT JT 26 segs Rt (OC.ret () : OC (QB (2 ^ 20)) Dig Unit)
        (fun _ => []) G

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, fun _ _ _ h => Option.some_ne_none _ h.symm,
    fun G _ _ _ _ _ h => OutShS.stagePub_outCS (H := liftH G) (V := fxCfgS.pubAt _) h,
    fun _ domain hs hL E R B I BT JT segs Rt G => cbOutXG_nil _ _ none domain hs hL _ _ _ 0 76 0 8 0 _ E R B I BT JT 26
      segs Rt _ G⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutX
