/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers), part 34: **OUT-C's reading and doom on J's run at the
generic block tower** (`SBTrace.JTraceG`, S's run type at `laterChainR lrV2`), at ANY stage family whose accepted OUT-C
steps are accepted `jOutcVerify`s at `Vo`, generic in the column extractor.

v1's `RunRd.jcsr_outc_rd` / `jcsr_outc_doom_run` read a trace of v1's run type (`jBlockTower`, v1's mask field
`maskField` through `hPm`) and v1's stage family `jStageStepsS`. OUT-C reads the run's operations through all 26
blocks, so the block tower matters here (unlike IN-C, `SWTr`). The twins replace:
* the trace by `SBTrace.JTraceG E R I JT J LC tags cfg fH l segs G` (any later chains `LC`, oracle-indexed first rung
  `fH`), the operations `Rt.preOps mS T 26` by `SBTrace.preOpsG Rt mS T 26`, `jBlkOps` by `jBlkOpsG`;
* `hPm` (v1's mask field) by `hM : SBTrace.MaskOps J mS` (at S `SBTrace.maskOps_of_maskFieldR lrV2`), so the run's
  transcript after the blocks is `SBTrace.jst_opsG`'s;
* the stage family by any `I` with **`HOvO I Vo`** (an accepted OUT-C step of `I G` is an accepted `jOutcVerify` at
  `Vo`; v1 `RunRd.jcsr_outC_ok`, at S `OutShS.stagePub_outCS` with `Vo := (cfg.pubAt s).output`);
* the extractor `tag h64` by `xE` (`SWOutA.sshΦOG`, `shd_ΛOG`, `SWOutF.jcso_doom_of_not_relG`).

Results: `preOpsG_bindPre`, **`jcsr_outc_rdT`**, **`jcsr_outc_doom_runT`**. Premise added (an instance fact, not a
conclusion): `hOv`. Premise replaced: `hPm` by `hM` (implied by it at v1: `SBTrace.maskOps_of_maskField`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `HOvO` holds at S's installed stage record at every statement
(`OutShS.stagePub_outCS`); failure control: a refusing OUT-C step (`none`) is no accepted step.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTr
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBTrace
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutShS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutRd

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.Exec.StageV
open ZK60.J
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J.Run
open ZK60.ProtocolClassify
open ZK60.Exec.StageCheck
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.TokenRun (ctlPos)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_outFrame_ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace (MaskOps JTraceG jBlkOpsG preOpsG jst_opsG jpre_fitG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (bindPreT jcsr_hXT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutF
open scoped ENNReal

/-! ## 1. The OUT-C stage-family fact and the prefix -/

section Pre

variable {L : ℕ} {SrcC FP Blk WideClaims JointProof Bytes : Type} {InSeg : Type}

/-- **An accepted OUT-C step of the stage family is an accepted `jOutcVerify` at `Vo`.** -/
def HOvO (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg StageSeg Blk WideClaims JointProof)) (Vo : OutcV) :
    Prop :=
  ∀ (G : QB L → Dig) (seg : StageSeg) (t t' : Tr) (recs : List (Lane × TermClaim)) (ic : List Block.ZClaim),
    (I G).outC seg t = some (t', recs, ic) → jOutcVerify (liftH G) Vo seg t = .ok ((recs, ic), t')

variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg StageSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg StageSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg StageSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
  {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ} {segs : (QB L → Dig) → List Bytes}

/-- The run's operations before block `k` at the generic tower start with the bind prefix. -/
theorem preOpsG_bindPre (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTraceG E R I JT J LC tags cfg fH l segs G) (k : ℕ) :
    ∃ more, preOpsG Rt mS T k = bindPreT Rt T ++ more :=
  ⟨Rt.inOps T.inSeg ++ (List.range k).flatMap fun j =>
      if hj : j < ZK60.J.blocks then
        jStageOps j (Rt.bdig G j) ++ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj)
      else [], by simp only [preOpsG, bindPreT, List.append_assoc]⟩

end Pre

/-! ## 2. OUT-C's reading -/

section OutRd

variable {L : ℕ} {SrcC FP Blk WideClaims JointProof Bytes : Type}
variable {key : Option Dig} {domain : List UInt8}

/-- **OUT-C'S READING ON J'S RUN** (W16R2's `stg_outc_rd` for J's fixed positions). On every trace of J's run, for every
tail `rest` within `L` bytes: the transcript of J's operations through the 26 blocks, OUT-C's frame, OUT-C's head and
slots, then `rest`, is a reading of OUT-C with header J's operations through the blocks and the frame, under OUT-C's
one schedule, `m = 2`, `(0, γ, α)`. The core's canonicity and slot shapes (`hcanO`, `hshO`) are the OUT-C decoder's
guarantee (abstract in J1); `hfitB` is `jpre_fit`'s block fit. -/
theorem jcsr_outc_rdT (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (Vo : OutcV)
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
    {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List Bytes}
    (hOv : HOvO I Vo) (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (hM : MaskOps J mS)
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {G : QB L → Dig}
    (T : JTraceG E R I JT J LC tags cfg fH l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (hcanO : Block.CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L) :
    ∃ ch rs, StgRd key domain L (fun _ => Vo.bp) 2 ((preOpsG Rt mS T ZK60.J.blocks).length + 2) OutcV.bga G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (preOpsG Rt mS T ZK60.J.blocks ++ ZK60.ProtocolClassify.rtOutcFrame Vo.stageIndex Vo.pub.wDigest
          ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest))
      (preOpsG Rt mS T ZK60.J.blocks ++ ZK60.ProtocolClassify.rtOutcFrame Vo.stageIndex Vo.pub.wDigest)
      T.outSeg.core ch rs := by
  have hv := hOv G _ _ _ _ _ T.houtC
  obtain ⟨-, -, ch, recs, accJ, accW, t4, t5, t6, hst, -⟩ := jOutcVerify_ok (liftH G) Vo _ _ _ _ _ hv
  have e := jst_opsG Rt mS hM hgeom hdecS T ZK60.J.blocks le_rfl
  rw [jcsr_outFrame_ops, e, ← runOps_append] at hst
  refine ⟨ch, recs, by simp [ZK60.ProtocolClassify.rtOutcFrame], ?_, hcanO, hshO, ⟨accW, t4, hst⟩, rest, hrest, rfl⟩
  intro op hop
  rcases List.mem_append.mp hop with h | h
  · exact jpre_fitG Rt mS (by omega) T hfitB ZK60.J.blocks op (List.mem_append_left _ h)
  · exact ZK60.ProtocolClassify.rtOutcFrame_fit Vo.stageIndex Vo.pub.wDigest L hL20 op h

end OutRd

/-! ## 3. OUT-C's doom -/

section OutDoom

variable {K : Type} [Field K] [Algebra GF K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof Bytes : Type}

/-- **OUT-C'S DOOM ON J'S RUN** (S2's `jcso_doom_of_not_relG` placed on J's run, S4 step 1). On every trace of J's run
and every tail `rest` within `L` bytes, at the transcript `τ` of J's operations through the blocks, OUT-C's frame, head,
slots and `rest`: a refused `jcsOutRel` at `jcXr` (with the verdict bound `b ≤ 1`, premise (d)) gives a READING of
OUT-C at `τ` AND OUT-C's doom there, at OUT-C's one verifier `Vo` (W16R2's family `F` taken constant, so its verdict
read-back `hW` is `rfl`). The premises `hpos` and `hX` of S2 are DISCHARGED (`JRt.preOps_bindPre`, `jcsr_hX`). -/
theorem jcsr_outc_doom_runT (U : K) (xE : ColEx L)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (key : Option Dig) (domain : List UInt8) (hL20 : 2 ^ 20 ≤ L) (absOf : QB L → Option (List UInt8)) (O : OutcPub)
    (P0 : Block.BlockParams) (Vi : IncV) (p : RtPart) (Vo : OutcV) (b n0 rA rH e : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hostOf : ℕ → List (ℕ × ℕ)) (Fst : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (hrA : rA = 76)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hdB : Vo.pub.dBits = 12)
    (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hdPad : Vo.pub.dPad = 4096) (hlt : Vo.pub.lt ≤ ogStage.lc) (hlc : 0 < Vo.bp.logCols)
    (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPv : Rp.out.Valid)
    -- premise (d): the statement's verdict bound
    (hb : b ≤ 1)
    (hverd : Vo.pub.verdict = b) (hrowR : Vo.pub.verdictRow = Rp.row.val)
    (hcc : Vo.pub.c = Rp.out.c) (hlim : Vo.pub.limbs = Rp.out.limbs) (hdd : Vo.pub.d = shieldS0.d)
    (hwl : shieldS0.d ≤ Vo.pub.wDelta.length)
    (hwD : ∀ i : Fin shieldS0.d, Vo.pub.wDelta.getD i.val 0 = Rp.out.wΔ i)
    (hg0 : Rp.out.g0 = Vo.pub.g0) (hcn : Rp.out.cn = Vo.pub.cn) (htn : Rp.out.tn = Vo.pub.tn)
    (hceps : Vo.pub.ceps = Rp.out.ceps)
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
    {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List Bytes}
    (hOv : HOvO I Vo) (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (hM : MaskOps J mS)
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (Lg : (QB L → Dig) → List (QB L × Dig)) {G : QB L → Dig}
    (T : JTraceG E R I JT J LC tags cfg fH l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (hcanO : Block.CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hnot : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b (jcXr xJ absOf Lg E R segs) G) :
    (∃ ch rs, StgRd key domain L (fun _ => Vo.bp) 2 ((preOpsG Rt mS T ZK60.J.blocks).length + 2) OutcV.bga G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
          ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest))
      (preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest) T.outSeg.core ch rs)
    ∧ StgDoomAtV U key domain P0 (fun _ => Vo.bp) 2 ((preOpsG Rt mS T ZK60.J.blocks).length + 2) OutcV.bga hostOf
      absOf Fst
      (sshΦOG U hbij xE P0 (fun _ => Vo) n0 ((preOpsG Rt mS T ZK60.J.blocks).length + 2) ogStage.lc ogStage.h
        ogStage.Q ogStage.e rA rH (jCsIOO U jcsEv xJ Rt.rootPos))
      sshDgO e (shd_ΛOG U xE O ((preOpsG Rt mS T ZK60.J.blocks).length + 2)) G (Lg G)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
          ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)) := by
  obtain ⟨more, hmore⟩ := preOpsG_bindPre Rt mS T ZK60.J.blocks
  refine ⟨jcsr_outc_rdT hL20 Vi p Vo hOv Rt mS hM hgeom hdecS T hfitB hcanO hshO rest hrest, ?_⟩
  have hlen : Rt.hdr.length + 2 ≤ (preOpsG Rt mS T ZK60.J.blocks).length := by
    rw [hmore]
    simp [bindPreT, jBindOps]
  have hpos : Rt.rootPos < (preOpsG Rt mS T ZK60.J.blocks).length + 2 + (7 + 2) := by
    unfold JRt.rootPos
    omega
  have hX : jXv xJ Rt.rootPos (stgVw absOf (Lg G) (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
      (preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
        ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)))
      = jcXr xJ absOf Lg E R segs G := by
    rw [hmore]
    simp only [List.append_assoc]
    exact jcsr_hXT Rt T xJ absOf Lg _
  exact jcso_doom_of_not_relG U xE hbij hU key domain absOf O P0 (fun _ => Vo) b n0
    ((preOpsG Rt mS T ZK60.J.blocks).length + 2) rA rH e xJ Rt.rootPos hpos hostOf Fst hrA G (Lg G) _ hP hgt hgeomO
    hsl rfl hGb hOL hllo hldo hdB hlift htB hbo hdPad hlt hlc hOlt Rp hPv hb hverd hrowR hcc hlim hdd hwl hwD hg0 hcn
    htn hceps (jcXr xJ absOf Lg E R segs) hX hnot

end OutDoom

/-! ## 4. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iI)

/-- Premises (failure control): a refusing OUT-C step (`none`) is no accepted step. Honest: `HOvO` holds at S's
installed stage record at the deployed configuration, at every statement, with `Vo` the statement's OUT-C verifier. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises _ := ∀ (t' : Tr) (recs : List (Lane × TermClaim)) (ic : List Block.ZClaim),
    (none : Option (Tr × List (Lane × TermClaim) × List Block.ZClaim)) ≠ some (t', recs, ic)
  honestAccepts s := HOvO (L := 2 ^ 20) (iI (Vi := viDS fxCfgS) (p := pDS fxCfgS) (fxCfgS.pubAt s))
    (fxCfgS.pubAt s).output

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, fun _ _ _ h => Option.some_ne_none _ h.symm,
    fun G _ _ _ _ _ h => OutShS.stagePub_outCS (H := liftH G) (V := fxCfgS.pubAt _) h⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutRd
