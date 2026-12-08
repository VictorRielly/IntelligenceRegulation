/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers), part 39: **OUT-C's doom and its union / split window covers
at a per-verdict verifier family `F`** (FINDING J7c-6, option (a)): the twins of `SWOutRd.jcsr_outc_doom_runT` and
`SWOutCv.stOutUCoverT`, `stOutSCoverT`, `stOutSDCoverT`, with the define polynomial `SWOutA.sshΦOG … F …`, the slot
polynomial `SWOutC.stgFstOG … (vdWout F) …` and the opening failure `SWOutFF.StOutOpenFailF … F Vo …` in place of the
constant family `fun _ => Vo`. The reading's schedule stays `fun _ => Vo.bp`.

Results: **`jcsr_outc_doom_runF`**, **`stOutUCoverF`**, **`stOutSCoverF`**, **`stOutSDCoverF`**.

Premises added (instance facts, not conclusions): `hFb : F b = Vo` (the statement's verifier is the family at its
verdict; at S `rfl` at `F := OutShS.voS cfg`) and `hW` (the verdict read back from the window prover's transcript prefix
is `Vo`'s; at S the header's verdict absorb, `RunVerdictW.vdByte_eq` with `b ≤ 1`). At `F := fun _ => Vo` both are
`rfl` and the originals are recovered.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S's verifier family `voS` the premise `hFb` holds at every statement
(`OutShS.pubAt_outputS`); failure control: the read-back is not automatic (the empty prefix reads verdict `0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutFF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutCv
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutCvF

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunDoom (jcsfF0 jcsf_doom2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl (jcsf_slotStart_of)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerOutO (jcspd_ioo_value)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_outFrame_ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog stFullOps_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStU (EvStUJ StUSl StUDf StULk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStU
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStL (evStU_split)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (EvStSDJ EvStLkJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCv (noRekey)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace (MaskOps JTraceG jBlkOpsG preOpsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (bindPreT jcsr_hXT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutC
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutE
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutF
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutFF
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutRd (HOvO preOpsG_bindPre jcsr_outc_rdT)
open Code
open scoped ENNReal

/-! ## 3. OUT-C's doom -/

section OutDoom

variable {K : Type} [Field K] [Algebra GF K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof Bytes : Type}

/-- **OUT-C'S DOOM ON J'S RUN** (S2's `jcso_doom_of_not_relG` placed on J's run, S4 step 1). On every trace of J's run
and every tail `rest` within `L` bytes, at the transcript `τ` of J's operations through the blocks, OUT-C's frame, head,
slots and `rest`: a refused `jcsOutRel` at `jcXr` (with the verdict bound `b ≤ 1`, premise (d)) gives a READING of
OUT-C at `τ` AND OUT-C's doom there, the define polynomial at the per-verdict family `F` (`F b = Vo`, read-back
`hW` at `τ`; FINDING J7c-6). The premises `hpos` and `hX` of S2 are DISCHARGED (`JRt.preOps_bindPre`, `jcsr_hX`). -/
theorem jcsr_outc_doom_runF (U : K) (xE : ColEx L)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (key : Option Dig) (domain : List UInt8) (hL20 : 2 ^ 20 ≤ L) (absOf : QB L → Option (List UInt8)) (O : OutcPub)
    (P0 : Block.BlockParams) (Vi : IncV) (p : RtPart) (F : ℕ → OutcV) (Vo : OutcV) (b n0 rA rH e : ℕ)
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
    (hb : b ≤ 1) (hFb : F b = Vo)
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
    -- the verdict read back from the transcript's prefix is `Vo`'s
    (hW : vdWout F ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
      (preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
        ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)).take n0) = Vo)
    (hnot : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b (jcXr xJ absOf Lg E R segs) G) :
    (∃ ch rs, StgRd key domain L (fun _ => Vo.bp) 2 ((preOpsG Rt mS T ZK60.J.blocks).length + 2) OutcV.bga G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
          ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest))
      (preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest) T.outSeg.core ch rs)
    ∧ StgDoomAtV U key domain P0 (fun _ => Vo.bp) 2 ((preOpsG Rt mS T ZK60.J.blocks).length + 2) OutcV.bga hostOf
      absOf Fst
      (sshΦOG U hbij xE P0 F n0 ((preOpsG Rt mS T ZK60.J.blocks).length + 2) ogStage.lc ogStage.h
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
  subst hFb
  exact jcso_doom_of_not_relG U xE hbij hU key domain absOf O P0 F b n0
    ((preOpsG Rt mS T ZK60.J.blocks).length + 2) rA rH e xJ Rt.rootPos hpos hostOf Fst hrA G (Lg G) _ hP hgt hgeomO
    hsl hW hGb hOL hllo hldo hdB hlift htB hbo hdPad hlt hlc hOlt Rp hPv hb hverd hrowR hcc hlim hdd hwl hwD hg0 hcn
    htn hceps (jcXr xJ absOf Lg E R segs) hX hnot

end OutDoom


/-! ## 4. The covers -/

section OutC

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof Bytes : Type}

/-- **OUT-C'S UNION COVER**: on a trace `T` of J's accepted run reaching OUT-C's head after `hdrO` operations (`hO`), at a
window prover `A` whose stage operations are J's operations through the blocks, OUT-C's frame, head, slots and `rest`
(`hops`), a refused `jcsOutRel` at J's census matrix over the window log gives OUT-C's union window event `EvStUJ` (slots
`stgFstOG …` hosted by `stgHostOut P0`), or OUT-C's opening failure at the window log. -/
theorem stOutUCoverF (U : K) (xE : ColEx L)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (O : OutcPub)
    (P0 : Block.BlockParams) (Vi : IncV) (p : RtPart) (F : ℕ → OutcV) (Vo : OutcV) (b n0 rA rH S e : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hrA : rA = 76)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (h7 : 7 < P0.geom.slots.length)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hdB : Vo.pub.dBits = 12)
    (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hdPad : Vo.pub.dPad = 4096) (hlt : Vo.pub.lt ≤ ogStage.lc) (hlt12 : Vo.pub.lt = 12) (hlc : 0 < Vo.bp.logCols)
    (hOllo : O.llo = 12) (hOldo : O.ldo = 12) (hOltab : O.ltab = 12) (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPv : Rp.out.Valid)
    (hb : b ≤ 1) (hFb : F b = Vo)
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
    -- OUT-C's slot geometry within `L`
    (hgeomL : ∀ k, k < Vo.bp.geom.slots.length → 56 + 16 * ((Block.slotShape Vo.bp k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms Vo.bp k ≤ L)
    -- the window (rekey predicate, the run key's offset and forest rule, header length, start) and its prover
    (Rk : List UInt8 → Bool) (o : UInt64) (Wf : UInt64 → ℕ) (hdrO s0 : ℕ) {β : Type} (A : OC (QB L) Dig β)
    (ops : β → List Op) {G : QB L → Dig}
    (hn0 : n0 ≤ hdrO + 8) (hpos8 : Rt.rootPos < hdrO + 8)
    (T : JTraceG E R I JT J LC tags cfg fH l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (hcanO : Block.CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hO : (preOpsG Rt mS T ZK60.J.blocks).length + 2 = hdrO)
    (hops : ops (A.run G) = preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
      ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)
    -- the verdict read back from the window prover's transcript prefix is `Vo`'s (FINDING J7c-6)
    (hW : vdWout F ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))).take n0) = Vo)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hlab : ∀ lb x, Op.absorb lb x ∈ ops (A.run G) → Rk lb = false)
    (hs0 : s0 ≤ hdrO)
    (hnot : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
      (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G) :
    EvStUJ U Rk key domain hs hL o Wf P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (stgHostOut P0)
      (sshΦOG U hbij xE P0 F n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOO U jcsEv xJ Rt.rootPos))
      sshDgO e (shd_ΛOG U xE O hdrO)
      (stgFstOG U hbij xE P0 (vdWout F) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S
        (jCsIOO U jcsEv xJ Rt.rootPos)) s0 A ops G
    ∨ StOutOpenFailF U xE key domain hs hL F Vo n0 hdrO rA rH S (jCsIOO U jcsEv xJ Rt.rootPos) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  subst hrA
  have hL81 : 81 ≤ L := le_trans (by norm_num) hL20
  have hsl : 7 ≤ P0.geom.slots.length := h7.le
  have hIOl : VwLoc (hdrO + (7 + 2)) (jCsIOO U jcsEv xJ Rt.rootPos) :=
    vwLoc_jCsIOO U jcsEv xJ Rt.rootPos _ (by omega)
  have hhost := stg_hhOut (fun (_ : Unit) (_ : ℕ) => Vo) P0 (fun _ _ => hP) () 0
  obtain ⟨⟨ch, rs, hrd⟩, hdoom⟩ := jcsr_outc_doom_runF U xE hbij hU key domain hL20
    (Block.absOfC (chainEncB key domain hs L hL)) O P0 Vi p F Vo b n0 76 rH e xJ (fun _ => [])
    (jcsfF0 U P0 (fun _ => [])) rfl hP hgt hgeomO hsl hGb hOL hllo hldo hdB hlift htB hbo hdPad hlt hlc hOlt Rp hPv hb
    hFb hverd hrowR hcc hlim hdd hwl hwD hg0 hcn htn hceps hOv Rt mS hM hgeom hdecS (wLog A) T hfitB hcanO hshO rest
    hrest (by rw [← hops]; exact hW) hnot
  rw [hO] at hrd hdoom
  have hhfit := hrd.2.1
  have hhlen := hrd.1
  by_cases hOT : JcsOpenOutOkG U xE key domain hs hL Vo hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))
    ∧ StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrO OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      (fun v _ => ((vdWout F) (v.2.take n0)).bp)
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrO (hdrO + 4 + 2)
        (jCsIOO U jcsEv xJ Rt.rootPos))
      (stgMsvG U xE S (hdrO + 3)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))
  swap
  · exact Or.inr hOT
  obtain ⟨hok', htrue⟩ := hOT
  refine Or.inl ⟨hok, ?_, noRekey Rk 0 _ hlab, ?_, ?_⟩
  · rw [hops]
    intro op hop
    simp only [List.mem_append] at hop
    rcases hop with (((h | h) | h) | h) | h
    · exact hhfit op (List.mem_append_left _ h)
    · exact hhfit op (List.mem_append_right _ h)
    · exact StageFS.stageRootOps_len Vo.bp T.outSeg.core 2 L hL81 op h
    · exact stFullOps_fit Vo.bp T.outSeg.core hL81 hgt hshO hgeomL op h
    · exact hrest op h
  · rw [hops]
    simp only [List.length_append] at hhlen ⊢
    omega
  rw [hops] at hok' htrue hW ⊢
  have hterm := jcspd_outc_termAtF U hbij hU xE key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 F Vo n0
    hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv xJ Rt.rootPos) G _ _ hP hgeomO hN
    (jcspd_ioo_value jcsEv xJ Rt.rootPos U) htrue
  -- the slot branch, or every slot starts alive
  by_cases hslot : StgSlotStartAt U key domain P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (stgHostOut P0)
      (Block.absOfC (chainEncB key domain hs L hL))
      (stgFstOG U hbij xE P0 (vdWout F) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S
        (jCsIOO U jcsEv xJ Rt.rootPos)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
          ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest))
  swap
  · refine Or.inl ⟨?_, hterm⟩
    by_contra hne
    exact hslot (jcsf_slotStart_of U key domain P0 _ 2 _ _ _ _ _ G _ _ hne)
  have hDV := jcspd_outc_defAtF U hbij hU xE key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 F Vo n0
    hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv xJ Rt.rootPos) G _ _ hP hgt hgeomO hhost hN
    hN64 hIOl hslot htrue hok'.2.1
  -- the doom: a doomed define draw, or a doomed LogUp run
  rcases jcsf_doom2 U key domain P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (fun _ => []) _ _ sshDgO e _ G _ _ hdoom _ _ ch
    rs hrd with hd | hd
  · exact Or.inr (Or.inl ⟨⟨_, _, ch, rs, hrd, hd⟩, hDV⟩)
  by_cases hal : ∀ hdr core ch rs, StgRd key domain L (fun _ => Vo.bp) 2 hdrO OutcV.bga G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
          ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest))
        hdr core ch rs →
      ∀ k ∈ stgDrawing P0, (stgDefSqV P0 2 hdrO (Block.absOfC (chainEncB key domain hs L hL))
        (sshΦOG U hbij xE P0 F n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH
          (jCsIOO U jcsEv xJ Rt.rootPos)) sshDgO k).St
        (A.runLog G).2
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps Vo.bp core 2 ++ Block.fullOps Vo.bp 0 (core.slots.take k))) []
  swap
  · refine Or.inr (Or.inl ⟨?_, hDV⟩)
    by_contra hne
    apply hal
    intro hdr core ch rs hr k hk
    by_contra hn
    exact hne ⟨hdr, core, ch, rs, hr, k, hk, hn⟩
  have hLV := shd_hLO_of_slotsTG U xE O hdrO hdrO (by omega) rH (hdrO + 4 + 2) key domain (fun _ => Vo.bp)
    OutcV.bga (Block.absOfC (chainEncB key domain hs L hL)) G _ _
    (jcsc_outc_slotsF U hbij hU key domain (Block.absOfC (chainEncB key domain hs L hL)) xE O P0 F Vo n0 hdrO rH
      (jCsIOO U jcsEv xJ Rt.rootPos) hIOl (by omega) hP hgt hgeomO hsl hGb hOL hllo hldo hltab hlt hlc G _ _ hW hal)
    (jcsc_outc_sumF U hbij hU key domain hs hL xE O P0 F Vo n0 hdrO rH S (jCsIOO U jcsEv xJ Rt.rootPos) hIOl hP hgt
      hgeomO h7 hN hN64 hGb hOL hlt12 hlc hOllo hOldo hOltab hOlt G _ _ hok' hslot htrue)
  exact Or.inr (Or.inr ⟨⟨_, _, ch, rs, hrd, hd⟩, hLV⟩)

/-- **OUT-C'S SPLIT COVER**: under `stOutUCoverF`'s premises (without its start), a refused `jcsOutRel` at J's
census matrix over the window log gives OUT-C's slots + define union window event at `s1`, its LogUp window event at
`s2`, or OUT-C's opening failure at the window log (stage header `hdrO`, `m = 2`). -/
theorem stOutSCoverF (U : K) (xE : ColEx L)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (O : OutcPub)
    (P0 : Block.BlockParams) (Vi : IncV) (p : RtPart) (F : ℕ → OutcV) (Vo : OutcV) (b n0 rA rH S e : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hrA : rA = 76)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (h7 : 7 < P0.geom.slots.length)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hdB : Vo.pub.dBits = 12)
    (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hdPad : Vo.pub.dPad = 4096) (hlt : Vo.pub.lt ≤ ogStage.lc) (hlt12 : Vo.pub.lt = 12) (hlc : 0 < Vo.bp.logCols)
    (hOllo : O.llo = 12) (hOldo : O.ldo = 12) (hOltab : O.ltab = 12) (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPv : Rp.out.Valid)
    (hb : b ≤ 1) (hFb : F b = Vo)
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
    (hgeomL : ∀ k, k < Vo.bp.geom.slots.length → 56 + 16 * ((Block.slotShape Vo.bp k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms Vo.bp k ≤ L)
    (Rk : List UInt8 → Bool) (o : UInt64) (Wf : UInt64 → ℕ) (hdrO s1 s2 : ℕ)
    (h1 : s1 ≤ hdrO + (7 + 2)) (h2 : s2 ≤ hdrO + (7 + 2)) {β : Type} (A : OC (QB L) Dig β)
    (ops : β → List Op) {G : QB L → Dig}
    (hn0 : n0 ≤ hdrO + 8) (hpos8 : Rt.rootPos < hdrO + 8)
    (T : JTraceG E R I JT J LC tags cfg fH l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (hcanO : Block.CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hO : (preOpsG Rt mS T ZK60.J.blocks).length + 2 = hdrO)
    (hops : ops (A.run G) = preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
      ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)
    -- the verdict read back from the window prover's transcript prefix is `Vo`'s (FINDING J7c-6)
    (hW : vdWout F ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))).take n0) = Vo)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hlab : ∀ lb x, Op.absorb lb x ∈ ops (A.run G) → Rk lb = false)
    (hnot : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
      (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G) :
    EvStSDJ U Rk key domain hs hL o Wf P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (stgHostOut P0)
      (sshΦOG U hbij xE P0 F n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOO U jcsEv xJ Rt.rootPos))
      sshDgO
      (stgFstOG U hbij xE P0 (vdWout F) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S
        (jCsIOO U jcsEv xJ Rt.rootPos)) s1 A ops G
    ∨ EvStLkJ U Rk key domain hs hL o Wf (fun _ => Vo.bp) 2 hdrO OutcV.bga e (shd_ΛOG U xE O hdrO) s2 A ops G
    ∨ StOutOpenFailF U xE key domain hs hL F Vo n0 hdrO rA rH S (jCsIOO U jcsEv xJ Rt.rootPos) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  rcases stOutUCoverF U xE hbij hU key domain hs hL hL20 O P0 Vi p F Vo b n0 rA rH S e xJ hrA hP hgt hgeomO h7
    hN hN64 hGb hOL hllo hldo hltab hdB hlift htB hbo hdPad hlt hlt12 hlc hOllo hOldo hOltab hOlt Rp hPv hb hFb hverd hrowR
    hcc hlim hdd hwl hwD hg0 hcn htn hceps hOv Rt mS hM hgeom hdecS hgeomL Rk o Wf hdrO 0 A ops hn0 hpos8 T hfitB
    hcanO hshO rest hrest hO hops hW hok hlab (Nat.zero_le _) hnot with hev | hx
  · exact (evStU_split U Rk key domain hs hL o Wf P0 _ 2 hdrO OutcV.bga (stgHostOut P0) _ sshDgO e _ _ 0 s1 s2 h1 h2
      A ops G hev).elim Or.inl (fun h => Or.inr (Or.inl h))
  · exact Or.inr (Or.inr hx)

/-- **THE `sd` WINDOW'S COVER AT OUT-C** (the closure lane's `hacc` for `jwGood (stage, sd) := ¬ (Ref ∧ ¬ EvStLkJ)`): a
refused `jcsOutRel` without the LogUp window's event gives the union window's event or the opening failure. -/
theorem stOutSDCoverF (U : K) (xE : ColEx L)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (O : OutcPub)
    (P0 : Block.BlockParams) (Vi : IncV) (p : RtPart) (F : ℕ → OutcV) (Vo : OutcV) (b n0 rA rH S e : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hrA : rA = 76)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (h7 : 7 < P0.geom.slots.length)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hdB : Vo.pub.dBits = 12)
    (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hdPad : Vo.pub.dPad = 4096) (hlt : Vo.pub.lt ≤ ogStage.lc) (hlt12 : Vo.pub.lt = 12) (hlc : 0 < Vo.bp.logCols)
    (hOllo : O.llo = 12) (hOldo : O.ldo = 12) (hOltab : O.ltab = 12) (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPv : Rp.out.Valid)
    (hb : b ≤ 1) (hFb : F b = Vo)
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
    (hgeomL : ∀ k, k < Vo.bp.geom.slots.length → 56 + 16 * ((Block.slotShape Vo.bp k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms Vo.bp k ≤ L)
    (Rk : List UInt8 → Bool) (o : UInt64) (Wf : UInt64 → ℕ) (hdrO s1 s2 : ℕ)
    (h1 : s1 ≤ hdrO + (7 + 2)) (h2 : s2 ≤ hdrO + (7 + 2)) {β : Type} (A : OC (QB L) Dig β)
    (ops : β → List Op) {G : QB L → Dig}
    (hn0 : n0 ≤ hdrO + 8) (hpos8 : Rt.rootPos < hdrO + 8)
    (T : JTraceG E R I JT J LC tags cfg fH l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (hcanO : Block.CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hO : (preOpsG Rt mS T ZK60.J.blocks).length + 2 = hdrO)
    (hops : ops (A.run G) = preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
      ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)
    -- the verdict read back from the window prover's transcript prefix is `Vo`'s (FINDING J7c-6)
    (hW : vdWout F ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))).take n0) = Vo)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hlab : ∀ lb x, Op.absorb lb x ∈ ops (A.run G) → Rk lb = false)
    (hnot : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
      (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G)
    (hnl : ¬ EvStLkJ U Rk key domain hs hL o Wf (fun _ => Vo.bp) 2 hdrO OutcV.bga e (shd_ΛOG U xE O hdrO) s2 A ops
      G) :
    EvStSDJ U Rk key domain hs hL o Wf P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (stgHostOut P0)
      (sshΦOG U hbij xE P0 F n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOO U jcsEv xJ Rt.rootPos))
      sshDgO
      (stgFstOG U hbij xE P0 (vdWout F) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S
        (jCsIOO U jcsEv xJ Rt.rootPos)) s1 A ops G
    ∨ StOutOpenFailF U xE key domain hs hL F Vo n0 hdrO rA rH S (jCsIOO U jcsEv xJ Rt.rootPos) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  rcases stOutSCoverF U xE hbij hU key domain hs hL hL20 O P0 Vi p F Vo b n0 rA rH S e xJ hrA hP hgt hgeomO h7
    hN hN64 hGb hOL hllo hldo hltab hdB hlift htB hbo hdPad hlt hlt12 hlc hOllo hOldo hOltab hOlt Rp hPv hb hFb hverd hrowR
    hcc hlim hdd hwl hwD hg0 hcn htn hceps hOv Rt mS hM hgeom hdecS hgeomL Rk o Wf hdrO s1 s2 h1 h2 A ops hn0 hpos8 T
    hfitB hcanO hshO rest hrest hO hops hW hok hlab hnot with h | h | h
  · exact Or.inl h
  · exact absurd h hnl
  · exact Or.inr h

end OutC

/-! ## 5. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)

/-- Premises (failure control): the empty prefix reads verdict `0`, not `1` (the read-back `hW` is a real premise).
Honest: at S's verifier family `OutShS.voS` the statement's OUT-C verifier is the family at its verdict (`hFb`), at
every statement of the deployed fixture. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises _ := vdByte ([] : List (TItem × Dig)) ≠ 1
  honestAccepts s := OutShS.voS fxCfgS s.verdict = (fxCfgS.pubAt s).output

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, by show vdByte ([] : List (TItem × Dig)) ≠ 1; unfold vdByte Block.absAt; simp, (OutShS.pubAt_outputS fxCfgS _).symm⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutCvF
