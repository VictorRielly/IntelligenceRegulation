/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers): **OUT-C's census-to-`StgTrueAt` step at S** (the
reduction lane's `OpnOS.OutTrueStepF` hypothesis, per oracle, at S's actual objects), the OUT-C twin of `SWTruS`, and
with it OUT-C's side event `CbOutXF` inside OUT-C's opening event at the objects read at each oracle.

Generic, at the generic block tower (`SBTrace.JTraceG`), an extractor `xE`, a per-verdict family `F` and a stage family
with `SWOutRd.HOvO`:
* **`jcspd_outc_trueAtF`** (`PerOutO.jcspd_outc_trueAt` at `xE` and the reader `vdWout F`, given the read-back `hW`);
* **`jio_out_viewT`** (the OUT-C half of `JRunProf.jrun_stages_io_view` at a stage family with `HOvO`: `JRunStage.jOutc_io`
  and `SWTr.jcsr_hXT`);
* **`cbOut_trueAtF`** (`CBOpen.cbOut_trueAt`'s twin: reading `SWOutRd.jcsr_outc_rdT`, the operations through the
  blocks `SBTrace.jst_opsG`);
* **`outTrueStepT`**: `OutTrueStepF`'s implication at one oracle.

At S (families and schedule at the prover's statement, `cxS`, `voS cfg`, `xJSS`), at ANY window prover `Ap` (so at
`SWPassE.ApSE` and at the `vOCSE2` prover alike):
* **`outTrueStepS`**: the step, from the plain operation split `hopsS` (the window system's `hopsO`), `6 < n0` and the
  statement's verdict below `256` (the header carries the verdict as one byte, `SWOutSdS.vd_clsHdr`);
* **`xoutSdF_mem`**: `CbOutXF … G → OpnOS.jcsOpenEvOutG …` at the objects read at `G` (`OpnOS.cbOutF_mem`).

Named inputs, none a conclusion: `hopsS`, `h6`, `hv` (the verdict bound: wherever OUT-C's relation is refused the
verdict is at most `1`, `SWOutSat.not_outSatVS`, so the bundle's OUT-C side event is taken with `verdict ≤ 1`), the
public `hL20`, `hhf`, `hs`, `hL`. No probability bound is added; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a verdict below `256` reads back from its byte; failure control: `256`
does not (its byte is `0`), so the verdict premise is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutFF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutRd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnOS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.PerOutO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWDecO
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWTruO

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_outFrame_ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RdUniq (jcsu_rd_unique jcsu_acc_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh jBlockTowerG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace (MaskOps JTraceG jBlkOpsG preOpsG jst_opsG jpre_fitG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (bindPreT jcsr_hXT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx stgCsvG stgMsvG cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutF (JcsOpenOutOkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutFF (StOutOpenFailF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutRd (HOvO preOpsG_bindPre jcsr_outc_rdT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOS (OutTrueStepF cbOutF_mem jcsOpenEvOutG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutXSF (CbOutXF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog)

/-! ## 1. Generic -/

section Gen

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **OUT-C'S `StgTrueAt` AT AN EXTRACTOR AND A PER-VERDICT FAMILY** (`PerOutO.jcspd_outc_trueAt` at `xE` and the
reader `vdWout F`, given the read-back `hW`). -/
theorem jcspd_outc_trueAtF (U : K) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (F : ℕ → OutcV) (Vo : OutcV)
    (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (n0 hdrLen rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hW : (vdWout F (τ.take n0)).bp = Vo.bp)
    (hok : JcsOpenOutOkG U xE key domain hs hL Vo hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S G Lg τ)
    (hdr0 : List Op) (core0 : Block.Core) (ch0 : List Fp2) (rs0 : List Block.SlotRec)
    (h0 : StgRd key domain L (fun _ => Vo.bp) 2 hdrLen OutcV.bga G τ hdr0 core0 ch0 rs0)
    (accW : Block.Acc) (t4 : Tr)
    (hWs : StageFS.stageSlots (liftH G) Vo.bp 2 OutcV.bga core0
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok (ch0, rs0, accW, t4))
    (hout : accW.claims.out = [])
    (hinp : ∀ (rest : List Op) (c : Block.ZClaim), c ∈ accW.claims.inp →
      csIO (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr0 ++ rest))) .inp c = c.value.toK U) :
    StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      (fun v _ => ((vdWout F) (v.2.take n0)).bp)
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH hdrLen (hdrLen + 4 + 2) csIO)
      (stgMsvG U xE S (hdrLen + 3)) G Lg τ := by
  refine ssh_trueAt_of_split U key domain _ 2 hdrLen OutcV.bga _ _ _ _ G Lg τ
    (ssh_readO key domain F Vo.bp hdrLen n0 _ G Lg τ hW hgt) ?_ hok.2.1
  refine ssh_claimsAt_of_split U key domain _ 2 hdrLen OutcV.bga _ _ G Lg τ
    (fun hdr core ch rs hrd acc t' hacc k q hq => hok.1 hdr core ch rs hrd acc t' hacc k q hq) ?_
  intro hdr core ch rs hrd acc t' hacc k q hq
  have hh := (jcsu_rd_unique key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga G τ (fun _ => hgt) hdr core ch rs hdr0
    core0 ch0 rs0 hrd h0).1
  obtain ⟨-, hacc'⟩ := jcsu_acc_eq key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga G τ (fun _ => hgt) hdr core ch rs
    hdr0 core0 ch0 rs0 hrd h0 acc accW t' t4 hacc hWs
  subst hacc'
  subst hh
  refine ⟨fun z hz => ?_, fun z hz => by rw [hout] at hz; cases hz⟩
  have e := hinp (StageFS.stageRootOps Vo.bp core 2 ++ Block.fullOps Vo.bp 0 (core.slots.take k)
    ++ Block.slotPreOps Vo.bp k q) z hz
  simp only [List.append_assoc] at e ⊢
  exact e


variable {SrcC FP Blk WideClaims JointProof : Type} {key : Option Dig} {domain : List UInt8}

/-- **OUT-C's IO half on J's view at any trace of the generic tower** (the OUT-C half of
`JRunProf.jrun_stages_io_view` at a stage family with `HOvO`): every `B_out` claim OUT-C opens is true under `jCsIOO`
at every view of an operation list starting with the bind prefix. -/
theorem jio_out_viewT (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : (QB L → Dig) → List (QB L × Dig)) (Vi : IncV) (p : RtPart) (Vo : OutcV)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
    {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ} {segs : (QB L → Dig) → List (List UInt8)}
    (hOv : HOvO I Vo) (Rt : JRt key domain L E R I) {G : QB L → Dig}
    (T : JTraceG E R I JT J LC tags cfg fH l segs G)
    (hc : CensusTrue U ev (jcXr xJ absOf Lg E R segs G) T.c) :
    ∃ accW : Acc, (∃ ch recs t4, StageFS.stageSlots (liftH G) Vo.bp 2 OutcV.bga T.outSeg.core
        (Vo.frame (liftH G) (T.st ZK60.J.blocks).1) = .ok (ch, recs, accW, t4))
      ∧ ∀ (rest : List Op) (c : Block.ZClaim), c ∈ accW.claims.inp →
        jCsIOO U ev xJ Rt.rootPos (stgVw absOf (Lg G) (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (bindPreT Rt T ++ rest))) .inp c = c.value.toK U := by
  obtain ⟨-, -, -, ⟨tO, hto, hmo⟩, -⟩ := T.census_spec
  have hv := hOv G _ _ _ _ _ T.houtC
  rw [hto, T.hic] at hv
  obtain ⟨aO, hsO, hO⟩ := jOutc_io U hU ev (jcXr xJ absOf Lg E R segs G) (liftH G) Vo T.outSeg _ T.tr2 tO hv
    (hc _ hmo)
  refine ⟨aO, hsO, fun rest c hcm => ?_⟩
  show ioSem U ev (jXv xJ Rt.rootPos _) (ZK60.J.sites - 1) c = c.value.toK U
  rw [jcsr_hXT Rt T xJ absOf Lg rest]
  exact hO c hcm

/-- **OUT-C'S `StgTrueAt` AT THE WINDOW PROVER ON A TRACE OF THE GENERIC TOWER** (the twin of `CBOpen.cbOut_trueAt` at
an extractor `xE`, a per-verdict family `F` with the read-back `hW`, and a stage family with `HOvO`): OUT-C's opening
facts at the prover's log and transcript, with the census true of the matrix read from that log, give `StgTrueAt`. -/
theorem cbOut_trueAtF (U : K) (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (F : ℕ → OutcV) (Vo : OutcV) (n0 rA rH S hdrO : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
    {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ} {segs : (QB L → Dig) → List (List UInt8)}
    (hOv : HOvO I Vo) (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (hM : MaskOps J mS)
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) {G : QB L → Dig}
    (T : JTraceG E R I JT J LC tags cfg fH l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS
      (T.blk j hj), op.len ≤ L)
    (hcanO : Block.CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hO : (preOpsG Rt mS T ZK60.J.blocks).length + 2 = hdrO)
    (hops : ops (A.run G) = preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
      ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)
    (hW : (vdWout F ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))).take n0)).bp = Vo.bp)
    (hc : CensusTrue U jcsEv (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs G) T.c)
    (hok : JcsOpenOutOkG U xE key domain hs hL Vo hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))) :
    StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrO OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      (fun v _ => ((vdWout F) (v.2.take n0)).bp)
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH hdrO (hdrO + 4 + 2) (jCsIOO U jcsEv xJ Rt.rootPos))
      (stgMsvG U xE S (hdrO + 3)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  obtain ⟨accW0, ⟨chW, recsW, t4W, hSW⟩, hinpW⟩ := jio_out_viewT (key := key) (domain := domain) U hU jcsEv xJ
    (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) Vi p Vo hOv Rt T hc
  obtain ⟨ch, rs, hrd⟩ := jcsr_outc_rdT hL20 Vi p Vo hOv Rt mS hM hgeom hdecS T hfitB hcanO hshO rest hrest
  rw [← hops, hO] at hrd
  have hv := hOv G _ _ _ _ _ T.houtC
  obtain ⟨-, -, chV, recsV, accJ, accV, t4V, t5, t6, hstV, -, -, -, -, -, -, -, -, hout, -, -, -, -, -⟩ :=
    jOutcVerify_ok (liftH G) Vo _ _ _ _ _ hv
  rw [hstV] at hSW
  simp only [Except.ok.injEq, Prod.mk.injEq] at hSW
  obtain ⟨-, -, hWV, -⟩ := hSW
  subst hWV
  have e := jst_opsG Rt mS hM hgeom hdecS T ZK60.J.blocks le_rfl
  rw [jcsr_outFrame_ops, e, ← runOps_append] at hstV
  obtain ⟨-, -, -, -, ⟨acc0, t0', hacc0⟩, -⟩ := id hrd
  have hacc0' : StageFS.stageSlots (liftH G) Vo.bp 2 OutcV.bga T.outSeg.core
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
        (preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest)) = .ok (ch, rs, acc0, t0') := hacc0
  rw [hstV] at hacc0'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hacc0'
  obtain ⟨hc1, hc2, -, -⟩ := hacc0'
  subst hc1
  subst hc2
  have hinp : ∀ (rest' : List Op) (c : Block.ZClaim), c ∈ accV.claims.inp →
      jCsIOO U jcsEv xJ Rt.rootPos (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (A.runLog G).2
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          ((preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest) ++ rest'))) .inp c
        = c.value.toK U := by
    intro rest' c hc'
    obtain ⟨more, hmore⟩ := preOpsG_bindPre Rt mS T ZK60.J.blocks
    have el : (preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest) ++ rest'
        = bindPreT Rt T ++ (more ++ (rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++ rest')) := by
      rw [hmore]
      simp only [List.append_assoc]
    rw [el]
    exact hinpW (more ++ (rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++ rest')) c hc'
  exact jcspd_outc_trueAtF U xE key domain hs hL F Vo hgt n0 hdrO rA rH S (jCsIOO U jcsEv xJ Rt.rootPos) G _ _ hW hok
    (preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest) T.outSeg.core chV recsV hrd accV t4V
    hstV hout hinp

/-- **`OpnOS.OutTrueStepF`'S IMPLICATION AT ONE ORACLE** on the generic tower, at a stage family with `HOvO`, from the
OUT-C decoder's guarantee, the blocks' fit, the window prover's operations and the verdict read-back on every trace. -/
theorem outTrueStepT (U : K) (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (F : ℕ → OutcV) (Vo : OutcV) (n0 rA rH S hdrO : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (LC : (HIn → Dig) → LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (l : ℕ) (segs : (QB L → Dig) → List (List UInt8))
    (hOv : HOvO I Vo) (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (hM : MaskOps J mS)
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) (G : QB L → Dig)
    (hfitT : ∀ T : JTraceG E R I JT J LC tags cfg fH l segs G, ∀ j (hj : j < ZK60.J.blocks),
      ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (hcanT : ∀ T : JTraceG E R I JT J LC tags cfg fH l segs G,
      Block.CoreCanon T.outSeg.core ∧ StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (hopsT : ∀ T : JTraceG E R I JT J LC tags cfg fH l segs G, ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ L)
      ∧ (preOpsG Rt mS T ZK60.J.blocks).length + 2 = hdrO
      ∧ ops (A.run G) = preOpsG Rt mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
        ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)
    (hWT : JTraceG E R I JT J LC tags cfg fH l segs G →
      (vdWout F ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))).take n0)).bp = Vo.bp) :
    OutTrueStepF U xE key domain hs hL Vi p F Vo n0 rA rH S hdrO xJ E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))) JT l segs Rt A ops G := by
  intro hacc hc hok hfail
  obtain ⟨T⟩ : Nonempty (JTraceG E R I JT J LC tags cfg fH l segs G) := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨rest, hrest, hO, hops⟩ := hopsT T
  exact hfail ⟨hok, cbOut_trueAtF U hU xE key domain hs hL hL20 Vi p F Vo n0 rA rH S hdrO xJ hgt hOv Rt mS hM hgeom
    hdecS A ops T (hfitT T) (hcanT T).1 (hcanT T).2 rest hrest hO hops (hWT T) (hc T) hok⟩

end Gen

/-! ## 2. At S -/

section AtS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (RtSS xJSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWNumO (hgt_O)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar (jpS_hM jpS_hgeom sRS_hdecS sRS_hfitB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBBr (firstS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSdS (TrOS vd_clsHdr)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDecO (hdecO_S)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Algebra GF K]

include hhf in
/-- **OUT-C'S CENSUS-TO-`StgTrueAt` STEP AT S** (`OpnOS.OutTrueStepF`'s implication at the oracle `G`, at the objects
`XoutSdFE` reads there: S's families and schedule at the prover's statement, S's salted extractor `cxS`, S's verifier
family `voS cfg` and the statement's verifier, J's matrix reading `xJSS`), at ANY window prover `Ap` whose operations on
every trace are the run's through OUT-C's slots and a fitting tail (`hopsS`, the window system's `hopsO` in its plain
form). Inputs: `6 < n0` (the read-back prefix) and the statement's verdict below `256` (the header's one-byte verdict;
`≤ 1` wherever OUT-C's relation is refused, `SWOutSat.not_outSatVS`). -/
theorem outTrueStepS (U : K) (hU : U ^ 2 = algebraMap GF K 7) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (n0 rH S hdrO : ℕ) (h6 : 6 < n0) {β : Type} (Ap : OC (QB Lq) Dig β) (ops : β → List Op) (G : QB Lq → Dig)
    (hv : (sOfA Lq s0 A G).verdict < 256)
    (hopsS : ∀ T : TrOS Lq hL20 R cfg s0 A G, ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq)
      ∧ (preOpsG (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T ZK60.J.blocks).length + 2 = hdrO
      ∧ ops (Ap.run G) = preOpsG (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T ZK60.J.blocks
        ++ rtOutcFrame (voS cfg (sOfA Lq s0 A G).verdict).stageIndex (voS cfg (sOfA Lq s0 A G).verdict).pub.wDigest
        ++ StageFS.stageRootOps (voS cfg (sOfA Lq s0 A G).verdict).bp T.outSeg.core 2
        ++ Block.fullOps (voS cfg (sOfA Lq s0 A G).verdict).bp 0 T.outSeg.core.slots ++ rest) :
    OutTrueStepF U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.key cfg.domain hs hL (viDS cfg) (pDS cfg)
      (voS cfg) (voS cfg (sOfA Lq s0 A G).verdict) n0 76 rH S hdrO (xJSS Lq hL20 R cfg U)
      (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
      (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) ZK60.J.blocks (aSg (aProj s0 A))
      (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) Ap ops G :=
  outTrueStepT U hU (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.key cfg.domain hs hL hL20 (viDS cfg) (pDS cfg)
    (voS cfg) (voS cfg (sOfA Lq s0 A G).verdict) n0 76 rH S hdrO (xJSS Lq hL20 R cfg U) (hgt_O cfg _)
    (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
    (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (jpS cfg (sOfA Lq s0 A G)) (laterChainR lrV2)
    (cfg.pubAt (sOfA Lq s0 A G)).tags
    (jCfgV2 (cfg.pubAt (sOfA Lq s0 A G)).blockKey (cfg.pubAt (sOfA Lq s0 A G)).nttLog)
    (fun H => firstS lrV2 H (cfg.pubAt (sOfA Lq s0 A G))) ZK60.J.blocks (aSg (aProj s0 A))
    (fun G' _ _ _ _ _ h => OutShS.stagePub_outCS (H := liftH G') (V := cfg.pubAt (sOfA Lq s0 A G)) h)
    (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) (jpS_hM cfg (sOfA Lq s0 A G))
    (jpS_hgeom cfg (sOfA Lq s0 A G))
    (fun G' k raw b' p' fr fin h => sRS_hdecS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) (sOfA Lq s0 A G) G' k raw b' p' fr
      fin h)
    Ap ops G
    (fun T j hj => sRS_hfitB cfg (icsDS hL20 cfg) hL20 (sOfA Lq s0 A G) (sOfA Lq s0 A G) G _ _ _ _ _ (T.blk j hj))
    (fun T => hdecO_S Lq hL20 cfg (sOfA Lq s0 A G) G T.rawO _ _ _ T.hdecOut)
    hopsS
    (fun T => by
      obtain ⟨rest, -, -, hops⟩ := hopsS T
      obtain ⟨more, hmore⟩ := preOpsG_bindPre (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T
        ZK60.J.blocks
      have e : vdWout (voS cfg) ((opTrace (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (ops (Ap.run G))).take
          n0) = voS cfg (sOfA Lq s0 A G).verdict := by
        rw [hops, hmore]
        simp only [SWTr.bindPreT, List.append_assoc]
        exact vd_clsHdr (liftH G) _ (cfg.hw (sOfA Lq s0 A G).hdr) (sOfA Lq s0 A G).inRoot (sOfA Lq s0 A G).verdict _
          n0 h6 hv (voS cfg)
      rw [e])

include hhf in
/-- **OUT-C'S SIDE EVENT AT S IS INSIDE OUT-C'S OPENING EVENT AT THE OBJECTS READ AT THE ORACLE** (`OpnOS.cbOutF_mem`
with `outTrueStepS`), at any window prover `Ap` with the plain `hopsS`, where the statement's verdict is below `256`. -/
theorem xoutSdF_mem (U : K) (hU : U ^ 2 = algebraMap GF K 7) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (n0 rH S hdrO : ℕ) (h6 : 6 < n0) {β : Type} (Ap : OC (QB Lq) Dig β) (ops : β → List Op) (G : QB Lq → Dig)
    (hv : (sOfA Lq s0 A G).verdict < 256)
    (hopsS : ∀ T : TrOS Lq hL20 R cfg s0 A G, ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq)
      ∧ (preOpsG (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T ZK60.J.blocks).length + 2 = hdrO
      ∧ ops (Ap.run G) = preOpsG (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T ZK60.J.blocks
        ++ rtOutcFrame (voS cfg (sOfA Lq s0 A G).verdict).stageIndex (voS cfg (sOfA Lq s0 A G).verdict).pub.wDigest
        ++ StageFS.stageRootOps (voS cfg (sOfA Lq s0 A G).verdict).bp T.outSeg.core 2
        ++ Block.fullOps (voS cfg (sOfA Lq s0 A G).verdict).bp 0 T.outSeg.core.slots ++ rest)
    (hX : CbOutXF U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.key cfg.domain hs hL (viDS cfg) (pDS cfg)
      (voS cfg) (voS cfg (sOfA Lq s0 A G).verdict) n0 76 rH S hdrO (xJSS Lq hL20 R cfg U)
      (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
      (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) ZK60.J.blocks (aSg (aProj s0 A))
      (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) Ap ops G) :
    jcsOpenEvOutG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.key cfg.domain hs hL
      (voS cfg (sOfA Lq s0 A G).verdict) hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S
      (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
      (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) ZK60.J.blocks (aSg (aProj s0 A)) Ap ops G :=
  cbOutF_mem U _ cfg.key cfg.domain hs hL (viDS cfg) (pDS cfg) (voS cfg) _ n0 76 rH S hdrO _ _ _ _ _ _ _ _ _ _ Ap ops G
    (outTrueStepS Lq hL20 R cfg hhf hs hL U hU s0 A n0 rH S hdrO h6 Ap ops G hv hopsS) hX

end AtS

/-! ## 3. Non-vacuity -/

/-- Premises: the header's one-byte verdict reads back a verdict below `256` (`1` at the fixture). Failure control: a
verdict of `256` or more does not read back (its byte is `0`), so the premise `hv` is load-bearing. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises v := v < 256 ∧ (UInt8.ofNat v).toNat = v
  honestAccepts v := (UInt8.ofNat (v + 255)).toNat ≠ v + 255

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), ⟨by norm_num, by show (UInt8.ofNat 1).toNat = 1; decide⟩, by show (UInt8.ofNat (1 + 255)).toNat ≠ 1 + 255; decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWTruO
