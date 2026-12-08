/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 33: **IN-C's census-to-`StgTrueAtC` step at S's stage
family** (the reduction lane's `OpnIS.InTrueStepG` hypothesis, per oracle, at S's actual objects), and with it IN-C's
side event `SWInCS.XinSdS` included in IN-C's opening event at the objects read at each oracle's statement.

Generic, at ANY block stage and block tower (a trace of `ZK60.J.RunTrace`) and ANY stage family `I` with `hIv` (an
accepted IN-C step of `I G` is an accepted `jIncVerify` at `Vi`; at S `SWTr.hIv_cfgS`):
* `jrun_io_inT` (the IN-C half of `JRunInst.jrun_stages_io_S`), `jio_in_viewT` (the IN-C half of
  `JRunProf.jrun_stages_io_view`, the view's matrix by `SWTr.jcsr_hXT`);
* `jcsci_inc_rdWT` (`ComposeI.jcsci_inc_rdW` at `SWTr.pre0T` / `bindPreT`);
* **`cbIn_trueAtCT`** (`CBOpen.cbIn_trueAtC` at an extractor `xE` and endpoint `epX`, through
  `SWTru.jcspi_inc_trueAtCG`);
* **`inTrueStepT`**: `OpnIS.InTrueStepG`'s implication at one oracle, from the decoder's canonicity and the window
  prover's operations `pre0T ++ rest` (the IN-C cover's own premises `hcanT`, `hopsA`).

At S (families at the prover's statement `sOfA … G`, schedule `SWInCS.RtSS`, extractor `cxS`, endpoint `SWInCS.epSS`,
window prover `(SWInCS.ApSS …).bind (ret ∘ f)`):
* **`inTrueStepS`**: the step at every oracle;
* **`xinSdS_mem`**: `XinSdS … G → OpnIS.jcsOpenEvInG` at the objects read at `G` (`OpnISp.cbInG_mem`);
* **`xinSdS_bound`**: `Pr[XinSdS] ≤ ε` from `Pr[fun G => jcsOpenEvInG (objects at G) … G] ≤ ε`
  (`OpnISp.cbInG_open_boundP`); that bound is the reduction lane's part (C).

Named inputs, none a conclusion: `hcan` (the IN-C decoder's canonicity, `FinalCSJ3`'s), `hopsA` (the window system's,
as in `SWInCS.hcInSd_S`), the public facts `hL20`, `hhf`, `hs`, `hL`. No probability bound is added; the constant does
not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S's deployed configuration `hIv` holds at S's stage family and IN-C's
head draws are `15`; failure control: a refusing IN-C step (`none`) is no accepted step.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWInCS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTru
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnISp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeI
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWTruS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_bind_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen (JcsOpenInOkG StInOpenFailG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTru (jcspi_inc_trueAtCG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (bindPreT pre0T jInHead_opsT jcsr_hXT hIv_cfgS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnIS (jcsOpenEvInG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnISp (cbInG_mem cbInG_open_boundP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWStg (CbInXG)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JHonest
open scoped ENNReal

/-! ## 1. IN-C's IO half and reading at any block stage, tower and stage family -/

section Gen

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **IN-C's IO half on any trace** (the IN-C half of `JRunInst.jrun_stages_io_S` at a stage family `I` whose accepted
IN-C steps are accepted `jIncVerify`s at `Vi`). -/
theorem jrun_io_inT (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : ℕ → K)
    (H : HIn → Dig) (Vi : IncV) (p : RtPart) {Bytes : Type}
    {E : Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {B : BlockSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : StageSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {BT : ZK60.B6b.BlockTowerIface (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof).TS
      (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof).CS
      (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof).Dig
      (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof).SrcClaims
      (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof).TowerProof}
    {JT : ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof} {l : ℕ} {segs : List Bytes}
    (hIv : ∀ seg t t' recs pend br, I.inC seg t = some (t', recs, pend, br) →
      ∃ e, jIncVerify H Vi e seg.1 t = .ok ((recs, pend), t'))
    (T : ZK60.J.RunTrace E R B I BT JT l segs) (hc : CensusTrue U ev X T.c) :
    ∃ accW : Acc, (∃ recs t4, stSlotsLoop H (Vi.bp (incCtx Vi.pub (Vi.headCh H T.inSeg.1.core
        (jIncFrame H Vi (R.bindRoot (R.state T.tr0) T.root T.tr0))).1)) (incElog Vi.pub Vi.geo.bLogN) Fp2.zero Fp2.zero
        Fp2.zero [] 0 T.inSeg.1.core.slots {} (Vi.slotT H T.inSeg.1.core (jIncFrame H Vi (R.bindRoot (R.state T.tr0)
        T.root T.tr0))) = .ok (recs, accW, t4))
      ∧ ∀ c ∈ accW.claims.out, ioSem U ev X 0 c = c.value.toK U := by
  obtain ⟨-, -, ⟨ti, hti, hmi⟩, -, -⟩ := T.census_spec
  obtain ⟨e, hv⟩ := hIv _ _ _ _ _ _ T.hinC
  rw [hti, T.hpending] at hv
  exact jInc_io U hU ev X H Vi e T.inSeg.1 _ T.tr1 ti hv (hc _ hmi)

variable {key : Option Dig} {domain : List UInt8}

/-- **IN-C's IO half on J's view at any trace** (the IN-C half of `JRunProf.jrun_stages_io_view`): every `B_in` claim
IN-C leaves is true under `jCsIOI` at every view of an operation list starting with the bind prefix. -/
theorem jio_in_viewT (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : (QB L → Dig) → List (QB L × Dig)) (epX : StgVw L → Block.ZClaim → K) (Vi : IncV) (p : RtPart)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {l : ℕ} {segs : (QB L → Dig) → List (List UInt8)}
    {Bk : BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {BT : ZK60.B6b.BlockTowerIface (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof).TS
      (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof).CS
      (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof).Dig
      (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof).SrcClaims
      (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof).TowerProof}
    (hIv : ∀ G seg t t' recs pend br, (I G).inC seg t = some (t', recs, pend, br) →
      ∃ e, jIncVerify (liftH G) Vi e seg.1 t = .ok ((recs, pend), t'))
    (Rt : JRt key domain L E R I) {G : QB L → Dig}
    (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G))
    (hc : CensusTrue U ev (jcXr xJ absOf Lg E R segs G) T.c) :
    ∃ accW : Acc, (∃ recs t4, stSlotsLoop (liftH G) (Vi.bp (incCtx Vi.pub (Vi.headCh (liftH G) T.inSeg.1.core
        (jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0))).1)) (incElog Vi.pub Vi.geo.bLogN)
        Fp2.zero Fp2.zero Fp2.zero [] 0 T.inSeg.1.core.slots {} (Vi.slotT (liftH G) T.inSeg.1.core
        (jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0))) = .ok (recs, accW, t4))
      ∧ ∀ (rest : List Op) (c : Block.ZClaim), c ∈ accW.claims.out →
        jCsIOI U ev xJ Rt.rootPos epX (stgVw absOf (Lg G) (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (bindPreT Rt T ++ rest))) .out c = c.value.toK U := by
  obtain ⟨aI, hsI, hI⟩ := jrun_io_inT U hU ev (jcXr xJ absOf Lg E R segs G) (liftH G) Vi p (hIv G) T hc
  refine ⟨aI, hsI, fun rest c hcm => ?_⟩
  show ioSem U ev (jXv xJ Rt.rootPos _) 0 c = c.value.toK U
  rw [jcsr_hXT Rt T xJ absOf Lg rest]
  exact hI c hcm

/-- **IN-C's reading at a given slot loop on any trace** (`ComposeI.jcsci_inc_rdW` at `SWTr.pre0T` / `bindPreT`). -/
theorem jcsci_inc_rdWT (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (cx0 : IncCtx)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {l : ℕ} {segs : (QB L → Dig) → List (List UInt8)}
    {Bk : BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {BT : ZK60.B6b.BlockTowerIface (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof).TS
      (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof).CS
      (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof).Dig
      (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof).SrcClaims
      (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof).TowerProof}
    (Rt : JRt key domain L E R I)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    {G : QB L → Dig} (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G))
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (recs : List Block.SlotRec) (accW : Block.Acc) (t4 : Tr)
    (hW : stSlotsLoop (liftH G) (Vi.bp (incCtx Vi.pub (Vi.headCh (liftH G) T.inSeg.1.core
        (jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0))).1)) (incElog Vi.pub Vi.geo.bLogN)
        Fp2.zero Fp2.zero Fp2.zero [] 0 T.inSeg.1.core.slots {} (Vi.slotT (liftH G) T.inSeg.1.core
        (jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0))) = .ok (recs, accW, t4)) :
    StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) (incHeadDraws Vi.pub) (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (pre0T Rt T ++ rest))
        (bindPreT Rt T ++ jIncFrameOps Vi) T.inSeg.1.core
        (Vi.headCh (liftH G) T.inSeg.1.core (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
          (bindPreT Rt T ++ jIncFrameOps Vi))).1 recs
      ∧ stSlotsLoop (liftH G) (Vi.bp (incCtx Vi.pub (Vi.headCh (liftH G) T.inSeg.1.core
          (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (bindPreT Rt T ++ jIncFrameOps Vi))).1))
          (incElog Vi.pub Vi.geo.bLogN) Fp2.zero Fp2.zero Fp2.zero [] 0 T.inSeg.1.core.slots {}
          (Vi.slotT (liftH G) T.inSeg.1.core
            (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (bindPreT Rt T ++ jIncFrameOps Vi)))
        = .ok (recs, accW, t4) := by
  have hfr : jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0)
      = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (bindPreT Rt T ++ jIncFrameOps Vi) := by
    rw [jIncFrame_ops, jInHead_opsT Rt T, runOps_append]
  rw [hfr] at hW
  refine ⟨?_, hW⟩
  have hs : Vi.slots (liftH G) T.inSeg.1.core
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (bindPreT Rt T ++ jIncFrameOps Vi))
      = .ok (recs, accW, t4) := hW
  obtain ⟨acc', hst⟩ := ZK60.ProtocolClassify.stg_inc_stageSlots (liftH G) Vi T.inSeg.1.core _ recs accW t4 hs
  obtain ⟨-, -, hfitI⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
  obtain ⟨M, hM⟩ : ∃ M, Rt.inOps T.inSeg = jIncFrameOps Vi ++ (StageFS.stageRootOps (Vi.bp cx0) T.inSeg.1.core
      (incHeadDraws Vi.pub) ++ Block.fullOps (Vi.bp cx0) 0 T.inSeg.1.core.slots) ++ M :=
    ⟨_, by rw [hin, ZK60.ProtocolClassify.rtPartStps_ops]; rfl⟩
  refine ⟨?_, ?_, hcan, ⟨T.inSeg.2.1.1, T.inSeg.2.1.2.1⟩, ⟨acc', t4, hst⟩, M ++ rest, ?_, ?_⟩
  · simp [bindPreT, jBindOps, jIncFrameOps]
  · intro op hop
    simp only [bindPreT, List.mem_append] at hop
    rcases hop with (h | h) | h
    · exact Rt.hhdrFit op h
    · exact jcsr_bind_fit _ _ hL20 op h
    · exact jIncFrameOps_fit Vi L hL20 op h
  · intro op hop
    rcases List.mem_append.mp hop with h | h
    · exact hfitI op (by rw [hM]; exact List.mem_append_right _ h)
    · exact hrest op h
  · rw [show pre0T Rt T = bindPreT Rt T ++ Rt.inOps T.inSeg from rfl, hM,
      ZK60.ProtocolClassify.stg_incBp_root Vi cx0 (incCtx Vi.pub (Vi.headCh (liftH G)
      T.inSeg.1.core (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (bindPreT Rt T ++ jIncFrameOps Vi))).1),
      ZK60.ProtocolClassify.stg_incBp_full Vi cx0 (incCtx Vi.pub (Vi.headCh (liftH G)
      T.inSeg.1.core (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (bindPreT Rt T ++ jIncFrameOps Vi))).1)]
    simp only [List.append_assoc]

variable [Fintype K] [DecidableEq K]

/-- **IN-C'S `StgTrueAtC` AT THE WINDOW PROVER, at an extractor and any trace** (`CBOpen.cbIn_trueAtC` at `xE`, `epX`,
a stage family with `hIv`, and a trace of any block stage and tower). -/
theorem cbIn_trueAtCT (U : K) (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L) (epX : StgVw L → Block.ZClaim → K)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (n0 rA rH S : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {l : ℕ} {segs : (QB L → Dig) → List (List UInt8)}
    {Bk : BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {BT : ZK60.B6b.BlockTowerIface (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof).TS
      (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof).CS
      (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof).Dig
      (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof).SrcClaims
      (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof).TowerProof}
    (hIv : ∀ G seg t t' recs pend br, (I G).inC seg t = some (t', recs, pend, br) →
      ∃ e, jIncVerify (liftH G) Vi e seg.1 t = .ok ((recs, pend), t'))
    (Rt : JRt key domain L E R I)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hm : incHeadDraws Vi.pub = 15)
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) {G : QB L → Dig}
    (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G))
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hops : ops (A.run G) = pre0T Rt T ++ rest)
    (hc : CensusTrue U jcsEv (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs G) T.c)
    (hok : JcsOpenInOkG U xE epX key domain hs hL Vi (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e
      rA rH S G (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))) :
    StgTrueAtC U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Block.absOfC (chainEncB key domain hs L hL))
      (fun v ch => ((vdWin Vi) (v.2.take n0)).bp (incCtx ((vdWin Vi) (v.2.take n0)).pub ch))
      (fun v k => incElog ((vdWin Vi) (v.2.take n0)).pub ((vdWin Vi) (v.2.take n0)).geo.bLogN k)
      (SWExt.stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH (Rt.hdr.length + 4)
        (Rt.hdr.length + 4 + 4 + 15) (jCsIOI U jcsEv xJ Rt.rootPos epX))
      (SWExt.stgMsvG U xE S (Rt.hdr.length + 4 + 3)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  obtain ⟨accW, ⟨recsW, t4W, hW⟩, houtW⟩ := jio_in_viewT U hU jcsEv xJ (Block.absOfC (chainEncB key domain hs L hL))
    (wLog A) epX Vi p hIv Rt T hc
  obtain ⟨h0, hloop⟩ := jcsci_inc_rdWT hL20 Vi p cx0 Rt hin T hcan rest hrest recsW accW t4W hW
  rw [← hops, hm] at h0
  have hout : ∀ (rest' : List Op) (c : Block.ZClaim), c ∈ accW.claims.out →
      jCsIOI U jcsEv xJ Rt.rootPos epX
        (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (A.runLog G).2
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) ((bindPreT Rt T ++ jIncFrameOps Vi) ++ rest'))) .out c
        = c.value.toK U := by
    intro rest' c hc'
    have e := houtW (jIncFrameOps Vi ++ rest') c hc'
    rw [← List.append_assoc] at e
    exact e
  exact jcspi_inc_trueAtCG U xE epX key domain hs hL Vi n0 (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q
    ogStage.e rA rH S (jCsIOI U jcsEv xJ Rt.rootPos epX) (fun _ _ => rfl) G _ _ hgt hok _ _ _ _ h0 accW t4W hloop hout

/-- **`OpnIS.InTrueStepG`'s implication at one oracle**, at a stage family with `hIv`, from the decoder's canonicity
and the window prover's operations `pre0T ++ rest` on every trace at that oracle. -/
theorem inTrueStepT (U : K) (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L) (epX : StgVw L → Block.ZClaim → K)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (n0 rA rH S : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (B : (QB L → Dig) → BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2)
      (List UInt8))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8))
    (hIv : ∀ G seg t t' recs pend br, (I G).inC seg t = some (t', recs, pend, br) →
      ∃ e, jIncVerify (liftH G) Vi e seg.1 t = .ok ((recs, pend), t'))
    (Rt : JRt key domain L E R I)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hm : incHeadDraws Vi.pub = 15)
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) (G : QB L → Dig)
    (hcanT : ∀ T : ZK60.J.RunTrace (E G) (R G) (B G) (I G) (BT G) (JT G) l (segs G), Block.CoreCanon T.inSeg.1.core)
    (hopsA : ∀ T : ZK60.J.RunTrace (E G) (R G) (B G) (I G) (BT G) (JT G) l (segs G),
      ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ L) ∧ ops (A.run G) = pre0T Rt T ++ rest) :
    RunAcc E R B I BT JT l segs G →
    CensusOK E R B I BT JT l segs U jcsEv (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs)
      G →
    JcsOpenInOkG U xE epX key domain hs hL Vi (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) →
    ¬ StInOpenFailG U xE epX key domain hs hL Vi n0 (Rt.hdr.length + 4) rA rH S
      (jCsIOI U jcsEv xJ Rt.rootPos epX) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  intro hacc hc hok hfail
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨rest, hrest, hops⟩ := hopsA T
  exact hfail ⟨hok, cbIn_trueAtCT U hU xE epX key domain hs hL hL20 Vi p cx0 n0 rA rH S xJ hIv Rt hin hm hgt A ops T
    (hcanT T) rest hrest hops (hc T) hok⟩

end Gen

/-! ## 2. At S -/

section AtS

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (RtSS ApSS xJSS epSS XinSdS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWNum (hmI_S hgt_S)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS iRL_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA ClA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Exec.StageV (StageSeg)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **IN-C'S CENSUS-TO-`StgTrueAtC` STEP AT S** (`OpnIS.InTrueStepG`'s implication, at every oracle `G`, at the objects
`XinSdS` reads there: S's families and schedule at the prover's statement, S's salted extractor and endpoint, the
window prover). Inputs: the IN-C decoder's canonicity `hcan` and the window system's `hopsA` (both those of
`SWInCS.hcInSd_S`). -/
theorem inTrueStepS (U : K) (hU : U ^ 2 = algebraMap GF K 7) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core)
    (n0 rH S : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op) (G : QB Lq → Dig)
    (hopsA : ∀ (T : ZK60.J.RunTrace (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G) (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G) blocks (aSg (aProj s0 A) G)),
      ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest) :
    RunAcc (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
        (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
        (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
        (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
        (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A)) G →
    CensusOK (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
        (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
        (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
        (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
        (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A)) U jcsEv
        (jcXr (xJSS Lq hL20 R cfg U) (Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
          (wLog ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))))
          (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
          (aSg (aProj s0 A))) G →
    JcsOpenInOkG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key cfg.domain hs hL
      (viDS cfg) ((RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e 41
      rH S G (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
        (ops (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G))) →
    ¬ StInOpenFailG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key cfg.domain hs
      hL (viDS cfg) n0 ((RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hdr.length + 4) 41 rH S
      (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).rootPos
        (epSS Lq hL20 R cfg hs hL U)) G
      (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
        (ops (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G))) := by
  refine inTrueStepT U hU (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key
    cfg.domain hs hL hL20 (viDS cfg) (pDS cfg) rcCx0 n0 41 rH S (xJSS Lq hL20 R cfg U)
    (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
    (hIv_cfgS cfg (sOfA Lq s0 A G)) (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => rfl) (hmI_S cfg)
    (hgt_S cfg hL20) ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))) ops G ?_ hopsA
  intro T
  have e1 := iRL_decodeIn lrV2OC (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G T.raw0
    ((sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G).state T.tr0) ((sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G).pos T.tr0)
  exact hcan (sOfA Lq s0 A G) G _ _ _ _ (e1.symm.trans T.hdecIn)

/-- **IN-C'S SIDE EVENT AT S IS INSIDE IN-C'S OPENING EVENT AT THE OBJECTS READ AT EACH ORACLE** (`OpnISp.cbInG_mem`
with `inTrueStepS`). -/
theorem xinSdS_mem (U : K) (hU : U ^ 2 = algebraMap GF K 7) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core)
    (n0 rH S : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op) (G : QB Lq → Dig)
    (hopsA : ∀ (T : ZK60.J.RunTrace (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G) (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G) blocks (aSg (aProj s0 A) G)),
      ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest)
    (hX : XinSdS Lq hL20 R cfg hhf hs hL U sJ0 decOut d0 o0 s0 A n0 rH S f ops G) :
    jcsOpenEvInG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key cfg.domain hs hL
      (ClA Lq hL20 R cfg hs hL s0 A) (viDS cfg) ((RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hdr.length + 4) ogStage.lc
      ogStage.h ogStage.Q ogStage.e 41 rH S
      (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
      (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
      ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))) ops G :=
  cbInG_mem U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key cfg.domain hs hL
    (ClA Lq hL20 R cfg hs hL s0 A) (viDS cfg) (pDS cfg) n0 41 rH S (xJSS Lq hL20 R cfg U)
    (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
    (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a)))
    ops G (inTrueStepS Lq hL20 R cfg hhf hs hL U hU sJ0 decOut d0 o0 s0 A hcan n0 rH S f ops G hopsA) hX

/-- **(f): `Pr[XinSdS] ≤ ε` FROM THE OPENING EVENT'S BOUND AT THE OBJECTS READ AT EACH ORACLE**
(`OpnISp.cbInG_open_boundP`; the opening event's bound itself is the reduction lane's part (C)). -/
theorem xinSdS_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core)
    (n0 rH S : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op)
    (hopsA : ∀ (G : QB Lq → Dig) (T : ZK60.J.RunTrace (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G) (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G) blocks (aSg (aProj s0 A) G)),
      ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest)
    (ε : ℝ≥0∞)
    (hopen : prH (fun G => jcsOpenEvInG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U)
      cfg.key cfg.domain hs hL (ClA Lq hL20 R cfg hs hL s0 A) (viDS cfg)
      ((RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S
      (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
      (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
      ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))) ops G) ≤ ε) :
    prH (XinSdS Lq hL20 R cfg hhf hs hL U sJ0 decOut d0 o0 s0 A n0 rH S f ops) ≤ ε :=
  cbInG_open_boundP _ _ ε (fun G hX => xinSdS_mem Lq hL20 R cfg hhf hs hL U hU sJ0 decOut d0 o0 s0 A hcan n0 rH S f ops
    G (hopsA G) hX) hopen

end AtS

/-! ## 3. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWNum (hmI_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iI)

/-- Premises (failure control): a refusing IN-C step (`none`) is no accepted step, so `hIv` reads a real acceptance.
Honest: at S's deployed configuration `hIv` holds at S's stage family at every statement, and IN-C's head draws are
`15` (the two S facts `inTrueStepS` feeds `inTrueStepT`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises _ := ∀ (t' : Tr) (recs : List (Lane × TermClaim)) (pend : List Block.ZClaim) (br : Option Dig),
    (none : Option (Tr × List (Lane × TermClaim) × List Block.ZClaim × Option Dig)) ≠ some (t', recs, pend, br)
  honestAccepts s := (∀ (G : QB (2 ^ 20) → Dig) seg t t' recs pend br,
      (iI (Vi := viDS fxCfgS) (p := pDS fxCfgS) (L := 2 ^ 20) (fxCfgS.pubAt s) G).inC seg t
        = some (t', recs, pend, br) →
      ∃ e, jIncVerify (liftH G) (viDS fxCfgS) e seg.1 t = .ok ((recs, pend), t'))
    ∧ incHeadDraws (viDS fxCfgS).pub = 15

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, fun _ _ _ _ h => Option.some_ne_none _ h.symm, hIv_cfgS fxCfgS _, hmI_S fxCfgS⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWTruS
