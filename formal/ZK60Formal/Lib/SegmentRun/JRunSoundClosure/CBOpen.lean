/-
D102 step 7, J7 closure (the coordinator's rulings on FINDING 7, option (a), and on the stage side event): **the stage
union windows' side events bounded at the WINDOW prover**. The window-cores lane's covers `WinCvStL.stInSDCover` /
`stOutSDCover` land in the union window's event or the opening failure `WinCvStU.StInOpenFail` (resp.
`StOutOpenFail`) at the window prover's log, `¬ (JcsOpenInOk ∧ StgTrueAtC)`. This file proves that failure is the
opening event of `Stages/OpenEv` at the same prover, so its probability is the NAMED `JcsOpenBndIn` / `JcsOpenBndOut`
stated at the window prover (`runP Adv vOC` at assembly; here any prover `A` with operations `ops`), never a
`jcLg4`-stated bound:

* **`cbIn_trueAtC`**: on a trace `T` whose operations the prover replays (`ops (A.run G) = preOps T 0 ++ rest`), with J's
  census true of the matrix READ FROM THE PROVER'S OWN LOG (`jcXr xJ absOf (wLog A) E R segs`, item 3's choice of `X`),
  IN-C's opening facts at the prover's log give `StgTrueAtC` there (`PerInC.jcspi_inc_trueAtC`); the census's `B_in` half
  is obtained at the prover's log directly (`jStageIOV_of` with `jcXr_hXJ`), so `ComposeI.jcsci_hout`'s move from
  `jcLg4` is not needed. **`cbOut_trueAt`**: OUT-C's twin (`PerOutO.jcspd_outc_trueAt`; reading `RunRd.jcsr_outc_rd`, the
  records matched to OUT-C's verifier as in `ComposeO`).
* `CbInX` / `CbOutX`: the side events as the closure lane's `Xw` for the two union windows: the run accepts, the census
  is true of `jcXr … (wLog A)`, (IN-C: the input commitment is close at the prover's log, `CloseIn`), and the opening
  failure holds at the prover's log and transcript.
* **`cbIn_open_bound`**: `Pr[CbInX] ≤ εInOpen` from `JcsOpenBndIn … A ops εInOpen`; **`cbOut_open_bound`**:
  `Pr[CbOutX] ≤ εOutOpen` from `JcsOpenBndOut … A ops εOutOpen`. Named premises (none carries a conclusion; each a
  property of the prover parameter or of J's decoders, as in `ComposeI` / `ComposeO`): `hopsA` (on every trace the
  prover's operations are the run's through IN-C, resp. through the blocks, OUT-C's frame, head and slots, followed by
  a tail within `L`: the closure lane's value equations for vOC), `hcanT` (IN-C's core canonical, `RunRd.jcsr_canon_in`),
  OUT-C's `hfitT`, `hcanT`, `hshT` (as `ComposeO`), `hOT` (OUT-C's header length, discharged by `cbOut_hO`).
* OUT-C's positional facts at J (item 4 of the closure plan): **`cbOut_hO`** (`(preOps T 26).length + 2 = hdrO` with
  `hdrO := Rt.hdrLen (jBlkLen …) 26`, from `jpre_length`), **`cbOut_hpos8`** (`Rt.rootPos < hdrO + 8`), `cbOut_hn0`
  (`n0 ≤ hdrO + 8` at `n0 := hdrO + 8`).

The generic step is `cb_prH_sub` (an event included in a bounded event is bounded by the same number).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `cb_prH_sub` at `RelInst`'s fixture (`AsmInst.fxSound` moved to the
relation `fxRelR`): its event has a member at `RunFS.tfH` (`RelInst.fxRel_member`) and the evaluated bound is
`19/64 < 1` (`AsmInst.fx_bound_lt_one`); and both opening facts hold off the readings (`OpenEv.jcsoe_ok_nil`), so the
opening failures are not identically true.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvStU
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RelInst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBOpen

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_outFrame_ops jcsr_outC_ok jcsr_outc_rd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerInC (jcspi_inc_trueAtC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerOutO (jcspd_outc_trueAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenInOk JcsOpenOutOk jcsOpenEvIn jcsOpenEvOut
  JcsOpenBndIn JcsOpenBndOut jcsoe_ok_nil)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeI (jcsci_inc_rdW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStU (StInOpenFail StOutOpenFail)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.ProtocolClassify (prH_mono)
open Code
open scoped ENNReal

/-! ## 1. The generic step -/

section Gen

variable {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]

/-- **An event included in a bounded event is bounded by the same number.** -/
theorem cb_prH_sub (Xe Ye : (Q → D) → Prop) (ε : ℝ≥0∞) (hsub : ∀ H, Xe H → Ye H) (hY : prH Ye ≤ ε) :
    prH Xe ≤ ε :=
  (prH_mono hsub).trans hY

end Gen

/-! ## 2. IN-C -/

section InC

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **IN-C'S `StgTrueAtC` AT THE WINDOW PROVER FROM ITS OPENING FACTS AND THE CENSUS AT ITS OWN LOG**: on a trace
`T` whose operations the prover `A` replays through IN-C, with J's census true of the matrix read from `A`'s log at
J's root (`jcXr xJ absOf (wLog A) E R segs`), IN-C's opening facts at `A`'s log and transcript give `StgTrueAtC` there. -/
theorem cbIn_trueAtC (U : K) (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV) (n0 rA rH S : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hm : incHeadDraws Vi.pub = 15)
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G)
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hops : ops (A.run G) = Rt.preOps mS T 0 ++ rest)
    (hc : CensusOK E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags cfg first) JT l segs U jcsEv
      (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G)
    (hok : JcsOpenInOk U tag h64 key domain hs hL Vi (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e
      rA rH S G (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))) :
    StgTrueAtC U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Block.absOfC (chainEncB key domain hs L hL))
      (fun v ch => ((vdWin Vi) (v.2.take n0)).bp (incCtx ((vdWin Vi) (v.2.take n0)).pub ch))
      (fun v k => incElog ((vdWin Vi) (v.2.take n0)).pub ((vdWin Vi) (v.2.take n0)).geo.bLogN k)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH (Rt.hdr.length + 4) (Rt.hdr.length + 4 + 4 + 15)
        (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)))
      (stgMsv U tag h64 S (Rt.hdr.length + 4 + 3)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  have hio := jStageIOV_of U hU jcsEv xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A)
    (endpointClaim tag L h64 key domain hs hL U) Vi p epRoot Vo JT J tags cfg first l segs Rt
    (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G hc
    (fun T' => jcXr_hXJ xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R
      (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G T')
  obtain ⟨accW, ⟨recsW, t4W, hW⟩, houtW⟩ := (hio T).1
  obtain ⟨h0, hloop⟩ := jcsci_inc_rdW hL20 Vi p cx0 epRoot Vo Rt hin mS T hcan rest hrest recsW accW t4W hW
  rw [← hops, hm] at h0
  have hout : ∀ (rest' : List Op) (c : Block.ZClaim), c ∈ accW.claims.out →
      jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)
        (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (A.runLog G).2
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) ((Rt.bindPre T ++ jIncFrameOps Vi) ++ rest'))) .out c
        = c.value.toK U := by
    intro rest' c hc'
    have e := houtW (jIncFrameOps Vi ++ rest') c hc'
    rw [← List.append_assoc] at e
    exact e
  exact jcspi_inc_trueAtC U tag h64 key domain hs hL Vi n0 (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q
    ogStage.e rA rH S (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)) (fun _ _ => rfl) G
    _ _ hgt hok _ _ _ _ h0 accW t4W hloop hout

/-- **IN-C's union window's side event at the window prover** (the closure lane's `Xw` for `.inl .inSd`): the run
accepts, J's census is true of the matrix read from `A`'s log, the input commitment is close at `A`'s log, and IN-C's
opening failure (`WinCvStU.StInOpenFail`) holds at `A`'s log and transcript. -/
def CbInX (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {Hdr : Type} (s : ClsStmt Hdr)
    (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV) (n0 rA rH S : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8))
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) (G : QB L → Dig) : Prop :=
  RunAcc E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs G
    ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs U jcsEv
      (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G
    ∧ (let C := shdP_cin Hdr tag
       let eo := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) (A.runLog G).2 s
       CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX eo) (exU eo))
    ∧ StInOpenFail U tag h64 key domain hs hL Vi n0 (Rt.hdr.length + 4) rA rH S
      (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))

/-- **IN-C'S UNION WINDOW SIDE EVENT IS BOUNDED BY THE NAMED OPENING BOUND AT THE WINDOW PROVER**:
`Pr[CbInX] ≤ εInOpen` from `JcsOpenBndIn … A ops εInOpen`. -/
theorem cbIn_open_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL20 : 2 ^ 20 ≤ L) {Hdr : Type} (s : ClsStmt Hdr) (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (epRoot : Dig)
    (Vo : OutcV) (n0 rA rH S : ℕ) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP}
    {l : ℕ} {segs : (QB L → Dig) → List (List UInt8)}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hm : incHeadDraws Vi.pub = 15)
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) (mS : ℕ → ℕ)
    (hcanT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      segs G), Block.CoreCanon T.inSeg.1.core)
    (hopsA : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      segs G), ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ L) ∧ ops (A.run G) = Rt.preOps mS T 0 ++ rest)
    (εInOpen : ℝ≥0∞)
    (hopen : JcsOpenBndIn U tag h64 key domain hs hL s Vi (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q
      ogStage.e rA rH S E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs A ops εInOpen) :
    prH (CbInX U tag h64 key domain hs hL s Vi p epRoot Vo n0 rA rH S xJ E R JT J tags cfg fH l segs Rt A ops)
      ≤ εInOpen := by
  refine cb_prH_sub _ _ εInOpen ?_ hopen
  intro G hX
  obtain ⟨hacc, hc, hcl, hfail⟩ := hX
  refine ⟨hacc, hcl, fun hok => hfail ⟨hok, ?_⟩⟩
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨rest, hrest, hops⟩ := hopsA G T
  exact cbIn_trueAtC U hU tag h64 key domain hs hL hL20 Vi p cx0 epRoot Vo n0 rA rH S xJ Rt hin hm hgt A ops mS T
    (hcanT G T) rest hrest hops hc hok

end InC

/-! ## 3. OUT-C -/

section OutC

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **OUT-C'S `StgTrueAt` AT THE WINDOW PROVER FROM ITS OPENING FACTS AND THE CENSUS AT ITS OWN LOG**: on a trace `T`
whose operations the prover `A` replays through the blocks, OUT-C's frame, head and slots, with J's census true of the
matrix read from `A`'s log, OUT-C's opening facts at `A`'s log and transcript give `StgTrueAt` there. -/
theorem cbOut_trueAt (U : K) (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV) (n0 rA rH S hdrO : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)) (mtag : ℕ → MTag) (mS : ℕ → ℕ)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOps (liftH G) J tags cfg first mS (T.blk j hj), op.len ≤ L)
    (hcanO : Block.CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hO : (Rt.preOps mS T ZK60.J.blocks).length + 2 = hdrO)
    (hops : ops (A.run G) = Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
      ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)
    (hc : CensusOK E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags cfg first) JT l segs U jcsEv
      (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G)
    (hok : JcsOpenOutOk U tag h64 key domain hs hL Vo hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))) :
    StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrO OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take n0)).bp)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH hdrO (hdrO + 4 + 2) (jCsIOO U jcsEv xJ Rt.rootPos))
      (stgMsv U tag h64 S (hdrO + 3)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  have hio := jStageIOV_of U hU jcsEv xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A)
    (endpointClaim tag L h64 key domain hs hL U) Vi p epRoot Vo JT J tags cfg first l segs Rt
    (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G hc
    (fun T' => jcXr_hXJ xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R
      (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G T')
  obtain ⟨ch, rs, hrd⟩ := jcsr_outc_rd hL20 Vi p epRoot Vo Rt mtag mS hPm hgeom hdecS T hfitB hcanO hshO rest hrest
  rw [← hops, hO] at hrd
  -- OUT-C's verifier: the slot phase at the trace's state, and no `.out` claim
  have hv := jcsr_outC_ok T.houtC
  obtain ⟨-, -, chV, recsV, accJ, accV, t4V, t5, t6, hstV, -, -, -, -, -, -, -, -, hout, -, -, -, -, -⟩ :=
    jOutcVerify_ok (liftH G) Vo _ _ _ _ _ hv
  -- the census's `B_out` half at the window prover's log
  obtain ⟨accW, ⟨chW, recsW, t4W, hSW⟩, hinpW⟩ := (hio T).2
  rw [hstV] at hSW
  simp only [Except.ok.injEq, Prod.mk.injEq] at hSW
  obtain ⟨-, -, hWV, -⟩ := hSW
  subst hWV
  rw [jcsr_outFrame_ops, (jOutHead_ops Rt mtag mS hPm hgeom hdecS T).1, ← runOps_append] at hstV
  -- the reading's records are the verifier's
  obtain ⟨-, -, -, -, ⟨acc0, t0', hacc0⟩, -⟩ := id hrd
  have hacc0' : StageFS.stageSlots (liftH G) Vo.bp 2 OutcV.bga T.outSeg.core
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
        (Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest)) = .ok (ch, rs, acc0, t0') := hacc0
  rw [hstV] at hacc0'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hacc0'
  obtain ⟨hc1, hc2, -, -⟩ := hacc0'
  subst hc1
  subst hc2
  have hinp : ∀ (rest' : List Op) (c : Block.ZClaim), c ∈ accV.claims.inp →
      jCsIOO U jcsEv xJ Rt.rootPos (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (A.runLog G).2
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          ((Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest) ++ rest'))) .inp c
        = c.value.toK U := by
    intro rest' c hc'
    obtain ⟨more, hmore⟩ := JRt.preOps_bindPre Rt mS T ZK60.J.blocks
    have el : (Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest) ++ rest'
        = Rt.bindPre T ++ (more ++ (rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++ rest')) := by
      rw [hmore]
      simp only [List.append_assoc]
    rw [el]
    exact hinpW (more ++ (rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++ rest')) c hc'
  exact jcspd_outc_trueAt U tag h64 key domain hs hL Vo hgt n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S
    (jCsIOO U jcsEv xJ Rt.rootPos) G _ _ hok
    (Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest) T.outSeg.core chV recsV hrd accV t4V
    hstV hout hinp

/-- **OUT-C's union window's side event at the window prover** (the closure lane's `Xw` for `.inl .outSd`): the run
accepts, J's census is true of the matrix read from `A`'s log, and OUT-C's opening failure
(`WinCvStU.StOutOpenFail`) holds at `A`'s log and transcript. -/
def CbOutX (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV) (n0 rA rH S hdrO : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8))
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) (G : QB L → Dig) : Prop :=
  RunAcc E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs G
    ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs U jcsEv
      (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G
    ∧ StOutOpenFail U tag h64 key domain hs hL Vo n0 hdrO rA rH S (jCsIOO U jcsEv xJ Rt.rootPos) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))

/-- **OUT-C'S UNION WINDOW SIDE EVENT IS BOUNDED BY THE NAMED OPENING BOUND AT THE WINDOW PROVER**:
`Pr[CbOutX] ≤ εOutOpen` from `JcsOpenBndOut … A ops εOutOpen`. -/
theorem cbOut_open_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV) (n0 rA rH S hdrO : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP}
    {l : ℕ} {segs : (QB L → Dig) → List (List UInt8)}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)) (mtag : ℕ → MTag) (mS : ℕ → ℕ)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op)
    (hfitT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      segs G), ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOps (liftH G) J tags cfg (fH (liftH G)) mS (T.blk j hj),
        op.len ≤ L)
    (hcanT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      segs G), Block.CoreCanon T.outSeg.core)
    (hshT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      segs G), StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (hOT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      segs G), (Rt.preOps mS T ZK60.J.blocks).length + 2 = hdrO)
    (hopsA : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      segs G), ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ L)
        ∧ ops (A.run G) = Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
          ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)
    (εOutOpen : ℝ≥0∞)
    (hopen : JcsOpenBndOut U tag h64 key domain hs hL Vo hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S E R
      (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs A ops εOutOpen) :
    prH (CbOutX U tag h64 key domain hs hL Vi p epRoot Vo n0 rA rH S hdrO xJ E R JT J tags cfg fH l segs Rt A ops)
      ≤ εOutOpen := by
  refine cb_prH_sub _ _ εOutOpen ?_ hopen
  intro G hX
  obtain ⟨hacc, hc, hfail⟩ := hX
  refine ⟨hacc, fun hok => hfail ⟨hok, ?_⟩⟩
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨rest, hrest, hops⟩ := hopsA G T
  exact cbOut_trueAt U hU tag h64 key domain hs hL hL20 Vi p epRoot Vo n0 rA rH S hdrO xJ hgt Rt mtag mS hPm hgeom
    hdecS A ops T (hfitT G T) (hcanT G T) (hshT G T) rest hrest (hOT G T) hops hc hok

/-- **OUT-C's header length at J** (`hO`): the run's operations through the 26 blocks plus OUT-C's frame are
`Rt.hdrLen (jBlkLen J mS cntA cntH) 26` long, on every trace (`jpre_length`). -/
theorem cbOut_hO {key : Option Dig} {domain : List UInt8} {Vi : IncV} {p : RtPart} {epRoot : Dig} {Vo : OutcV}
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)) (mS : ℕ → ℕ)
    (cntA cntH : ℕ → ℕ → ℕ)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {G : QB L → Dig} (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G) :
    (Rt.preOps mS T ZK60.J.blocks).length + 2 = Rt.hdrLen (jBlkLen J mS cntA cntH) ZK60.J.blocks := by
  rw [jpre_length Rt mS cntA cntH hdefA hdefH hdecS T ZK60.J.blocks le_rfl]
  rfl

/-- **J's root position is below OUT-C's union window start** (`hpos8`), at any header length at least the run
header's. -/
theorem cbOut_hpos8 {key : Option Dig} {domain : List UInt8} {Bytes InSeg OutSeg : Type}
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    (Rt : JRt key domain L E R I) (bl : ℕ → ℕ) : Rt.rootPos < Rt.hdrLen bl ZK60.J.blocks + 8 := by
  unfold JRt.rootPos JRt.hdrLen
  omega

/-- **OUT-C's family cut** (`hn0`) at `n0 := hdrO + 8` (OUT-C's verifier family is constant, `vdWout (fun _ => Vo)`). -/
theorem cbOut_hn0 (hdrO : ℕ) : hdrO + 8 ≤ hdrO + 8 := le_rfl

end OutC

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (tfH tfE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (fxRelR fxRel fxRel_member)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (fx_bound_lt_one)

/-- **`cb_prH_sub` at `RelInst`'s fixture**: the relation-failure event (a member at `RunFS.tfH`) is bounded by the
evaluated `19/64`. -/
theorem fxOpenSub :
    prH (fun H => True ∧ ¬ fxRelR H)
      ≤ ((1 : ℕ) : ℝ≥0∞) * tfE + (((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE)) + collBound (1 + 0 + 3) (Fin 64)
        + collBound (1 + 0 + 3 + 1) (Fin 64) :=
  cb_prH_sub _ _ _ (fun _ h => h) fxRel

/-- The component's non-vacuity (gate convention): `cb_prH_sub` at `RelInst`'s fixture, whose event has a member at
`RunFS.tfH` with evaluated bound `19/64 < 1`; and the two opening facts hold off the readings (the empty transcript),
so the opening failures are not identically true. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool ⊕ (Fin 64 × Bool) → Fin 64
  premises _ := prH (fun H => True ∧ ¬ fxRelR H)
      ≤ ((1 : ℕ) : ℝ≥0∞) * tfE + (((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE)) + collBound (1 + 0 + 3) (Fin 64)
        + collBound (1 + 0 + 3 + 1) (Fin 64)
  honestAccepts H := (True ∧ ¬ fxRelR H)
    ∧ ((1 : ℕ) : ℝ≥0∞) * tfE + (((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE)) + collBound (1 + 0 + 3) (Fin 64)
      + collBound (1 + 0 + 3 + 1) (Fin 64) < 1
    ∧ ∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
      (hL : (startMsg domain).length ≤ 64) (Vi : IncV) (Vo : OutcV) (G : QB 64 → Dig),
      JcsOpenInOk (0 : GF) MTag.legacy le_rfl none domain hs hL Vi 0 0 0 0 0 0 0 0 G [] []
        ∧ JcsOpenOutOk (0 : GF) MTag.legacy le_rfl none domain hs hL Vo 0 0 0 0 0 0 0 0 G [] []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨tfH, fxOpenSub, fxRel_member, fx_bound_lt_one, fun domain hs hL Vi Vo G => jcsoe_ok_nil (0 : GF) MTag.legacy le_rfl
    none domain hs hL Vi Vo 0 0 0 0 0 0 0 0 G []⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBOpen
