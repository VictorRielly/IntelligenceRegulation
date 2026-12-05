/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece O2 (OUT-C, work-order step 7 (a)): **the replay twin
of OUT-C's stage prover that also outputs OUT-C's openings.**

The stage lane's OUT-C prover `jcsRepO` (`Stages/RunPvO.lean`) outputs the run's operations through the 26 blocks and
OUT-C's frame, head and slots, not OUT-C's `M`, `A`, `H` openings, so W16R2's opening argument (whose kinds live on the
openings' rounds) cannot run on its transcript. The twin `jsoRepO` asks EXACTLY `jcsRepO`'s queries and outputs, at a
part layout `p`, the same operations followed by OUT-C's openings as W16R2's part steps lay them out (`M`, `A`, `H`, and
the layout's closing window holding the empty opening `IncV.ozk0`, which no kind checks: `Kinds2`), together with the
decoded OUT-C segment.

* `jsoOpenO`: OUT-C's openings' operations at a layout `p`; **`jso_rtOutc_ops`**: W16R2's OUT-C part steps on the
  segment's data are OUT-C's frame, head and slots followed by `jsoOpenO` (`rtPartStps_ops`);
* `jsoRepO`; **`jso_repO_log`**, **`jso_pvO_log`**: the twin's log (and its prover's) is `jcsRepO`'s;
  **`jso_repO_bounded`**: `jcsRepO`'s budget;
* **`jso_repO_run`**: on every trace of the H-tower (first rung `fH (liftH G)`), the twin outputs the run's operations
  through the blocks, OUT-C's part steps on the trace's OUT-C segment, and `some T.outSeg`; **`jso_repO_ext`**: its
  operations are `jcsRepO`'s followed by `jsoOpenO p T.outSeg`.

No new premise: the replay's component equations are `jcsRepO_run`'s.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on an empty segment list the twin outputs no segment and the same log as
`jcsRepO` (`jso_repO_nil`, `jso_repO_log`), at `L = 64`, an empty header and IN-C, every decoder.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepI
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepO

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcsRepO jcsRepO_run jcsRepO_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepI (jso_runLog_ret)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4 (JcBlkRepH)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

/-! ## 1. OUT-C's openings as operations -/

/-- **OUT-C's openings' operations at a part layout `p`**: `M`, `A`, `H`, then the layout's closing window holding the
segment's first close (none on J: the empty opening `IncV.ozk0`). -/
def jsoOpenO (p : RtPart) (seg : StageSeg) : List Op :=
  stpsOps (mStps p.S seg.core.maskOpen ++ (pcsStps p.wA p.mA seg.core.aOpen ++ (pcsStps p.wH p.mH seg.core.hOpen
    ++ pcsStps p.wX p.mX (seg.closes.headD IncV.ozk0))))

/-- **W16R2's OUT-C part steps are OUT-C's frame, head and slots, then its openings.** -/
theorem jso_rtOutc_ops (p : RtPart) (Vo : OutcV) (seg : StageSeg) :
    stpsOps (rtPartStps p (rtOutcData Vo seg))
      = rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++ StageFS.stageRootOps Vo.bp seg.core 2
        ++ Block.fullOps Vo.bp 0 seg.core.slots ++ jsoOpenO p seg := by
  rw [rtPartStps_ops]
  simp only [rtOutcData, jsoOpenO, List.append_assoc]

/-! ## 2. The twin -/

section Rep

variable {L : ℕ} {Bytes InSeg JP : Type}

/-- **The replay twin of OUT-C's stage prover**: `jcsRepO`'s queries, outputting the operations through the blocks and
W16R2's OUT-C part steps at the layout `p` on the decoded OUT-C segment, and that segment (`([], none)` where a segment
or a decode is missing). -/
def jsoRepO (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (decO0 : Bytes → Dig → Dig → Option (StageSeg × JP × Dig)) (Vo : OutcV) (p : RtPart) (nb : ℕ)
    (segs : List Bytes) : OC (QB L) Dig (List Op × Option StageSeg) :=
  (jcNewOC domain key).bind fun tn => (jOpsOC tn hdr).bind fun t0 =>
    match segs[0]? with
    | none => .ret ([], none)
    | some raw0 =>
      match decIn0 raw0 (st0 t0) (pos0 t0) with
      | none => .ret ([], none)
      | some d =>
        (jcOpsN (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).bind fun t1 =>
          (jcLoop decF pos0 (st0 t0) blkOC segs (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)
            nb).bind fun y =>
              match segs[nb + 1]? with
              | none => .ret ([], none)
              | some raw =>
                match decO0 raw (st0 t0) (pos0 y.1) with
                | none => .ret ([], none)
                | some o => .ret (y.2 ++ stpsOps (rtPartStps p (rtOutcData Vo o.1)), some o.1)

/-- **The twin's log is `jcsRepO`'s.** -/
theorem jso_repO_log (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (decO0 : Bytes → Dig → Dig → Option (StageSeg × JP × Dig)) (Vo : OutcV) (p : RtPart) (nb : ℕ)
    (segs : List Bytes) (G : QB L → Dig) :
    ((jsoRepO domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo p nb segs).runLog G).2
      = ((jcsRepO domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo nb segs).runLog G).2 := by
  unfold jsoRepO jcsRepO
  rw [OC.runLog_bind, OC.runLog_bind]
  rw [OC.runLog_bind, OC.runLog_bind]
  congr 1
  cases h0 : segs[0]? with
  | none => rfl
  | some raw0 =>
    dsimp only
    cases h1 : decIn0 raw0 (st0 ((jOpsOC ((jcNewOC domain key).run G) hdr).run G))
        (pos0 ((jOpsOC ((jcNewOC domain key).run G) hdr).run G)) with
    | none => rfl
    | some d =>
      dsimp only
      rw [OC.runLog_bind, OC.runLog_bind, OC.runLog_bind, OC.runLog_bind]
      congr 2
      cases h2 : segs[nb + 1]? with
      | none => rfl
      | some raw =>
        dsimp only
        split
        · rename_i heq
          simp only [heq, jso_runLog_ret]
        · rename_i o heq
          simp only [heq, jso_runLog_ret]

/-- **The twin's prover has the log of OUT-C's stage prover.** -/
theorem jso_pvO_log (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (decO0 : List UInt8 → Dig → Dig → Option (StageSeg × JP × Dig)) (Vo : OutcV) (p : RtPart) (nb : ℕ)
    (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) :
    ((jcProver Adv (jsoRepO domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo p nb)).runLog G).2
      = ((jcProver Adv (jcsRepO domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo nb)).runLog
        G).2 := by
  rw [jcProver_log, jcProver_log, jso_repO_log]

/-- **The twin's query budget is `jcsRepO`'s.** -/
theorem jso_repO_bounded (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (decO0 : Bytes → Dig → Dig → Option (StageSeg × JP × Dig)) (Vo : OutcV) (p : RtPart)
    (qb : ℕ → ℕ) (hB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (nb : ℕ) (segs : List Bytes) :
    (jsoRepO domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo p nb segs).Bounded
      (1 + (hdr.length + ((2 + inLen) + ∑ j ∈ Finset.range nb, qb j))) := by
  refine OC.Bounded.bind (jcNewOC_bounded domain key) fun tn => ?_
  refine OC.Bounded.bind (jOpsOC_bounded tn hdr _ le_rfl) fun t0 => ?_
  split
  · trivial
  · split
    · trivial
    · refine OC.Bounded.bind (jcOpsN_bounded _ _ _) fun t1 => ?_
      rw [← Nat.add_zero (∑ j ∈ Finset.range nb, qb j)]
      refine OC.Bounded.bind (jcLoop_bounded decF pos0 (st0 t0) blkOC qb hB segs _ nb) fun y => ?_
      split
      · trivial
      · split <;> trivial

/-- On an empty segment list the twin outputs no segment. -/
theorem jso_repO_nil (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (decO0 : Bytes → Dig → Dig → Option (StageSeg × JP × Dig)) (Vo : OutcV) (p : RtPart) (nb : ℕ)
    (G : QB L → Dig) :
    ((jsoRepO domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo p nb []).run G).2 = none := by
  unfold jsoRepO
  rw [OC.run_bind, OC.run_bind]
  rfl

end Rep

/-! ## 3. The twin on a trace of the H-tower -/

section Trace

variable {L : ℕ} {SrcC FP Bytes InSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg StageSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg StageSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg StageSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {l : ℕ}
  {segs : (QB L → Dig) → List Bytes}

/-- **ON EVERY TRACE OF THE H-TOWER THE TWIN OUTPUTS OUT-C'S PART STEPS AND OUT-C'S SEGMENT** (`jcsRepO_run`'s
twin): the run's operations through the 26 blocks, W16R2's OUT-C part steps at `p` on the trace's OUT-C segment, and
`some T.outSeg`. -/
theorem jso_repO_run (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (stmtD0 : Dig → Dig)
    {fH : (HIn → Dig) → SrcC → FirstBlock FP} (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig)
    (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig)
    (hst : ∀ G, (R G).state = st0) (hpos : ∀ G, (R G).pos = pos0)
    (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig)) (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC)
    (decO0 : Bytes → Dig → Dig → Option (StageSeg × JointProof × Dig)) (hdo : ∀ G, (R G).decodeOut = decO0)
    (Vo : OutcV) (p : RtPart) (G : QB L → Dig) (T : JTrace E R I JT J tags cfg (fH (liftH G)) l segs G) :
    (jsoRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo p ZK60.J.blocks
        (segs G)).run G
      = (Rt.preOps mS T ZK60.J.blocks ++ stpsOps (rtPartStps p (rtOutcData Vo T.outSeg)), some T.outSeg) := by
  -- the header
  have h0 : (jOpsOC (Tr.newKeyed (liftH G) domain key) Rt.hdr).run G = T.tr0 := by
    rw [jOpsOC_run]
    exact (Rt.hstart G T.tr0 T.htr0).symm
  -- segment 0 and IN-C
  have hdin := T.hdecIn
  rw [hdi G, hst G, hpos G] at hdin
  obtain ⟨e1, hlen, -⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
  have hbind := Rt.hbind G ((R G).state T.tr0) T.root T.tr0
  rw [hsd G, hst G] at hbind
  have h1 : (jcOpsN (2 + Rt.inLen) T.tr0 (jBindOps (stmtD0 (st0 T.tr0)) T.root ++ Rt.inOps T.inSeg)).run G
      = (T.st 0).1 := by
    rw [jcOpsN_run]
    · rw [T.hst0, runOps_append, ← hbind, ← hst G, ← e1]
    · rw [List.length_append, hlen]
      simp [jBindOps]
  -- the blocks
  have hl := BridgeH.Rep4.jcLoop_traceH Rt mS bdig0 hbd pos0 st0 hst hpos decF hdf blkOC hblk T
    (Rt.hdr ++ jBindOps (stmtD0 (st0 T.tr0)) T.root ++ Rt.inOps T.inSeg) ZK60.J.blocks le_rfl
  -- OUT-C's segment
  have hraw : (segs G)[ZK60.J.blocks + 1]? = some T.rawO := T.hrawO
  have hdec : decO0 T.rawO (st0 T.tr0) (pos0 (T.st ZK60.J.blocks).1) = some (T.outSeg, T.proof, T.endO) := by
    rw [← hst G, ← hpos G, ← hdo G]
    exact T.hdecOut
  rw [jsoRepO, OC.run_bind, jcNewOC_run, OC.run_bind, h0]
  try dsimp only
  rw [T.hraw0]
  try dsimp only
  rw [hdin]
  try dsimp only
  rw [OC.run_bind, h1, OC.run_bind, hl]
  try dsimp only
  rw [hraw]
  try dsimp only
  rw [hdec]
  simp only [OC.run, JRt.preOps, jcBlksOps, hsd G, hst G, List.append_assoc]

/-- **The twin's operations are OUT-C's stage prover's, then OUT-C's openings** (on every trace of the H-tower). -/
theorem jso_repO_ext (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (stmtD0 : Dig → Dig)
    {fH : (HIn → Dig) → SrcC → FirstBlock FP} (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig)
    (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig)
    (hst : ∀ G, (R G).state = st0) (hpos : ∀ G, (R G).pos = pos0)
    (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig)) (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC)
    (decO0 : Bytes → Dig → Dig → Option (StageSeg × JointProof × Dig)) (hdo : ∀ G, (R G).decodeOut = decO0)
    (Vo : OutcV) (p : RtPart) (G : QB L → Dig) (T : JTrace E R I JT J tags cfg (fH (liftH G)) l segs G) :
    ((jsoRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo p ZK60.J.blocks
        (segs G)).run G).1
      = (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo ZK60.J.blocks
          (segs G)).run G ++ jsoOpenO p T.outSeg := by
  rw [jso_repO_run Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk decO0 hdo Vo p G T,
    jcsRepO_run Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk decO0 hdo Vo G T
      ZK60.J.blocks rfl, jso_rtOutc_ops]
  simp only [List.append_assoc]

end Trace

/-! ## 4. Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): on an empty segment list the twin outputs no segment
(`jso_repO_nil`) and its log is `jcsRepO`'s (`jso_repO_log`), at `L = 64`, an empty header and IN-C, every decoder. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 64 → Dig
  premises _ := True
  honestAccepts G := ∀ (Vo : OutcV) (p : RtPart),
    ((jsoRepO (L := 64) (Bytes := List UInt8) (InSeg := Unit) (JP := Unit) [] none [] (fun _ => []) 0 id
        (fun _ => zeroDig) (fun _ => zeroDig) (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ t => .ret ([], t))
        (fun _ _ _ => none) Vo p 26 []).run G).2 = none
      ∧ ((jsoRepO (L := 64) (Bytes := List UInt8) (InSeg := Unit) (JP := Unit) [] none [] (fun _ => []) 0 id
        (fun _ => zeroDig) (fun _ => zeroDig) (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ t => .ret ([], t))
        (fun _ _ _ => none) Vo p 26 []).runLog G).2
        = ((jcsRepO (L := 64) (Bytes := List UInt8) (InSeg := Unit) (JP := Unit) [] none [] (fun _ => []) 0 id
          (fun _ => zeroDig) (fun _ => zeroDig) (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ t => .ret ([], t))
          (fun _ _ _ => none) Vo 26 []).runLog G).2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((fun _ => zeroDig) : QB 64 → Dig), trivial, fun _ _ => ⟨jso_repO_nil _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    jso_repO_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepO
