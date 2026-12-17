/-
D108, the S bundle's window system (the J7 instance lane), `FstBatS`'s `hTow` at S, part 4 (generic): **the recording
pass's per-block operations are the run's operations** on every trace of the generic tower, so `SBGateS.PassRepG`
(both clauses) holds at the recording pass, and the rung gate follows from `SBGateS.gateR_of_traceG` with no premise
about the pass's output.

* **`inPre_runT`**: on a trace, the IN prefix `VSing.inPre` (fresh transcript, header, segment 0's position tag and
  IN-C decoder, `bind_root` and IN-C) runs its continuation at the trace's header transcript `T.tr0` and the state after
  IN-C `((T.st 0).1, hdr ++ bind ++ IN-C operations)` (twin of the prefix part of `SBRep.jcRep_runPG`);
* **`inPreLoop_runG`**: the IN prefix followed by the block loop to `n ≤ blocks` collects exactly `preOpsG … n`;
* **`pass_opsG`**: PassRepG's SECOND clause: block `j`'s per-block operations in the recording pass `vOCJsTG` are
  `preOpsG … (j + 1)` (`RunPassJ.out_lists` at the pass, then `inPreLoop_runG`);
* **`passRep_ofG`**: `PassRepG` at the recording pass at every block (`SBRep.pass_replaysG` and `pass_opsG`).

Premises: the run schedule's run equations at `G` (`hinOps`, `hinLen`, `hsd`, `hbd`, `hst`, `hpos`, `hdi`, `hdf`)
and `JcBlkRepG` of the pass's block computation, exactly `SBRep.pass_replaysG`'s; none carries a conclusion. No
probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBGateS`'s (the replay-shaped output meets the gate at `lo = hi = 2`
and fails it at `lo = 3`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRep
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBGateS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunPassJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatPo

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC jcLoopOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT jcTermOCHT jcBlkOCT blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre inPre_map)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (spLoopT outOCT vSingOCT vOCJsTG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingTR (prjB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRep (JcBlkRepG jcBlksOpsG jcLoop_tracePG pass_replaysG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBGateS (PassRepG)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.ProtocolClassify (RtPart)

/-! ## 1. The IN prefix and the loop on a trace -/

section Trace

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
  {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ} {segs : (QB L → Dig) → List Bytes}

/-- **The IN prefix on a trace** (module header). -/
theorem inPre_runT {β : Type} (Rt : JRt key domain L E R I) (G : QB L → Dig) (stmtD0 : Dig → Dig)
    (hsd : Rt.stmtD G = stmtD0) (st0 : Tr → Dig) (hst : (R G).state = st0) (posC : Tr → OC (QB L) Dig Dig)
    (hpos : (R G).pos = fun t => (posC t).run G)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (hdi : (R G).decodeIn = fun r b s => (decInC r b s).run G)
    (T : JTraceG E R I JT J LC tags cfg fH l segs G) (dflt : β) (c : Tr → Tr × List Op → OC (QB L) Dig β) :
    (inPre domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 posC decInC (segs G) dflt c).run G
      = (c T.tr0 ((T.st 0).1, Rt.hdr ++ jBindOps (stmtD0 (st0 T.tr0)) T.root ++ Rt.inOps T.inSeg)).run G := by
  have h0 : (jOpsOC (Tr.newKeyed (liftH G) domain key) Rt.hdr).run G = T.tr0 := by
    rw [jOpsOC_run]
    exact (Rt.hstart G T.tr0 T.htr0).symm
  have hdin : (decInC T.raw0 (st0 T.tr0) ((posC T.tr0).run G)).run G = some (T.inSeg, T.root, T.end0) := by
    have h := T.hdecIn
    rw [hdi, hst, hpos] at h
    exact h
  obtain ⟨e1, hlen, -⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
  have hbind := Rt.hbind G ((R G).state T.tr0) T.root T.tr0
  rw [hsd, hst] at hbind
  have h1 : (jcOpsN (2 + Rt.inLen) T.tr0 (jBindOps (stmtD0 (st0 T.tr0)) T.root ++ Rt.inOps T.inSeg)).run G
      = (T.st 0).1 := by
    rw [jcOpsN_run]
    · rw [T.hst0, runOps_append, ← hbind, ← hst, ← e1]
    · rw [List.length_append, hlen]
      simp [jBindOps]
  unfold inPre
  rw [OC.run_bind, jcNewOC_run, OC.run_bind, h0]
  dsimp only
  rw [T.hraw0]
  dsimp only
  rw [OC.run_bind, OC.run_bind, hdin]
  dsimp only
  rw [OC.run_bind, h1]

/-- **The IN prefix and the block loop to `n` collect the run's operations before block `n`** (module header). -/
theorem inPreLoop_runG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (G : QB L → Dig) (stmtD0 : Dig → Dig)
    (hsd : Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig) (hbd : Rt.bdig G = bdig0) (st0 : Tr → Dig)
    (hst : (R G).state = st0) (posC : Tr → OC (QB L) Dig Dig) (hpos : (R G).pos = fun t => (posC t).run G)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (hdi : (R G).decodeIn = fun r b s => (decInC r b s).run G)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (hdf : (R G).decodeFrame = fun j r b p => (decFC j r b p).run G)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepG R J LC tags cfg fH mS bdig0 blkOC)
    (T : JTraceG E R I JT J LC tags cfg fH l segs G) (n : ℕ) (hn : n ≤ ZK60.J.blocks) :
    (inPre domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 posC decInC (segs G) ([] : List Op)
      fun t0 x => (jcLoopOC decFC posC (st0 t0) blkOC (segs G) x n).bind fun y => OC.ret y.2).run G
      = preOpsG Rt mS T n := by
  have hl := jcLoop_tracePG Rt mS bdig0 hbd (fun t => (posC t).run G) st0 hst hpos
    (fun j r b p => (decFC j r b p).run G) hdf blkOC hblk T
    (Rt.hdr ++ jBindOps (stmtD0 (st0 T.tr0)) T.root ++ Rt.inOps T.inSeg) n hn
  rw [inPre_runT Rt G stmtD0 hsd st0 hst posC hpos decInC hdi T, OC.run_bind, jcLoopOC_run, hl]
  simp only [OC.run, preOpsG, jcBlksOpsG, hsd, hst]

end Trace

/-! ## 2. The recording pass's per-block operations -/

section Pass

variable {L : ℕ} {PB FP OutSeg Blk WideClaims JointProof : Type} {Vi : IncV} {p : RtPart}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig BlockSrc (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig BlockSrc (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig BlockSrc (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams BlockSrc FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
  {l : ℕ} {segs : (QB L → Dig) → List (List UInt8)}

/-- **BLOCK `j`'S PER-BLOCK OPERATIONS IN THE RECORDING PASS ARE THE RUN'S OPERATIONS BEFORE BLOCK `j + 1`** on every
trace at `G` of the generic tower (module header; premises exactly `SBRep.pass_replaysG`'s). -/
theorem pass_opsG (Rt : JRt key domain L E R I) (G : QB L → Dig) (au : AuOC L) (cx0 : IncCtx)
    (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (F : FirstOCT L BlockSrc FP) (o0 : JOut)
    (hinOps : Rt.inOps = inOpsJ Vi p cx0) (hinLen : Rt.inLen = (jIncPart p).len)
    (hsd : Rt.stmtD G = V.stmtDigest) (hbd : Rt.bdig G = V.blockDigest) (hst : (R G).state = Tr.state)
    (hpos : (R G).pos = fun t => (posOC t).run G) (hdi : (R G).decodeIn = fun r b s => (decIn r b s).run G)
    (hdf : (R G).decodeFrame = fun j r b q => (decF j r b q).run G)
    (hblk : JcBlkRepG R J LC tags cfg F.fH (fun _ => 23) V.blockDigest
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)))
    (T : JTraceG E R I JT J LC tags cfg F.fH l segs G) (j : ℕ) (hj : j < ZK60.J.blocks) :
    ((vOCJsTG au domain key Rt.hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 (segs G)).run G).1.2.1.getD j []
      = preOpsG Rt (fun _ => 23) T (j + 1) := by
  have hblk' : JcBlkRepG R J LC tags cfg F.fH (fun _ => 23) V.blockDigest
      (prjB (jcBlkOCT J (fun _ => 23) V.blockDigest nB (jcSrcOCs J nB d0) (jcTermOCHT au tags cfg F nB))) := hblk
  unfold vOCJsTG vSingOCT blkOCJT
  refine (inPre_map G domain key Rt.hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn (segs G)
    _ ([] : List Op) _
    (fun t0 x => (jcLoopOC decF posOC (Tr.state t0)
      (prjB (jcBlkOCT J (fun _ => 23) V.blockDigest nB (jcSrcOCs J nB d0) (jcTermOCHT au tags cfg F nB))) (segs G) x
      (j + 1)).bind fun y => OC.ret y.2)
    (fun r : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
      × List (List Op) => r.1.2.1.getD j []) ?_ ?_).trans ?_
  · simp [List.getD_eq_getElem?_getD, hj]
  · intro t0 x
    obtain ⟨-, o2, -⟩ := RunPassJ.out_lists G posOC decF J (fun _ => 23) V.blockDigest nB (jcSrcOCs J nB d0)
      (jcTermOCHT au tags cfg F nB) o0 blocks decOut (segs G) (Tr.state t0) x j hj
    rw [o2, OC.run_bind]
    exact (DecIO.ocRun_ret G _).symm
  · rw [← hinOps, ← hinLen]
    exact inPreLoop_runG Rt (fun _ => 23) G V.stmtDigest hsd V.blockDigest hbd Tr.state hst posOC hpos decIn hdi decF
      hdf _ hblk' T (j + 1) hj

/-- **`PassRepG` AT THE RECORDING PASS** at every block, on every trace at `G` of the generic tower (module header). -/
theorem passRep_ofG (Rt : JRt key domain L E R I) (G : QB L → Dig) (au : AuOC L) (cx0 : IncCtx)
    (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (F : FirstOCT L BlockSrc FP) (o0 : JOut)
    (hinOps : Rt.inOps = inOpsJ Vi p cx0) (hinLen : Rt.inLen = (jIncPart p).len)
    (hsd : Rt.stmtD G = V.stmtDigest) (hbd : Rt.bdig G = V.blockDigest) (hst : (R G).state = Tr.state)
    (hpos : (R G).pos = fun t => (posOC t).run G) (hdi : (R G).decodeIn = fun r b s => (decIn r b s).run G)
    (hdf : (R G).decodeFrame = fun j r b q => (decF j r b q).run G)
    (hblk : JcBlkRepG R J LC tags cfg F.fH (fun _ => 23) V.blockDigest
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)))
    (T : JTraceG E R I JT J LC tags cfg F.fH l segs G) (j : ℕ) (hj : j < ZK60.J.blocks) :
    PassRepG Rt (fun _ => 23) T o0
      ((vOCJsTG au domain key Rt.hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 (segs G)).run G) j hj :=
  ⟨pass_replaysG Rt G au cx0 V decIn decF decOut nB d0 F o0 hinOps hinLen hsd hbd hst hpos hdi hdf hblk T j hj,
    pass_opsG Rt G au cx0 V decIn decF decOut nB d0 F o0 hinOps hinLen hsd hbd hst hpos hdi hdf hblk T j hj⟩

end Pass

/-! ## 3. Non-vacuity -/

/-- `SBGateS`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBGateS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBGateS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatPo
