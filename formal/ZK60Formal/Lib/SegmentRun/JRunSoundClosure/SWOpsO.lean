/-
Profile J v2 (D109), the S bundle's window system, OUT-C's operation fact: **`hopsO` at the extended run prover
`SWPassE.ApSE`** (FINDING J7c-7 option (a)), in the reduction lane's form (`OpnOutBS.jcsOpenBndOutS`'s `hopsO`): on
every trace the run chain's operations (`SWPassE.ropsS`) are the run's operations through the `26` blocks
(`OutCntS.W0S`), then OUT-C's part steps on the trace's OUT-C segment at S's verifier at the statement's verdict.

* generic: **`spLoopT_fst`** (the recording loop's `spLoopF` state is the stage prover's block loop `jcLoopOC`, through
  `VSingT.spLoopT_proj` and `VSingF.spLoopF_run`), **`vSingOCT_runT`** (on an input whose IN-C segment decodes and
  whose OUT-C segment is present, the recording pass's operation state is the block loop's and its OUT-C decode is the
  decoder's run at the loop's final transcript);
* at S: **`apSS_traceO`** (on every trace `T` of S at any parameter statement, `SWInCS.ApSS`'s operation state is
  `W0S T` and its OUT-C decode is some datum whose segment is `T.outSeg`; the `OutAgTS.sOutRepTS_agree_trace` route:
  IN-C's decode and transcript from the trace, the loop by `OutCntS.loopS_trace`, OUT-C's decode by
  `DecOutS.decOutS_run`), **`hopsO_SE`** (by `SWPassE.apSE_run`: at `ApSE` the run chain's operations are `W0S T`,
  OUT-C's part steps `stpsOps (rtPartStps (jIncPart (pOS cfg)) (rtOutcData (voS cfg v) T.outSeg))` and nothing more).

No premise beyond the public `hhf`, `hL20`; no premise carries a conclusion. No probability bound; the constant does
not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): an output whose OUT-C decode is present gains OUT-C's operations under
the extension (`ropsS_outE` at `some`) and one without keeps its operations; failure control: an absent decode adds
nothing, so a list with one more operation is not the extension of the empty list.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOpsI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutAgTS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsO

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (stpsOps)
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcOpsN jcOpsN_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)

/-! ## 1. Generic: the recording pass's operation state and OUT-C decode -/

section Gen

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **The recording loop's block state is the stage prover's block loop.** -/
theorem spLoopT_fst (G : QB L → Dig)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hB : ∀ j fr t, prj (blkOCT j fr t) = blkOC j fr t) (bdig0 : ℕ → Dig) (o0 : JOut) (segs : List Bytes)
    (x : Tr × List Op) (n : ℕ) :
    ((VSingT.spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G).1.1 = (jcLoopOC decFC posC b blkOC segs x n).run G := by
  have h := congrArg (fun c => OC.run G c) (VSingT.spLoopT_proj decFC posC b blkOCT blkOC hB bdig0 o0 segs x n)
  simp only [OC.run_bind] at h
  rw [VSingF.spLoopF_run] at h
  exact congrArg Prod.fst h

/-- **On an input whose IN-C segment decodes and whose OUT-C segment is present, the recording pass's operation state
is the block loop's, and its OUT-C decode is the decoder's run at the loop's final transcript.** -/
theorem vSingOCT_runT (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hB : ∀ j fr t, prj (blkOCT j fr t) = blkOC j fr t) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes)
    (raw0 : Bytes) (h0 : segs[0]? = some raw0) (d : InSeg × Dig × Dig)
    (hd : (decInC raw0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))
      ((posC (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)).run G)).run G = some d)
    (raw : Bytes) (h1 : segs[nb + 1]? = some raw) :
    ((VSingT.vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOCT o0 nb decOutC segs).run
        G).1.2.2
      = ((jcLoopOC decFC posC (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)) blkOC segs
          ((jcOpsN (L := L) (2 + inLen) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)
            (jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1
              ++ inOps d.1)).run G,
            hdr ++ jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1
              ++ inOps d.1) nb).run G).2
    ∧ ((VSingT.vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOCT o0 nb decOutC segs).run
        G).1.1.2
      = (decOutC raw (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))
          ((posC ((jcLoopOC decFC posC (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)) blkOC segs
            ((jcOpsN (L := L) (2 + inLen) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)
              (jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1
                ++ inOps d.1)).run G,
              hdr ++ jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1
                ++ inOps d.1) nb).run G).1).run G)).run G := by
  unfold VSingT.vSingOCT
  rw [SBX.inPre_eqD, OpnICg.inPreD_runE domain key hdr inOps inLen stmtD0 st0 posC decInC segs _ _ G raw0 h0 d hd,
    OC.run_bind]
  have hL := spLoopT_fst G decFC posC (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)) blkOCT blkOC hB
    bdig0 o0 segs
    ((jcOpsN (L := L) (2 + inLen) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)
      (jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1 ++ inOps d.1)).run G,
      hdr ++ jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1 ++ inOps d.1) nb
  rw [← hL]
  generalize (VSingT.spLoopT decFC posC (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)) blkOCT bdig0
    o0 segs _ nb).run G = y
  unfold VSingT.outOCT VSingF.outOCF VSing.outOC
  rw [OC.run_bind, OC.run_bind]
  refine ⟨rfl, ?_⟩
  simp only [h1]
  rw [OC.run_bind, OC.run_bind]
  rfl

end Gen

/-! ## 2. At S -/

section AtS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS vOCS nBS rtSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS icsDS iRL_pos iRL_state iRL_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS decOutS_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (blkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS pOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (TrS W0S loopS_trace)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (ApSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ropsS outE outcOpsS ApSE apSE_run ropsS_outE)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

include hhf in
/-- **ON EVERY TRACE, `ApSS`'S OPERATION STATE IS THE RUN'S OPERATIONS THROUGH THE 26 BLOCKS AND ITS OUT-C DECODE IS
THE TRACE'S OUT-C SEGMENT** (any parameter statement `sJ` of the trace: S's block parameters are statement-free). -/
theorem apSS_traceO {sJ : ClsStmt Hdr} (G : QB Lq → Dig)
    (T : TrS Lq hL20 cfg sJ (sOfA Lq s0 A G) blocks (aSg (aProj s0 A)) G) :
    ropsS ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).run G) = W0S Lq hL20 cfg hhf T
      ∧ ∃ o, ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).run G).1.1.2 = some o ∧ o.1 = T.outSeg := by
  have e : (ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).run G
      = (vOCS Lq cfg sJ0 (decOutS Lq cfg) d0 o0 ((aProj s0 A).run G)).run G := OC.run_bind _ _ _
  -- IN-C: the header's transcript, the decode by queries, the transcript entering block 0
  have ht0 : runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw (sOfA Lq s0 A G))
      = T.tr0 :=
    (jHdr_start cfg.domain cfg.key cfg.hw (sOfA Lq s0 A G) (liftH G) T.tr0 T.htr0).symm
  have hdec : (iRL lrV2 (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G).decodeIn T.raw0
      ((iRL lrV2 (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G).state T.tr0)
      ((iRL lrV2 (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G).pos T.tr0)
        = some (T.inSeg, T.root, T.end0) := T.hdecIn
  rw [iRL_decodeIn (lrV2OC (L := Lq)), iRL_state, iRL_pos] at hdec
  have hd : (decOS Lq cfg (sOfA Lq s0 A G) T.raw0
      (Tr.state (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw (sOfA Lq s0 A G))))
      ((posOC (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
        (clsHdrOf cfg.hw (sOfA Lq s0 A G)))).run G)).run G = some (T.inSeg, T.root, T.end0) := by
    rw [ht0]
    exact hdec
  have hx0 : (jcOpsN (L := Lq) (2 + (jIncPart (pDS cfg)).len) T.tr0
      (jBindOps ((cfg.pubAt (sOfA Lq s0 A G)).stmtDigest (Tr.state T.tr0)) (T.inSeg, T.root, T.end0).2.1
        ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 (T.inSeg, T.root, T.end0).1)).run G = (T.st 0).1 := by
    obtain ⟨e1, hl1, -⟩ := (rtSJ Lq hL20 cfg hhf (sOfA Lq s0 A G)).hin G T.inSeg _ T.tr1 T.inRecs T.pending none
      T.hinC
    have hl1' : (inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg).length = (jIncPart (pDS cfg)).len := hl1
    rw [jcOpsN_run G _ _ _ (by simp only [List.length_append, jBindOps, List.length_cons, List.length_nil, hl1']; omega)]
    rw [runOps_append, T.hst0]
    show _ = T.tr1
    rw [e1, (rtSJ Lq hL20 cfg hhf (sOfA Lq s0 A G)).hbind]
    rfl
  have hraw0 : (aSg (aProj s0 A) G)[0]? = some T.raw0 := T.hraw0
  have hrawO : (aSg (aProj s0 A) G)[ZK60.J.blocks + 1]? = some T.rawO := T.hrawO
  obtain ⟨hops, hdo⟩ := vSingOCT_runT G cfg.domain cfg.key (clsHdrOf cfg.hw (sOfA Lq s0 A G))
    (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len (cfg.pubAt (sOfA Lq s0 A G)).stmtDigest
    (cfg.pubAt (sOfA Lq s0 A G)).blockDigest Tr.state posOC (decOS Lq cfg (sOfA Lq s0 A G))
    (decFrameOCA lrV2OC (cfg.pubAt (sOfA Lq s0 A G)))
    (blkOCJT (auLeaf (lrV2OC (L := Lq)).oc) (jpS cfg sJ0) (cfg.pubAt (sOfA Lq s0 A G)).blockDigest (nBS cfg sJ0) d0
      (cfg.pubAt sJ0).tags (jCfgV2 (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog)
      (firstOCTA lrV2OC (cfg.pubAt (sOfA Lq s0 A G))))
    (blkS Lq cfg sJ (sOfA Lq s0 A G) d0) (fun _ _ _ => rfl) o0 blocks (decOutS Lq cfg (sOfA Lq s0 A G))
    (aSg (aProj s0 A) G) T.raw0 hraw0 _ hd T.rawO hrawO
  rw [ht0, hx0, loopS_trace Lq hL20 cfg hhf d0 T _ ZK60.J.blocks le_rfl] at hops hdo
  -- OUT-C's decode on the trace
  have hdo0 : ((ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun.runStepsR lrV2 (liftH G)
      (cfg.pubAt (sOfA Lq s0 A G))).decodeOut T.rawO (Tr.state T.tr0)
        ((posOC (T.st ZK60.J.blocks).1).run G)).map (fun r => (r.1, r.2.1.bytes, r.2.2))
      = some (T.outSeg, T.proof, T.endO) := by
    rw [← iRL_pos (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G]
    exact T.hdecOut
  obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp hdo0
  have hdo' : (decOutS Lq cfg (sOfA Lq s0 A G) T.rawO (Tr.state T.tr0)
      ((posOC (T.st ZK60.J.blocks).1).run G)).run G = some o := by
    rw [decOutS_run]
    exact ho
  refine ⟨?_, o, ?_, congrArg Prod.fst hoe⟩
  · unfold ropsS
    rw [e]
    unfold vOCS VSingT.vOCJsTG
    exact hops
  · rw [e]
    unfold vOCS VSingT.vOCJsTG
    exact hdo.trans hdo'

include hhf in
/-- **`hopsO` AT THE EXTENDED RUN PROVER** (the reduction lane's form, `OpnOutBS.jcsOpenBndOutS`'s `hopsO` at
`ApSE`): on every trace the run chain's operations are the run's operations through the 26 blocks, then OUT-C's part
steps on the trace's OUT-C segment at S's verifier at the statement's verdict, then nothing. -/
theorem hopsO_SE (nE : ℕ) {sJ : ClsStmt Hdr} (G : QB Lq → Dig)
    (T : TrS Lq hL20 cfg sJ (sOfA Lq s0 A G) blocks (aSg (aProj s0 A)) G) :
    ∃ rest : List Op,
      ropsS (((ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).bind (fun a => OC.ret (id a))).run G)
        = W0S Lq hL20 cfg hhf T ++ stpsOps (rtPartStps (jIncPart (pOS cfg))
          (rtOutcData (voS cfg (sOfA Lq s0 A G).verdict) T.outSeg)) ++ rest := by
  obtain ⟨hops, o, hdo, ho⟩ := apSS_traceO Lq hL20 R cfg hhf sJ0 d0 o0 s0 A G T
  refine ⟨[], ?_⟩
  rw [OC.run_bind]
  show ropsS ((ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).run G) = _
  rw [apSE_run, ropsS_outE]
  have e : (runP (aProj s0 A) (vOCS Lq cfg sJ0 (decOutS Lq cfg) d0 o0)).run G
      = (ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).run G := rfl
  rw [e, hdo, show ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).run G).1.2.2
    = ropsS ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).run G) from rfl, hops, List.append_nil, ← ho]
  rfl

end AtS

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ropsS outE outcOpsS)

/-- Premises (failure control): an absent OUT-C decode adds nothing, so a list with one more operation is not the
extended operation list of an output with no operations and no decode. Honest: an output without an OUT-C decode keeps
its operations under the extension. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises l := ropsS (outE fxCfgS 0 (((([], none), [], [])), [])) ≠ Op.absorb [] [] :: l
  honestAccepts l := ropsS (outE fxCfgS 0 (((([], none), [], l)), [])) = l

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([] : List Op), fun h => List.cons_ne_nil _ _ h.symm, rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsO
