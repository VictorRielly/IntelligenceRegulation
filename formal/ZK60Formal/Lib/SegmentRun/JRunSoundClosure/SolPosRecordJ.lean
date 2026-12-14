/-
Path-pinned records of the recording verifier. The record-list entry at a
reached block is the record produced by that block at the pass's actual state.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungLogJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWAnL
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTlS

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosRecordJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG (PathF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRun (t0A x1A sA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingTR (recOC prjB jcRecOC vSingOCT_rec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vSingOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (jcBlkOCT blkOCJT jcTermOCHT FirstOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWAnL (tmA)

section Prefix
variable {L : ℕ} {Bytes InSeg β : Type}

/-- The header's run in the prefix is the named canonical header transcript. -/
theorem header_run (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) :
    (jOpsOC ((jcNewOC domain key).run G) hdr).run G = t0A G domain key hdr := rfl

/-- Once IN-C has produced `x`, the generic prefix executes its continuation at that exact value. -/
theorem inPre_run_of_x1 (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (segs : List Bytes) (dflt : β) (cont : Tr → Tr × List Op → OC (QB L) Dig β) (x : Tr × List Op)
    (hx : x1A G domain key hdr inOps inLen stmtD0 st0 posC decInC segs = some x) :
    (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt cont).run G =
      (cont (t0A G domain key hdr) x).run G := by
  unfold inPre
  rw [OC.run_bind, OC.run_bind, header_run]
  cases hs : segs[0]? with
  | none => simp only [x1A, hs] at hx; cases hx
  | some raw =>
    simp only [OC.run_bind]
    cases hd : (decInC raw (st0 (t0A G domain key hdr)) ((posC (t0A G domain key hdr)).run G)).run G with
    | none => simp only [x1A, hs, hd] at hx; cases hx
    | some d =>
      simp only [x1A, hs, hd, Option.some.injEq] at hx
      rw [← hx, OC.run_bind]
end Prefix

section Record
variable {L : ℕ} {Bytes InSeg Oo : Type} (G : QB L → Dig)
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig)
  (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op))
  (segs : List Bytes)

/-- At a path-pinned decoded frame, the record is this frame's block record. -/
theorem recOC_of_path (b : Dig) (j : ℕ) (y : Tr × List Op) (raw : Bytes) (q : Dig)
    (fr : Core × Option (List UInt8)) (fin : Dig)
    (hp : PathF decFC posC b segs G j raw q fr fin y.1) :
    (recOC decFC posC b blkOCT segs j y).run G = ((blkOCT j fr y.1).run G).2 := by
  obtain ⟨hr, hq, hd⟩ := hp
  simp only [recOC, hr, OC.run_bind, hq, hd, OC.run]

/-- The one-block record reader uses exactly the IN-C and loop states pinned by the pass. -/
theorem jcRecOC_of_path (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (x : Tr × List Op) (hx : x1A G domain key hdr inOps inLen stmtD0 st0 posC decInC segs = some x)
    (j : ℕ) (raw : Bytes) (q : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
    (hp : PathF decFC posC (st0 (t0A G domain key hdr)) segs G j raw q fr fin
      (sA G decFC posC (st0 (t0A G domain key hdr)) (prjB blkOCT) segs x j).1) :
    (jcRecOC decFC posC blkOCT segs domain key hdr inOps inLen stmtD0 st0 decInC j).run G =
      ((blkOCT j fr (sA G decFC posC (st0 (t0A G domain key hdr)) (prjB blkOCT) segs x j).1).run G).2 := by
  unfold jcRecOC
  rw [inPre_run_of_x1 G domain key hdr inOps inLen stmtD0 st0 posC decInC segs _ _ x hx, OC.run_bind]
  exact recOC_of_path G decFC posC blkOCT segs _ j _ raw q fr fin hp

/-- A reached block's entry in the recording pass is its exact path-pinned record. -/
theorem pass_record_of_path (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (bdig0 : ℕ → Dig) (o0 : JOut) (nb : ℕ) (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo))
    (x : Tr × List Op) (hx : x1A G domain key hdr inOps inLen stmtD0 st0 posC decInC segs = some x)
    (j : ℕ) (hj : j < nb) (raw : Bytes) (q : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
    (hp : PathF decFC posC (st0 (t0A G domain key hdr)) segs G j raw q fr fin
      (sA G decFC posC (st0 (t0A G domain key hdr)) (prjB blkOCT) segs x j).1) :
    ((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOCT o0 nb decOutC segs).run G).2.getD
      j [] = ((blkOCT j fr (sA G decFC posC (st0 (t0A G domain key hdr)) (prjB blkOCT) segs x j).1).run G).2 := by
  rw [vSingOCT_rec G decFC posC blkOCT bdig0 o0 segs domain key hdr inOps inLen stmtD0 st0 decInC nb decOutC j hj]
  exact jcRecOC_of_path G decFC posC blkOCT segs domain key hdr inOps inLen stmtD0 st0 decInC x hx j raw q fr fin hp
end Record

section Block
variable {L : ℕ} {FP : Type}

/-- The block's record is the terminal record at the canonical source claims and pre-operation transcript. -/
theorem block_record_tmA (G : QB L → Dig) (au : TwRung.AuOC L) (J : ℕ → JParams BlockSrc FP)
    (bdig0 : ℕ → Dig) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag)
    (cfg : BlockCfg) (F : FirstOCT L BlockSrc FP) (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    ((blkOCJT au J bdig0 nB d0 tags cfg F j fr t).run G).2 =
      ((jcTermOCHT au tags cfg F nB j fr (tmA G J bdig0 nB d0 j fr t).1
        (tmA G J bdig0 nB d0 j fr t).2).run G).2 := by
  obtain ⟨t0, sc, tM, ht0, hsc, htM, hr, _⟩ := RungLogJ.jcBlkOCT_term G J (fun _ => 23) bdig0 nB
    (jcSrcOCs J nB d0) (jcTermOCHT au tags cfg F nB) j fr t
  subst t0
  subst sc
  subst tM
  exact hr
end Block

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := VSingTR.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := VSingTR.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosRecordJ
