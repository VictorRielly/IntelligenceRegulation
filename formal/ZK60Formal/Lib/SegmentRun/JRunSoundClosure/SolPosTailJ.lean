/-
An accepted terminal decode and bind identify the exact tower-tail record.
The path and cap hypotheses are facts of the reached computation.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosRecordJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRecT

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosTailJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (wRet wLift wBind wOBind)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwHead (wBind_rec wLift_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (jcTermOCHT FirstOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcBindBlockOC jcContextOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyTailS (tailT termTowerT_eq)
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRun (t0A x1A sA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG (PathF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingTR (prjB vOCJsTG_rec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWAnL (tmA)

/-- Returning after a writer computation adds no recorded operations. -/
theorem wRet_record {I O α : Type} (G : I → O) (a : α) :
    ((wRet (I := I) (O := O) a).run G).2 = [] := rfl

section Tail
variable {L : ℕ} {SrcC FP : Type}

/-- Exact equality with the tower tail's record at the accepted bind and plan digest. -/
theorem term_record_of_accept (G : QB L → Dig) (au : AuOC L) (tags : Role → MTag)
    (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (nB : ℕ → ℕ) (j : ℕ)
    (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr)
    (hcap : sc.2.1.length + sc.2.2.length ≤ nB j) (d : FP × LaterTail)
    (hd : (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run G = some d)
    (r : Tr × Dig × List Fp2)
    (hr : (jcBindBlockOC cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run G = some r) :
    ((jcTermOCHT au tags cfg F nB j fr sc tM).run G).2 =
      ((tailT au tags cfg F sc.1 ((jcContextOC (L := L) cfg.kOpen cfg.later r.2.1).run G)
        r.2.2 fr.1.aRoot fr.1.hRoot d).run G).2 := by
  unfold jcTermOCHT
  rw [ite_eq_left hcap, termTowerT_eq]
  simp only [wBind_rec, wRet_record, List.append_nil]
  simp only [wOBind, wBind_rec, wLift_run, hd, hr, List.nil_append]
end Tail

section Pass
variable {L : ℕ} {PB FP : Type}

/-- The pass's exact path-pinned record is the accepted terminal tail's record.
All premises are path values and code checks; no record/listing fact is assumed. -/
theorem pass_tail_record (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FP) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FP) (o0 : JOut) (segs : List (List UInt8))
    (x : Tr × List Op)
    (hx : x1A G domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn segs = some x)
    (j : ℕ) (hj : j < blocks) (t : Tr)
    (ht : t = (sA G decF posOC (Tr.state (t0A G domain key hdr))
      (prjB (blkOCJT au J V.blockDigest nB d0 tags cfg F)) segs x j).1)
    (raw : List UInt8) (q : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
    (hp : PathF decF posOC (Tr.state (t0A G domain key hdr)) segs G j raw q fr fin t)
    (hcap : (tmA G J V.blockDigest nB d0 j fr t).1.2.1.length +
      (tmA G J V.blockDigest nB d0 j fr t).1.2.2.length ≤ nB j) (d : FP × LaterTail)
    (hd : (jcDecTowerOC cfg.later (F.dec (tmA G J V.blockDigest nB d0 j fr t).1.1 fr.1.aRoot fr.1.hRoot)
      (fr.2.getD [])).run G = some d) (r : Tr × Dig × List Fp2)
    (hr : (jcBindBlockOC cfg.kOpen (tmA G J V.blockDigest nB d0 j fr t).2 fr.1.aRoot fr.1.hRoot
      (tmA G J V.blockDigest nB d0 j fr t).1.2.1 (tmA G J V.blockDigest nB d0 j fr t).1.2.2 cfg.allowZero).run G = some r) :
    ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).2.getD j [] =
      ((tailT au tags cfg F (tmA G J V.blockDigest nB d0 j fr t).1.1
        ((jcContextOC (L := L) cfg.kOpen cfg.later r.2.1).run G) r.2.2 fr.1.aRoot fr.1.hRoot d).run G).2 := by
  rw [vOCJsTG_rec G au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs j hj]
  have hp' : PathF decF posOC (Tr.state (t0A G domain key hdr)) segs G j raw q fr fin
      (sA G decF posOC (Tr.state (t0A G domain key hdr))
        (prjB (blkOCJT au J V.blockDigest nB d0 tags cfg F)) segs x j).1 := by
    rw [← ht]
    exact hp
  rw [SolPosRecordJ.jcRecOC_of_path G decF posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F) segs
    domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn x hx j raw q fr fin hp', ← ht,
    SolPosRecordJ.block_record_tmA G au J V.blockDigest nB d0 tags cfg F j fr t]
  exact term_record_of_accept G au tags cfg F nB j fr _ _ hcap d hd r hr
end Pass

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := KeyTailS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := KeyTailS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosTailJ
