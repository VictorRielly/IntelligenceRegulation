/- Every recorded block operation list is a prefix of the run operations. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDSe2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosListS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunOpsJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosOpsJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre outOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spStepF spLoopF outOCF vSingOCF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG vSingOCT_proj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.B6b.TowerExec (BlockSrc BlockCfg Role)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)

/-- All recorded entries are prefixes, including entries copied on a failed decode. -/
def RecordedPrefixes (ls : List (List Op)) (ops : List Op) : Prop :=
  ∀ l ∈ ls, l <+: ops

theorem recordedPrefixes_mono {ls : List (List Op)} {ops ops' : List Op}
    (h : RecordedPrefixes ls ops) (hp : ops <+: ops') : RecordedPrefixes ls ops' :=
  fun l hl => (h l hl).trans hp

theorem recordedPrefixes_snoc {ls : List (List Op)} (ops : List Op)
    (h : RecordedPrefixes ls ops) : RecordedPrefixes (ls ++ [ops]) ops := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact h l hl
  · simpa only [List.mem_singleton.mp hl] using List.prefix_refl ops

section Loop

variable {L : ℕ} {Oo Bytes InSeg : Type}

/-- The loop only extends its operations and records the resulting whole prefix. -/
theorem spLoopF_prefixes (G : QB L → Dig)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (bdig0 : ℕ → Dig) (o0 : JOut) (segs : List Bytes) (x : Tr × List Op) :
    ∀ n, RecordedPrefixes ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).2.2
      ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).1.2
  | 0 => by intro l hl; simp [spLoopF, OC.run] at hl
  | n + 1 => by
    have h := spLoopF_prefixes G decFC posC b blkOC bdig0 o0 segs x n
    rw [spLoopF, OC.run_bind]
    generalize (spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G = y at h
    unfold spStepF
    have hdflt := recordedPrefixes_snoc y.1.2 h
    rcases segs[n + 1]? with _ | raw
    · exact hdflt
    · simp only [OC.run_bind]
      rcases (decFC n raw b ((posC y.1.1).run G)).run G with _ | d
      · exact hdflt
      · dsimp only
        rw [OC.run_bind]
        generalize (blkOC n d.1 y.1.1).run G = z
        exact recordedPrefixes_snoc _ (recordedPrefixes_mono h (List.prefix_append y.1.2 z.1))

/-- Every per-block list returned by the recording pass is a prefix of its run list. -/
theorem vSingOCF_prefixes (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) :
    RecordedPrefixes
      ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run G).2.1
      ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run G).2.2 := by
  unfold vSingOCF inPre
  simp only [OC.run_bind]
  generalize (jOpsOC ((jcNewOC (L := L) domain key).run G) hdr).run G = t0
  have hd : RecordedPrefixes (List.replicate nb []) [] := by
    intro l hl
    rw [List.eq_of_mem_replicate hl]
  rcases segs[0]? with _ | raw0
  · exact hd
  · simp only [OC.run_bind]
    rcases (decInC raw0 (st0 t0) ((posC t0).run G)).run G with _ | d
    · exact hd
    · dsimp only
      rw [OC.run_bind]
      generalize (jcOpsN (L := L) (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).run G = t1
      rw [OC.run_bind]
      have h := spLoopF_prefixes G decFC posC (st0 t0) blkOC bdig0 o0 segs
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb
      generalize (spLoopF decFC posC (st0 t0) blkOC bdig0 o0 segs
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb).run G = y at h
      unfold outOCF outOC
      rw [OC.run_bind]
      rcases segs[nb + 1]? with _ | raw
      · exact h
      · simp only [OC.run_bind]
        exact h

end Loop

section J

variable {L : ℕ} {PB FPj : Type}

/-- Projection to J's pass preserves the prefix invariant. -/
theorem vOCJsTG_prefixes (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig)
    (hdr : List Op) (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj) (o0 : JOut) (segs : List (List UInt8)) :
    RecordedPrefixes
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1.2.1
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1.2.2 := by
  have e : ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1
      = (vSingOCF domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn
          decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 blocks decOut segs).run G := by
    rw [← vSingOCT_proj decF posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F)
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) (fun _ _ _ => rfl) V.blockDigest o0
      segs domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn blocks decOut, OC.run_bind]
    rfl
  rw [e]
  exact vSingOCF_prefixes G domain key hdr _ _ _ _ _ _ decIn decF _ o0 blocks decOut segs

theorem getD_prefix {ls : List (List Op)} {ops : List Op} (h : RecordedPrefixes ls ops) (k : ℕ) :
    ls.getD k [] <+: ops := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : ls[k]? with _ | l
  · exact List.nil_prefix
  · exact h l (List.mem_of_getElem? hi)

end J

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

/-- Actual S needs no acceptance, source-shape or fallback premise for operation custody. -/
theorem vOCS_prefixes (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    RecordedPrefixes ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1
      ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.2 :=
  vOCJsTG_prefixes G (auLeaf (lrV2OC (L := Lq)).oc) cfg.domain cfg.key (clsHdrOf cfg.hw b.1) (viDS cfg)
    (pDS cfg) rcCx0 (cfg.pubAt b.1) (decOS Lq cfg b.1) (decFrameOCA lrV2OC (cfg.pubAt b.1)) (decOut b.1)
    (jpS cfg sJ) (SBHBr.nBS cfg sJ) d0 (cfg.pubAt sJ).tags
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1)) o0 b.2

/-- J's pre-terminal operations are in the actual S run, including every failed-decode branch. -/
theorem vOCS_recOK (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    RunOpsJ.RecOK (fun i c => BlkRep.jcPreOps (jpS cfg sJ) (fun _ => 23) i (c, none)) o0
      ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.1.1
      ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.2 := by
  intro i jo hi
  rcases (BatOp.vOCS_recP Lq cfg sJ decOut d0 o0 hd0 b G).2 i jo hi with he | ⟨opsK, zo, fr, hq, he, hls⟩
  · exact Or.inl he
  · obtain ⟨va, vh, term, -, hz⟩ := hq
    have hp := vOCS_prefixes Lq cfg sJ decOut d0 o0 b G (opsK ++ zo) (List.mem_of_getElem? hls)
    rw [hz] at hp
    refine Or.inr ?_
    rw [he]
    refine List.IsPrefix.trans ?_ hp
    refine ⟨jTowerOps fr.1.aRoot fr.1.hRoot va vh term, ?_⟩
    simp only [List.append_assoc]
    rfl

/-- Extending the pass preserves the same J record invariant at the final run list. -/
theorem final_recOK (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    RunOpsJ.RecOK (fun i c => BlkRep.jcPreOps (jpS cfg sJ) (fun _ => 23) i (c, none)) o0
      ((RDSe2.vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G).1.1.1
      (SWPassE.ropsS ((RDSe2.vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G)) := by
  rw [RDSe2.vOCSE2_run, SWPassE.vOCSE_run]
  exact RunOpsJ.recOK_mono (vOCS_recOK Lq cfg sJ decOut d0 o0 hd0 b G)
    (SWPassE.opsE_pfx cfg b.1.verdict ((vOCS Lq cfg sJ decOut d0 o0 b).run G))

/-- The final pass keeps the per-block records and only appends to the run operations. -/
theorem final_block_cut_prefix (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) (k n : ℕ) :
    ((((RDSe2.vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G).1.2.1.getD k []).take n)
      <+: SWPassE.ropsS ((RDSe2.vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G) := by
  rw [RDSe2.vOCSE2_run, SWPassE.vOCSE_run]
  exact (List.take_prefix n _).trans
    ((getD_prefix (vOCS_prefixes Lq cfg sJ decOut d0 o0 b G) k).trans
      (SWPassE.opsE_pfx cfg b.1.verdict ((vOCS Lq cfg sJ decOut d0 o0 b).run G)))

end AtS

/-- A nonempty record may contain several successive prefixes. -/
theorem fixture_prefixes : RecordedPrefixes [[Op.squeeze], [Op.squeeze, Op.absorb [] []]]
    [Op.squeeze, Op.absorb [] []] := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact List.prefix_append [Op.squeeze] [Op.absorb [] []]
  · exact List.prefix_refl _

/-- Losing a recorded operation is rejected by the invariant. -/
theorem fixture_lost : ¬ RecordedPrefixes [[Op.squeeze]] [] := by
  intro h
  have hp := h [Op.squeeze] (by simp)
  have hn := hp.length_le
  simp at hn

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := RecordedPrefixes [[Op.squeeze], [Op.squeeze, Op.absorb [] []]] [Op.squeeze, Op.absorb [] []]
  honestAccepts _ := ¬ RecordedPrefixes [[Op.squeeze]] []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fixture_prefixes, fixture_lost⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosOpsJ
