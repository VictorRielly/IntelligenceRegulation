/-
Profile J v2 (D109), the S bundle's window system, OUT-C's operation split for the stage covers: **`hcOutSd_SE`'s
`hopsO` at the extended run prover `SWPassE.ApSE`** (`SWOutSE.hcOutSd_SE`, at `ops := SWPassE.ropsS`, `f := id`, OUT-C's
decoder `DecOutS.decOutS`).

* **`w0S_split`**: on every trace of S, the run's operations through the 26 blocks (`OutCntS.W0S`) are the run's
  prefix before block `0` (header, `bind_root`, IN-C) followed by EXACTLY 26 blocks of J's fixed shape
  (`CBHdrJ.BsJ`): the stage prover's block loop through the trace (`OutCntS.loopS_trace`) is the recording loop's
  (`VSingF.spLoopF_run`), which appends one block of J's shape per decoded frame (`BatHd.spLoopF_hdF` with
  `BatHd.blkS_bSh`); the count is `26` because `W0S` has `inSq + 26·1091` squeezes (`OutCntS.w0S_sq`, `SBHs2.jpS_blk`)
  and each block `1091` (`CBHdrJ.flatMap_sq_J`);
* **`ropsSE_trace`**: on every trace, the run chain's operations at `ApSE` are `W0S T` followed by OUT-C's part steps
  (`SWOpsO.apSS_traceO`, `SWPassE.apSE_run`);
* **`hopsO_SdSE`**: `hcOutSd_SE`'s `hopsO` at the constants `cIn = (jIncPart (pDS cfg)).sq`, `hdrO = hlS + 2`,
  `sB = hlS`, `sH + 6890 = hlS + (sI - sB)`, `(jIncPart (pOS cfg)).sq ≤ gO` (public counts): the split, the header
  length, `|zhOut| + 6890 = hlS` (`CBOut.zhOut_len`), the operations through OUT-C's single phase and the rest of
  OUT-C's part (`rtPartStps_ops`, its fit and squeeze count from `OutShS.hOutS`).

Named premises: the public `hhf`, `hL20`; `hd0` (the default source's lengths `111` / `45`, a free choice met by
`SBHs2.d0F`); the window constants above. None carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `26` blocks of `1091` squeezes give the `28366` of `W0S`'s count beyond
IN-C, and the zero-gap count `|zhOut| + 6890`; failure control: `25` blocks do not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOpsO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutSE
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BndOutS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsOS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (stpsOps sqN sqN_append)
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS vOCS nBS rtSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace (preOpsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (blkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS pOS hOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (TrS W0S hlS hqS loopS_trace w0S_len w0S_sq okS_trace sqBlks
  fx_sq26)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndOutS (hlS_const)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq (jcBlkSq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (BSh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (BShJ BsJ flatMap_sq_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOut (zhOut zhOut_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (ApSS RtSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ropsS ApSE apSE_run ropsS_outE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSdS (TrOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsO (apSS_traceO)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)

include hhf in
/-- **THE RUN'S OPERATIONS THROUGH THE 26 BLOCKS SPLIT INTO THE PREFIX AND 26 BLOCKS OF J'S SHAPE** on every trace. -/
theorem w0S_split {sJ s : ClsStmt Hdr} {l : ℕ} {segs : (QB Lq → Dig) → List (List UInt8)} {G : QB Lq → Dig}
    (d0 : BlockSrc × List Fp2 × List Fp2) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (o0 : JOut)
    (T : TrS Lq hL20 cfg sJ s l segs G) :
    ∃ bs : List BSh, bs.length = 26 ∧ BsJ bs ∧ sqN (clsHdrOf cfg.hw s
        ++ jBindOps ((cfg.pubAt s).stmtDigest (Tr.state T.tr0)) T.root ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg)
          = (jIncPart (pDS cfg)).sq
      ∧ W0S Lq hL20 cfg hhf T = (clsHdrOf cfg.hw s
        ++ jBindOps ((cfg.pubAt s).stmtDigest (Tr.state T.tr0)) T.root ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg)
          ++ bs.flatMap (BSh.ops 23) := by
  have hy : (jcLoopOC (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) posOC (Tr.state T.tr0) (blkS Lq cfg sJ s d0)
      (segs G) ((T.st 0).1, clsHdrOf cfg.hw s ++ jBindOps ((cfg.pubAt s).stmtDigest (Tr.state T.tr0)) T.root
        ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg) 26).run G = ((T.st ZK60.J.blocks).1, W0S Lq hL20 cfg hhf T) :=
    loopS_trace Lq hL20 cfg hhf d0 T _ ZK60.J.blocks le_rfl
  have hc : ∀ j raw b' p d, (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s) j raw b' p).run G = some d →
      ∀ t, ∃ bb : BSh, ((blkS Lq cfg sJ s d0 j d.1 t).run G).1 = bb.ops 23 ∧ BShJ bb := by
    intro j raw b' p d h t
    obtain ⟨bb, h1, h2, -⟩ := BatHd.blkS_bSh Lq cfg sJ (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt s).blockDigest d0 hd0
      (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt s)) s G
      j raw b' p d h t
    exact ⟨bb, h1, h2⟩
  obtain ⟨⟨bs, -, hbs, he⟩, -, -⟩ := BatHd.spLoopF_hdF G (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) posOC
    (Tr.state T.tr0) (blkS Lq cfg sJ s d0) (cfg.pubAt s).blockDigest o0 (segs G) hc
    ((T.st 0).1, clsHdrOf cfg.hw s ++ jBindOps ((cfg.pubAt s).stmtDigest (Tr.state T.tr0)) T.root
      ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg) 26
  rw [VSingF.spLoopF_run, hy] at he
  have hW : W0S Lq hL20 cfg hhf T = (clsHdrOf cfg.hw s
      ++ jBindOps ((cfg.pubAt s).stmtDigest (Tr.state T.tr0)) T.root ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg)
        ++ bs.flatMap (BSh.ops 23) := he
  -- the prefix's squeezes
  have hin : sqN (inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg) = (jIncPart (pDS cfg)).sq := by
    have hok := okS_trace Lq hL20 cfg T
    show sqN (Link.stpsOps (rtPartStps (jIncPart (pDS cfg)) (jIncData (viDS cfg) rcCx0 T.inSeg.1))) = _
    rw [InCnt.jcPartSq, hok.2.1]
    rfl
  have hP0 : sqN (clsHdrOf cfg.hw s
      ++ jBindOps ((cfg.pubAt s).stmtDigest (Tr.state T.tr0)) T.root ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg)
        = (jIncPart (pDS cfg)).sq := by
    rw [sqN_append, sqN_append, hin, clsHdrOf, clsHdrOps_sqN]
    simp [jBindOps, sqN]
  -- the count: 26 blocks
  have hq := w0S_sq Lq hL20 cfg hhf T
  have hblk : (fun j => jcBlkSq (jpS cfg sJ) (fun _ => 23) jCntA jCntH j) = fun _ => 1091 :=
    funext fun j => (SBHs2.jpS_blk cfg sJ j).1
  have hqv : hqS cfg sJ = (jIncPart (pDS cfg)).sq + 28366 := by
    unfold hqS
    rw [show jcBlkSq (jpS cfg sJ) (fun _ => 23) jCntA jCntH = fun _ => 1091 from hblk, fx_sq26]
  rw [hW, sqN_append, hP0, flatMap_sq_J bs hbs, hqv] at hq
  exact ⟨bs, by omega, hbs, hP0, hW⟩

variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

include hhf in
/-- **On every trace the run chain's operations at `ApSE` are `W0S T` followed by OUT-C's part steps.** -/
theorem ropsSE_trace (nE : ℕ) {sJ : ClsStmt Hdr} (G : QB Lq → Dig)
    (T : TrS Lq hL20 cfg sJ (sOfA Lq s0 A G) blocks (aSg (aProj s0 A)) G) :
    ropsS (((ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).bind (fun a => OC.ret (id a))).run G)
      = W0S Lq hL20 cfg hhf T ++ stpsOps (rtPartStps (jIncPart (pOS cfg))
        (rtOutcData (voS cfg (sOfA Lq s0 A G).verdict) T.outSeg)) := by
  obtain ⟨hops, o, hdo, ho⟩ := apSS_traceO Lq hL20 R cfg hhf sJ0 d0 o0 s0 A G T
  rw [OC.run_bind]
  show ropsS ((ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).run G) = _
  rw [apSE_run, ropsS_outE]
  have e : (runP (aProj s0 A) (vOCS Lq cfg sJ0 (decOutS Lq cfg) d0 o0)).run G
      = (ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).run G := rfl
  rw [e, hdo, show ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).run G).1.2.2
    = ropsS ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).run G) from rfl, hops, ← ho]
  rfl

include hhf in
/-- **`hcOutSd_SE`'S `hopsO` AT `ApSE`** (`ops := ropsS`, `f := id`, OUT-C's decoder `decOutS`), at the window
constants `cIn = (jIncPart (pDS cfg)).sq`, `hdrO = hlS + 2`, `sB = hlS`, `sH + 6890 = hlS + (sI - sB)` and
`(jIncPart (pOS cfg)).sq ≤ gO`. -/
theorem hopsO_SdSE (nE : ℕ) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (cIn gO hdrO sB sH sI : ℕ)
    (hcIn : cIn = (jIncPart (pDS cfg)).sq) (hgO : (jIncPart (pOS cfg)).sq ≤ gO) (hdrOe : hdrO = hlS cfg sJ0 + 2)
    (hsB : sB = hlS cfg sJ0) (hsH : sH + 6890 = hlS cfg sJ0 + (sI - sB))
    (G : QB Lq → Dig) (T : TrOS Lq hL20 R cfg s0 A G) :
    ∃ (P0ops : List Op) (bs : List BSh) (rest : List Op), (∀ op ∈ rest, op.len ≤ Lq)
      ∧ preOpsG (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T blocks
        = P0ops ++ bs.flatMap (BSh.ops 23)
      ∧ Link.sqN P0ops = cIn ∧ bs.length = 26 ∧ BsJ bs
      ∧ (preOpsG (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T blocks).length + 2 = hdrO
      ∧ sB = (P0ops ++ bs.flatMap (BSh.ops 23)).length ∧ sH = (zhOut P0ops bs).length + (sI - sB)
      ∧ ropsS (OC.run G ((ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).bind fun a => OC.ret (id a)))
        = preOpsG (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T blocks
          ++ rtOutcFrame (voS cfg (sOfA Lq s0 A G).verdict).stageIndex
            (voS cfg (sOfA Lq s0 A G).verdict).pub.wDigest
          ++ StageFS.stageRootOps (voS cfg (sOfA Lq s0 A G).verdict).bp T.outSeg.core 2
          ++ Block.fullOps (voS cfg (sOfA Lq s0 A G).verdict).bp 0 T.outSeg.core.slots ++ rest
      ∧ Link.sqN (rtOutcFrame (voS cfg (sOfA Lq s0 A G).verdict).stageIndex
            (voS cfg (sOfA Lq s0 A G).verdict).pub.wDigest
          ++ StageFS.stageRootOps (voS cfg (sOfA Lq s0 A G).verdict).bp T.outSeg.core 2
          ++ Block.fullOps (voS cfg (sOfA Lq s0 A G).verdict).bp 0 T.outSeg.core.slots ++ rest) ≤ gO := by
  obtain ⟨bs, hbl, hbs, hP0, hW⟩ := w0S_split Lq hL20 R cfg hhf d0 hd0 o0 (sJ := sOfA Lq s0 A G) T
  have hpre : preOpsG (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => 23) T blocks
      = W0S Lq hL20 cfg hhf (sJ := sOfA Lq s0 A G) T := rfl
  have hlen : (W0S Lq hL20 cfg hhf (sJ := sOfA Lq s0 A G) T).length = hlS cfg sJ0 :=
    (w0S_len Lq hL20 cfg hhf T).trans (hlS_const cfg (sOfA Lq s0 A G) sJ0)
  have hlenP : (clsHdrOf cfg.hw (sOfA Lq s0 A G)
      ++ jBindOps ((cfg.pubAt (sOfA Lq s0 A G)).stmtDigest (Tr.state T.tr0)) T.root
      ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg ++ bs.flatMap (BSh.ops 23)).length = hlS cfg sJ0 := by
    rw [← hW]
    exact hlen
  have hok : RtPartOk Lq (jIncPart (pOS cfg)) (rtOutcData (voS cfg (sOfA Lq s0 A G).verdict) T.outSeg) :=
    hOutS Lq hL20 cfg (sJ := sOfA Lq s0 A G) T
  obtain ⟨rest, hpart'⟩ : ∃ rest : List Op,
      stpsOps (rtPartStps (jIncPart (pOS cfg)) (rtOutcData (voS cfg (sOfA Lq s0 A G).verdict) T.outSeg))
        = rtOutcFrame (voS cfg (sOfA Lq s0 A G).verdict).stageIndex (voS cfg (sOfA Lq s0 A G).verdict).pub.wDigest
          ++ StageFS.stageRootOps (voS cfg (sOfA Lq s0 A G).verdict).bp T.outSeg.core 2
          ++ Block.fullOps (voS cfg (sOfA Lq s0 A G).verdict).bp 0 T.outSeg.core.slots ++ rest :=
    ⟨_, by
      rw [rtPartStps_ops]
      simp only [rtOutcData, List.append_assoc]
      rfl⟩
  refine ⟨_, bs, rest, ?_, hpre.trans hW, by rw [hP0, hcIn], hbl, hbs, ?_, ?_, ?_, ?_, ?_⟩
  · intro op hop
    exact hok.2.2.2.2.2 op (by rw [hpart']; exact List.mem_append_right _ hop)
  · rw [hpre, hlen, hdrOe]
  · rw [hlenP, hsB]
  · have hz := zhOut_len (clsHdrOf cfg.hw (sOfA Lq s0 A G)
      ++ jBindOps ((cfg.pubAt (sOfA Lq s0 A G)).stmtDigest (Tr.state T.tr0)) T.root
      ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg) bs hbl hbs
    rw [hlenP] at hz
    omega
  · rw [ropsSE_trace Lq hL20 R cfg hhf sJ0 d0 o0 s0 A nE G T, hpart', hpre]
    simp only [List.append_assoc]
  · rw [← hpart', InCnt.jcPartSq, hok.2.1]
    exact hgO

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- Premises (failure control): `25` blocks of `1091` squeezes do not make the `28366` of 26 blocks. Honest: `26`
blocks do, and the zero-gap count `26 · 265 = 6890`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := 1091 * (n - 1) ≠ 28366
  honestAccepts n := 1091 * n = 28366 ∧ 265 * n = 6890

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(26 : ℕ), by show 1091 * (26 - 1) ≠ 28366; decide, by show 1091 * 26 = 28366 ∧ 265 * 26 = 6890; decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsOS
