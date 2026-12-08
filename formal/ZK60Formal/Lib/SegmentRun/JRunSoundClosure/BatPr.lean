/-
D108, the S bundle's window system (the J7 instance lane), `FstBatS`'s `hTow` at S, part 7 (generic): **the recording
pass's record at block `k` is the terminal part's at the TRACE's block run**: frame `Bk.fr`, source claims `Bk.sc`,
transcript `Bk.tM` of the accepted block stage `Bk := T.blk k`.

So `BatTwW.towHd_termSW`'s `hrec0` holds at `fr := Bk.fr`, `sc := Bk.sc`, `tM := Bk.tM` (objects of the accepted run,
not of the pass), and the header identification `hsrc` / `hva` / `hvh` becomes a statement about the accepted stage.

* **`pass_recG`**: `((vOCJsTG …).run G).2.getD k [] = ((jcTermOCHT au tags cfg F nB k Bk.fr Bk.sc Bk.tM).run G).2`
  (`RunPassJ.out_lists`' record clause, `BatPo.inPre_runT`, `SBRep.jcLoop_tracePG`, `RunPassJ.rec_dec`,
  `RunFaJ.blkT_snd`; the source part by `SBRep.jcSrcRepsG`, the transcript by `SBTrace.jc_tMG`).

Premises: `SBRep.pass_replaysG`'s run equations and `JcBlkRepG`, and three facts of J's parameters and record:
`hM` (`MaskOps`), `hgeom`, `hdecS` (as `SBGateS`), and the cap `hnB` (`SBRep.JcLenRepG`); none carries a conclusion. No
probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBGateS`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGtS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatPr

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT jcTermOCHT jcBlkOCT blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre inPre_map)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vSingOCT vOCJsTG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingTR (prjB recOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRep (JcBlkRepG JcLenRepG jcLoop_tracePG jcSrcRepsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatPo (inPre_runT)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA decFrameOCA decFrameOCA_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS iRL_pos iRL_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (rtSJ vOCS nBS blkRepS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (vOCSE_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2 vOCSE2_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatPbS (termPS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGtS (TrGS)

section Pass

variable {L : ℕ} {PB FP OutSeg Blk WideClaims JointProof : Type} {Vi : IncV} {p : RtPart}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig BlockSrc (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig BlockSrc (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig BlockSrc (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams BlockSrc FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
  {l : ℕ} {segs : (QB L → Dig) → List (List UInt8)}

/-- **THE RECORDING PASS'S RECORD AT BLOCK `k` IS THE TERMINAL PART'S AT THE TRACE'S BLOCK RUN** (module header). -/
theorem pass_recG (Rt : JRt key domain L E R I) (G : QB L → Dig) (au : AuOC L) (cx0 : IncCtx)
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
    (hM : MaskOps J (fun _ => 23))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (hnB : JcLenRepG R J LC tags cfg F.fH (fun _ => 23) nB)
    (T : JTraceG E R I JT J LC tags cfg F.fH l segs G) (k : ℕ) (hk : k < ZK60.J.blocks) :
    ((vOCJsTG au domain key Rt.hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 (segs G)).run G).2.getD k []
      = ((jcTermOCHT au tags cfg F nB k (T.blk k hk).fr (T.blk k hk).sc (T.blk k hk).tM).run G).2 := by
  have hblk' : JcBlkRepG R J LC tags cfg F.fH (fun _ => 23) V.blockDigest
      (prjB (jcBlkOCT J (fun _ => 23) V.blockDigest nB (jcSrcOCs J nB d0) (jcTermOCHT au tags cfg F nB))) := hblk
  -- the trace's block `k`: decoded frame, source claims, transcript before the terminal part
  have hdec : (decF k (T.blk k hk).raw (Tr.state T.tr0) ((posOC (T.st k).1).run G)).run G
      = some ((T.blk k hk).fr, (T.blk k hk).fin) := by
    have h := (T.blk k hk).hdec
    rw [hdf] at h
    have e1 : (R G).state T.tr0 = Tr.state T.tr0 := congrFun hst T.tr0
    have e2 : (R G).pos (T.st k).1 = (posOC (T.st k).1).run G := congrFun hpos _
    simp only [e1, e2] at h
    exact h
  have hlen := hnB G (segs G) _ k hk _ _ _ _ (T.blk k hk)
  have hpre : (jcPreOps J (fun _ => 23) k (T.blk k hk).fr).length ≤ nB k := by
    rw [jcBlkOps_splitG, List.length_append] at hlen
    omega
  have ht0 : (jcOpsN 2 (T.st k).1 (jStageOps k (V.blockDigest k))).run G = (R G).absorbStage k (T.st k).1 := by
    rw [jcOpsN_run G 2 _ _ (by simp [jStageOps]), Rt.hstage, hbd]
  have hsc := jcSrcRepsG R J LC tags cfg F.fH (fun _ => 23) nB hnB d0 G (segs G) _ k hk _ _ _ _ (T.blk k hk)
  have hsl := (hdecS G k _ _ _ _ _ (T.blk k hk).hdec).1
  have htM := jc_tMG (liftH G) J (fun _ => 23) hM _ (R G) (segs G) _ k _ _ _ _ (T.blk k hk)
    (fun i hi => hgeom k i (by rw [← hsl]; exact hi))
  unfold vOCJsTG vSingOCT blkOCJT
  refine (inPre_map G domain key Rt.hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC decIn (segs G)
    _ ([] : List Op) _
    (fun t0 x => (jcLoopOC decF posOC (Tr.state t0)
      (prjB (jcBlkOCT J (fun _ => 23) V.blockDigest nB (jcSrcOCs J nB d0) (jcTermOCHT au tags cfg F nB))) (segs G) x
      k).bind (recOC decF posOC (Tr.state t0)
        (jcBlkOCT J (fun _ => 23) V.blockDigest nB (jcSrcOCs J nB d0) (jcTermOCHT au tags cfg F nB)) (segs G) k))
    (fun r : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
      × List (List Op) => r.2.getD k []) ?_ ?_).trans ?_
  · simp [List.getD_eq_getElem?_getD, hk]
  · intro t0 x
    obtain ⟨-, -, o3⟩ := RunPassJ.out_lists G posOC decF J (fun _ => 23) V.blockDigest nB (jcSrcOCs J nB d0)
      (jcTermOCHT au tags cfg F nB) o0 blocks decOut (segs G) (Tr.state t0) x k hk
    refine o3.trans ?_
    rw [OC.run_bind]
  · rw [← hinOps, ← hinLen, inPre_runT Rt G V.stmtDigest hsd Tr.state hst posOC hpos decIn hdi T, OC.run_bind,
      jcLoopOC_run, jcLoop_tracePG Rt (fun _ => 23) V.blockDigest hbd (fun t => (posOC t).run G) Tr.state hst hpos
        (fun j r b p => (decF j r b p).run G) hdf _ hblk' T _ k hk.le]
    rw [(RunPassJ.rec_dec G decF posOC (Tr.state T.tr0)
      (jcBlkOCT J (fun _ => 23) V.blockDigest nB (jcSrcOCs J nB d0) (jcTermOCHT au tags cfg F nB)) (segs G) k _
      (T.blk k hk).raw ((T.blk k hk).fr, (T.blk k hk).fin) (T.blk k hk).hraw hdec).1]
    rw [RunFaJ.blkT_snd, ht0, hsc, jcOpsN_run G (nB k) _ _ hpre, ← htM]

end Pass

/-! ## At S -/

section AtS

open ZK60.ProtocolClassify

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R0 : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R0)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

include hhf in
/-- **S's recording pass's record at block `k` is S's terminal part at the trace's block run** (module header). -/
theorem recT_S (G : QB Lq → Dig) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (T : TrGS Lq hL20 cfg sJ P G) (k : ℕ)
    (hk : k < blocks) :
    ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G).2.getD k []
      = ((termPS Lq cfg sJ k (T.blk k hk).fr (T.blk k hk).sc (T.blk k hk).tM).run G).2 :=
  pass_recG (E := sES (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1)
    (R := sRS cfg (icsDS hL20 cfg) (P.run G).1) (I := sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1)
    (rtSJ Lq hL20 cfg hhf (P.run G).1) G (auLeaf (lrV2OC (L := Lq)).oc) rcCx0 (cfg.pubAt (P.run G).1)
    (decOS Lq cfg (P.run G).1) (decFrameOCA lrV2OC (cfg.pubAt (P.run G).1)) (decOut (P.run G).1) (nBS cfg sJ) d0
    (firstOCTA lrV2OC (cfg.pubAt (P.run G).1)) o0 rfl rfl rfl rfl rfl
    (funext fun t => iRL_pos (cfg.pubAt (P.run G).1) (icsDS hL20 cfg (P.run G).1) G t)
    (funext fun r => funext fun b => funext fun x =>
      iRL_decodeIn lrV2OC (cfg.pubAt (P.run G).1) (icsDS hL20 cfg (P.run G).1) G r b x)
    (funext fun j => funext fun r => funext fun b => funext fun q =>
      (decFrameOCA_run lrV2OC G (cfg.pubAt (P.run G).1) j r b q).symm)
    (blkRepS Lq hL20 cfg sJ d0 (P.run G).1) (jpS_hM cfg sJ) (jpS_hgeom cfg sJ)
    (fun G' k raw b p fr fin h => sRS_hdecS cfg (icsDS hL20 cfg) sJ (P.run G).1 G' k raw b p fr fin h)
    (sRS_hnB cfg (icsDS hL20 cfg) sJ (P.run G).1 (laterChainR lrV2) _ _ _) T k hk

include hhf in
/-- **The same at the FINAL pass `vOCSE2`** (its record list is `vOCS`'s). -/
theorem recT_SE2 (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8) (G : QB Lq → Dig)
    (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (T : TrGS Lq hL20 cfg sJ P G) (k : ℕ) (hk : k < blocks) :
    ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (P.run G)).run G).2.getD k []
      = ((termPS Lq cfg sJ k (T.blk k hk).fr (T.blk k hk).sc (T.blk k hk).tM).run G).2 := by
  rw [vOCSE2_run, vOCSE_run]
  exact recT_S Lq hL20 cfg hhf sJ decOut d0 o0 G P T k hk

end AtS

/-! ## Non-vacuity -/

/-- `SBGateS`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBGateS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBGateS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatPr
