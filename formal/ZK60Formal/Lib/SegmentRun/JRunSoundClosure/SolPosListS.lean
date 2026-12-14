/-
The actual salted verifier's tower listing contains its reached block's tail
record. All inputs are the pass's path values and successful code checks.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosTailJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWPosS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTwS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTlS

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosListS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingTR (prjB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA decFrameOCA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT towerDom anchorDom planDom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (offS WfS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry3 (hW_S hW64_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2 hTSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRun (x1A t0A sA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG (PathF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWAnL (tmA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyTailS (tailT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcBindBlockOC jcContextOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ)

section S
variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}
  (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- The recording block at the installed leaf rule and S's own first rung. -/
noncomputable def blockTS (sJ : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (s : ClsStmt Hdr) :=
  blkOCJT (auLeaf (lrV2OC (L := Lq)).oc) (jpS cfg sJ) (cfg.pubAt s).blockDigest (nBS cfg sJ) d0
    (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt s))

/-- S's exact forest steps. -/
noncomputable def stepsS : Steps (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) :=
  stepsF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg))

variable (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
  (Adv : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))

/-- The actual final pass's tower chain at the pinned cap and rule. -/
noncomputable def towerHeadsS (G : QB Lq → Dig) (j : ℕ) :=
  hTSE2 cfg Lq sJ decOut d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom Adv
    (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
    (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (hW_S (cInS cfg) (gOS cfg))
    (hW64_S (cInS cfg) (gOS cfg)) NRS (Or.inr rfl) G j

/-- Every prefix of the final tower record is represented by the actual capped tower listing. -/
theorem record_items_prefix (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (G : QB Lq → Dig) (j : ℕ)
    (pre : List Op)
    (hp : pre <+: ((vOCSE2 cfg Lq sJ decOut d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom
      (Adv.run G)).run G).2.getD j []) :
    (opItems 0 pre).map (NIt.std (some cfg.P₀.blockKey)) <+:
      ((towerHeadsS Lq cfg sJ decOut d0 o0 Adv G j).flatMap (stepsS Lq cfg).items).map (fun a => a.1.1) := by
  exact SWPosR.pfx_trI_runHd (R := fun _ => false) (Ks := KsT cfg.key cfg.P₀.blockKey) (L := Lq)
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg)) NRS (some cfg.P₀.blockKey) (Or.inr rfl) _ pre hp
    (SWTwS.hparT_SE2 Lq hL20 cfg sJ decOut d0 o0 (cInS cfg) (gOS cfg) cfg.P₀.blockKey NRS NRS
      towerDom anchorDom planDom Adv G j (SWPosS.h64TS cfg))
    (SWTwS.hfitT_SE2 Lq hL20 cfg sJ decOut d0 o0 cfg.P₀.blockKey NRS NRS towerDom anchorDom planDom hL64 Adv G j)
    (by rw [SWTwS.recSE2]; exact RDTw.vOCS_towLen_NRS Lq cfg sJ decOut d0 o0 (Adv.run G) G j)

variable (G : QB Lq → Dig) (x : Tr × List Op)
  (hx : x1A G cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
    (jIncPart (pDS cfg)).len (cfg.pubAt (Adv.run G).1).stmtDigest Tr.state posOC (decOS Lq cfg (Adv.run G).1)
    (Adv.run G).2 = some x)
  (j : ℕ) (hj : j < blocks) (t : Tr)
  (ht : t = (sA G (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1)) posOC
    (Tr.state (t0A G cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1)))
    (prjB (blockTS Lq cfg sJ d0 (Adv.run G).1)) (Adv.run G).2 x j).1)
  (raw : List UInt8) (q : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
  (hp : PathF (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1)) posOC
    (Tr.state (t0A G cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1))) (Adv.run G).2 G j raw q fr fin t)
  (hcap : (tmA G (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0 j fr t).1.2.1.length +
    (tmA G (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0 j fr t).1.2.2.length ≤ nBS cfg sJ j)

include hx hj ht hp hcap in
/-- The record read by the final tower listing is exactly the reached block's tail record at S. -/
theorem recS_tail (d : FirstRungP × LaterTail)
    (hd : (jcDecTowerOC (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later
      ((firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1)).dec
        (tmA G (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0 j fr t).1.1 fr.1.aRoot fr.1.hRoot)
      (fr.2.getD [])).run G = some d) (r : Tr × Dig × List Fp2)
    (hr : (jcBindBlockOC (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).kOpen
      (tmA G (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0 j fr t).2 fr.1.aRoot fr.1.hRoot
      (tmA G (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0 j fr t).1.2.1
      (tmA G (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0 j fr t).1.2.2
      (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).allowZero).run G = some r) :
    ((vOCSE2 cfg Lq sJ decOut d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom (Adv.run G)).run G).2.getD j [] =
      ((tailT (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
        (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1))
        (tmA G (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0 j fr t).1.1
        ((jcContextOC (L := Lq) (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).kOpen
          (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later r.2.1).run G)
        r.2.2 fr.1.aRoot fr.1.hRoot d).run G).2 := by
  rw [SWTwS.recSE2]
  unfold vOCS
  exact SolPosTailJ.pass_tail_record G (auLeaf (lrV2OC (L := Lq)).oc) cfg.domain cfg.key
    (clsHdrOf cfg.hw (Adv.run G).1) (viDS cfg) (pDS cfg) rcCx0 (cfg.pubAt (Adv.run G).1)
    (decOS Lq cfg (Adv.run G).1) (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1)) (decOut (Adv.run G).1)
    (jpS cfg sJ) (nBS cfg sJ) d0 (cfg.pubAt sJ).tags
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1))
    o0 (Adv.run G).2 x hx j hj t ht raw q fr fin hp hcap d hd r hr

variable (hL : (startMsg cfg.domain).length ≤ Lq) (h64 : 64 ≤ Lq)
  {hinj : Function.Injective (stT cfg.key cfg.domain hL cfg.P₀.blockKey h64)}
  {hst : ∀ c, decodeLink (stT cfg.key cfg.domain hL cfg.P₀.blockKey h64 c).2.1 = none}

include hx hj ht hp hcap in
/-- The complete tower-listing premise and hence TailPosT at S, on the pass's actual path, for every oracle and output. -/
theorem tailPosT_S_on_path (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (extra : List (JRootT × List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)))
    (hR : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq))
    (hA hP : ℕ → List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)) :
    SWBkT.TailPosT (st := stT cfg.key cfg.domain hL cfg.P₀.blockKey h64) (hinj := hinj) (hst := hst)
      (stepsS Lq cfg) G
      (extra ++ repJ JRootT.run JRootT.tower JRootT.anchor JRootT.plan hR
        (towerHeadsS Lq cfg sJ decOut d0 o0 Adv G) hA hP blocks)
      (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
      (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1))
      (tmA G (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0 j fr t).1 fr
      (tmA G (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0 j fr t).2 := by
  apply SWTlS.tailPosT_S Lq cfg hL h64
  intro d r hd hr
  refine ⟨towerHeadsS Lq cfg sJ decOut d0 o0 Adv G j,
    List.mem_append_right extra (RepJ.repJ_memT _ _ _ _ _ _ _ _ _ hj), ?_⟩
  apply record_items_prefix Lq cfg sJ decOut d0 o0 Adv hL20 hL64 G j
  rw [recS_tail Lq cfg sJ decOut d0 o0 Adv G x hx j hj t ht raw q fr fin hp hcap d hd r hr]

end S

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWTlS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWTlS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosListS
