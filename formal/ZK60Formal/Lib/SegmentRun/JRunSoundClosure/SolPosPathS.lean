/- Canonical anchor and plan paths and decoder separation at the deployed salted objects. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosBlockJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosListS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRepB

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosPathS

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


open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyTailS
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWAnL (ancA plnA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRepB (ancF plnF blkSP)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}
  (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- S's first-rung decoder only asks outside both forest keys. -/
theorem first_dec_outside (s : ClsStmt Hdr) (sc : BlockSrc) (aRoot hRoot : Dig) (bytes : List UInt8) :
    AllQ (fun z : QB Lq => ¬ KsT cfg.key cfg.P₀.blockKey z.1)
      ((firstOCTA lrV2OC (cfg.pubAt s)).dec sc aRoot hRoot bytes) := by
  refine allQ_mono (fun z hz hK => ?_)
    (firstDecodeOC_keysQ lrV2OC (fun tag s b => KeyDecS.lrV2OC_keysQ tag s b)
      cfg.P₀.towerTags _ aRoot hRoot bytes)
  rcases hK with hr | ho
  · exact twK_ne_key cfg z.1 (Or.inr hz) hr
  · have hz' : RoleK JPrivacy.DeployedV2Keys.jV2TowerTags z.1 := by
      rw [← cfg.hkeys.towerTags]
      exact hz
    exact SWTlS.roleK_ne_open z.1 hz' (by rw [ho, cfg.hkeys.blockKey])

variable (sJ : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2)
  (Adv : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (G : QB Lq → Dig)
  (x : Tr × List Op)
  (hx : x1A G cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
    (jIncPart (pDS cfg)).len (cfg.pubAt (Adv.run G).1).stmtDigest Tr.state posOC (decOS Lq cfg (Adv.run G).1)
    (Adv.run G).2 = some x)
  (j : ℕ) (raw : List UInt8) (q : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
  (hp : PathF (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1)) posOC
    (Tr.state (t0A G cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1))) (Adv.run G).2 G j raw q fr fin
    (sA G (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1)) posOC
      (Tr.state (t0A G cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1)))
      (blkSP Lq cfg sJ d0 (Adv.run G).1) (Adv.run G).2 x j).1)

include hx hp in
/-- The actual final anchor listing is the reached frame's canonical listing. -/
theorem anchor_path :
    ancF Lq cfg sJ d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) Adv G j =
      ancA (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) G (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest
        (nBS cfg sJ) d0 (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
        (firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1)).toFirstOC (Or.inr rfl) j fr
        (sA G (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1)) posOC
          (Tr.state (t0A G cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1)))
          (blkSP Lq cfg sJ d0 (Adv.run G).1) (Adv.run G).2 x j).1 := by
  unfold ancF SWRepB.ancS
  exact SWAnL.ancP_path (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) G cfg.domain cfg.key
    (clsHdrOf cfg.hw (Adv.run G).1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt (Adv.run G).1).stmtDigest Tr.state posOC (decOS Lq cfg (Adv.run G).1)
    (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1)) (blkSP Lq cfg sJ d0 (Adv.run G).1) (Adv.run G).2
    (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
    (firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1)).toFirstOC (Or.inr rfl) x hx j raw q fr fin hp

include hx hp in
/-- The actual final plan listing is the reached frame's canonical listing. -/
theorem plan_path :
    plnF Lq cfg sJ d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) Adv G j =
      plnA (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) G (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest
        (nBS cfg sJ) d0 (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
        (firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1)).toFirstOC (Or.inr rfl) j fr
        (sA G (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1)) posOC
          (Tr.state (t0A G cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1)))
          (blkSP Lq cfg sJ d0 (Adv.run G).1) (Adv.run G).2 x j).1 := by
  unfold plnF SWRepB.plnS
  exact SWAnL.plnP_path (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) G cfg.domain cfg.key
    (clsHdrOf cfg.hw (Adv.run G).1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt (Adv.run G).1).stmtDigest Tr.state posOC (decOS Lq cfg (Adv.run G).1)
    (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1)) (blkSP Lq cfg sJ d0 (Adv.run G).1) (Adv.run G).2
    (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
    (firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1)).toFirstOC (Or.inr rfl) x hx j raw q fr fin hp

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWTlS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWTlS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosPathS
