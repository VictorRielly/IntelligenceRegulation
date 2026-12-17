/- All recording-block position obligations at the actual deployed salted path. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosPathS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWBkS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWPosF

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosAtS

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


open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRoot (hdsRA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InvR (AtP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosListS (stepsS towerHeadsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (jcBlkOCT jcTermOCHT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV2StageTranscript)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}
  (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
  (Adv : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))

/-- The exact path-prefix listing used by the recording block contract. -/
noncomputable def runPrefixS (G : QB Lq → Dig) :=
  hdsRA (R := fun _ => false) (Ks := KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
    (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) G cfg.domain cfg.key (Or.inl rfl)
    (clsHdrOf cfg.hw (Adv.run G).1) (viDS cfg) (pDS cfg) rcCx0 (cfg.pubAt (Adv.run G).1)
    (decOS Lq cfg (Adv.run G).1) (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1))
    (blkSP Lq cfg sJ d0 (Adv.run G).1) (Adv.run G).2

/-- The final tower/anchor/plan listing with the path's run-prefix entry. -/
noncomputable def listedS (G : QB Lq → Dig)
    (hR : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)) :=
  (JRootT.run, runPrefixS Lq cfg sJ d0 Adv G) ::
    repJ JRootT.run JRootT.tower JRootT.anchor JRootT.plan hR
      (towerHeadsS Lq cfg sJ decOut d0 o0 Adv G)
      (ancF Lq cfg sJ d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) Adv G)
      (plnF Lq cfg sJ d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) Adv G) blocks

variable (hL : (startMsg cfg.domain).length ≤ Lq) (h64 : 64 ≤ Lq)
  {hinj : Function.Injective (stT cfg.key cfg.domain hL cfg.P₀.blockKey h64)}
  {hst : ∀ c, decodeLink (stT cfg.key cfg.domain hL cfg.P₀.blockKey h64 c).2.1 = none}

/-- The complete block invariant and guarded anchor/plan query contract at S, for every adversary. -/
theorem blocksS (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (G : QB Lq → Dig)
    (hR : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)) :
    SWPosF.BlkP (st := stT cfg.key cfg.domain hL cfg.P₀.blockKey h64) (hinj := hinj) (hst := hst)
      (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
      (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg)) G
      (listedS Lq cfg sJ decOut d0 o0 Adv G hR) (auLeaf (lrV2OC (L := Lq)).oc) cfg.domain cfg.key (Or.inl rfl)
      (clsHdrOf cfg.hw (Adv.run G).1) (viDS cfg) (pDS cfg) rcCx0 (cfg.pubAt (Adv.run G).1)
      (decOS Lq cfg (Adv.run G).1) (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1))
      (jpS cfg sJ) (nBS cfg sJ) d0 (cfg.pubAt sJ).tags
      (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1))
      (Adv.run G).2 JRootT.run
      (SWFnA.AqAPg (forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
        (stT cfg.key cfg.domain hL cfg.P₀.blockKey h64) hinj hst) (stepsS Lq cfg) G JRootT.anchor JRootT.plan
        (ancF Lq cfg sJ d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) Adv G)
        (plnF Lq cfg sJ d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) Adv G)) := by
  intro x hx P j raw q fr fin hj hp hAtP hl
  let y := sA G (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1)) posOC
    (Tr.state (t0A G cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1)))
    (blkSP Lq cfg sJ d0 (Adv.run G).1) (Adv.run G).2 x j
  have hAnc := SolPosPathS.anchor_path Lq cfg sJ d0 Adv G x hx j raw q fr fin hp
  have hPln := SolPosPathS.plan_path Lq cfg sJ d0 Adv G x hx j raw q fr fin hp
  have hCaps := SWBkS.capsBlkS Lq cfg sJ (auLeaf (lrV2OC (L := Lq)).oc)
    (cfg.pubAt (Adv.run G).1).blockDigest d0 hd0 (cfg.pubAt sJ).tags
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1))
    (Adv.run G).1 G j raw (Tr.state (t0A G cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1))) q
    (fr, fin) hp.2.2 y.1
  change (opItems 0 (y.2 ++ ((prj (jcBlkOCT (jpS cfg sJ) (fun _ => 23)
    (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0)
    (jcTermOCHT (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
      (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
      (firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1)) (nBS cfg sJ)) j fr y.1)).run G).1)).map (NIt.std cfg.key)
    <+: ((runPrefixS Lq cfg sJ d0 Adv G).flatMap (stepsS Lq cfg).items).map (fun z => z.1.1) at hl
  rw [SWBkS.blk_val] at hl
  have hb := SolPosBlockJ.blkT_trp_lst (hinj := hinj) (hst := hst)
    (fun _ => false) (KsT cfg.key cfg.P₀.blockKey)
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg)) G
    (listedS Lq cfg sJ decOut d0 o0 Adv G hR) (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
    (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1))
    (Or.inr rfl) RungFitJ.rmPins_false (by omega) j fr y.1 y.2 P
    (SolPosPathS.first_dec_outside Lq cfg (Adv.run G).1) JRootT.run (runPrefixS Lq cfg sJ d0 Adv G)
    jV2StageTranscript (by rw [← cfg.hkeys.key]; exact hAtP) hCaps.1 hCaps.2
    (by rw [← cfg.hkeys.key]; exact hl)
    JRootT.anchor (by exact (show (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ 256 by decide +kernel).trans (by omega)) rfl
    (by rw [← hAnc]; exact List.mem_cons_of_mem _ (RepJ.repJ_memA _ _ _ _ _ _ _ _ _ hj))
    JRootT.plan (by exact (show (startMsg (ascii "b6b-native-tower-plan")).length ≤ 256 by decide +kernel).trans (by omega)) rfl
    (by rw [← hPln]; exact List.mem_cons_of_mem _ (RepJ.repJ_memP _ _ _ _ _ _ _ _ _ hj))
    (fun hcap => SolPosListS.tailPosT_S_on_path Lq cfg sJ decOut d0 o0 Adv G x hx j hj y.1 rfl
      raw q fr fin hp hcap hL h64 hL20 hL64 [(JRootT.run, runPrefixS Lq cfg sJ d0 Adv G)] hR
      (ancF Lq cfg sJ d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) Adv G)
      (plnF Lq cfg sJ d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) Adv G))
  refine ⟨hb.1, ?_, ?_⟩
  · have hInv := hb.2.1
    rw [← cfg.hkeys.key] at hInv
    exact hInv
  · unfold SWFnA.AqAPg
    rw [hAnc, hPln]
    exact hb.2.2

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWTlS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWTlS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosAtS
