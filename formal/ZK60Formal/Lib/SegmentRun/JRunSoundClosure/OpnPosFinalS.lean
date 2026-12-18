/- Final position and guarded query coverage at the deployed salted verifier pass. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnPosAtS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWFnB
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Inst
import ZK60Formal.Lib.SegmentRun.JHonest.AdmTokSJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnPosFinalS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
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
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnPosListS (stepsS towerHeadsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (jcBlkOCT jcTermOCHT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV2StageTranscript)


open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (hRSE2)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
  (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq)
  (sJ : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

set_option linter.defProp false in
/-- The final pass's PosN bound and guarded query coverage, with every block premise discharged.
Its only data-size premise is the code's fixed fallback claim lengths. -/
noncomputable def posFn_closed (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) :=
  SWFnB.posFn_SD2 Lq hL20 R cfg hp hs hL hL64 h64 sJ d0 o0 s0 A hd0
    (fun G => OpnPosAtS.blocksS Lq cfg sJ (decOutS Lq cfg) d0 o0 (aProj s0 A) hL h64 hL20 hL64 hd0 G
      (hRSE2 cfg Lq sJ (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom
        (aProj s0 A) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey)
        (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
        (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
        (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg)) NRS (Or.inl rfl) G))

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS jDeployedConfigS_dom jDeployedConfigS_hdr)
open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ

/-- Every remaining size/header/domain premise at the actual deployed configuration. -/
def PositionPremisesAtS (R : ClassifyRunPublicP shieldS0) : Prop :=
  JHdrPinS (jDeployedConfigS R).hw ∧
    decodeLink (startMsg (jDeployedConfigS R).domain) = none ∧
    (startMsg (jDeployedConfigS R).domain).length ≤ 2 ^ 20 ∧
    (2 ^ 20 : ℕ) < 2 ^ 64 ∧ (64 : ℕ) ≤ 2 ^ 20 ∧
    (SBHs2.d0F (⟨[], [], true⟩ : BlockSrc)).2.1.length = 111 ∧
    (SBHs2.d0F (⟨[], [], true⟩ : BlockSrc)).2.2.length = 45

theorem positionPremises_atS (R : ClassifyRunPublicP shieldS0) : PositionPremisesAtS R := by
  refine ⟨?_, (jDeployedConfigS_dom R).2.1, ?_, by norm_num, by norm_num,
    (SBHs2.d0F_hd0 (⟨[], [], true⟩ : BlockSrc)).1, (SBHs2.d0F_hd0 (⟨[], [], true⟩ : BlockSrc)).2⟩
  · refine FarDepSJ.pinS_of_exported _ fun h => ?_
    have hp := jDeployedConfigS_hdr (R := R) (Lq := 2 ^ 20) (le_refl _) h
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  · rw [(jDeployedConfigS_dom R).2.2]
    norm_num

/-- Concrete public premises and an admitted token; malformed fallback size and out-of-vocabulary token fail. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClassifyRunPublicP shieldS0
  premises R := R = admRunS
  honestAccepts R := PositionPremisesAtS R ∧ classifySpecP R admTokS = some 0 ∧
    classifySpecP R oobTokS = none ∧ ¬ (List.replicate 110 Fp2.zero).length = 111

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨admRunS, rfl, positionPremises_atS admRunS, admTokS_admissible, oobTokS_refused, by simp⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnPosFinalS
