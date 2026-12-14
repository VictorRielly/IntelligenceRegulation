/- Stage-window prefix and item-cap obligations at the final deployed family. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosWinJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Inst
import ZK60Formal.Lib.SegmentRun.JHonest.AdmTokSJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosStageS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (liftF stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS tlWS twS offS_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS MS NOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry3 (hW_S hW64_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd (gOps hdCnt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsI (opsIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ropsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWFitO (opsGS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOut (headsOut OKOut)


open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (pOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosWinJ (inHeads outHeads runHeads)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- All five stage windows' actual head readers. -/
noncomputable def stageHeads (sJ : ClsStmt Hdr) (out : OutS) : JStW4 →
    List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)
  | .census => []
  | .inLk | .inSd => inHeads Lq cfg out
  | .outLk => outHeads Lq cfg (hlS cfg sJ + 3 - 6890) (hlS cfg sJ + 3) (NOS cfg sJ) out
  | .outSd => outHeads Lq cfg (hlS cfg sJ + 10 - 6890) (hlS cfg sJ + 10) (NOS cfg sJ) out

theorem MS_le_NRS : MS cfg ≤ NRS := by
  change 10 + (jIncPart (pDS cfg)).len ≤ NRS
  rw [SBHs2.pDS_len, RDLn.NRS_eq]
  decide

theorem NOS_le_NRS (sJ : ClsStmt Hdr) : NOS cfg sJ ≤ NRS := by
  change hlS cfg sJ + (jIncPart (pOS cfg)).len ≤ NRS
  rw [PfVS.hlS_eq, PfVS.pOS_len, RDLn.NRS_eq]
  decide

theorem stageHeads_prefix (sJ : ClsStmt Hdr) (out : OutS) (s : JStW4) :
    stageHeads Lq cfg sJ out s <+: runHeads Lq cfg out := by
  cases s with
  | census => exact List.nil_prefix
  | inLk => exact SolPosWinJ.inHeads_prefix Lq cfg out
  | inSd => exact SolPosWinJ.inHeads_prefix Lq cfg out
  | outLk => exact SolPosWinJ.outHeads_prefix Lq cfg _ _ _ out
  | outSd => exact SolPosWinJ.outHeads_prefix Lq cfg _ _ _ out

theorem stageHeads_count (sJ : ClsStmt Hdr) (out : OutS) (s : JStW4) :
    ((stageHeads Lq cfg sJ out s).flatMap (SolPosListS.stepsS Lq cfg).items).length ≤ NRS := by
  cases s with
  | census => exact Nat.zero_le _
  | inLk => exact (SolPosWinJ.inHeads_count Lq cfg out).trans (MS_le_NRS cfg)
  | inSd => exact (SolPosWinJ.inHeads_count Lq cfg out).trans (MS_le_NRS cfg)
  | outLk => exact (SolPosWinJ.outHeads_count Lq cfg _ _ _ out).trans (NOS_le_NRS cfg sJ)
  | outSd => exact (SolPosWinJ.outHeads_count Lq cfg _ _ _ out).trans (NOS_le_NRS cfg sJ)

section Final

variable (hL20 : 2 ^ 20 ≤ Lq)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (sJ : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr)
  (A : AdvS Hdr Lq) (nI : ℕ)

/-- Only the heads field is normalized, keeping the native stage computations opaque. -/
theorem gSF_heads (out : OutS) (s : JStW4) :
    (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ d0 o0 s0 A nI s).heads () out =
      stageHeads Lq cfg sJ out s := by
  cases s <;> rfl

/-- The stage-window head-prefix field, stronger than the final pass's required specialization. -/
theorem hS (out : OutS) (s : JStW4) :
    (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ d0 o0 s0 A nI s).heads () out <+: runHeads Lq cfg out := by
  rw [gSF_heads Lq cfg hL20 hdom U hbij sJ d0 o0 s0 A nI out s]
  exact stageHeads_prefix Lq cfg sJ out s

/-- The stage-window item-cap field, at the actual final family and for every output. -/
theorem hSi (out : OutS) (s : JStW4) :
    (((RedGs.gSF Lq hL20 R cfg hdom U hbij sJ d0 o0 s0 A nI s).heads () out).flatMap
      (SolPosListS.stepsS Lq cfg).items).length ≤ NRS := by
  rw [gSF_heads Lq cfg hL20 hdom U hbij sJ d0 o0 s0 A nI out s]
  exact stageHeads_count Lq cfg sJ out s

/-- The exact final-pass specialization of the stage head-prefix field. -/
theorem hS_final (G : QB Lq → Dig) (s : JStW4) :
    (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ d0 o0 s0 A nI s).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (RDSe2.vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS
          ForestJT.towerDom ForestJT.anchorDom ForestJT.planDom)).run G)
      <+: runHeads Lq cfg
        ((RDSe2.vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS
          ForestJT.towerDom ForestJT.anchorDom ForestJT.planDom ((AdaptDeployedJ.aProj s0 A).run G)).run G) := by
  rw [OC.run_bind]
  exact hS Lq cfg hL20 hdom U hbij sJ d0 o0 s0 A nI _ s

/-- The exact final-pass specialization of the stage head item cap. -/
theorem hSi_final (G : QB Lq → Dig) (s : JStW4) :
    (((RedGs.gSF Lq hL20 R cfg hdom U hbij sJ d0 o0 s0 A nI s).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (RDSe2.vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS
          ForestJT.towerDom ForestJT.anchorDom ForestJT.planDom)).run G)).flatMap
        (SolPosListS.stepsS Lq cfg).items).length ≤ NRS :=
  hSi Lq cfg hL20 hdom U hbij sJ d0 o0 s0 A nI _ s

end Final

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS jDeployedConfigS_dom)
open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.RunShape (classifySpecP)

/-- At the concrete deployed configuration both guards fit; nonempty heads fail the empty-prefix control. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClassifyRunPublicP shieldS0
  premises R := R = admRunS
  honestAccepts R := MS (jDeployedConfigS R) ≤ NRS ∧
    NOS (jDeployedConfigS R) (jDeployedConfigS R).refusedStmt ≤ NRS ∧
    (jDeployedConfigS R).domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes ∧
    classifySpecP R admTokS = some 0 ∧ classifySpecP R oobTokS = none ∧ ¬ ([0] <+: ([] : List ℕ))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨admRunS, rfl, MS_le_NRS (jDeployedConfigS admRunS), NOS_le_NRS (jDeployedConfigS admRunS) _,
    (jDeployedConfigS_dom admRunS).1, admTokS_admissible, oobTokS_refused, by simp⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosStageS
