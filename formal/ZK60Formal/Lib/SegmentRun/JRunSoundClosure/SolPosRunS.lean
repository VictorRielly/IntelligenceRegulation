/- Run-root window prefixes and caps at the actual final S pass. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosOpsJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosTowerS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedHk
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HpfxJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosRunS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.Block ZK60.Exec.StageV ZK60.Sound ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT towerDom anchorDom planDom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (offS WfS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry3 (hW_S hW64_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS nBS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ)
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr) (o0 : JOut)

/-- The common bounded head reader of S's five non-bind run windows. -/
noncomputable def blockHeads (k : Fin blocks) (sI : ℕ) (out : OutS) :
    List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) :=
  CBBRB.headsRB (fun _ => false) (KsT cfg.key cfg.P₀.blockKey)
    (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key (Or.inl rfl)
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (RedGs.oS cfg k)
    (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg))
    (RedHk.ZhS cfg k) (RedHk.sHS cfg sJ k) sI (RedHk.eIS cfg sJ k) (fOutT o0 k.1 out)

theorem eIS_le_NRS (k : Fin blocks) : RedHk.eIS cfg sJ k ≤ NRS := by
  unfold RedHk.eIS
  rw [SBHs2.hdrLenS_eq, SBHs2.pDS_len, RDLn.NRS_eq]
  have hk : k.1 < 26 := k.2
  omega

/-- Refused readers are empty; accepted readers enforce the bounded item guard. -/
theorem blockHeads_count (k : Fin blocks) (sI : ℕ) (out : OutS) :
    ((blockHeads Lq cfg sJ o0 k sI out).flatMap (SolPosListS.stepsS Lq cfg).items).length ≤ NRS := by
  classical
  unfold blockHeads CBBRB.headsRB
  split_ifs with h
  · exact h.2.trans (eIS_le_NRS cfg sJ k)
  · exact Nat.zero_le _

/-- Actual recorded S entries satisfy the pre-terminal prefix invariant used by the bounded reader. -/
theorem blockHeads_prefix (d0 : BlockSrc × List Fp2 × List Fp2)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) (k : Fin blocks) (sI : ℕ) :
    blockHeads Lq cfg sJ o0 k sI ((vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 nE kO nT dT dA dP b).run G)
      <+: SolPosWinJ.runHeads Lq cfg
        ((vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 nE kO nT dT dA dP b).run G) := by
  unfold blockHeads SolPosWinJ.runHeads
  exact HpfxJ.headsRB_runG (fun _ => false) (KsT cfg.key cfg.P₀.blockKey)
    (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key (Or.inl rfl)
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (RedGs.oS cfg k)
    (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg))
    (RedHk.ZhS cfg k) (RedHk.sHS cfg sJ k) sI (RedHk.eIS cfg sJ k)
    (jpS cfg sJ) k.1 o0 _ _
    (SolPosOpsJ.final_recOK Lq cfg sJ (DecOutS.decOutS Lq cfg) d0 o0 hd0 nE kO nT dT dA dP b G)
    (by change o0.1.1.length ≠ hdrLenS cfg sJ k.1
        rw [h0, SBHs2.hdrLenS_eq]
        simp)
    rfl rfl rfl rfl (RedGs.hWrS cfg sJ k)

section Family

variable (hL20 : 2 ^ 20 ≤ Lq)
  (hdom : cfg.domain = JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (hK : Fintype.card K = gP ^ 2) (d0 : BlockSrc × List Fp2 × List Fp2)
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (hR : ShieldU1Run R)
  (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)
    (QB Lq) Dig OutS)

/-- Installing the native block family chooses one of these bounded readers at every non-bind run window. -/
theorem gBF_run_heads (out : OutS) (k : Fin blocks) (j : JBW8)
    (hj : CBForest.onT j = false) (hb : j ≠ .bind) :
    ∃ sI, (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR
      (RedHk.ZhS cfg) (RedHk.sHS cfg sJ) (RedHk.eIS cfg sJ) gT k j).heads () out
      = blockHeads Lq cfg sJ o0 k sI out := by
  cases j <;> first | contradiction | exact ⟨_, rfl⟩

/-- `hBi` for all five native run windows, on every output. -/
theorem hBi_nonbind (out : OutS) (k : Fin blocks) (j : JBW8)
    (hj : CBForest.onT j = false) (hb : j ≠ .bind) :
    (((RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR
      (RedHk.ZhS cfg) (RedHk.sHS cfg sJ) (RedHk.eIS cfg sJ) gT k j).heads () out).flatMap
        (SolPosListS.stepsS Lq cfg).items).length ≤ NRS := by
  obtain ⟨sI, he⟩ := gBF_run_heads Lq cfg sJ o0 hL20 hdom h64 U hbij hK d0 s0 A hR gT out k j hj hb
  rw [he]
  exact blockHeads_count Lq cfg sJ o0 k sI out

/-- `hB` for all five native run windows at the final pass, for every adversary and oracle. -/
theorem hB_nonbind_final (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (G : QB Lq → Dig) (k : Fin blocks) (j : JBW8)
    (hj : CBForest.onT j = false) (hb : j ≠ .bind) :
    (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR
      (RedHk.ZhS cfg) (RedHk.sHS cfg sJ) (RedHk.eIS cfg sJ) gT k j).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS
          towerDom anchorDom planDom)).run G)
      <+: SolPosWinJ.runHeads Lq cfg
        ((vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS
          towerDom anchorDom planDom ((AdaptDeployedJ.aProj s0 A).run G)).run G) := by
  rw [OC.run_bind]
  obtain ⟨sI, he⟩ := gBF_run_heads Lq cfg sJ o0 hL20 hdom h64 U hbij hK d0 s0 A hR gT _ k j hj hb
  rw [he]
  exact blockHeads_prefix Lq cfg sJ o0 d0 hd0 h0 NRS cfg.P₀.blockKey NRS
    towerDom anchorDom planDom _ G k sI

end Family

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := CBBRB.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := CBBRB.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosRunS
