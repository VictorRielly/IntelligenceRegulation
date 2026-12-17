/- Item caps for the deployed bind reader cut at the draws. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTk
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosStageS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosOpsJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosBindS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.ProtocolClassify
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry3 (hW_S hW64_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ)
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)

/-- J7's posted bind reader at the deployed keys, rule and cut. -/
noncomputable def bindHeads (k : Fin blocks) : OutS →
    List (ForestJ.ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) :=
  BatTk.hdBFt (fun _ => false) (KsT cfg.key cfg.P₀.blockKey)
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
    (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
    (fun j => BatHdS.sHdBS cfg sJ j.1) (fun j => BatHdS.eBS cfg sJ j.1)
    (fun j => BatTk.nBtS cfg sJ j.1) k

/-- The posted cut is an affine public constant. -/
theorem bind_cut_eq (k : ℕ) : BatTk.nBtS cfg sJ k = 2163 + 1553 * k := by
  unfold BatTk.nBtS BatHdS.aMS
  rw [SBHs2.hdrLenS_eq, (SBHs2.jpS_shape cfg sJ k).1, SBHs2.pDS_len]
  omega

/-- The last block has the largest cut, 40,988 operations. -/
theorem bind_cut_le (k : Fin blocks) : BatTk.nBtS cfg sJ k.1 ≤ 40988 := by
  rw [bind_cut_eq cfg sJ k.1]
  have hk : k.1 < 26 := k.2
  omega

/-- Every one of the 26 public bind cuts fits below the run replay cap. -/
theorem bind_cut_le_NRS (k : Fin blocks) : BatTk.nBtS cfg sJ k.1 ≤ NRS := by
  have h := bind_cut_le cfg sJ k
  rw [RDLn.NRS_eq]
  omega

/-- The `.bind` item-cap obligation holds for every output, including refused guards. -/
theorem bindHeads_count (k : Fin blocks) (out : OutS) :
    ((bindHeads Lq cfg sJ k out).flatMap (SolPosListS.stepsS Lq cfg).items).length ≤ NRS := by
  exact (BatSZ.hdBS_hhb (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
    (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg))
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
    (BatTk.opBt (BatTk.nBtS cfg sJ k.1) (BatHdS.opBk k))
    (BatHdS.sHdBS cfg sJ k.1) (BatHdS.eBS cfg sJ k.1) (BatTk.nBtS cfg sJ k.1) out).trans
      (bind_cut_le_NRS cfg sJ k)

/-- The actual final bind cut has custody in the actual final run operations, for all inputs and oracles. -/
theorem bind_ops_prefix (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig
    (Option (StageSeg × JHonest.OutWire.DecodedOutAttachment × Dig)))
    (d0 : ZK60.B6b.TowerExec.BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (b : ClsStmt Hdr × JPrivacy.InstalledReceiptLaw.JFrames) (G : QB Lq → Dig) (k : Fin blocks) :
    BatTk.opBt (BatTk.nBtS cfg sJ k.1) (BatHdS.opBk k)
      ((RDSe2.vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G)
      <+: SWPassE.ropsS ((RDSe2.vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G) :=
  SolPosOpsJ.final_block_cut_prefix Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP b G k.1 (BatTk.nBtS cfg sJ k.1)

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatTk.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatTk.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosBindS
