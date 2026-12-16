/- The posted first-rung reader lies in the final tower listing. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosTowerS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHgS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedHk

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosFirstS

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (offS WfS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry3 (hW_S hW64_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosListS (stepsS towerHeadsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}
  (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr) (o0 : JOut)

/-- The actual first-rung parameters at the public count for block `k`. -/
noncomputable def firstP (k : Fin blocks) :=
  BatSI.jSegS cfg.key cfg.P₀.blockKey (cfg.pubAt sJ).nttLog (RDRn.cntBS cfg k.1) 69 551

theorem first_item_cap (k : Fin blocks) : BatHgG.nHS (firstP cfg sJ k) = 1199 := by
  unfold BatHgG.nHS firstP
  rw [BatHgS.gk7]
  rfl

theorem first_head_count (k : Fin blocks) : BatHdS.mHS (firstP cfg sJ k) = 581 := by
  unfold BatHdS.mHS firstP
  rw [BatHgS.gk7]
  rfl

theorem first_cap_le_NRS (k : Fin blocks) : BatHgG.nHS (firstP cfg sJ k) ≤ NRS := by
  rw [first_item_cap cfg sJ k, RDLn.NRS_eq]
  decide

/-- The concrete first reader, with its own public item and head caps. -/
noncomputable def firstHeads (k : Fin blocks) : OutS →
    List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) :=
  BatHdS.hdwF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey)
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
    (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg)) cfg.P₀.blockKey (Or.inr rfl)
    cfg.key (BatHgG.nHS (firstP cfg sJ k)) (BatHdS.mHS (firstP cfg sJ k))
    (jpS cfg sJ) (nBS cfg sJ) (BatHdS.loGS cfg sJ) (BatHdS.hiGS cfg sJ) o0 k

variable (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (Adv : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))

/-- The posted first reader lies in the actual final tower listing for every input and oracle. -/
theorem firstHeads_prefix (G : QB Lq → Dig) (k : Fin blocks) :
    firstHeads Lq cfg sJ o0 k
      ((Adv.bind (vOCSE2 cfg Lq sJ decOut d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom)).run G)
      <+: towerHeadsS Lq cfg sJ decOut d0 o0 Adv G k.1 := by
  exact SolPosTowerS.rungS_listed Lq cfg sJ decOut d0 o0 Adv
    (BatHdS.loGS cfg sJ) (BatHdS.hiGS cfg sJ) 1 1
    (BatHgG.nHS (firstP cfg sJ k)) (BatHdS.mHS (firstP cfg sJ k)) (first_cap_le_NRS cfg sJ k) G k.1

section Family

variable (hL20 : 2 ^ 20 ≤ Lq)
  (hdom : cfg.domain = JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (hK : Fintype.card K = gP ^ 2) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (hR : ShieldU1Run R)
  (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)
    (QB Lq) Dig OutS)
  (hhd : ∀ k, (gT k .first).heads () = firstHeads Lq cfg sJ o0 k)

include hhd in
/-- The `.first` part of `hBT`, with only its producer's head-code identity. -/
theorem hBT_first (G : QB Lq → Dig) (k : Fin blocks) :
    (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR
      (RedHk.ZhS cfg) (RedHk.sHS cfg sJ) (RedHk.eIS cfg sJ) gT k .first).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS
          towerDom anchorDom planDom)).run G)
      <+: towerHeadsS Lq cfg sJ (DecOutS.decOutS Lq cfg) d0 o0 (AdaptDeployedJ.aProj s0 A) G k.1 := by
  change (gT k .first).heads () _ <+: _
  rw [hhd]
  exact firstHeads_prefix Lq cfg sJ o0 (DecOutS.decOutS Lq cfg) d0 (AdaptDeployedJ.aProj s0 A) G k

include hhd in
/-- The same field at the exact extended pass used by the current reduction. -/
theorem hBT_first_E (G : QB Lq → Dig) (k : Fin blocks) :
    (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR
      (RedHk.ZhS cfg) (RedHk.sHS cfg sJ) (RedHk.eIS cfg sJ) gT k .first).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (SWPassE.vOCSE cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS)).run G)
      <+: towerHeadsS Lq cfg sJ (DecOutS.decOutS Lq cfg) d0 o0 (AdaptDeployedJ.aProj s0 A) G k.1 := by
  have h := hBT_first Lq cfg sJ o0 d0 hL20 hdom h64 U hbij hK s0 A hR gT hhd G k
  simpa only [OC.run_bind, RDSe2.vOCSE2_run] using h

end Family

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := HpfxTJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := HpfxTJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosFirstS
