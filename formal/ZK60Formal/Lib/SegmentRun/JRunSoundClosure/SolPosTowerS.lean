/- Tower-window prefixes below the final replay cap, and preservation by the installed block family. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosStageS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HpfxTJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosTowerS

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosListS (stepsS towerHeadsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (trI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (rungHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)

/-- A gated rung prefix within its item cap survives the final replay cut. -/
theorem rungG_below_cut {L : ℕ} {SrcC FP Oo : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
    [DecidablePred Ks] (S : Steps (ItF R Ks L)) (kO : Dig) (hk : Ks (some kO)) (W : UInt64 → ℕ)
    (sHd sEnt nH mH ell : ℕ) (hn : nH ≤ ell) (key : Option Dig) (J : ℕ → JParams SrcC FP)
    (nB lo hi : ℕ → ℕ) (o0 : JOut) (k : ℕ)
    (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) :
    rungHdG R Ks S kO hk W sHd sEnt nH mH key J nB lo hi o0 k o <+:
      trI S ell (runHd R Ks L (some kO) hk W (o.2.getD k [])) :=
  ChsJ.pfx_trI S ell (HpfxTJ.rungHdG_pfx R Ks S kO hk W sHd sEnt nH mH key J nB lo hi o0 k o)
    ((HpfxTJ.rungHdG_bnd R Ks S kO hk W sHd sEnt nH mH key J nB lo hi o0 k o).trans hn)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}
  (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
  (Adv : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))

/-- The actual S rung head reader lies below its final hTSE2 listing, for every output and every shape. -/
theorem rungS_listed (lo hi : ℕ → ℕ) (sHd sEnt nH mH : ℕ) (hn : nH ≤ NRS)
    (G : QB Lq → Dig) (j : ℕ) :
    rungHdG (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (stepsS Lq cfg) cfg.P₀.blockKey (Or.inr rfl)
      (fun c => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)
        (c + offS cfg.P₀.blockKey (cInS cfg) (gOS cfg) (some cfg.P₀.blockKey)))
      sHd sEnt nH mH cfg.key (jpS cfg sJ) (nBS cfg sJ) lo hi o0 j
      ((Adv.bind (vOCSE2 cfg Lq sJ decOut d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom)).run G)
      <+: towerHeadsS Lq cfg sJ decOut d0 o0 Adv G j := by
  unfold towerHeadsS RDSe2.hTSE2
  rw [OC.run_bind]
  exact rungG_below_cut (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (stepsS Lq cfg)
    cfg.P₀.blockKey (Or.inr rfl) _ sHd sEnt nH mH NRS hn cfg.key (jpS cfg sJ) (nBS cfg sJ) lo hi o0 j _

section Family

variable (hL20 : 2 ^ 20 ≤ Lq)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (hK : Fintype.card K = gP ^ 2) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (hR : ShieldU1Run R)
  (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
  (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)
    (QB Lq) Dig OutS)

/-- Installing the block family preserves exactly the first/later tower windows. -/
theorem gBF_tower (k : Fin blocks) (j : JBW8) (hj : CBForest.onT j = true) :
    RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR Zh sH eI gT k j = gT k j := by
  cases j <;> first | rfl | contradiction

end Family

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := HpfxTJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := HpfxTJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosTowerS
