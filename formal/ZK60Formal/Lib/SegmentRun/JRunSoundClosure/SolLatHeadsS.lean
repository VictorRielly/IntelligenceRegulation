/- The block later reader and both tower prefixes in the final listing. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosFirstS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDTw
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHgS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedHk

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolLatHeadsS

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

/-- The later window starts after the first rung and the next rung's three root absorbs. -/
def a2 : ℕ := 1203

def sHd : ℕ := 584

/-- The existing public bound for the full recorded tower. -/
def itemCap : ℕ := RDTw.nTS

def headCap : ℕ := RDTw.nTS

theorem caps : a2 = 1203 ∧ sHd = 584 ∧ itemCap = 2866 ∧ headCap = 2866 := by
  decide

theorem cap_le_NRS : itemCap ≤ NRS := by
  rw [RDLn.NRS_eq]
  decide

/-- The later entry is exactly the first rung's item cap plus the next three absorbs. -/
theorem entry_items (k : Fin blocks) :
    a2 - 1 = BatHgG.nHS (SolPosFirstS.firstP cfg sJ k) + 3 := by
  rw [SolPosFirstS.first_item_cap cfg sJ k]
  decide

/-- The corresponding number of grouped heads. -/
theorem entry_heads (k : Fin blocks) :
    sHd = BatHdS.mHS (SolPosFirstS.firstP cfg sJ k) + 3 := by
  rw [SolPosFirstS.first_head_count cfg sJ k]
  decide

/-- The block later reader uses the full recorded tower, with its own grouped-head entry guard. -/
noncomputable def laterHeads (k : Fin blocks) : OutS →
    List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) :=
  RungGJ.rungHdG (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (stepsS Lq cfg)
    cfg.P₀.blockKey (Or.inr rfl)
    (fun c => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)
      (c + offS cfg.P₀.blockKey (cInS cfg) (gOS cfg) (some cfg.P₀.blockKey)))
    sHd (a2 - 1) itemCap headCap cfg.key (jpS cfg sJ) (nBS cfg sJ)
    (BatHdS.loGS cfg sJ) (BatHdS.hiGS cfg sJ) o0 k.1

/-- The reader enforces its exact entry position on every output, including refused runs. -/
theorem laterHeads_shape (k : Fin blocks) :
    JTowerSound.BindEvJ.HdShape (laterHeads Lq cfg sJ o0 k) (stepsS Lq cfg) sHd (a2 - 1) :=
  HpfxTJ.rungHdG_shape (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (stepsS Lq cfg)
    cfg.P₀.blockKey (Or.inr rfl) _ sHd (a2 - 1) itemCap headCap cfg.key
    (jpS cfg sJ) (nBS cfg sJ) (BatHdS.loGS cfg sJ) (BatHdS.hiGS cfg sJ) o0 k.1

variable (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (Adv : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))

/-- The later reader lies in the final tower listing at every input and oracle. -/
theorem laterHeads_prefix (G : QB Lq → Dig) (k : Fin blocks) :
    laterHeads Lq cfg sJ o0 k
      ((Adv.bind (vOCSE2 cfg Lq sJ decOut d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom)).run G)
      <+: towerHeadsS Lq cfg sJ decOut d0 o0 Adv G k.1 := by
  exact SolPosTowerS.rungS_listed Lq cfg sJ decOut d0 o0 Adv
    (BatHdS.loGS cfg sJ) (BatHdS.hiGS cfg sJ) sHd (a2 - 1) itemCap headCap cap_le_NRS G k.1

section Family

variable (hL20 : 2 ^ 20 ≤ Lq)
  (hdom : cfg.domain = JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (hK : Fintype.card K = gP ^ 2) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (hR : ShieldU1Run R)
  (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)
    (QB Lq) Dig OutS)
  (hhd : ∀ k, (gT k .later).heads () = laterHeads Lq cfg sJ o0 k)

include hhd in
/-- The `.later` part of `hBT`, with only its producer's head-code identity. -/
theorem hBT_later (G : QB Lq → Dig) (k : Fin blocks) :
    (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR
      (RedHk.ZhS cfg) (RedHk.sHS cfg sJ) (RedHk.eIS cfg sJ) gT k .later).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS
          towerDom anchorDom planDom)).run G)
      <+: towerHeadsS Lq cfg sJ (DecOutS.decOutS Lq cfg) d0 o0 (AdaptDeployedJ.aProj s0 A) G k.1 := by
  change (gT k .later).heads () _ <+: _
  rw [hhd]
  exact laterHeads_prefix Lq cfg sJ o0 (DecOutS.decOutS Lq cfg) d0 (AdaptDeployedJ.aProj s0 A) G k

include hhd in
/-- The same field at the exact extended pass used by the current reduction. -/
theorem hBT_later_E (G : QB Lq → Dig) (k : Fin blocks) :
    (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR
      (RedHk.ZhS cfg) (RedHk.sHS cfg sJ) (RedHk.eIS cfg sJ) gT k .later).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (SWPassE.vOCSE cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS)).run G)
      <+: towerHeadsS Lq cfg sJ (DecOutS.decOutS Lq cfg) d0 o0 (AdaptDeployedJ.aProj s0 A) G k.1 := by
  have h := hBT_later Lq cfg sJ o0 d0 hL20 hdom h64 U hbij hK s0 A hR gT hhd G k
  simpa only [OC.run_bind, RDSe2.vOCSE2_run] using h

variable (hfirst : ∀ k, (gT k .first).heads () = SolPosFirstS.firstHeads Lq cfg sJ o0 k)

include hhd hfirst in
/-- Both tower cases of the final listing field, at the actual extended verifier pass. -/
theorem hBT_E (G : QB Lq → Dig) (k : Fin blocks) (j : JBW8) (hj : CBForest.onT j = true) :
    (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR
      (RedHk.ZhS cfg) (RedHk.sHS cfg sJ) (RedHk.eIS cfg sJ) gT k j).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (SWPassE.vOCSE cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS)).run G)
      <+: towerHeadsS Lq cfg sJ (DecOutS.decOutS Lq cfg) d0 o0 (AdaptDeployedJ.aProj s0 A) G k.1 := by
  cases j with
  | first => exact SolPosFirstS.hBT_first_E Lq cfg sJ o0 d0 hL20 hdom h64 U hbij hK s0 A hR gT hfirst G k
  | later => exact hBT_later_E Lq cfg sJ o0 d0 hL20 hdom h64 U hbij hK s0 A hR gT hhd G k
  | bind => cases hj
  | m => cases hj
  | sc => cases hj
  | rel => cases hj
  | lk => cases hj
  | io => cases hj

end Family

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := HpfxTJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := HpfxTJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolLatHeadsS
