/-
D108, the S bundle's window system (the J7 instance lane): **the tower item `gTLG gB`'s `.first` and bind windows are
`WinOK`** at S's forest and steps, for EVERY block family `gB` (the ruling on FINDING red-sH2, option (a); twins of
`BatOkF.hTfOk_L` / `BatOkT.hTbOk_L`, whose proofs never name the window run).

* **`hTfOk_LG`**: block `k`'s `.first` window of `BatHcG.gTLG .. gB` is `WinOK` at `capB .first · uJ`, heads `nHS`
  (`BatOkF.winOK_ctE`: the rung at the block prover, the window state at the window run `BatGTG.runSG gB`);
* **`hTbOk_LG`**: block `k`'s bind window is `WinOK` at `capB .bind · uJ`, heads `BatTk.nBtS k`
  (`BatOkT.winOK_bindE`). The heads bound below the bind cut is `BatOkT.hnb_L` (family-free).

No premise carries a conclusion. No probability bound; the caps are `ConstJ.εJ`'s, the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatSW`'s (S's first-rung A shape meets the code premises).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOkF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHcG
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatOkG

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ εJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS MS NOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (hdrLenS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (hs_of_domS hL_of_domS)
open scoped ENNReal

open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatOkS (fSF stpSF)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)
  (csL : Fin blocks → List (QB Lq × Dig) → List (CSub Dig)) (skL : Fin blocks → List CSk)
  (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    OutS)

include hK in
/-- **`gTLG gB`'s `.first` windows are `WinOK`**, at every block family `gB` (module header). -/
theorem hTfOk_LG (k : Fin blocks) :
    WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg)
      (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB k .first)
      ((capB .first : ℝ≥0∞) * uJ)
      (BatHgG.nHS (BatSI.jSegS cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog (RDRn.cntBS cfg k.1) 69 551))
      () := by
  refine BatOkF.winOK_ctE (U := U) (hbij := hbij) (domT := ForestJT.towerDom)
    (hLT := by rw [ForestJT.towerDom_len]; omega) (R := fun _ => false) (Ks := KsT cfg.key cfg.P₀.blockKey)
    (st := stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
    (hinj := stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
    (hst := stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
    (hK := hK) (k := k) (he := ?_) (hB := ?_) (hc21 := ?_) (ht := ?_) (hfit := ?_) (hrad := ?_) (ha := ?_) (hcT := ?_) (hs1 := ?_)
    (h0 := ?_) (hsh := ?_) (hhb := ?_) ..
  · show 524150 = (2 ^ 21 - (2 ^ 20 + 275)) / 2
    norm_num
  · rfl
  · rfl
  · exact (BatPin.gfS_nums _ _).2.2.1
  · show 2 ^ 20 + 275 ≤ 2 ^ 21
    norm_num
  · show 524150 ≤ (2 ^ 21 - (2 ^ 20 + 275)) / 2
    norm_num
  · beta_reduce
    unfold BatHdS.a₃S
    omega
  · rfl
  · exact le_rfl
  · exact Nat.one_pos
  · exact BatHdS.hshT_F (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (BatSI.jSegS cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog
        (RDRn.cntBS cfg k.1) 69 551).kOpen (Or.inr rfl) cfg.key
      (BatHgG.nHS (BatSI.jSegS cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog (RDRn.cntBS cfg k.1) 69 551))
      (BatHdS.mHS (BatSI.jSegS cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog (RDRn.cntBS cfg k.1) 69 551))
      (jpS cfg sJ0) (SBHBr.nBS cfg sJ0) (BatHdS.loGS cfg sJ0) (BatHdS.hiGS cfg sJ0) o0 k
  · exact fun o => HpfxTJ.rungHdG_bnd ..


include hK in
/-- **`gTLG gB`'s bind windows are `WinOK`**, at every block family `gB` (module header). -/
theorem hTbOk_LG (k : Fin blocks) :
    WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg)
      (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB k .bind)
      ((capB .bind : ℝ≥0∞) * uJ) (BatTk.nBtS cfg sJ0 k.1) () := by
  have hl : hdrLenS cfg sJ0 k.1 + 10 < BatHdS.a₁S cfg sJ0 k.1 - 1 := by
    unfold BatHdS.a₁S BatHdS.aMS
    omega
  refine BatOkT.winOK_bindE (U := U) (hbij := hbij) (domB := cfg.domain) (hLB := hL_of_domS hdom hL20) (R := fun _ => false) (Ks := KsT cfg.key cfg.P₀.blockKey)
    (st := stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
    (hinj := stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
    (hst := stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
    (hK := hK) (k := k) (he := ?_) (hB := ?_) (hw60 := ?_) (hcB := ?_) (hsa := ?_) (labA := labA)
    (labH := labH) (haR := ?_) (hhR := ?_) (h0 := ?_) (hsh := ?_)
    (hhb := ?_) ..
  · show 524150 = (2 ^ 21 - (2 ^ 20 + 275)) / 2
    norm_num
  · rfl
  · show (156 : ℕ) ≤ 2 ^ 60
    norm_num
  · rfl
  · exact Nat.sub_le _ _
  · exact ZK60.Lib.SegmentRun.JTower.haR_xOfJP _ _ _ _ _ _ _ (by show hdrLenS cfg sJ0 k.1 < BatHdS.a₁S cfg sJ0 k.1 - 1; omega)
  · exact ZK60.Lib.SegmentRun.JTower.hhR_xOfJP _ _ _ _ _ _ _ (by show hdrLenS cfg sJ0 k.1 + 10 < BatHdS.a₁S cfg sJ0 k.1 - 1; omega)
  · show 0 < BatHdS.sHdBS cfg sJ0 k.1
    unfold BatHdS.sHdBS BatHdS.aMS
    rw [SBHs2.hdrLenS_eq]
    omega
  · exact BatTk.hshB_St _ _ _ _ _ _ _ _ cfg sJ0 k
  · exact fun o => BatSZ.hdBS_hhb ..

end AtS

/-! ## Non-vacuity -/

/-- `BatSW`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatSW.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatSW.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatOkG
