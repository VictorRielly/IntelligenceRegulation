/-
D108, the S bundle's window system (the J7 instance lane): **`BatTwF` and `BatRtS` generic in the block family** (the
ruling on FINDING red-sH2, option (a)): O's tower charges and `hroot` at the final family
`HdisJ.wdB gSF (gB (BatHcG.gTLG .. gB)) hi`, for every block family `gB` kind-wise equal to `gBF .. ZhS (sHK j) eIS`
(`hkw`; `rfl` at `BatGTG.gBK sHK`).

* **`eF_SG`**: block `k`'s `.first` window error is `csE` at `BatTwF.skS` (`BatHdS.hwT_F` at the pass-through
  `BatGTG.kw_first`, the run `BatGTG.runSG gB`);
* **`hTwF_SG`**: O's `hTwF` at `eFst := eFstS`, `≤ 10·(capB .first)·uJ`, every oracle and listing;
* **`hTwL_SG`**: O's `hTwL` at `eLat := eLatS` from the census lane's `hskL`, `hpotL` (`BatHcG.hwL_FG`);
* **`hroot_SG`**: every window sits on `rtJ .run .tower` (`hkw`, then component by component).

Named premises: those of `BatTwF` / `BatRtS` and `hkw` (satisfiable: `rfl` at `BatGTG.gBK`). None carries a
conclusion. No new probability bound; the constant does not move (`budB .first = 10·capB .first`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatTwF`'s (a two-round skeleton of error `1/2` has potential `1`;
failure control: it is not at most `1/2`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHcG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTwF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRtS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatTfG

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc ptsK keyBytes)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (a₁S a₂S a₃S jIk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHcF (hnS hnQS hleS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB budB uJ εJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (hs_of_domS hL_of_domS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (XE4Sk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs (csE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (eTBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSEf (eFstS eLatS)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (skT)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTower (JFirst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open scoped ENNReal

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
    OutS) (sHK : JBW8 → Fin blocks → ℕ)
  (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
    (sHK j) (RedHk.eIS cfg sJ0) gT k j)

/-- S's block instances at the final instance's objects (`O`'s `b4`). -/
local notation "BWS" => b4SSw Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U jcsEv
  (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
  (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
  (XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
  (SBPo3.RmS U cfg.P₀.stageTag Lq h64) cfg.P₀.ioIn cfg.P₀.ioOut (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64
  (RedPn.hL2S hL20) RedPn.e2S

/-- S's first-rung segment parameters at block `k` at the PIN (`m2 = 69`, `wB = 551`). -/
local notation "PSk" k:max => jSegS cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog (cntBS cfg k) 69 551

/-- S's step rule at the PIN. -/
local notation "WS" => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)

/-- S's forest key set (`O`'s). -/
local notation "KS" => KsT cfg.key cfg.P₀.blockKey

/-- S's final family at the `.later` windows `wLS csL skL` and the bind cut `hi`. -/
local notation "WdFG" hi:max => wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
  (gB (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB)) hi

include hkw in
/-- **Every block's `.first` window error at the final family is `csE` at `skS`** (module header). -/
theorem eF_SG (hi : ℕ → ℕ) (k : Fin blocks) :
    (WdFG hi).e (.inr (k, .first))
      = csE (WS) (BatTwF.skS (K := K) R cfg sJ0) ((capB .first : ℝ≥0∞) * uJ)
          (toTFK (fun _ => false) (KS) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))) := by
  have hLT : (startMsg ForestJT.towerDom).length ≤ Lq := by rw [ForestJT.towerDom_len]; omega
  rw [HdisJ.wdB_e]
  refine ((BatHdS.hwT_F U hbij (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
      (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
      (WS) cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) (BWS)
      (fun k => SBHs2.prMS cfg sJ0 k.1 k.2 ((BWS) k.1).jp rfl) (fun k => PSk k.1)
      (fun k => hnS cfg sJ0 k.1) (fun k => hnQS cfg sJ0 k.1) 524150 (2 ^ 21) (cfg.pubAt sJ0).tags h64
      laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows laterV2.w2.lanes (RedPn.hL2S hL20)
      (encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) RedPn.e2S (rowBits laterV2.w2.rowVars)
      (ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) 2502 2604 256 (fun k => hleS cfg sJ0 k.1)
      (fun k => a₁S cfg sJ0 k.1) (fun k => a₂S cfg sJ0 k.1)
      (BatGTG.runSG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI gB
        (BatGTL.wLS Lq R cfg sJ0 o0 csL skL)) 0 1 40989
      (keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-native-rung-parent") 10 (fun k => a₃S (PSk k.1))
      JRootT.tower JRootT.run (some cfg.P₀.blockKey) cfg.key ((capB .first : ℝ≥0∞) * uJ)
      ((capB .bind : ℝ≥0∞) * uJ) 1 1 (fun k => BatHdS.sHdBS cfg sJ0 k.1)
      (fun k => BatHdS.hdwF (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WS)
        (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (PSk k.1).kOpen (Or.inr rfl) cfg.key
        (BatHgG.nHS (PSk k.1)) (BatHdS.mHS (PSk k.1)) (SBInst.jpS cfg sJ0) (SBHBr.nBS cfg sJ0) (BatHdS.loGS cfg sJ0)
        (BatHdS.hiGS cfg sJ0) o0 k)
      (fun k => BatTk.hdBFt (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WS)
        (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
        (fun j => BatHdS.sHdBS cfg sJ0 j.1) (fun j => BatHdS.eBS cfg sJ0 j.1) (fun j => BatTk.nBtS cfg sJ0 j.1) k)
      (BatGTL.wLS Lq R cfg sJ0 o0 csL skL) (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      ForestJT.towerDom hLT rfl _ k
      ((BatGTG.kw_first gB sHK hkw _ k).trans rfl)).e_eq).trans ?_
  rw [BatTwF.skT_S Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR k]

include hkw in
/-- **O's `hTwF` at `eFst := eFstS`** for every oracle and every listing (module header). -/
theorem hTwF_SG (hi : ℕ → ℕ) (H : QB Lq → Dig) (its : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)) :
    ((forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
        (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
        (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
        (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))).toEnc
        JRootT.tower).vSumFrom (eFstS (WdFG hi)) H [] its ≤ (capB .first : ℝ≥0∞) * 10 * uJ := by
  exact (BatTwF.vSum_eTBlock_le (WdFG hi) .first _ _ _ _ _
    (fun k => eF_SG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL gB sHK hkw hi k) H its).trans
    (BatTwF.potS_le R cfg sJ0 (by
      rw [← BatTwF.eR_S Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR ⟨0, by decide⟩]
      exact CapFbJ.errR_le_first _ rfl hK rfl rfl le_rfl le_rfl ⟨0, by decide⟩))

include hkw in
/-- **O's `hTwL` at `eLat := eLatS`** for every oracle and every listing, from two facts of the `.later` windows'
skeletons `skL` (the census lane's later cover): the blocks share one skeleton, and its potential is within
`budB .later` (module header). -/
theorem hTwL_SG (hskL : ∀ k : Fin blocks, skL k = skL ⟨0, by decide⟩)
    (hpotL : ((skL ⟨0, by decide⟩).map (fun c => (c.R.n : ℝ≥0∞) * c.ε)).sum ≤ (budB .later : ℝ≥0∞) * uJ)
    (hi : ℕ → ℕ) (H : QB Lq → Dig) (its : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)) :
    ((forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
        (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
        (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
        (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))).toEnc
        JRootT.tower).vSumFrom (eLatS (WdFG hi)) H [] its ≤ (budB .later : ℝ≥0∞) * uJ := by
  have hLT : (startMsg ForestJT.towerDom).length ≤ Lq := by rw [ForestJT.towerDom_len]; omega
  refine (BatTwF.vSum_eTBlock_le (WdFG hi) .later _
    (toTFK (fun _ => false) (KS) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))) (WS) (skL ⟨0, by decide⟩)
    ((capB .later : ℝ≥0∞) * uJ) (fun k => ?_) H its).trans hpotL
  rw [HdisJ.wdB_e, (BatHcG.hwL_FG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL gB sHK hkw hLT k).e_eq, hskL k]


include hkw in
/-- **`hroot` at the final family with block family `gB`** (`BatRtS.hroot_S`'s twin). -/
theorem hroot_SG (hi : ℕ → ℕ) :
    ∀ w, (wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (gB (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB)) hi).root w
      = CBForest.rtJ JRootT.run JRootT.tower w := by
  intro w
  rcases w with s | ⟨k, j⟩
  · cases s <;> rfl
  · change (gB (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB) k j).root () = _
    rw [hkw]
    cases j <;> rfl

end AtS

/-! ## Non-vacuity -/

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatTwF.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatTwF.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatTfG
