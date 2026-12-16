/-
D108, the S bundle's window system (the J7 instance lane): **`BatGTL` and `BatHcO` generic in the block family** (the
ruling on FINDING red-sH2, option (a)): the tower item, its producer identities, the `.later` window, the position
lane's `hBT` and `O.hcFirst` at the final theorem's objects, for every block family `gB` kind-wise equal to the
single-start family `gBF .. ZhS (sHK j) eIS` at some per-kind starts `sHK` (`hkw`; `rfl` at `BatGTG.gBK sHK`, so at
the ruling's per-kind family).

* **`gTLG gB csL skL`** (the item `gT`): `BatGTG.gTFinG gB (BatGTL.wLS csL skL)`; **`gTLG_F`**: at `gBF .. sHS ..` it
  is `BatGTL.gTL`;
* **`hhd_LG`**, **`hfirst_LG`**: the producer identities (`rfl`, any `gB`);
* **`hwL_FG`**: block `k`'s `.later` window of `wdJT gSF (gB gTLG)` is `IsLWinK2` at the tower root (`hkw`: the
  `.later` kind passes the tower window through);
* **`hBT_LG`**: the position lane's `hBT` on the tower kinds of `gB gTLG` (`SolLatHeadsS.hBT_E`);
* **`hcFirst_OG`**: `BatHcO.hcFirst_O` with the final family `HdisJ.wdB gSF (gB (gTFinG gB wL)) hiSJ`: the listing
  rewritten by `BatGTG.chsW_gTFinG` (`hgB` from `hkw`), the pins `hwT` / `hwB` by `BatHdS.hwT_F` / `hwB_F` at the
  pass-throughs `BatGTG.kw_first` / `kw_bind`, the run `BatGTG.runSG gB wL`.

Named premises: those of `BatGTL` / `BatHcO` (public pins, `wL`, `csL`, `skL`) and `hkw` (satisfiable: `rfl` at
`BatGTG.gBK`, which is `gBF .. sHS ..` at constant starts). None carries a conclusion. No probability bound; the
constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatGT`'s (the fuel covers the last block; one lower fails).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGTG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGTL
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatHcG

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc ptsK firstOpeningProfile keyBytes)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (evFirstG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS JHdrPinS hs_of_domS hL_of_domS hhf_of_pinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS nBS fHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst towerDom anchorDom planDom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHgG (nHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (mHS loGS hiGS hdwF a₁S a₂S a₃S eBS sHdBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHcF (hnS hnQS hleS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (bndW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (chsW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB ubJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (XE4Sk)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open scoped ENNReal

section Lat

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

/-- **THE ITEM `gT` for the block family `gB`** with the block `.later` windows `BatGTL.wLS csL skL`. -/
noncomputable def gTLG : Fin blocks → JBW8 →
    Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS :=
  BatGTG.gTFinG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI gB (BatGTL.wLS Lq R cfg sJ0 o0 csL skL)

/-- **At `gBF .. sHS ..` it is `BatGTL.gTL`.** -/
theorem gTLG_F :
    gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL
        (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
          (RedHk.eIS cfg sJ0))
      = BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL := by
  unfold gTLG BatGTL.gTL
  rw [BatGTG.gTFinG_F]

/-- **The `.later` producer identity** at every block family. -/
theorem hhd_LG (k : Fin blocks) :
    (gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB k .later).heads ()
      = SolLatHeadsS.laterHeads Lq cfg sJ0 o0 k := rfl

/-- **The `.first` producer identity** at every block family. -/
theorem hfirst_LG (k : Fin blocks) :
    (gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB k .first).heads ()
      = SolPosFirstS.firstHeads Lq cfg sJ0 o0 k := rfl

variable (sHK : JBW8 → Fin blocks → ℕ)
  (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
    (sHK j) (RedHk.eIS cfg sJ0) gT k j)

include hkw in
/-- **Block `k`'s `.later` window of the final family** (block family `gB`) is the two-start keyed window at the
tower root. -/
theorem hwL_FG (hLT : (startMsg towerDom).length ≤ Lq) (k : Fin blocks) :
    IsLWinK2 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey)
      (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64) (some cfg.P₀.blockKey) towerDom hLT
      (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (csL k)
      (skL k) ((capB .later : ℝ≥0∞) * uJ) SolLatHeadsS.sHd (SolLatHeadsS.a2 - 1)
      (wdJT (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
        (gB (gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB)))
      (SolLatHeadsS.laterHeads Lq cfg sJ0 o0 k) (.inr (k, .later)) :=
  BatSZ.hwK2_wdJT _ _ towerDom hLT _ _ _ _ _ _ _ _ _ _ k .later JRootT.tower
    ((BatGTG.kw_later gB sHK hkw _ k).trans rfl) rfl

include hkw in
/-- **The position lane's `hBT` (tower kinds) at `gB` and `gTLG`** (`SolLatHeadsS.hBT_E`; the tower kinds of `gB`
are those of `gTLG`). -/
theorem hBT_LG (G : QB Lq → Dig) (k : Fin blocks) (j : JBW8) (hj : CBForest.onT j = true) :
    (gB (gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB) k j).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (SWPassE.vOCSE cfg Lq sJ0 (DecOutS.decOutS Lq cfg) d0 o0 NRS)).run G)
      <+: SolPosListS.towerHeadsS Lq cfg sJ0 (DecOutS.decOutS Lq cfg) d0 o0 (AdaptDeployedJ.aProj s0 A) G k.1 := by
  have h := SolLatHeadsS.hBT_E Lq cfg sJ0 o0 d0 hL20 hdom h64 U hbij hK s0 A hR
    (gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB)
    (hhd_LG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB)
    (hfirst_LG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB) G k j hj
  cases j with
  | first => rw [BatGTG.kw_first gB sHK hkw]; exact h
  | later => rw [BatGTG.kw_later gB sHK hkw]; exact h
  | bind => cases hj
  | m => cases hj
  | sc => cases hj
  | rel => cases hj
  | lk => cases hj
  | io => cases hj

end Lat

section Hc

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)
  (wL : Fin blocks → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS)
  (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    OutS) (sHK : JBW8 → Fin blocks → ℕ)
  (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR
    (RedHk.ZhS cfg) (sHK j) (RedHk.eIS cfg sJ0) gT k j)

/-- S's block instances at the final instance's objects at `d0 := d0F b0` (`O`'s `b4`). -/
local notation "BWS" => b4SSw Lq cfg sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 (aProj s0 A) U jcsEv
  (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
  (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
  (XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
  (SBPo3.RmS U cfg.P₀.stageTag Lq h64) cfg.P₀.ioIn cfg.P₀.ioOut (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64
  (RedPn.hL2S hL20) RedPn.e2S

/-- S's first-rung segment parameters at block `k` at the PIN. -/
local notation "PSk" k:max => jSegS cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog (cntBS cfg k) 69 551

/-- S's step rule at the PIN. -/
local notation "WS" => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)

/-- S's forest key set (`O`'s). -/
local notation "KS" => KsT cfg.key cfg.P₀.blockKey

/-- S's window type. -/
local notation "WinS" => Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS

/-- S's forest at the final instance (`O`'s `forestJ Rm Ks L st hinj hst`). -/
local notation "FS" => forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
  (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
  (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
  (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))

/-- S's steps (`O`'s). -/
local notation "SS" => stepsF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
  (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
  (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg))

/-- The final pass (`O`'s `vOC`). -/
local notation "VF" => vOCSE2 cfg Lq sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 NRS cfg.P₀.blockKey NRS towerDom
  anchorDom planDom

/-- The final window family (`O`'s `Wd`). -/
local notation "WdFG" => wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 (SBHs2.d0F b0) o0 s0 A nI)
  (gB (BatGTG.gTFinG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI gB wL))
  (SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0)

include hp hU hL64 hkw in
/-- **`O.hcFirst` AT THE FINAL THEOREM'S OBJECTS** (module header), every pin discharged at the final family. -/
theorem hcFirst_OG (h0 : o0.1.1 = []) :
    ∀ (k : Fin blocks) (G : QB Lq → Dig),
      RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G →
      ¬ FreshHitQ (guessTgtJ (fun _ => false) (KS) (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
          (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
          (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom)))
        (OC.runLog G (runF (FS) (SS) ((aProj s0 A).bind (VF)) (chsW (WdFG)))).2 →
      NoCollL (OC.runLog G (runF (FS) (SS) ((aProj s0 A).bind (VF)) (chsW (WdFG)))).2 →
      evFirstG (laterChainR lrV2) U cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) k.1
        (jcAtH (jb4At cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) (BWS) G k.1) (fHS cfg sJ0) G) G →
      ¬ bndOf (evWin (FS) (SS) (WdFG) (runP (aProj s0 A) (VF)) (chsW (WdFG))) k.1 G →
      evWin (FS) (SS) (WdFG) (runP (aProj s0 A) (VF)) (chsW (WdFG)) (.inr (k, .first)) G
        ∨ SWDry.XwFin Lq hL20 R cfg hp (hs_of_domS hdom) (hL_of_domS hdom hL20) h64 U sJ0 (SBHs2.d0F b0) o0 NRS NRS
          towerDom anchorDom planDom s0 A 7 69 551 (rsLat laterV2) (SWDry3.hW_S (cInS cfg) (gOS cfg))
          (SWDry3.hW64_S (cInS cfg) (gOS cfg)) nI (.inr (k, .first)) G := by
  intro k
  have hLT : (startMsg towerDom).length ≤ Lq := by rw [ForestJT.towerDom_len]; omega
  have hLP : (startMsg planDom).length ≤ Lq := by rw [ForestJT.planDom_len]; omega
  have hLA : (startMsg anchorDom).length ≤ Lq := by rw [ForestJT.anchorDom_len]; omega
  refine BatHcF.hcFirst_St Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0 b0 o0 s0 A U hU hbij jcsEv
    (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
    (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
    (XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
    (SBPo3.RmS U cfg.P₀.stageTag Lq h64) cfg.P₀.ioIn cfg.P₀.ioOut (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64
    (RedPn.hL2S hL20) RedPn.e2S hL64 h0 (hs_of_domS hdom) (hL_of_domS hdom hL20) k NRS cfg.P₀.blockKey NRS
    towerDom anchorDom planDom (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
    (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
    (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
    (wdJT (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 (SBHs2.d0F b0) o0 s0 A nI)
      (gB (BatGTG.gTFinG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI gB wL)))
    (ubJ (SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0))
    (εmax := (capB .first : ℝ≥0∞) * uJ) (εB := (capB .bind : ℝ≥0∞) * uJ) (2 ^ 21) 40989
    (BatGT.hfB_S R cfg sJ0 k) hLT ?_ ?_ JRootT.anchor JRootT.plan hLP rfl hLA rfl
  · refine BatGT.isLWin_chs (BatGTG.chsW_gTFinG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI gB
      (BatGTG.hgB_kw gB sHK hkw) wL
      (ubJ (SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0))) ?_
    exact BatHdS.hwT_F U hbij (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
      (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
      WS cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) (BWS)
      (fun k => SBHs2.prMS cfg sJ0 k.1 k.2 ((BWS) k.1).jp rfl) (fun k => PSk k.1)
      (fun k => hnS cfg sJ0 k.1) (fun k => hnQS cfg sJ0 k.1) 524150 (2 ^ 21) (cfg.pubAt sJ0).tags h64
      laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows laterV2.w2.lanes (RedPn.hL2S hL20)
      (encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) RedPn.e2S (rowBits laterV2.w2.rowVars)
      (ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) 2502 2604 256 (fun k => hleS cfg sJ0 k.1)
      (fun k => a₁S cfg sJ0 k.1) (fun k => a₂S cfg sJ0 k.1)
      (BatGTG.runSG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI gB wL) 0 1 40989
      (keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-native-rung-parent") 10 (fun k => a₃S (PSk k.1))
      JRootT.tower JRootT.run (some cfg.P₀.blockKey) cfg.key ((capB .first : ℝ≥0∞) * uJ)
      ((capB .bind : ℝ≥0∞) * uJ) 1 1 (fun k => sHdBS cfg sJ0 k.1)
      (fun k => hdwF (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) WS
        (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (PSk k.1).kOpen (Or.inr rfl) cfg.key
        (nHS (PSk k.1)) (mHS (PSk k.1)) (jpS cfg sJ0) (nBS cfg sJ0) (loGS cfg sJ0) (hiGS cfg sJ0) o0 k)
      (fun k => BatTk.hdBFt (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) WS
        (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
        (fun j => sHdBS cfg sJ0 j.1) (fun j => eBS cfg sJ0 j.1) (fun j => BatTk.nBtS cfg sJ0 j.1) k)
      wL (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 (SBHs2.d0F b0) o0 s0 A nI) towerDom hLT rfl _ k
      ((BatGTG.kw_first gB sHK hkw _ k).trans rfl)
  · exact BatHdS.hwB_F U hbij (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
      (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
      WS cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) (BWS)
      (fun k => SBHs2.prMS cfg sJ0 k.1 k.2 ((BWS) k.1).jp rfl) (fun k => PSk k.1)
      (fun k => hnS cfg sJ0 k.1) (fun k => hnQS cfg sJ0 k.1) 524150 (2 ^ 21) (cfg.pubAt sJ0).tags h64
      laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows laterV2.w2.lanes (RedPn.hL2S hL20)
      (encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) RedPn.e2S (rowBits laterV2.w2.rowVars)
      (ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) 2502 2604 256 (fun k => hleS cfg sJ0 k.1)
      (fun k => a₁S cfg sJ0 k.1) (fun k => a₂S cfg sJ0 k.1)
      (BatGTG.runSG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI gB wL) 0 1 40989
      (keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-native-rung-parent") 10 (fun k => a₃S (PSk k.1))
      JRootT.tower JRootT.run (some cfg.P₀.blockKey) cfg.key ((capB .first : ℝ≥0∞) * uJ)
      ((capB .bind : ℝ≥0∞) * uJ) 1 1 (fun k => sHdBS cfg sJ0 k.1)
      (fun k => hdwF (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) WS
        (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (PSk k.1).kOpen (Or.inr rfl) cfg.key
        (nHS (PSk k.1)) (mHS (PSk k.1)) (jpS cfg sJ0) (nBS cfg sJ0) (loGS cfg sJ0) (hiGS cfg sJ0) o0 k)
      (fun k => BatTk.hdBFt (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) WS
        (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
        (fun j => sHdBS cfg sJ0 j.1) (fun j => eBS cfg sJ0 j.1) (fun j => BatTk.nBtS cfg sJ0 j.1) k)
      wL (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 (SBHs2.d0F b0) o0 s0 A nI) rfl _ k
      ((BatGTG.kw_bind gB sHK hkw _ k).trans rfl)

end Hc

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatGT.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatGT.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatHcG
