/-
D108, the S bundle's window system (the J7 instance lane): **`O.hcFirst` in the final theorem's exact form**
(`RedOq.J7OthQ`'s field at `RedG9.ks9`'s objects), at the tower family `gT := BatGT.gTFin`, for every adversary `A`.

* **`hcFirst_O`**: `BatHcF.hcFirst_St` at `Wd := wdJT gSF (gBF .. gTFin)`, `ub := ubJ hiSJ` (so the bounded family is the
  reduction lane's `HdisJ.wdB gSF (gBF .. gTFin) hiSJ`), the pass `vOCSE2 .. NRS P₀.blockKey NRS towerDom anchorDom
  planDom`, `B = 2^21`, `f = 40989` (`hfB := BatGT.hfB_S`), the caps `capB .first · uJ`, `capB .bind · uJ`, the anchor
  and plan roots `.anchor`, `.plan` (`ForestJT.stT_anchor` / `stT_plan`), with the two window pins DISCHARGED at the
  final family: `hwT` by `BatHdS.hwT_F` (the `.first` window of `gTFin` is `gTSF`'s, `rfl`) after rewriting the
  listing to `BatGT.chsF` (`BatGT.chsW_gTFin`), `hwB` by `BatHdS.hwB_F` (`rfl`). The side family is the final one
  (`SWDry.XwFin`, whose `.first` member is `hcFirst_St`'s `xFS`, `SWXw.XwS_first`).

This is the satisfiability witness for `hcFirst_St`'s pins `hwT`, `hwB`: they hold at the family the final theorem
uses. Remaining premises: public pins only (`hdom`, `hp`, `hL20`, `hL64`, `h64`, `hU`, `hK`, `h0 : o0.1.1 = []`) and
the `.later` windows `wL` (a named parameter, from the position lane). The block source is `d0 := SBHs2.d0F b0`
(the reduction lane instantiates `ks9` there). None carries a conclusion. No probability bound; the constant does
not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatGT`'s (the fuel covers the last block; one lower fails).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWDry
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatHcO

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
open scoped ENNReal

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)
  (wL : Fin blocks → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS)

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
local notation "WdF" => wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 (SBHs2.d0F b0) o0 s0 A nI)
  (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
    (RedHk.eIS cfg sJ0) (BatGT.gTFin Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI wL))
  (SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0)

include hp hU hL64 in
/-- **`O.hcFirst` AT THE FINAL THEOREM'S OBJECTS** (module header), every pin discharged at the final family. -/
theorem hcFirst_O (h0 : o0.1.1 = []) :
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
        (OC.runLog G (runF (FS) (SS) ((aProj s0 A).bind (VF)) (chsW (WdF)))).2 →
      NoCollL (OC.runLog G (runF (FS) (SS) ((aProj s0 A).bind (VF)) (chsW (WdF)))).2 →
      evFirstG (laterChainR lrV2) U cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) k.1
        (jcAtH (jb4At cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) (BWS) G k.1) (fHS cfg sJ0) G) G →
      ¬ bndOf (evWin (FS) (SS) (WdF) (runP (aProj s0 A) (VF)) (chsW (WdF))) k.1 G →
      evWin (FS) (SS) (WdF) (runP (aProj s0 A) (VF)) (chsW (WdF)) (.inr (k, .first)) G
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
      (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
        (RedHk.eIS cfg sJ0) (BatGT.gTFin Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI wL)))
    (ubJ (SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0))
    (εmax := (capB .first : ℝ≥0∞) * uJ) (εB := (capB .bind : ℝ≥0∞) * uJ) (2 ^ 21) 40989
    (BatGT.hfB_S R cfg sJ0 k) hLT ?_ ?_ JRootT.anchor JRootT.plan hLP rfl hLA rfl
  · refine BatGT.isLWin_chs (BatGT.chsW_gTFin Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI wL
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
      (BatGT.runS Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI wL) 0 1 40989
      (keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-native-rung-parent") 10 (fun k => a₃S (PSk k.1))
      JRootT.tower JRootT.run (some cfg.P₀.blockKey) cfg.key ((capB .first : ℝ≥0∞) * uJ)
      ((capB .bind : ℝ≥0∞) * uJ) 1 1 (fun k => sHdBS cfg sJ0 k.1)
      (fun k => hdwF (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) WS
        (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (PSk k.1).kOpen (Or.inr rfl) cfg.key
        (nHS (PSk k.1)) (mHS (PSk k.1)) (jpS cfg sJ0) (nBS cfg sJ0) (loGS cfg sJ0) (hiGS cfg sJ0) o0 k)
      (fun k => BatTk.hdBFt (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) WS
        (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
        (fun j => sHdBS cfg sJ0 j.1) (fun j => eBS cfg sJ0 j.1) (fun j => BatTk.nBtS cfg sJ0 j.1) k)
      wL (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 (SBHs2.d0F b0) o0 s0 A nI) towerDom hLT rfl _ k rfl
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
      (BatGT.runS Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI wL) 0 1 40989
      (keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-native-rung-parent") 10 (fun k => a₃S (PSk k.1))
      JRootT.tower JRootT.run (some cfg.P₀.blockKey) cfg.key ((capB .first : ℝ≥0∞) * uJ)
      ((capB .bind : ℝ≥0∞) * uJ) 1 1 (fun k => sHdBS cfg sJ0 k.1)
      (fun k => hdwF (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) WS
        (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (PSk k.1).kOpen (Or.inr rfl) cfg.key
        (nHS (PSk k.1)) (mHS (PSk k.1)) (jpS cfg sJ0) (nBS cfg sJ0) (loGS cfg sJ0) (hiGS cfg sJ0) o0 k)
      (fun k => BatTk.hdBFt (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) WS
        (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
        (fun j => sHdBS cfg sJ0 j.1) (fun j => eBS cfg sJ0 j.1) (fun j => BatTk.nBtS cfg sJ0 j.1) k)
      wL (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 (SBHs2.d0F b0) o0 s0 A nI) rfl _ k rfl

end AtS

/-! ## Non-vacuity -/

/-- `BatGT`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatGT.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatGT.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatHcO
