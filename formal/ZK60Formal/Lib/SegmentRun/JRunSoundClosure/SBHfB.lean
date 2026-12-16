/-
Profile J v2 (D109), lane J7b, items 6b and 6c: **the block facts provider `hF` at the SUV seal**
(`SBKlP.BlkFactsSG` at the block reader parameters `SBKr` and the ruling's per-kind family `RedK11.gBKS`, for every
adversary `A` and block `k`), the last non-public input of the seal's statement 1.

* **`hF_B`** (at S, every `A`, `k`): on the provider's inputs (an accepted run, the window guards on the final
  window log, the block acceptance from `evLaterG`, the window log split `hRl`, the pinned hand-off `PinB`, the two
  later replays, BASE's verifier and the two pins), the three facts:
  - `first`: `SBFbS.firstB_S` at the block reader `SBKr.J0B` and the claim terms `SBKr.tsLB` (statement header the
    window chain's first nine entries, zero `θ`), with the record's values from `SBPnK.pinB_recK`;
  - `chain`: `SBLcF.lcfB` at the same record and `fv` (window root and heads from `BatHcG.hwL_FG`);
  - `roots`: `SBRqB.rootsP` (`hfirst`: `SBVl.firstDecodeR_w2`; `hw2`, `hlat` by `rfl`).
* **`hF_all`**: `hF_B` in the binder form `SBKlP.ksJ7WPL` (and `FinSl12.sealSUV12`) take.

Premises: the public premises of the seal (`hp`, `hdom`, `hL64`, `h64`, `hU`, `hbij`, `hK`, `h0`). None carries a
conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBLcF`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLcF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBKlP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRqB
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBHfB

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR replayR verifyBaseR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc keyBytes)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS JHdrPinS hs_of_domS hL_of_domS hhf_of_pinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (fHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst towerDom anchorDom planDom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS hLwS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (chsW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (XE4Sk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLwP (PinB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCp (PinR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVl (VB rWB r3fB rBfB rMfB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (w2V w3V bV)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc (oRC expS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwF (G0S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (cxJ)
open ZK60.Lib.SegmentRun.JTower (keyE fpB)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr) (hR : ShieldU1Run R) (nI : ℕ)

include hp hU hL64 in
/-- **THE BLOCK FACTS PROVIDER AT S** (module header), at block `k` and adversary `A`. -/
theorem hF_B (h0 : o0.1.1 = []) (A : AdvS Hdr Lq) (k : Fin blocks) :
    SBKlP.BlkFactsSG Lq hL20 R cfg hp hdom h64 U hbij sJ0 b0 o0 s0 A hR nI (SBKr.xFB cfg)
      (SBKr.J0B Lq cfg U hbij sJ0) (SBKr.a₃FB cfg sJ0) (SBKr.labFB cfg) SBKr.nttB (SBKr.sB cfg sJ0)
      (SBKr.mwB cfg sJ0) (SBKr.tsLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR)
      (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A) k := by
  intro G hacc hgd hev Rl hRl w2Root b2 tail b3 bB terminal pt2 pt3 gens2 gens3 hPin hR3 hR4 hB hP2 hP3
  obtain ⟨hng, hnc⟩ := hgd
  have hhf := hhf_of_pinS cfg.hw hp hL20
  obtain ⟨T⟩ := BatXIn.trGS_of (Lq := Lq) (hL20 := hL20) (cfg := cfg) (sJ := sJ0) (aProj s0 A) G hacc
  obtain ⟨bga, rs, acc, hw, -⟩ := hev
  -- the source and the first rung's segment count
  obtain ⟨sc, -, hsc, -, -, -, -, -, -, -, -, hn2J⟩ :=
    RDRc.runC_S Lq cfg sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 (aProj s0 A) U jcsEv
      (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
      (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
      (XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
      (SBPo3.RmS U cfg.P₀.stageTag Lq h64) cfg.P₀.ioIn cfg.P₀.ioOut (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64
      (RedPn.hL2S hL20) RedPn.e2S hL20 hL64 (SBHs2.d0F_hd0 b0) h0 k.1 k.2 G (laterChainR lrV2)
      (hs_of_domS hdom) (hL_of_domS hdom hL20) bga rs acc hw 69 (zeroDig, zeroDig, zeroDig)
      ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩
  -- the record's values
  obtain ⟨-, pk, tgt, pt, gens, ws, tb, -, hacc', hdw, hT, hZp, hZo, -, hb2, -, hb3, hbB, hrec⟩ :=
    SBPnK.pinB_recK Lq hL20 cfg hhf sJ0 (decOutS Lq cfg) b0 o0 (aProj s0 A) U jcsEv
      (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
      (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
      (XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
      (SBPo3.RmS U cfg.P₀.stageTag Lq h64) cfg.P₀.ioIn cfg.P₀.ioOut (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64
      (RedPn.hL2S hL20) RedPn.e2S hL64 h0 (hs_of_domS hdom) (hL_of_domS hdom hL20) G T k.1 k.2 NRS cfg.P₀.blockKey NRS towerDom anchorDom
      planDom bga rs acc hw sc hsc (zeroDig, zeroDig, zeroDig) ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩ w2Root b2 tail b3 bB pt2
      pt3 gens2 gens3 hPin hR3 hR4 hP2 hP3
  obtain ⟨g2, h3⟩ := SBOf.pin_lens (liftH G) lrV2 (cfg.pubAt sJ0).tags 21 ⟨laterV2.w2, laterV2.w3⟩ w2Root b2
    tail.second b3 pt2 gens2 hR3 hP2
  obtain ⟨g3, h4⟩ := SBOf.pin_lens (liftH G) lrV2 (cfg.pubAt sJ0).tags 21 ⟨laterV2.w3, laterV2.w4⟩
    tail.second.nextRoot b3 tail.third bB pt3 gens3 hR4 hP3
  have hkr7 := SBLcF.kr_of_n2J hn2J rfl (BatHgS.gk7 _ _ _ _ _ _)
  have hgl : gens.length = 275 := by
    have h := (SBLcF.towStps_cnt _ _ _ tgt pt gens).symm.trans hZp
    rw [hkr7] at h
    omega
  have hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ Lq := by
    have h := ForestJT.planDom_len
    unfold ForestJT.planDom at h
    omega
  have hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ Lq := by
    have h := ForestJT.anchorDom_len
    unfold ForestJT.anchorDom at h
    omega
  have hLT : (startMsg towerDom).length ≤ Lq := by rw [ForestJT.towerDom_len]; omega
  -- the first rung's values at the block reader
  obtain ⟨P, o, cx, hPD, hoD, hcxD⟩ := SBLcF.tow_vals hZp
  obtain ⟨lbl, d, hh0⟩ := SBLcF.pre_hdZ (liftH G) (some cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
    (Tr.newKeyed (liftH G) towerDom (some cfg.P₀.blockKey)) hZp 8
  have hfb : ∃ fv : ZK60.Lib.SegmentRun.JTowerSound.LaterEvW.LaterFirstVals (SBKr.J0B Lq cfg U hbij sJ0 A k)
      (SBKr.nttB k) (SBKr.sB cfg sJ0 k) (SBKr.mwB cfg sJ0 k)
      (SBKr.tsLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A k
        (((b4SSw Lq cfg sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 (aProj s0 A) U jcsEv (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
      (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
      (XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
      (SBPo3.RmS U cfg.P₀.stageTag Lq h64) cfg.P₀.ioIn cfg.P₀.ioOut (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64
      (RedPn.hL2S hL20) RedPn.e2S k.1).A.runLog G).2 ++ Rl))
      w2V Lq b2 G, _ :=
    SBFbS.firstB_S Lq hL20 cfg hhf sJ0 (decOutS Lq cfg) b0 o0 (aProj s0 A) U hbij jcsEv
      (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
      (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
      (XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
      (SBPo3.RmS U cfg.P₀.stageTag Lq h64) cfg.P₀.ioIn cfg.P₀.ioOut (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64
      (RedPn.hL2S hL20) RedPn.e2S hU hL64 h0 (hs_of_domS hdom) (hL_of_domS hdom hL20) G T k NRS cfg.P₀.blockKey NRS towerDom anchorDom
      planDom bga rs acc hw sc hsc (zeroDig, zeroDig, zeroDig) ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩ b2 _ cfg.hkeys.key
      (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) (Or.inl cfg.hkeys.key.symm)
      (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
      (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
      .run .anchor .plan (by rw [ForestJT.stT_run, cfg.hkeys.key]) hLP rfl hLA rfl pk tgt pt gens ws tb hacc' hdw hT _
      hrec Rl (by rw [← hRl]; exact hng) (by rw [← hRl]; exact hnc) (BatHcF.hnS cfg sJ0 k.1) (BatHcF.hnQS cfg sJ0 k.1) _ 524150 _
      (2 ^ 21) (BatHdS.a₂S cfg sJ0 k.1) (some (cfg.pubAt sJ0).blockKey) _ _ _ _ _ (SBKr.J0B Lq cfg U hbij sJ0 A k)
      rfl rfl rfl _ (fun _ => 0) lbl d hh0 (fpB [o.rung.fold.maskSum]) o.rung.w2Root.toList
      (ascii "scalar,ordered-source-and-u")
  subst hPD hoD hcxD
  obtain ⟨fv, eT, er, -, etw, -, egs, et5, elb, -, exθ, em0, ew2, emb⟩ := hfb
  -- the window's root and heads
  have hwF := BatHcG.hwL_FG Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
    (SBKr.csLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A) (SBKr.skLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A)
    (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A) (RedGk.sHKS cfg sJ0) (fun _ _ _ => rfl) hLT k
  -- the later chain's facts
  obtain ⟨cf⟩ := SBLcF.lcfB Lq hL20 cfg hhf sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 hL64 G (aProj s0 A) T k NRS NRS
    towerDom anchorDom planDom (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
    (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
    (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom)) hLT rfl _ rfl rfl rfl _
    hkr7 _ tgt pt gens hZp hZo w2Root b2 tail b3 bB pt2 pt3 gens2 gens3 h3 g2 h4 g3 hb2 hb3 hbB hrec U hbij
    (G0S R cfg sJ0).a (BatHcF.hnS cfg sJ0 0) (BatHcF.hnQS cfg sJ0 0) (G0S R cfg sJ0).uWords 524150 (G0S R cfg sJ0).k
    (2 ^ 21) 156 id (fun _ _ => ⟨fun _ _ _ => 0, fun _ => 0, fun _ _ => 0⟩) (fun _ _ _ => 0) (fun _ _ _ => 0)
    (SBKr.nttB k)
    (SBKr.tsLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A k
      (((b4SSw Lq cfg sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 (aProj s0 A) U jcsEv (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
      (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
      (XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
      (SBPo3.RmS U cfg.P₀.stageTag Lq h64) cfg.P₀.ioIn cfg.P₀.ioOut (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64
      (RedPn.hL2S hL20) RedPn.e2S k.1).A.runLog G).2 ++ Rl))
    (by rw [hgl]; rfl) rfl
    (by
      show 69 = ZK60.Lib.SegmentRun.JTower.idxCnt (G0S R cfg sJ0).a.checks (G0S R cfg sJ0).a.checks
      rw [show (G0S R cfg sJ0).a.checks = 275 from rfl, BatTwH.idx69])
    (hkr7.trans (BatHgS.gk7 cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog (cntBS cfg k.1) 69 551).symm)
    (SBKr.a₃FB cfg sJ0 k)
    (by
      unfold SBKr.a₃FB BatHdS.a₃S
      rw [hn2J]
      rfl)
    fv eT er etw egs et5 elb exθ em0 ew2 emb
    (wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 (SBHs2.d0F b0) o0 s0 A nI)
      (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A
        (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
          (SBKr.csLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A)
          (SBKr.skLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A)
          (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A)))
      (SBRg.hiSJ Lq hL20 cfg hhf sJ0))
    (Sum.inr (k, CBBind.JBW8.later))
    ((runP (aProj s0 A) (vOCSE2 cfg Lq sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 NRS cfg.P₀.blockKey NRS towerDom
      anchorDom planDom)).run G) hwF.root_eq ((congrFun hwF.heads_eq _).trans (by rw [BatXIn.runP_run]))
  -- the roots
  have hroots := SBRqB.rootsP (cfg.pubAt sJ0).tags h64 laterV2 (hLwS Lq hL20).1 (hLwS Lq hL20).2.1
    (hLwS Lq hL20).2.2.1 (hLwS Lq hL20).2.2.2 cfg.key cfg.domain _ _ G b2 w2Root tail
    (fun _ aR' hR' first fp h => SBVl.firstDecodeR_w2 lrV2 (liftH G) (cfg.pubAt sJ0).tags _ aR' hR' first fp h)
    (fun _ _ => rfl) rfl hPin
  exact ⟨⟨fv, cf, hroots⟩⟩

include hp hU hL64 in
/-- **THE PROVIDER IN THE SEAL'S BINDER FORM** (`SBKlP.ksJ7WPL`'s and `FinSl12.sealSUV12`'s `hF`). -/
theorem hF_all (h0 : o0.1.1 = []) :
    ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa) (k : Fin blocks),
      SBKlP.BlkFactsSG Lq hL20 R cfg hp hdom h64 U hbij sJ0 b0 o0 s0 A hR nI (SBKr.xFB cfg)
        (SBKr.J0B Lq cfg U hbij sJ0) (SBKr.a₃FB cfg sJ0) (SBKr.labFB cfg) SBKr.nttB (SBKr.sB cfg sJ0)
        (SBKr.mwB cfg sJ0) (SBKr.tsLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR)
        (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A) k :=
  fun _ A _ _ _ k => hF_B Lq hL20 R cfg hp hdom hL64 h64 U hU hbij hK sJ0 b0 o0 s0 hR nI h0 A k

end AtS

/-! ## Non-vacuity -/

/-- `SBLcF`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBLcF.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBLcF.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBHfB
