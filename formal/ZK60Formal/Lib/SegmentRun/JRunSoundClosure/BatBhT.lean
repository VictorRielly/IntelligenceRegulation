/-
D108, the S bundle's window system (the J7 instance lane), ruling on FINDING J7-s53, option (a), part 8: **`hbh` AT S
AT THE BIND WINDOW ENDED AT THE DRAWS** (the premise `hbh` of `BatXF.hcFirst_SX`), for every prover `Pr` (so for
every adversary `A`, at `Pr := aProj s0 A`), at the run prover `runP Pr (vOCSE2 ..)`.

* **`bindHdZ_St`** (twin of `BatGd.bindHdZ_SA` at the cut window `BatTk.hdBFt`, cap `nBtS = aM + 275`): `BindHdZ`
  at S's block instance `BW k`, its profile `prMS`, `a₁ := a₁S`, with `Z` the whole-step parse of `BatTk.fstHdr_SAt`,
  `Y := bindAb o ++ [.sq 156]` and NO rest (`r := []`); the fits from `BatXIn.hfit1_G`, the length bound
  `|vSJ| = aM + 115 ≤ aM + 119` from `BatGd.vSJlen_S`; proved at the first-rung variant `RDJp.bi4F` and moved to `BW k`
  by `RDJp.bindHdZ_tr` (same prover, same run through `M`, profiles passed explicitly).

Named premises: the acceptance `hw` (the first conjunct of `evFirstG`), the window pin `hhdB` (a fact of S's window
system), the standing public choices (`hL20`, `hL64`, `h0`, `hs`, `hL`). None carries a conclusion. No probability
bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatTk`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatXSt
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatBhT

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR firstBlockR maskFieldR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP decodeTower)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG evFirstG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (rtSJ vOCS hdrLenS nBS fHS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGtS (TrGS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc (oRC expS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JTower
open ZK60.B6b.TowerExec (ptsK firstOpeningProfile NIt NItB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg absAtR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE (EvFirstAHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSV (firstVJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHgG (nHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (mHS loGS hiGS hdwF opBk a₁S a₃S eBS nBdS sHdBS aMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ (hdBS GdBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZB (BindHdZ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSF (FstBatS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLw (W2GoodAS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (TowHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (rungHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (FirstExpandOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatXOt (FstMsg fstIn_S2 opBk_vOCSE2 items_ge_nHeads hdBS_items_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.B6b.TowerExec (keyBytes)

/-! ## 1. Generic: `BindHdZ` moves from the first-rung variant `bi4F` to the block instance -/

section Gen

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {L : ℕ}
  {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
  {SrcC FP : Type}

/-- **`BindHdZ` at `bi4F bi fR` (S's profile at its parameters) gives `BindHdZ` at `bi`** (S's profile at `bi`'s):
same prover, same run through `M` (`RDJp.bindHdZ_tr`), generic in `bi` so that no block instance is unfolded. -/
theorem bindHdZ_ofF (Rw : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {ι W α : Type}
    (Wf : UInt64 → ℕ) (a₁ : ℕ) (key : Option Dig) (off : Option Dig → UInt64) (bi : BlkInst4 K L SrcC FP S Lay)
    (fR : SrcC → FirstBlock FP) (k : ℕ) (hk : k < blocks) (hP : bi.jp.P = (jpS cfg sJ k).P)
    (hPF : (RDJp.bi4F bi fR).jp.P = (jpS cfg sJ k).P)
    (Wd : Wins W ι (ItF Rw Ks L) (QB L) Dig α) (wB : W) (Ar : OC (QB L) Dig α) (G : QB L → Dig)
    (h : BindHdZ Rw Ks Wf a₁ key off (RDJp.bi4F bi fR) (SBHs2.prMS cfg sJ k hk (RDJp.bi4F bi fR).jp hPF) Wd wB Ar G) :
    BindHdZ Rw Ks Wf a₁ key off bi (SBHs2.prMS cfg sJ k hk bi.jp hP) Wd wB Ar G :=
  RDJp.bindHdZ_tr Rw Ks Wf a₁ key off (RDJp.bi4F bi fR) bi _ _ (RDJp.bi4F_A bi fR)
    (fun o => RDJp.vSJ_congr _ _ (RDJp.bi4F_P bi fR) (RDJp.bi4F_srcA bi fR) (RDJp.bi4F_srcH bi fR) rfl o) Wd wB Ar G h

end Gen

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (b0 : BlockSrc) (o0 : JOut) (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr' : ℕ} {μ ι' : Type} [Fintype μ] [DecidableEq μ] [Fintype ι']
  (hR : ShieldU1Run R) (RD : JcRD Lq kr' μ ι') (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- S's block instances with the salted W2 goodness `b4SSw ..`. -/
local notation "BW" => b4SSw Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2

/-- S's first-rung segment parameters at block `k` at the PIN (`m2 = 69`, `wB = 551`). -/
local notation "PSk" k:max => jSegS cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) 69 551

/-- S's first-rung expansion at the oracle. -/
local notation "exS" G:max => (expS (L := Lq) (cfg.pubAt sJ).tags
  (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)).expandH (liftH G)

/-- S's step rule at the PIN. -/
local notation "WS" => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)


include hL20 in
/-- **`hbh` AT S AT THE FINAL PASS, BIND WINDOW ENDED AT THE DRAWS** (module header): on every oracle at which block
`k`'s first rung accepts (`hw`, the first conjunct of `evFirstG`), `BindHdZ` at S's block instance `BW k`, its
profile `prMS`, the pinned window `Wd` whose `.bind` heads are `BatTk.hdBFt` at `nBtS`, and the run prover
`runP Pr (vOCSE2 ..)`. -/
theorem bindHdZ_St (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (k : Fin blocks) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k.1).jp with first := fHS cfg sJ (liftH G) } k.1
      (hdrLenS cfg sJ k.1) G ((BW k.1).A.run G) bga rs acc)
    {ι : Type} (Wd : Wins JWin5 ι (ItF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq) (QB Lq) Dig OutS)
    (hhdB : Wd.heads (.inr (k, .bind))
      = BatTk.hdBFt (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg))
          WS (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
          (fun j => sHdBS cfg sJ j.1) (fun j => eBS cfg sJ j.1) (fun j => BatTk.nBtS cfg sJ j.1) k) :
    BindHdZ (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) WS (a₁S cfg sJ k.1) (PSk k.1).key
      (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) (BW k.1) (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) Wd
      (.inr (k, .bind)) (runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) G := by
  have hAr : ((runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP))).run G
      = (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G :=
    BatXIn.runP_run _ _ _
  have hAF : (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).A.run G
      = fOutT o0 k.1 ((vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run G)).run G) := by
    rw [RDJp.bi4F_A]
    exact SBLs.b4SSw_run Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
      k.1 G
  have hop : opBk k (((runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP))).run G)
      = ((vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run G)).run G).1.2.1.getD k.1 [] := by
    rw [hAr]
    exact opBk_vOCSE2 Lq cfg sJ decOut o0 (SBHs2.d0F b0) nE kO nT dT dA dP (Pr.run G) G k
  obtain ⟨hcs1, hcs2, -, -, -⟩ := BatHdS.constsS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
    (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
  have haM := BatHdS.aMS_eq cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
    (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
  have hNt : BatTk.nBtS cfg sJ k.1 = (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
      (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
        (fHS cfg sJ (liftH G)))).aM + 2 * 23 + 229 := by
    unfold BatTk.nBtS
    omega
  obtain ⟨-, -, -, -, -, -, Z, hZ, hok, hZv0⟩ := BatTk.fstHdr_SAt Lq cfg sJ decOut (SBHs2.d0F b0) o0
    (KsT cfg.key (cfg.pubAt sJ).blockKey) (gOS cfg) 7 69 551 (rsLat laterV2) (PSk k.1).kOpen
    (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
    (BatWX.hkeyS cfg sJ) (opBk k) (BatTk.nBtS cfg sJ k.1) (sHdBS cfg sJ k.1) (eBS cfg sJ k.1) (BatTk.nBtS cfg sJ k.1)
    (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))) Wd (.inr (k, .bind))
    (runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) G hL20 hL64 (SBHs2.d0F_hd0 b0) h0 k.1 k.2
    (Pr.run G) hAF hop
    (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsA_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsH_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsE_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (hhdB.trans rfl) hcs1 hcs2 hNt le_rfl (laterChainR lrV2) hs hL bga rs acc hw
    (oRC ((BW k.1).A.run G) acc (zeroDig, zeroDig, zeroDig) b0 (exS G) ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩)
    (BatXIn.oRC_jo _ _ _ _ _ _)
    (BatXIn.oRC_aR _ _ _ _ _ _).symm (BatXIn.oRC_hR _ _ _ _ _ _).symm (BatXIn.oRC_va _ _ _ _ _ _).symm
    (BatXIn.oRC_vh _ _ _ _ _ _).symm
  rw [BatXIn.oRC_jo] at hZ
  -- the fits of the run through `M` and the bind
  have hF := BatXIn.hfit1_G Lq cfg sJ decOut (SBHs2.d0F b0) o0 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))) G hL20
    hL64 (SBHs2.d0F_hd0 b0) h0 k.1 k.2 (Pr.run G) hAF
    (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsA_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsH_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsE_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (laterChainR lrV2) hs hL bga rs acc hw b0 (zeroDig, zeroDig, zeroDig) (exS G) ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩
    cfg.key
  -- the length of the run through `M`
  obtain ⟨hgood, hcs⟩ := BatGd.goodS_acc Lq cfg sJ decOut (SBHs2.d0F b0) o0
    (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))) G hL20 hL64 (SBHs2.d0F_hd0 b0) h0 k.1 k.2 (Pr.run G) hAF
    (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (laterChainR lrV2) hs hL bga rs acc hw
  have hgt : (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp.P.geom.slots.length
      = (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp.P.geom.terms.length := by
    rw [RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G))]
    exact SBPar.jpS_hgt cfg sJ k.1
  have hX := BatGd.vSJlen_S (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
      (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
        (fHS cfg sJ (liftH G)))) Lq _ hgood hcs hgt
  have hS2 : (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
      (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
        (fHS cfg sJ (liftH G)))).S = 23 := rfl
  -- `BindHdZ` at the first-rung variant `bi4F`, then moved to `BW k` (same prover, same run through `M`)
  have hF0 : BindHdZ (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) WS (a₁S cfg sJ k.1) (PSk k.1).key
      (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G)))
      (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
        (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
          (fHS cfg sJ (liftH G)))) Wd
      (.inr (k, .bind)) (runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) G := by
    refine ⟨Z, (bindAb (oRC ((BW k.1).A.run G) acc (zeroDig, zeroDig, zeroDig) b0 (exS G)
      ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩) ++ [Link.Stp.sq 156] : List Link.Stp), [], ?_, hZ, hok, hF, ?_⟩
    · rw [List.append_nil]
      exact hZv0
    · rw [hX, hS2, haM]
      unfold a₁S
      omega
  exact bindHdZ_ofF cfg sJ (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) WS (a₁S cfg sJ k.1) (PSk k.1).key
    (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) (BW k.1) (fHS cfg sJ (liftH G)) k.1 k.2 rfl
    (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    Wd (.inr (k, .bind)) (runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) G hF0

end AtS

/-! ## Non-vacuity -/

/-- `BatTk`'s (the cut point is load-bearing; module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatTk.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatTk.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatBhT
