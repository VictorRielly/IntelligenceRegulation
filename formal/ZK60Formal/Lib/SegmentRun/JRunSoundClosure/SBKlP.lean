/-
Profile J v2 (D109), lane J7b, the block side of the later windows at the SUV seal: **the block facts provider and
`hcLaterF` at the PER-KIND block family** (the ruling on FINDING red-sH2, option (a); the J7 table's item 14, a copy
twin of `SBKlR`).

The final theorem `BatOVP.ksJ7WP` reads `hcLaterF` at the family `HdisJ.wdB gSF (gB (BatHcG.gTLG .. gB)) hiSJ` with
`gB := RedK11.gBKS A` (`BatGTG.gBK .. RedGk.sHKS`). `SBKlR` is stated at the single-start family `gBF .. sHS ..`,
whose listing `chsW` differs (the M and Lk windows' heads start elsewhere). Its proof is generic in the listing: the
listing enters only through the run `runF .. (chsW Wd)`, the `.later` window's pins `hwin` (every family kind-wise
equal to `gBF` passes the `.later` window through: `BatHcG.hwL_FG`) and the prefix fact `BatPfx.b4SSw_pfxF` (any
`chs`).

* **`BlkFactsSG gB`**: `SBKlR.BlkFactsSR` at the family `wdB gSF (gB (gTLG .. gB)) hiSJ`, for any block family `gB`;
* **`hcLaterF_SG`**: `SBKlR.hcLaterF_SR`'s proof for every `gB` kind-wise equal to `gBF .. ZhS (sHK j) eIS` (`hkw`),
  with `BatHcG.hwL_FG` where `hcLaterF_SR` used `BatGTL.hwL_F`;
* **`hcLaterF_BK`**: at the block reader parameters (`SBKr`) and the ruling's family `RedK11.gBKS A` (`hkw` by `rfl`);
  one input `hF : ∀ k, BlkFactsSG .. (gBKS A) k`;
* **`ksJ7WPL`** / **`ksSUVJ7WPL`**: `BatOVP.ksJ7WP` at the census items `csL := SBKr.csLB`, `skL := SBKr.skLB` with
  `hskL := SBKs.hskL_S`, `hpotL := SBKs.hpotL_S`, `hTl := SBKr.hTl_B` and `hcLaterF` from `hcLaterF_BK .. (hF ..)`
  (the field's side family is the M-slot family `RedXm.XwM XwFin xMS` (`RedCm.toWinM`), entered by `Or.inl`).
  Binders: `ksJ7WP`'s with `csL skL hskL hpotL hTl hcLaterF` replaced by the provider `hF`.

Named premises: `hkw` (satisfiable: `rfl` at `BatGTG.gBK`, so at `gBKS`), the provider `hF` (the input this lane is
discharging). None carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBKr`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBKlR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOVP
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBKlP

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR replayR verifyBaseR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc ptsK keyBytes WTerm Shp)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (evLaterG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS JHdrPinS hs_of_domS hL_of_domS hhf_of_pinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS fHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst towerDom anchorDom planDom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS hLwS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (bndW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (chsW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB ubJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (XE4Sk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLwP (PinB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCp (PinR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXm (LaterFactsESG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVl (VB rWB r3fB rBfB rMfB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (w2V w3V bV)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB uJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHcF (hnS hnQS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwF (G0S JkS)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB uJ)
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
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
  (xF : Fin blocks → List (TItem × Dig) → Option (SxF × (Qc → K)))
  (J0 : AdvS Hdr Lq → Fin blocks → JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : Fin blocks → ℕ)
  (labF : Fin blocks → List UInt8) (nttLog : Fin blocks → ℕ) (s : Fin blocks → Shp) (mw : Fin blocks → ℕ)
  (tsL : AdvS Hdr Lq → Fin blocks → List (QB Lq × Dig) → SxF × (Qc → K) → List WTerm)

/-- S's block instances at the final instance's objects (`BatHcO`'s). -/
local notation "BWS" => b4SSw Lq cfg sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 (aProj s0 A) U jcsEv
  (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
  (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
  (XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
  (SBPo3.RmS U cfg.P₀.stageTag Lq h64) cfg.P₀.ioIn cfg.P₀.ioOut (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64
  (RedPn.hL2S hL20) RedPn.e2S

/-- S's forest key set. -/
local notation "KS" => KsT cfg.key cfg.P₀.blockKey

/-- S's forest at the final instance. -/
local notation "FS" => forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
  (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
  (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
  (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))

/-- S's steps. -/
local notation "SS" => stepsF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
  (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
  (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg))

/-- The final pass. -/
local notation "VF" => vOCSE2 cfg Lq sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 NRS cfg.P₀.blockKey NRS towerDom
  anchorDom planDom

variable (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    OutS)

/-- The final window family with block family `gB` at the block `.later` state `csLS` and skeleton `skLS`. -/
local notation "WdG" => wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 (SBHs2.d0F b0) o0 s0 A nI)
  (gB (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
    (SBKs.csLS Lq hL20 cfg h64 U hbij sJ0 b0 o0 s0 hR xF J0 a₃F labF nttLog s mw tsL A)
    (SBKs.skLS Lq hL20 cfg h64 U hbij sJ0 b0 o0 s0 hR xF J0 a₃F labF nttLog s mw tsL A) gB))
  (SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0)

/-- **The block facts provider at S on accepted runs, at the block family `gB`** (module header). -/
def BlkFactsSG (k : Fin blocks) : Prop :=
  ∀ G : QB Lq → Dig,
    RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G →
    (¬ FreshHitQ (guessTgtJ (fun _ => false) (KS) (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
        (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
        (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom)))
      (OC.runLog G (runF (FS) (SS) ((aProj s0 A).bind (VF)) (chsW (WdG)))).2
      ∧ NoCollL (OC.runLog G (runF (FS) (SS) ((aProj s0 A).bind (VF)) (chsW (WdG)))).2) →
    evLaterG (laterChainR lrV2) cfg.key cfg.domain k.1
      (jcAtH ((BWS k.1).atG cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) G) (fHS cfg sJ0) G) G →
    ∀ Rl, ((runF (FS) (SS) (runP (aProj s0 A) (VF)) (chsW (WdG))).runLog G).2 = (((BWS k.1).A).runLog G).2 ++ Rl →
    ∀ w2Root b2 tail b3 bB terminal ptarget2 ptarget3 gens2 gens3,
      PinB cfg.key cfg.domain
        (jcAtH ((BWS k.1).atG cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) G) (fHS cfg sJ0) G).jp
        (jcAtH ((BWS k.1).atG cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) G) (fHS cfg sJ0) G).A
        G b2 w2Root tail →
      replayR lrV2 (liftH G) (cfg.pubAt sJ0).tags (nttLog k) ⟨w2V, w3V⟩ w2Root b2 tail.second = some b3 →
      replayR lrV2 (liftH G) (cfg.pubAt sJ0).tags (nttLog k) ⟨w3V, bV⟩ tail.second.nextRoot b3 tail.third
        = some bB →
      verifyBaseR lrV2 (liftH G) (cfg.pubAt sJ0).tags bV tail.third.nextRoot bB tail.base = some terminal →
      PinR lrV2 (liftH G) (cfg.pubAt sJ0).tags ⟨w2V, w3V⟩ w2Root b2 tail.second ptarget2 gens2 →
      PinR lrV2 (liftH G) (cfg.pubAt sJ0).tags ⟨w3V, bV⟩ tail.second.nextRoot b3 tail.third ptarget3 gens3 →
      Nonempty (LaterFactsESG (xF := xF k) (J0 A k) (a₃F k) (labF k) (nttLog k) (s k) (mw k)
        (tsL A k (((BWS k.1).A.runLog G).2 ++ Rl)) w2V w3V bV Lq (fun _ => false) (KS)
        (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
        (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
        (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
        (SBKw.WfL cfg) (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg))
        (cfg.pubAt sJ0).tags h64 (hLwS Lq hL20).1 (hLwS Lq hL20).2.1 (hLwS Lq hL20).2.2.1 (hLwS Lq hL20).2.2.2
        (some cfg.P₀.blockKey) (some cfg.P₀.blockKey) SolLatHeadsS.a2 SBKs.b2aB SBKs.a3B SBKs.b3aB SBKs.aBB SBKs.aPB
        (WdG) (.inr (k, .later)) ((runP (aProj s0 A) (VF)).run G) (BWS k.1).A
        (VB laterV2 (cfg.pubAt sJ0).tags Lq h64 laterV2.w2 laterV2.w3 laterV2.w4 (hLwS Lq hL20).1
          (hLwS Lq hL20).2.1 (hLwS Lq hL20).2.2.1 (hLwS Lq hL20).2.2.2)
        (rWB laterV2) (r3fB laterV2) (rBfB laterV2) (rMfB laterV2) w2Root b2 tail b3 bB ptarget2 ptarget3 gens2
        gens3 G)


variable (sHK : JBW8 → Fin blocks → ℕ)
  (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR
    (RedHk.ZhS cfg) (sHK j) (RedHk.eIS cfg sJ0) gT k j)

include hp hU hkw in
/-- **THE WINDOW FIELD `hcLaterF` AT THE BLOCK FAMILY `gB`** (module header), from the provider on accepted runs. -/
theorem hcLaterF_SG (hp0 : ∀ k, (J0 A k).p = gP)
    (heF : ∀ k, HEq (J0 A k).eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : ∀ k, (J0 A k).m2 = idxCnt (J0 A k).t (J0 A k).t) (ht0 : ∀ k, 0 < (J0 A k).t)
    (hntt : ∀ k, nttLog k = 21)
    (hF : ∀ k, BlkFactsSG Lq hL20 R cfg hp hdom h64 U hbij sJ0 b0 o0 s0 A hR nI xF J0 a₃F labF nttLog s mw tsL gB k) :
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
        (OC.runLog G (runF (FS) (SS) ((aProj s0 A).bind (VF)) (chsW (WdG)))).2 →
      NoCollL (OC.runLog G (runF (FS) (SS) ((aProj s0 A).bind (VF)) (chsW (WdG)))).2 →
      evLaterG (laterChainR lrV2) cfg.key cfg.domain k.1
        (jcAtH (jb4At cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) (BWS) G k.1) (fHS cfg sJ0) G) G →
      evWin (FS) (SS) (WdG) (runP (aProj s0 A) (VF)) (chsW (WdG)) (.inr (k, .later)) G
        ∨ SWDry.XwFin Lq hL20 R cfg hp (hs_of_domS hdom) (hL_of_domS hdom hL20) h64 U sJ0 (SBHs2.d0F b0) o0 NRS NRS
          towerDom anchorDom planDom s0 A 7 69 551 (rsLat laterV2) (SWDry3.hW_S (cInS cfg) (gOS cfg))
          (SWDry3.hW64_S (cInS cfg) (gOS cfg)) nI (.inr (k, .later)) G := by
  intro k G hacc hng hnc hev
  have hLT : (startMsg towerDom).length ≤ Lq := by rw [ForestJT.towerDom_len]; omega
  have hwF := BatHcG.hwL_FG Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
    (SBKs.csLS Lq hL20 cfg h64 U hbij sJ0 b0 o0 s0 hR xF J0 a₃F labF nttLog s mw tsL A)
    (SBKs.skLS Lq hL20 cfg h64 U hbij sJ0 b0 o0 s0 hR xF J0 a₃F labF nttLog s mw tsL A) gB sHK hkw hLT k
  have hW2 : ∀ G', ((BWS) k.1).W2Good G' ↔ SBLw.W2GoodAS (cfg.pubAt sJ0).tags h64 cfg.key cfg.domain
      { ((BWS) k.1).jp with first := fHS cfg sJ0 (liftH G') } ((BWS) k.1).A U laterV2.w2.role laterV2.w2.codeLog
      laterV2.w2.rowVars laterV2.w2.rows laterV2.w2.lanes (hLwS Lq hL20).1
      (encLin (ptsK laterV2.w2.codeLog) (coefForm TwOkJ.hn2V)) (ljRad w2V) (rowBits laterV2.w2.rowVars)
      (ljCol laterV2.w2.width laterV2.w2.pads TwOkJ.hn2V) G' := by
    intro G'
    refine (SBLs.b4SSw_hW2 (k := k.1) (G := G') ..).trans ?_
    rw [RedPn.e2S_eq, WdTwJ.ljRad_w2V]
  have h := SolLatCoverG.hcLater_prefixG (U := U) (hU := hU) (hbij := hbij) (J := J0 A k) (a₃F := a₃F k)
    (labF := labF k) (nttLog := nttLog k) (s := s k) (mw := mw k) (s2 := w2V) (s3 := w3V) (sB := bV)
    (hn2 := TwOkJ.hn2V) (hn3 := TwOkJ.hn3V) (hnB := TwOkJ.hnBV) (hq2 := TwOkJ.hq2V) (hq3 := TwOkJ.hq3V)
    (e2 := ljRad w2V) (e3 := ljRad w3V) (B2 := 2 ^ w2V.codeLog) (B3 := 2 ^ w3V.codeLog) (Wf := SBKw.WfL cfg)
    (a2 := SolLatHeadsS.a2) (b2a := SBKs.b2aB) (a3 := SBKs.a3B) (b3a := SBKs.b3aB) (kk := some cfg.P₀.blockKey)
    (eB := ljRad bV) (hqB := TwOkJ.hqBV) (A := 2 ^ bV.codeLog) (eA := ljRad bV) (aB := SBKs.aBB) (aP := SBKs.aPB)
    (hasMsgB := fun _ => true) (labB := fun _ => keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-base-targets")
    (relB := fun _ => True) (hmP := fun _ => true)
    (labP := fun _ => keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-base-masked-pads")
    (tags := (cfg.pubAt sJ0).tags) (h64 := h64) (xF := xF k) (tsL := tsL A k)
    (dVr := fun _ _ => 0) (dur := fun _ => 0) (dVn := fun _ _ => 0) (dun := fun _ => 0) (dDn := fun _ => 0)
    (dMn := fun _ => 0) (R := fun _ => false) (Ks := KS) (off := offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
    (st := stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
    (hinj := stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
    (hst := stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
    (hW := SWDry3.hW_S (cInS cfg) (gOS cfg)) (hW64 := SWDry3.hW64_S (cInS cfg) (gOS cfg))
    (hL2 := (hLwS Lq hL20).1) (hL3 := (hLwS Lq hL20).2.1) (hLB := (hLwS Lq hL20).2.2.1)
    (hLm := (hLwS Lq hL20).2.2.2)
    (key := cfg.key) (domain := cfg.domain) (hs := hs_of_domS hdom) (hL := hL_of_domS hdom hL20) (dW := towerDom)
    (hLW := hLT) (kB := some cfg.P₀.blockKey)
    (sk := SBKs.skLS Lq hL20 cfg h64 U hbij sJ0 b0 o0 s0 hR xF J0 a₃F labF nttLog s mw tsL A k)
    (εmax := (capB .later : ℝ≥0∞) * uJ) (sHd := SolLatHeadsS.sHd) (Wd := WdG)
    (hd := SolLatHeadsS.laterHeads Lq cfg sJ0 o0 k) (Ar := runP (aProj s0 A) (VF)) (chs := chsW (WdG))
    (bi := (BWS) k.1) (fH := fHS cfg sJ0) (k := k)
    (hpfx := fun G' => BatPfx.b4SSw_pfxF (C := FS) (Stp := SS) (chs := chsW (WdG)) (k := k.1) (G := G') ..)
    (hLat := rfl) (hTgs := rfl) (hNtt := by rw [hntt k]; rfl) (hW2 := hW2)
    (hgeo2 := SBLs.hgeo2V (by rw [hntt k]; norm_num)) (hrows2 := SBLs.hrows2V) (hmw2 := SBLs.hmw2V)
    (h642 := SBLs.h642V) (hgeo3 := SBLs.hgeo3V (by rw [hntt k]; norm_num)) (hrows3 := SBLs.hrows3V)
    (hmw3 := SBLs.hmw3V) (h643 := SBLs.h643V) (hBr := SBLs.hBrV) (hc2 := SBLs.hc2V) (hc3 := SBLs.hc3V)
    (hcB := SBLs.hcBV) (hp := hp0 k) (heF := heF k) (hm2 := hm2 k) (ht0 := ht0 k)
    (hM0 := rfl) (hl0 := rfl) (hmP0 := rfl) (hlP := rfl)
    (hwin := ⟨hwF.root_eq, (BatWB.bndW_inW_free rfl).trans hwF.inW_eq, hwF.St_eq, hwF.s_eq, hwF.heads_eq,
      hwF.e_eq⟩)
    (hsh := SolLatHeadsS.laterHeads_shape Lq cfg sJ0 o0 k)
    (V := VB laterV2 (cfg.pubAt sJ0).tags Lq h64 laterV2.w2 laterV2.w3 laterV2.w4 (hLwS Lq hL20).1
      (hLwS Lq hL20).2.1 (hLwS Lq hL20).2.2.1 (hLwS Lq hL20).2.2.2)
    (rW := rWB laterV2) (r3f := r3fB laterV2) (rBf := rBfB laterV2) (rMf := rMfB laterV2)
    (Acc := fun G' => RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
          (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
          (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
          (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
          (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
          (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G' ∧ ¬ FreshHitQ (guessTgtJ (fun _ => false) (KS)
        (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
        (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
        (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom)))
      (OC.runLog G' (runF (FS) (SS) ((aProj s0 A).bind (VF)) (chsW (WdG)))).2
      ∧ NoCollL (OC.runLog G' (runF (FS) (SS) ((aProj s0 A).bind (VF)) (chsW (WdG)))).2)
    (Bad := fun G' => evLaterG (laterChainR lrV2) cfg.key cfg.domain k.1
      (jcAtH (((BWS) k.1).atG cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) G') (fHS cfg sJ0) G') G')
    (Xo := fun _ => False) (hBad := fun _ hb => hb) (hF := fun G' hA hB _ => hF k G' hA.1 hA.2 hB)
    G ⟨hacc, hng, hnc⟩ hev
  rcases h with h | h | h
  · exact Or.inl h
  · exact h.elim
  · right
    rw [SBLs.b4SSw_hbiA] at h
    exact h


/-- The final window family at the ruling's per-kind block family, the block `.later` state `csLB` and skeleton
`skLB` (`ksJ7WP`'s). -/
local notation "WdK" => wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 (SBHs2.d0F b0) o0 s0 A nI)
  (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A
    (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
      (SBKr.csLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A)
      (SBKr.skLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A)
      (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A)))
  (SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0)

include hp hU in
/-- **THE WINDOW FIELD `hcLaterF` AT THE BLOCK READER AND THE PER-KIND FAMILY, on accepted runs** (module header):
`hcLaterF_SG` at `gBKS A` with the rung's public shape and the NTT size discharged; its one input is the provider. -/
theorem hcLaterF_BK
    (hF : ∀ k, BlkFactsSG Lq hL20 R cfg hp hdom h64 U hbij sJ0 b0 o0 s0 A hR nI (SBKr.xFB cfg)
      (SBKr.J0B Lq cfg U hbij sJ0) (SBKr.a₃FB cfg sJ0) (SBKr.labFB cfg) SBKr.nttB (SBKr.sB cfg sJ0)
      (SBKr.mwB cfg sJ0) (SBKr.tsLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR)
      (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A) k) :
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
        (OC.runLog G (runF (FS) (SS) ((aProj s0 A).bind (VF)) (chsW (WdK)))).2 →
      NoCollL (OC.runLog G (runF (FS) (SS) ((aProj s0 A).bind (VF)) (chsW (WdK)))).2 →
      evLaterG (laterChainR lrV2) cfg.key cfg.domain k.1
        (jcAtH (jb4At cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) (BWS) G k.1) (fHS cfg sJ0) G) G →
      evWin (FS) (SS) (WdK) (runP (aProj s0 A) (VF)) (chsW (WdK)) (.inr (k, .later)) G
        ∨ SWDry.XwFin Lq hL20 R cfg hp (hs_of_domS hdom) (hL_of_domS hdom hL20) h64 U sJ0 (SBHs2.d0F b0) o0 NRS NRS
          towerDom anchorDom planDom s0 A 7 69 551 (rsLat laterV2) (SWDry3.hW_S (cInS cfg) (gOS cfg))
          (SWDry3.hW64_S (cInS cfg) (gOS cfg)) nI (.inr (k, .later)) G :=
  hcLaterF_SG (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hp := hp) (hdom := hdom) (h64 := h64) (U := U)
    (hU := hU) (hbij := hbij) (hK := hK) (sJ0 := sJ0) (b0 := b0) (o0 := o0) (s0 := s0) (A := A) (hR := hR) (nI := nI)
    (xF := SBKr.xFB cfg) (J0 := SBKr.J0B Lq cfg U hbij sJ0) (a₃F := SBKr.a₃FB cfg sJ0) (labF := SBKr.labFB cfg) (nttLog := SBKr.nttB)
    (s := SBKr.sB cfg sJ0) (mw := SBKr.mwB cfg sJ0) (tsL := SBKr.tsLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR)
    (fun k => SBKr.p_B Lq cfg U hbij sJ0 A k) (fun k => SBKr.eF_B Lq cfg U hbij sJ0 A k)
    (fun k => SBKr.m2_B Lq cfg U hbij sJ0 A k) (fun k => by rw [SBKr.t_B Lq cfg U hbij sJ0 A k]; norm_num)
    (gB := RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A)
    (sHK := RedGk.sHKS cfg sJ0) (hkw := fun _ _ _ => rfl) (fun _ => rfl) hF

end AtS

section Plug

open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (budB)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr) (nI : ℕ) (hR : ShieldU1Run R)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **`BatOVP.ksJ7WP` with the census items at the block reader and `hcLaterF` from the provider** (module header). -/
noncomputable def ksJ7WPL :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI (h0 : o0.1.1 = []) hio
    (hF : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa) (k : Fin blocks),
      BlkFactsSG Lq hL20 R cfg hp hdom h64 U hbij sJ0 b0 o0 s0 A hR nI (SBKr.xFB cfg)
        (SBKr.J0B Lq cfg U hbij sJ0) (SBKr.a₃FB cfg sJ0) (SBKr.labFB cfg) SBKr.nttB (SBKr.sB cfg sJ0)
        (SBKr.mwB cfg sJ0) (SBKr.tsLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR)
        (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A) k)
    (hcMF hcScF hcRelF hcLkF :
      ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _) =>
  BatOVP.ksJ7WP Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 b0 o0 s0 nI hR hdom hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI h0 hio
    (fun _ A _ _ _ => SBKr.csLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A)
    (fun _ A _ _ _ => SBKr.skLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A)
    (fun qa A h1 hqa hA0 k => SBKs.hskL_S Lq hL20 cfg h64 U hbij sJ0 b0 o0 s0 hR (SBKr.xFB cfg)
      (SBKr.J0B Lq cfg U hbij sJ0) (SBKr.a₃FB cfg sJ0) (SBKr.labFB cfg) SBKr.nttB (SBKr.sB cfg sJ0)
      (SBKr.mwB cfg sJ0) (SBKr.tsLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR) qa A h1 hqa hA0 k)
    (fun qa A h1 hqa hA0 => SBKs.hpotL_S Lq hL20 cfg h64 U hbij hK sJ0 b0 o0 s0 hR (SBKr.xFB cfg)
      (SBKr.J0B Lq cfg U hbij sJ0) (SBKr.a₃FB cfg sJ0) (SBKr.labFB cfg) SBKr.nttB (SBKr.sB cfg sJ0)
      (SBKr.mwB cfg sJ0) (SBKr.tsLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR) qa A h1 hqa hA0)
    (fun qa A h1 hqa hA0 k => SBKr.hTl_B Lq hL20 cfg hdom h64 U hbij hK sJ0 b0 o0 s0 hR qa A h1 hqa hA0 k)
    (fun qa A h1 hqa hA0 k G hacc hng hnc hev => Or.imp_right Or.inl
      (hcLaterF_BK Lq hL20 R cfg hp hdom h64 U hU hbij hK sJ0 b0 o0 s0 A hR nI (hF qa A h1 hqa hA0) k G hacc hng hnc
        hev))
    hcMF hcScF hcRelF hcLkF

end Plug

/-- **`ksJ7WP` with the census items and `hcLaterF` supplied at the block reader** (the statement of `ksJ7WPL`). -/
theorem ksSUVJ7WPL : type_of% @ksJ7WPL := @ksJ7WPL


/-! ## Non-vacuity -/

/-- `SBKr`'s (the block rung's mask-sum label is the block's; failure control: it is not the census rung's). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBKr.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBKr.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBKlP
