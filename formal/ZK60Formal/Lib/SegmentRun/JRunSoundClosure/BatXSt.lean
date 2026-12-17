/-
D108, the S bundle's window system (the J7 instance lane), ruling on FINDING J7-s53, option (a), part 6: **`FstBatS` AT S
AT THE FINAL PASS WITH THE BIND WINDOW ENDED AT THE DRAWS, `FstMsg` DISCHARGED** (`hBatX`'s conclusion), for every
prover `Pr` (so for every adversary `A`, at `Pr := aProj s0 A`), at the run prover `runP Pr (vOCSE2 ..)`.

* **`fstBatS_St`**: twin of `BatXOt.fstBatS_S` at the bind window `BatTk.hdBFt` (cap `nBtS = aM + 275`), the header
  conjuncts from `BatTk.fstHdr_SAt` (bind heads EXACTLY `nHeads (Z ++ (bindAb o ++ [.sq 156]))`, rest `[]`), the
  fuel bound `hfB : nBtS + 1 ≤ f`, and the message conjuncts from `BatMsP.msgPass_S` at `iP = 0`, `iA = 1`,
  `lbl = keyBytes (some K_open) ++ "b6b-native-rung-parent"`. The premise `hMsg` of `fstBatS_S` is gone.

Named premises: run facts (`hw`, `hW2`, `hsc`, `T`), public choices, the window pins `hhdF`, `hhdB`, `hrtF`, `hrtB`,
`hwin`, the plan / anchor roots `hcP`, `hcA` (facts of S's window system), the fuel bound `hfB` (public constants)
and `hnE` (the complement of the first-rung event, as in `fstBatS_S`). None carries a conclusion. No probability
bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatMsP`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatMsP
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatXSt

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSF (FstBatS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLw (W2GoodAS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (TowHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (rungHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (FirstExpandOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatXOt (FstMsg fstIn_S2 opBk_vOCSE2 items_ge_nHeads hdBS_items_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.B6b.TowerExec (keyBytes)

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

include hhf in
/-- **`FstBatS` AT S AT THE FINAL PASS, BIND WINDOW ENDED AT THE DRAWS, NO MESSAGE PREMISE** (module header). -/
theorem fstBatS_St (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (T : TrGS Lq hL20 cfg sJ Pr G) (k : Fin blocks)
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k.1).jp with first := fHS cfg sJ (liftH G) } k.1
      (hdrLenS cfg sJ k.1) G ((BW k.1).A.run G) bga rs acc)
    (hW2 : (BW k.1).W2Good G)
    (sc : BlockSrc) (hsc : (BW k.1).jp.srcEval acc.claims.a acc.claims.h (BW k.1).jp.P.logupSumClaim = some sc)
    (pv : Dig × Dig × Dig) (dfl : FirstRungP) (key : Option Dig)
    {ι : Type} (st : ι → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wd : Wins JWin5 ι (ItF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq) (QB Lq) Dig OutS)
    (chs : OutS → List (ι × List (ItF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq)))
    (hwin : ∀ w o', ∃ hd, (Wd.root w, hd) ∈ chs o' ∧ Wd.heads w o' <+: hd)
    (hhdF : Wd.heads (.inr (k, .first))
      = hdwF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS
          (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (PSk k.1).kOpen (Or.inr rfl) key
          (nHS (PSk k.1)) (mHS (PSk k.1)) (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k)
    (hhdB : Wd.heads (.inr (k, .bind))
      = BatTk.hdBFt (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg))
          WS (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
          (fun j => sHdBS cfg sJ j.1) (fun j => eBS cfg sJ j.1) (fun j => BatTk.nBtS cfg sJ j.1) k)
    (hrtF : ∃ hLT : (startMsg (ascii firstOpeningProfile)).length ≤ Lq,
      st (Wd.root (.inr (k, .first))) = (some (PSk k.1).kOpen, ⟨startMsg (ascii firstOpeningProfile), hLT⟩))
    (hrtB : st (Wd.root (.inr (k, .bind))) = ((PSk k.1).key, ⟨startMsg cfg.domain, hL⟩))
    (rA rH : ℕ) (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH)
    (hLa : 32 + 8 * (PSk k.1).G.a.lanes ≤ Lq) (hLh : 32 + 8 * (PSk k.1).G.h.lanes ≤ Lq)
    (hnE : ¬ EvFirstAHS (cfg.pubAt sJ).tags Lq h64 (absDigC (chainEncB (PSk k.1).key cfg.domain hs Lq hL))
      (PSk k.1).G.a.lanes (PSk k.1).G.h.lanes hLa hLh (BW k.1).A (fun o' => o'.2.aRoot) (fun o' => o'.2.hRoot)
      (firstVJS (cfg.pubAt sJ).tags Lq h64 (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later
        (expS (L := Lq) (cfg.pubAt sJ).tags (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog))
        (PSk k.1).G.a.checks (PSk k.1).G.a.lanes (PSk k.1).G.h.lanes hLa hLh (PSk k.1).G.a.codeLog
        (PSk k.1).G.h.codeLog) G)
    (cA cP : ι) (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ Lq)
    (hcP : st cP = (some (PSk k.1).kOpen, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ Lq)
    (hcA : st cA = (some (PSk k.1).kOpen, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (f : ℕ) (hfB : BatTk.nBtS cfg sJ k.1 + 1 ≤ f) :
    FstBatS U (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) st hinj hst WS
      (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.domain hs hL BW k
      (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1) (cfg.pubAt sJ).tags h64 laterV2.w2.role
      laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows laterV2.w2.lanes hL2
      (encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) e2 (rowBits laterV2.w2.rowVars)
      (ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) rA rH (a₁S cfg sJ k.1) (laterChainR lrV2) hLa hLh Wd
      (.inr (k, .bind)) (runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) chs 0 1 f 10 (a₃S (PSk k.1))
      (keyBytes (some (PSk k.1).kOpen) ++ ascii "b6b-native-rung-parent") G := by
  have hAr : ((runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP))).run G = (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G :=
    BatXIn.runP_run _ _ _
  have hMsg := BatMsP.msgPass_S Lq hL20 cfg hhf sJ decOut b0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2
    e2 hL64 h0 hs hL G T k nE kO nT dT dA dP bga rs acc hw sc hsc pv dfl key st hinj hst Wd chs
    hhdF hhdB hrtB cA cP hLP hcP hLA hcA f (le_trans (by unfold BatTk.nBtS; omega) hfB)
  -- the run conjuncts at the acceptance (`n2J`)
  obtain ⟨sc', -, hsc', -, -, -, -, -, -, -, -, hn2⟩ :=
    RDRc.runC_S Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 hL20 hL64
      (SBHs2.d0F_hd0 b0) h0 k.1 k.2 G (laterChainR lrV2) hs hL bga rs acc hw 69 pv dfl
  have hss : sc' = sc := Option.some.inj (hsc'.symm.trans hsc)
  subst hss
  -- the acceptance conjuncts (`BatXIn.fstIn_S`)
  have hhdF' : Wd.heads (.inr (k, .first)) (((runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP))).run G)
      = RungGJ.rungHdG (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey)
          (stepsF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq
            (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS (SWDry3.hW_S (cInS cfg) (gOS cfg))
            (SWDry3.hW64_S (cInS cfg) (gOS cfg)))
          (PSk k.1).kOpen (Or.inr rfl)
          (fun c => WS (c + offS (PSk k.1).kOpen (cInS cfg) (gOS cfg) (some (PSk k.1).kOpen))) 1 1 (nHS (PSk k.1))
          (mHS (PSk k.1)) key (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k.1
          ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G) := by
    rw [hhdF, hAr]
    rfl
  have hIn := fstIn_S2 Lq hL20 cfg hhf sJ decOut b0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
    hL64 h0 hs hL G T k nE kO nT dT dA dP bga rs acc hw hW2 sc' hsc pv dfl key st Wd (runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) hhdF' hrtF rA rH hrA hrH hLa
    hLh hnE
  -- the header and the bind heads at `Z` (`RDFz.fstHdr_SA` at the first-rung variant of block `k`)
  have hAF : (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).A.run G
      = fOutT o0 k.1 ((vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run G)).run G) := by
    rw [RDJp.bi4F_A]
    exact SBLs.b4SSw_run Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
      k.1 G
  have hop : opBk k (((runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP))).run G) = ((vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run G)).run G).1.2.1.getD k.1 [] := by
    rw [hAr]
    exact opBk_vOCSE2 Lq cfg sJ decOut o0 (SBHs2.d0F b0) nE kO nT dT dA dP (Pr.run G) G k
  obtain ⟨hcs1, hcs2, hcs3, -, -⟩ := BatHdS.constsS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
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
  obtain ⟨hi0, -, -, -, -, -, Z, hZ, hok, hZv0⟩ := BatTk.fstHdr_SAt Lq cfg sJ decOut (SBHs2.d0F b0) o0
    (KsT cfg.key (cfg.pubAt sJ).blockKey) (gOS cfg) 7 69 551 (rsLat laterV2) (PSk k.1).kOpen
    (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
    (BatWX.hkeyS cfg sJ) (opBk k) (BatTk.nBtS cfg sJ k.1) (sHdBS cfg sJ k.1) (eBS cfg sJ k.1) (BatTk.nBtS cfg sJ k.1)
    (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))) Wd (.inr (k, .bind)) (runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) G hL20 hL64 (SBHs2.d0F_hd0 b0) h0 k.1 k.2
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
    (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl) (BatXIn.oRC_jo _ _ _ _ _ _)
    (BatXIn.oRC_aR _ _ _ _ _ _).symm (BatXIn.oRC_hR _ _ _ _ _ _).symm (BatXIn.oRC_va _ _ _ _ _ _).symm
    (BatXIn.oRC_vh _ _ _ _ _ _).symm
  have hA := BatHdS.aMS_eq cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
    (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
  have hb : a₁S cfg sJ k.1 = (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
      (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
        (fHS cfg sJ (liftH G)))).aM + 2 * 23 + 73 := by
    rw [hA]
    unfold a₁S
    omega
  have hS1 : (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl).S = 23 := rfl
  have hS2 : (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
      (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
        (fHS cfg sJ (liftH G)))).S = 23 := rfl
  have hi0' : i0J (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl)
      = a₁S cfg sJ k.1 :=
    (RDJp.i0J_congr (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
      (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
        (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
          (fHS cfg sJ (liftH G))))
      (RDJp.bi4F_P (BW k.1) (fHS cfg sJ (liftH G))).symm (RDJp.bi4F_srcA (BW k.1) (fHS cfg sJ (liftH G))).symm
      (RDJp.bi4F_srcH (BW k.1) (fHS cfg sJ (liftH G))).symm (hS1.trans hS2.symm)
      (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl)).trans (hi0.trans hb.symm)
  have hZ' : Link.stpsOps Z = Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
      (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl).jo) :=
    hZ.trans (congrArg Link.stpsOps (RDJp.vSJ_congr (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
      (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
        (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
          (fHS cfg sJ (liftH G))))
      (RDJp.bi4F_P (BW k.1) (fHS cfg sJ (liftH G))).symm (RDJp.bi4F_srcA (BW k.1) (fHS cfg sJ (liftH G))).symm
      (RDJp.bi4F_srcH (BW k.1) (fHS cfg sJ (liftH G))).symm (hS1.trans hS2.symm)
      (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl).jo).symm)
  have hZv : (Wd.heads (.inr (k, .bind)) (((runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP))).run G)).map Subtype.val
      = ZK60.Lib.SegmentRun.JTower.nHeads (fun _ => false) Lq cfg.key 0
        (Z ++ (ZK60.Lib.SegmentRun.JTower.bindAb (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl) ++ [.sq 156])) ++ [] := by
    rw [List.append_nil]
    exact hZv0
  -- the fits of the run through `M` and the bind (as in `BatXIn.fstIn_S`)
  have hF := BatXIn.hfit1_G Lq cfg sJ decOut (SBHs2.d0F b0) o0 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))) G hL20 hL64
    (SBHs2.d0F_hd0 b0) h0 k.1 k.2 (Pr.run G) hAF
    (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsA_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsH_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsE_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (laterChainR lrV2) hs hL bga rs acc hw sc' pv (exS G) dfl cfg.key
  rw [RDJp.bi4F_A (BW k.1) (fHS cfg sJ (liftH G))] at hF
  have hcnt := items_ge_nHeads (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq
    (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS (SWDry3.hW_S (cInS cfg) (gOS cfg))
    (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key _ _ [] _ (BatZB.opsZ_app _ _ Z _ hZ) hZv hok
    (fun it hit => hF it (by rw [BatXIn.oRC_jo] at hit; exact hit))
  have hcnt2 := (len_ops_bind (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
      (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
        (fHS cfg sJ (liftH G)))) (PSk k.1)
    (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl)).symm.trans_le hcnt
  rw [hi0, ← hb] at hcnt2
  -- assemble
  unfold FstBatS
  refine ⟨oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl, hi0', rfl, ?_, hwin _ _, hrtB, ⟨Z, [], hZ', hok, hZv⟩, ?_, ?_,
    hMsg.1, hMsg.2, (BatSG.jSegS_geo cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k.1) 69 551).1,
    hIn⟩
  · unfold a₃S
    rw [hn2]
    rfl
  · refine ⟨a₁S cfg sJ k.1, le_of_eq hi0'.symm, ?_, ?_, ?_⟩
    · show hdrLenS cfg sJ k.1 < a₁S cfg sJ k.1
      unfold a₁S aMS
      omega
    · show hdrLenS cfg sJ k.1 + 10 < a₁S cfg sJ k.1
      unfold a₁S aMS
      omega
    · exact le_trans (Nat.le_add_right _ _) hcnt2
  · rw [hhdB]
    unfold BatTk.hdBFt
    exact (Nat.add_le_add_right (hdBS_items_le _ _ _ _ _ _ _ _ _ _ _ _ _ _) 1).trans hfB

end AtS

/-! ## Non-vacuity -/

/-- `BatMsP`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatMsP.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatMsP.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatXSt
