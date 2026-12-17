/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlP.BlkFactsSG`), part 7 (at S): **the provider's first
rung replays at the tower parent `cxJ`**. On an accepted block run, a pinned hand-off `PinB .. b2 w2Root tail`'s batch
`b2` is the first rung's replay `firstBlockReplayR lrV2 ..` at the run header `o := oRC ..`, at the parent `cxJ ..`
(the tower chain's anchor) and the bind's draws, and `w2Root = o.rung.w2Root`. No trace is needed: the pin binds on
the transcript after `vSJ` (`SBPnB.pinB_hand`), so `bind_parent` and `context_ctx` apply as in `BatRA.acc_of_tvR`.

* **`acc_pinB`**: the module header's statement, with the tower key `pk` (`(PSk k).key = some pk`).

This is `SBFvB.lfv_fbR`'s replay premise at the block, at the values the record (`SBPnB.pinB_rec`) is made of.
Premises: `RDRc.runC_S`'s (the standing public choices, the accepted block run) and the pin. None carries a
conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBPnB`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPnB
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBAcB

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR firstBlockR firstBlockReplayR replayR verifyBaseR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP decodeTower LaterTail Batch firstOpeningProfile
  bindBlock context)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.HonestShield (KeySep)
open ZK60.Lib.SegmentRun.JTower (JHd JSegP idxCnt bind_parent context_ctx anchorPre)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG towerVerifyG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sIS sJTS aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (rtSJ vOCS hdrLenS nBS fHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGtS (TrGS gate_SE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc (oRC expS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (mHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS hok_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towStps towPre abOnly_towPre)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (cxJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcBindBlockOC jcBindBlockOC_run)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCp (PinR)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lStps)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd (bStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLwP (PinB)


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

include hL20 in
/-- **THE PROVIDER'S FIRST RUNG REPLAYS AT `cxJ`** (module header). -/
theorem acc_pinB (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (k : ℕ) (hk : k < blocks)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k).jp with first := fHS cfg sJ (liftH G) } k
      (hdrLenS cfg sJ k) G ((BW k).A.run G) bga rs acc)
    (sc : BlockSrc) (hsc : (BW k).jp.srcEval acc.claims.a acc.claims.h (BW k).jp.P.logupSumClaim = some sc)
    (pv : Dig × Dig × Dig) (dfl : FirstRungP) (w2Root : Dig) (b2 : Batch) (tail : LaterTail)
    (hPin : PinB cfg.key cfg.domain { (BW k).jp with first := fHS cfg sJ (liftH G) } (BW k).A G b2 w2Root tail) :
    ∃ (pk : Dig) (ws : List Fp2), (PSk k).key = some pk
      ∧ firstBlockReplayR lrV2 (liftH G) (cfg.pubAt sJ).tags (PSk k).G (PSk k).kOpen (cfg.pubAt sJ).nttLog (PSk k).z
          (oRC ((BW k).A.run G) acc pv sc (exS G) dfl).src
          (cxJ (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
            (oRC ((BW k).A.run G) acc pv sc (exS G) dfl) pk)
          ws (oRC ((BW k).A.run G) acc pv sc (exS G) dfl).aRoot (oRC ((BW k).A.run G) acc pv sc (exS G) dfl).hRoot
          (oRC ((BW k).A.run G) acc pv sc (exS G) dfl).rung = some b2
      ∧ w2Root = (oRC ((BW k).A.run G) acc pv sc (exS G) dfl).rung.w2Root := by
  obtain ⟨sc', -, hsc', hfS, hsl1, hwT, pk, hpk, hsq, hdecR, -, -⟩ :=
    RDRc.runC_S Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 hL20 hL64
      (SBHs2.d0F_hd0 b0) h0 k hk G (laterChainR lrV2) hs hL bga rs acc hw 69 pv dfl
  have hss : sc' = sc := Option.some.inj (hsc'.symm.trans hsc)
  subst hss
  obtain ⟨bytesP, fpP, tbP, parentP, wsP, hbP, hdP, hbdP, hrpP, hw2P⟩ :=
    SBPnB.pinB_hand (laterChainR lrV2) cfg.key cfg.domain (BW k).jp (fHS cfg sJ (liftH G)) k (hdrLenS cfg sJ k)
      (BW k).A G bga rs acc (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) lrV2 (SBHs2.prS_hPm cfg sJ k hk (BW k).jp rfl)
      hsl1 sc' hsc' hw b2 w2Root tail hPin
  rw [hfS] at hdP hrpP hw2P
  have hfp : fpP = (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).rung := hdecR bytesP hbP fpP tail hdP
  subst hfp
  have hpar := bind_parent (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
    (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) _ rfl hwT pk hpk (PSk k).zB tbP parentP wsP hbdP hsq
  have hrp' : firstBlockReplayR lrV2 (liftH G) (cfg.pubAt sJ).tags (PSk k).G (PSk k).kOpen (cfg.pubAt sJ).nttLog
      (PSk k).z (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).src
      (context (liftH G) (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).kOpen
        (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later parentP)
      wsP (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).aRoot (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).hRoot
      (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).rung = some b2 := hrpP
  obtain ⟨hkO, hGg, -, -⟩ := BatSG.jSegS_cfg cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) 69 551
  rw [hkO, hGg, hpar, context_ctx (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
    (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) (anchorPre (liftH G) (PSk k).kOpen pk)] at hrp'
  exact ⟨pk, wsP, hpk, hrp', hw2P⟩

end AtS

/-! ## Non-vacuity -/

/-- `SBPnB`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBPnB.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBPnB.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBAcB
