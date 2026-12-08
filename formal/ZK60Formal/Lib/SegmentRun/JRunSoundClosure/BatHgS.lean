/-
D108, the S bundle's window system (the J7 instance lane), `FstBatS`'s `hTow` at S, part 13: **`BatTwH.towHd_SX`
with EVERY run premise discharged**: the head-count prefix `hg` (`BatHgG.hg_termSW`), the window constants `h64W`,
the opening key `hks` and the default source `hd0`, at S's public choices.

At the PIN (`kr = 7`, `m2 = 69`, `wB = 551`, `lat = SWTwB.rsLat laterV2`), S's window constants `cIn := SWSdP.cInS
cfg`, `gO := SWSdP.gOS cfg`, keys `Ks := ForestJT.KsT cfg.key kO` (`kO` the public block key), the steps
`stepsF (fun _ => false) Ks Lq (offS kO cIn gO) (WfS cIn gO 7 69 551 lat) (SWDry3.hW_S ..) (SWDry3.hW64_S ..)`, one
head and one item first (`sHd = sEnt = 1`), head count `mHS P = 581`, item cap `BatHgG.nHS P = 1199`, and
`d0 := SBHs2.d0F b0`:

* **`gk7`**: `(jSegS ..).G.k = 7` (from `RDTw.first_numS`);
* **`h64W_S`**: `cIn + 28366 + gO + (G.k + 1 + 69) < 2^64` at S (`cIn ≤ 602`, `gO = 708`);
* **`stepsF_congr`**: the window steps depend only on the width function;
* **`towHd_SXF`**: `∃ pk, cfg.key = some pk ∧ ∀ tgt pt gens, TowVR … → TowHd …` at those objects, for every trace
  `T : TrGS ..`, every accepted block run `hw`, its source `hsc`, and any `key`.

`hks` is `Or.inr rfl` (the opening key is `K_open`, a member of `KsT`); `h64W` is a public fact of S's constants;
`hd0` is `SBHs2.d0F_hd0`. Remaining premises: the standing public choices `h0` (`o0.1.1 = []`), `hs`, `hL`, `hhf`,
`hL64`; the acceptance `hw` and `hsc` are run facts. None carries a conclusion. No probability bound; the constant
does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): S's first geometry has `G.k = 7`; failure control: it is not `8`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTwH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHgG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWDry3
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDTw
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatHgS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR firstBlockR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP decodeTower)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JTower (JHd)
open ZK60.Lib.SegmentRun.JTower (idxCnt)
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
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc (oRC expS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (mHS loGS hiGS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (gHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (rungHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (TowHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)

open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHgG (nHS)

/-! ## 1. S's public window facts -/

/-- **S's first geometry has `G.k = 7`** (module header). -/
theorem gk7 (key : Option Dig) (kO : Dig) (n cnt m2 wB : ℕ) : (jSegS key kO n cnt m2 wB).G.k = 7 := by
  have h := RDTw.first_numS kO n
  have hc : (blockFirstGeometry kO n).a.checks = 275 := rfl
  rw [hc] at h
  show (blockFirstGeometry kO n).k = 7
  omega

/-- **`h64W` at S's window constants** (module header). -/
theorem h64W_S {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (key : Option Dig) (kO : Dig) (n cnt : ℕ) :
    cInS cfg + 28366 + gOS cfg + ((jSegS key kO n cnt 69 551).G.k + 1 + 69) < 2 ^ 64 := by
  have h1 := OutPadS.part_sq_le _ (OutPadS.hpsDS cfg)
  rw [SBHs2.pDS_len] at h1
  have h1' : cInS cfg ≤ 602 := h1
  have h2 : gOS cfg = 708 := PfVS.pOS_sq cfg
  rw [gk7, h2]
  have e : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  omega

/-- **The window steps depend only on the width function** (module header). -/
theorem stepsF_congr (Rr : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ)
    (off : Option Dig → UInt64) (W1 W2 : UInt64 → ℕ) (h1 : ∀ k, 0 < W1 k) (h1' : ∀ k, W1 k ≤ 2 ^ 64)
    (h2 : ∀ k, 0 < W2 k) (h2' : ∀ k, W2 k ≤ 2 ^ 64) (e : W1 = W2) :
    stepsF Rr Ks L off W1 h1 h1' = stepsF Rr Ks L off W2 h2 h2' := by
  subst e
  rfl

/-! ## 2. `towHd_SX` with every run premise discharged -/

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

include hhf in
/-- **`FstBatS`'S `hTow` AT S ON EVERY TRACE, EVERY RUN PREMISE DISCHARGED** (module header). -/
theorem towHd_SXF (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (T : TrGS Lq hL20 cfg sJ Pr G) (k : ℕ) (hk : k < blocks)
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k).jp with first := fHS cfg sJ (liftH G) } k
      (hdrLenS cfg sJ k) G ((BW k).A.run G) bga rs acc)
    (sc : BlockSrc) (hsc : (BW k).jp.srcEval acc.claims.a acc.claims.h (BW k).jp.P.logupSumClaim = some sc)
    (pv : Dig × Dig × Dig) (dfl : FirstRungP) (key : Option Dig) :
    ∃ pk : Dig, cfg.key = some pk ∧
    ∀ tgt pt gens, TowVR lrV2 (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (cfg.pubAt sJ).tags (PSk k)
        (oRC ((BW k).A.run G) acc pv sc (exS G) dfl) pk tgt pt gens →
      TowHd (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
        (oRC ((BW k).A.run G) acc pv sc (exS G) dfl) pk (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey)
        (offS (PSk k).kOpen (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
        (rungHdG (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey)
          (stepsF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq (offS (PSk k).kOpen (cInS cfg) (gOS cfg))
            (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
            (SWDry3.hW64_S (cInS cfg) (gOS cfg)))
          (PSk k).kOpen (Or.inr rfl)
          (fun c => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)
            (c + offS (PSk k).kOpen (cInS cfg) (gOS cfg) (some (PSk k).kOpen))) 1 1 (nHS (PSk k))
          (mHS (PSk k)) key (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k
          ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G))
        tgt pt gens := by
  have e7 : (PSk k).G.k = 7 := gk7 _ _ _ _ _ _
  have hWG : ∀ c, 0 < WfS (cInS cfg) (gOS cfg) (PSk k).G.k 69 551 (rsLat laterV2) c := by
    rw [e7]
    exact SWDry3.hW_S _ _
  have hW64G : ∀ c, WfS (cInS cfg) (gOS cfg) (PSk k).G.k 69 551 (rsLat laterV2) c ≤ 2 ^ 64 := by
    rw [e7]
    exact SWDry3.hW64_S _ _
  have hS : stepsF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq (offS (PSk k).kOpen (cInS cfg) (gOS cfg))
      (WfS (cInS cfg) (gOS cfg) (PSk k).G.k 69 551 (rsLat laterV2)) hWG hW64G
      = stepsF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq (offS (PSk k).kOpen (cInS cfg) (gOS cfg))
        (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
        (SWDry3.hW64_S (cInS cfg) (gOS cfg)) :=
    stepsF_congr _ _ _ _ _ _ _ _ _ _ (by rw [e7])
  have h64W := h64W_S cfg cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k)
  -- the run conjuncts at the acceptance
  obtain ⟨sc', -, hsc', hfS, -, hwT, pk, hpk, hsq, hdecR, hwB, -⟩ :=
    RDRc.runC_S Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 hL20 hL64
      (SBHs2.d0F_hd0 b0) h0 k hk
      G (laterChainR lrV2) hs hL bga rs acc hw 69 pv dfl
  have hss : sc' = sc := Option.some.inj (hsc'.symm.trans hsc)
  subst hss
  -- the header identification and the tower at the trace's block run
  obtain ⟨hS1, hS2, hS3, haR, hhR⟩ := BatSrcS.hdrT_S Lq hL20 cfg hhf sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE
    XE4 Rm
    ioIn ioOut msX h64 hL2 e2 G T k hk (laterChainR lrV2) (fHS cfg sJ (liftH G)) bga rs acc hw sc' hsc pv (exS G) dfl
  obtain ⟨hfr, htv, ⟨fp, tail, hdT, hdD⟩, r, hr⟩ := BatTwT.tow_runG G (jpS cfg sJ) (laterChainR lrV2 (liftH G))
    (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt sJ))
    _ _ _ k _ _ _ _ (T.blk k hk)
  have hout := BatSrcS.out_S Lq hL20 cfg hhf sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn
    ioOut msX h64 hL2 e2 G
    T k hk
  have hjo : ((BW k).A.run G).1.2 = some (T.blk k hk).proof := by
    rw [hout]
    exact hfr
  -- the decoded first rung is the header's
  have hdec : ∀ fp' tail', decodeTower (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later
      ((exS G) (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).aRoot (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).hRoot)
      (T.blk k hk).proof = some (fp', tail') → fp' = (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).rung :=
    fun fp' tail' h => hdecR _ hjo fp' tail' h
  have hfS' : (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ)).fH (liftH G) (T.blk k hk).sc.1
      = firstBlockR lrV2 (liftH G) (cfg.pubAt sJ).tags (PSk k).G (PSk k).kOpen (cfg.pubAt sJ).nttLog (PSk k).z
        (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).src (exS G) := by
    rw [hS1]
    exact hfS
  rw [hfS', haR, hhR] at hdD
  rw [hfS', hS2, hS3, haR, hhR] at htv
  have hd1 : fp = (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).rung := hdec fp tail hdD
  -- the transcript
  have htM : (T.blk k hk).tM = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain (PSk k).key)
      (Link.stpsOps (ZK60.J.Blk.vSJ (SBHs2.prMS cfg sJ k hk (BW k).jp rfl)
        (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).jo)) := by
    show (T.blk k hk).tM = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) ((BW k).A.run G)))
    rw [hout, BatOp.vSJ_recS cfg sJ (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) k rfl rfl rfl rfl]
    exact BatTwT.tM_traceG (rtSJ Lq hL20 cfg hhf (Pr.run G).1) (fun _ => 23) (jpS_hM cfg sJ) (jpS_hgeom cfg sJ)
      (fun G' k raw b p fr fin h => sRS_hdecS cfg (icsDS hL20 cfg) sJ (Pr.run G).1 G' k raw b p fr fin h) T k hk
  -- the cap
  have hcap : (T.blk k hk).sc.2.1.length + (T.blk k hk).sc.2.2.length ≤ nBS cfg sJ k := by
    rw [hS2, hS3, ← hwT, BatSI.jSegS_wT, SBHs2.nBS_c]
    norm_num
  have hchk : (PSk k).G.a.checks = 275 :=
    (BatPin.gfS_nums (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).2.2.1
  have hm2 : (PSk k).m2 = idxCnt (PSk k).G.a.checks (PSk k).G.a.checks := by
    rw [hchk, BatTwH.idx69]
    rfl
  -- the head-count prefix
  have hgG := BatHgG.hg_termSW cfg sJ (cntBS cfg k) 69 551 G (KsT cfg.key (cfg.pubAt sJ).blockKey)
    (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (Oo := _) hL20 hL64 (cInS cfg) (gOS cfg) (rsLat laterV2) hWG hW64G h64W
    (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) pk (Or.inr rfl) k
    ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G) (nBS cfg sJ) (T.blk k hk).fr
    (T.blk k hk).sc (T.blk k hk).tM
    (BatPr.recT_SE2 Lq hL20 cfg hhf sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP G Pr T k hk) hcap (fp, tail) hdT hd1
    r hr haR hhR hS1 hS2 hS3 htM hwT hpk hsq hm2 hwB (laterChainR lrV2 (liftH G)) (exS G) (T.blk k hk).proof _ hdec htv
  rw [hS] at hgG
  have h := BatTwH.towHd_SX Lq hL20 cfg hhf sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX
    h64 hL2 e2 hL64 (SBHs2.d0F_hd0 b0) h0 hs hL G T k hk nE kO nT dT dA dP bga rs acc hw sc' hsc pv dfl (cInS cfg)
    (gOS cfg) (rsLat laterV2) h64W (KsT cfg.key (cfg.pubAt sJ).blockKey) _ (Or.inr rfl) 1 1 (nHS (PSk k)) key hgG
  rw [e7] at h
  exact h

end AtS

/-! ## Non-vacuity -/

/-- S's first geometry's row variables (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = (jSegS none zeroDig 0 0 69 551).G.k
  honestAccepts n := n = 7 ∧ n ≠ 8

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, gk7 none zeroDig 0 0 69 551, by rw [gk7]; decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatHgS
