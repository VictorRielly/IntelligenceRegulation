/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlP.BlkFactsSG`), the record, part 3 (at S): **on every
trace of S's recording pass, block `k`'s record at the final pass `vOCSE2` is the tower chain's steps, then the three
later rungs' operations**, at the accepted block run's own values.

* `keySepB`: every tower role tag of S's public instance is separated from `some K_open` (the pinned keys,
  `JDeployedConfigS.hkeys`, decided on the literals);
* `towStps_len`: the tower chain has `mHS P` steps when the rung has `G.k` fold rounds and `wB = 1 + 2·|cols|`;
* **`recS_split`**: for every trace `T : TrGS ..` and every accepted block run (`hw`, `hsc`, as in
  `BatHgS.towHd_SXF`), there are `pk`, a `TowVR lrV2` triple `(tgt, pt, gens)`, the decoded tail, the first rung's
  batch `b2` and the later values `b3 b4 pt2 pt3 gens2 gens3 term` such that: the tower steps `Zp := towStps (PSk k)
  o (cxJ ..) tgt pt gens` are whole steps under S's rule from counter `0`, `581` steps, `1199` operations; `b2.tr`
  is `Zp`'s transcript from the tower start `newKeyed firstOpeningProfile (some K_open)`; the trace's tower bytes
  decode to `(o.rung, tail)`; the later rungs meet `replayR`, `verifyBaseR` and `PinR` at W2 root `o.rung.w2Root`;
  and block `k`'s record at `vOCSE2` is `stpsOps Zp ++ (lStps W2 ++ (lStps W3 ++ bStps))`.

This is `SBLhS.chainL_S`'s `hrec` (with `Zp`, `hZp`, `hZo`, `hokp`; `lStps` begins with `lPre`). Premises: the
standing public choices and the run facts of `towHd_SXF`. None carries a conclusion. No probability bound; the
constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatHgS`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRsB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHgS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTwR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPe
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NoTrJk
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRsS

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

/-! ## 1. Public facts -/

/-- **Every tower role tag of S's public instance is separated from `some K_open`** (pinned keys). -/
theorem keySepB {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (s : ClsStmt Hdr) : ∀ r, KeySep ((cfg.pubAt s).tags r) (some (cfg.pubAt s).blockKey) := by
  have h : ∀ r, KeySep (cfg.P₀.towerTags r) (some cfg.P₀.blockKey) := by
    rw [cfg.hkeys.towerTags, cfg.hkeys.blockKey]
    intro r
    cases r <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  exact h

/-- **The tower chain has `mHS P` steps.** -/
theorem towStps_len (P : JSegP) (o : JHd) (cx : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (hkr : o.rung.fold.rounds.length = P.G.k) (hgl : gens.length = o.rung.cols.length)
    (hwB : P.wB = 1 + 2 * o.rung.cols.length) :
    (towStps P o cx tgt pt gens).length = mHS P := by
  have h9 : (towPre P o cx).length = 9 := by
    rw [← ZK60.Lib.SegmentRun.JTower.len_ops_ab _ (abOnly_towPre P o cx)]
    exact BatTwA.len_towPre P o cx
  unfold towStps mHS
  simp only [List.length_append, h9, ZK60.Lib.SegmentRun.JTower.s2, List.length_cons,
    ZK60.Lib.SegmentRun.JTower.foldStps_length, ZK60.Lib.SegmentRun.JTower.foldAb, List.length_map, hkr,
    List.length_nil, ZK60.Lib.SegmentRun.JTower.t3Stps_length, ZK60.Lib.SegmentRun.JTower.batStps]
  omega

/-! ## 2. The record at S on every trace -/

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
/-- **BLOCK `k`'S RECORD AT THE FINAL PASS ON EVERY TRACE: THE TOWER STEPS, THEN THE LATER RUNGS** (module header). -/
theorem recS_split (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (T : TrGS Lq hL20 cfg sJ Pr G) (k : ℕ) (hk : k < blocks)
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k).jp with first := fHS cfg sJ (liftH G) } k
      (hdrLenS cfg sJ k) G ((BW k).A.run G) bga rs acc)
    (sc : BlockSrc) (hsc : (BW k).jp.srcEval acc.claims.a acc.claims.h (BW k).jp.P.logupSumClaim = some sc)
    (pv : Dig × Dig × Dig) (dfl : FirstRungP) :
    ∃ (pk : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (tail : LaterTail) (b2 b3 b4 : Batch) (pt2 pt3 : Fp2)
      (gens2 gens3 : List (ℕ × Fp2 × Fp2)) (term : Tr),
      TowVR lrV2 (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (cfg.pubAt sJ).tags (PSk k)
        (oRC ((BW k).A.run G) acc pv sc (exS G) dfl) pk tgt pt gens
      ∧ (towStps (PSk k) (oRC ((BW k).A.run G) acc pv sc (exS G) dfl)
          (cxJ (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
            (oRC ((BW k).A.run G) acc pv sc (exS G) dfl) pk) tgt pt gens).length = 581
      ∧ (Link.stpsOps (towStps (PSk k) (oRC ((BW k).A.run G) acc pv sc (exS G) dfl)
          (cxJ (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
            (oRC ((BW k).A.run G) acc pv sc (exS G) dfl) pk) tgt pt gens)).length = 1199
      ∧ Link.StpOK (fun c => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)
          (c + offS (PSk k).kOpen (cInS cfg) (gOS cfg) (some (PSk k).kOpen))) 0
          (towStps (PSk k) (oRC ((BW k).A.run G) acc pv sc (exS G) dfl)
            (cxJ (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
              (oRC ((BW k).A.run G) acc pv sc (exS G) dfl) pk) tgt pt gens)
      ∧ b2.tr = runOps (liftH G) (Tr.newKeyed (liftH G) (ascii firstOpeningProfile) (some (PSk k).kOpen))
          (Link.stpsOps (towStps (PSk k) (oRC ((BW k).A.run G) acc pv sc (exS G) dfl)
            (cxJ (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
              (oRC ((BW k).A.run G) acc pv sc (exS G) dfl) pk) tgt pt gens))
      ∧ decodeTower laterV2 ((exS G) (oRC ((BW k).A.run G) acc pv sc (exS G) dfl).aRoot
          (oRC ((BW k).A.run G) acc pv sc (exS G) dfl).hRoot) (T.blk k hk).proof
        = some ((oRC ((BW k).A.run G) acc pv sc (exS G) dfl).rung, tail)
      ∧ b3.tr = runOps (liftH G) b2.tr (Link.stpsOps (lStps ⟨laterV2.w2, laterV2.w3⟩
          (oRC ((BW k).A.run G) acc pv sc (exS G) dfl).rung.w2Root b2 tail.second
          (idxCnt laterV2.w2.checks laterV2.w2.checks) pt2 gens2 (1 + 2 * laterV2.w2.checks)))
      ∧ b4.tr = runOps (liftH G) b3.tr (Link.stpsOps (lStps ⟨laterV2.w3, laterV2.w4⟩ tail.second.nextRoot b3
          tail.third (idxCnt laterV2.w3.checks laterV2.w3.checks) pt3 gens3 (1 + 2 * laterV2.w3.checks)))
      ∧ replayR lrV2 (liftH G) (cfg.pubAt sJ).tags (cfg.pubAt sJ).nttLog ⟨laterV2.w2, laterV2.w3⟩
          (oRC ((BW k).A.run G) acc pv sc (exS G) dfl).rung.w2Root b2 tail.second = some b3
      ∧ replayR lrV2 (liftH G) (cfg.pubAt sJ).tags (cfg.pubAt sJ).nttLog ⟨laterV2.w3, laterV2.w4⟩
          tail.second.nextRoot b3 tail.third = some b4
      ∧ verifyBaseR lrV2 (liftH G) (cfg.pubAt sJ).tags laterV2.w4 tail.third.nextRoot b4 tail.base = some term
      ∧ PinR lrV2 (liftH G) (cfg.pubAt sJ).tags ⟨laterV2.w2, laterV2.w3⟩
          (oRC ((BW k).A.run G) acc pv sc (exS G) dfl).rung.w2Root b2 tail.second pt2 gens2
      ∧ PinR lrV2 (liftH G) (cfg.pubAt sJ).tags ⟨laterV2.w3, laterV2.w4⟩ tail.second.nextRoot b3 tail.third pt3
          gens3
      ∧ ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G).2.getD k []
        = Link.stpsOps (towStps (PSk k) (oRC ((BW k).A.run G) acc pv sc (exS G) dfl)
            (cxJ (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
              (oRC ((BW k).A.run G) acc pv sc (exS G) dfl) pk) tgt pt gens)
          ++ (Link.stpsOps (lStps ⟨laterV2.w2, laterV2.w3⟩
                (oRC ((BW k).A.run G) acc pv sc (exS G) dfl).rung.w2Root b2 tail.second
                (idxCnt laterV2.w2.checks laterV2.w2.checks) pt2 gens2 (1 + 2 * laterV2.w2.checks))
            ++ (Link.stpsOps (lStps ⟨laterV2.w3, laterV2.w4⟩ tail.second.nextRoot b3 tail.third
                (idxCnt laterV2.w3.checks laterV2.w3.checks) pt3 gens3 (1 + 2 * laterV2.w3.checks))
              ++ Link.stpsOps (bStps laterV2.w4 tail.third.nextRoot b4 tail.base
                (idxCnt laterV2.w4.checks laterV2.w4.checks)))) := by
  have e7 : (PSk k).G.k = 7 := BatHgS.gk7 _ _ _ _ _ _
  have h64W := BatHgS.h64W_S cfg cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k)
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
  have hP : (PSk k).m2 = 69 ∧ (PSk k).wB = 551 := ⟨rfl, rfl⟩
  obtain ⟨hkO, hGg, hzB, -⟩ := BatSG.jSegS_cfg cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) 69 551
  -- the generic verifier's full acceptance at the trace's tower
  obtain ⟨fp', tail', trial, parent, ws, b2, term, hdc, hbd, hrp, hlc⟩ := SBRsB.tvG_full (liftH G) _ _ _ _ _ _ _ _ _ _ _ htv
  have e := hdc.symm.trans hdD
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  subst hd1
  -- the recorded bind is the verifier's
  have hr' := hr
  rw [haR, hhR, hS2, hS3] at hr'
  have hrr : r = (trial, parent, ws) := by
    rw [jcBindBlockOC_run] at hr'
    exact Option.some.inj (hr'.symm.trans hbd)
  subst hrr
  have hpar := bind_parent (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
    (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) _ htM hwT pk hpk (PSk k).zB trial parent ws hbd hsq
  have hacc : firstBlockReplayR lrV2 (liftH G) (cfg.pubAt sJ).tags (PSk k).G (PSk k).kOpen (cfg.pubAt sJ).nttLog
      (PSk k).z (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).src
      (cxJ (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
        (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) pk)
      ws (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).aRoot (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).hRoot
      (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).rung = some b2 := by
    have hf' : firstBlockReplayR lrV2 (liftH G) (cfg.pubAt sJ).tags (PSk k).G (PSk k).kOpen (cfg.pubAt sJ).nttLog
        (PSk k).z (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).src
        (context (liftH G) (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).kOpen
          (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later parent)
        ws (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).aRoot (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).hRoot
        (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).rung = some b2 := hrp
    rw [hkO, hGg, hpar, context_ctx (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
      (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) (anchorPre (liftH G) (PSk k).kOpen pk)] at hf'
    exact hf'
  -- the split of the terminal twin's record
  obtain ⟨b3, b4, pt2, pt3, gens2, gens3, h3, h4, hr2, hr3, hB, hp2, hp3, hsplit⟩ :=
    SBRsB.termT_towSplit G cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) lrV2OC (cfg.pubAt sJ).tags (PSk k)
      (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
      (cfg.pubAt sJ).nttLog (firstOCTA lrV2OC (cfg.pubAt sJ)) (BatTwR.hF_S cfg sJ (cntBS cfg k) 69 551) (nBS cfg sJ)
      k (T.blk k hk).fr (T.blk k hk).sc (T.blk k hk).tM hcap _ hdT rfl _ hr haR hhR hS1 hS2 hS3 htM hkO hGg hzB
      hwT pk hpk hsq hm2 hwB b2 hacc term hlc (SBNs.KsC (PSk k).kOpen)
      (SBPe.auK_leaf (PSk k).kOpen (cfg.pubAt sJ).tags (keySepB cfg sJ)) rfl
  -- a `TowVR` triple
  have hws := BatRecT.bind_ws G cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
    (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) _ htM hwT (PSk k).zB _ hr'
  obtain ⟨tgt, pt, gens, hT, hgl, hkr⟩ := BatHgG.towVR_ex lrV2 G cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl)
    (cfg.pubAt sJ).tags (PSk k) (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) pk (cfg.pubAt sJ).nttLog _ b2 hws hacc
  obtain ⟨htr, hrec⟩ := hsplit tgt pt gens hT
  -- whole steps and counts
  have hok := hok_S (cInS cfg) (gOS cfg) (PSk k).G.k 69 551 (rsLat laterV2) (PSk k).kOpen (PSk k)
    (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl)
    (cxJ (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
      (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) pk) tgt pt gens rfl rfl rfl hkr (by norm_num) (by norm_num) h64W
  rw [e7] at hok
  have hlen := towStps_len (PSk k) (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl)
    (cxJ (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
      (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) pk) tgt pt gens hkr hgl hwB
  have hops := BatHgG.ops_tow (PSk k) (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl)
    (cxJ (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
      (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) pk) tgt pt gens hkr
  have hcols : (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).rung.cols.length = 275 := by
    rw [hP.2] at hwB
    omega
  refine ⟨pk, tgt, pt, gens, tail', b2, b3, b4, pt2, pt3, gens2, gens3, term, hT, ?_, ?_, hok, htr, hdD, h3, h4, hr2,
    hr3, hB, hp2, hp3, ?_⟩
  · rw [hlen]
    unfold mHS
    rw [e7, hP.2]
  · rw [hops, e7, hP.1, hP.2, hgl, hcols]
  · rw [BatPr.recT_SE2 Lq hL20 cfg hhf sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP G Pr T k hk]
    exact hrec

end AtS

/-! ## Non-vacuity -/

/-- `BatHgS`'s (S's first geometry has `G.k = 7`; failure control: it is not `8`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatHgS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatHgS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRsS
