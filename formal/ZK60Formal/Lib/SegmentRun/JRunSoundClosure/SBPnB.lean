/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlP.BlkFactsSG`), part 4 (at S): **the provider's later
values are the record's**. `BlkFactsSG` hands the provider a pinned W2 hand-off `PinB .. b2 w2Root tail` (the block
verifier's own run: slot loop, mask check, tower bytes, `w2HandOf`), the two later replays `replayR` and the two later
pins `PinR`; on every trace of S's recording pass these are the values block `k`'s record at the final pass `vOCSE2`
is made of.

* `w2HandOf_repS`: `SBFvB.w2HandOf_rep` that also returns the source evaluation (`splitLast_concat`);
* `pinB_hand` (generic in the later chain, the first rung `f` and the leaf rule of the mask check): on an acceptance
  `JAccWG` at `{ Jp with first := f }`, a pinned hand-off decodes the run's tower bytes, binds on the transcript after
  `vSJ` (`BatRA.t5_vSJR`, the slot loop and the mask check are the acceptance's), replays the first rung at the
  acceptance's source and hands off the replay's W2 root;
* **`pinB_rec`** (at S, `SBRsS.recS_split`'s premises plus the provider's pinned values): the pinned W2 root is the
  run header's `o.rung.w2Root`, and with the pinned `b2`, `tail`, `b3`, `bB`, `pt2`, `gens2`, `pt3`, `gens3`: the tower
  steps `Zp := towStps (PSk k) o (cxJ ..) tgt pt gens` (`TowVR lrV2`, `581` steps, `1199` operations, whole steps under
  S's rule), `b2.tr` is `Zp`'s transcript from the tower start, the trace's bytes decode to `(o.rung, tail)`, `b3.tr`
  and `bB.tr` run on from `b2.tr`, and block `k`'s record at `vOCSE2` is `stpsOps Zp ++ (lStps W2 ++ (lStps W3 ++
  bStps))` at exactly those values. The decode, the bind and the first rung's replay are functions, so the pinned
  values meet the trace's; `b3`, `bB` by determinism of `replayR`; `pt2`, `gens2`, `pt3`, `gens3` by `SBBp.pinR_uniq`.

Premises: `recS_split`'s (the standing public choices, the trace, the accepted block run) and the provider's inputs.
None carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBRsS`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRsS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLwP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBBp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRA
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBPnB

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
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLwP (PinB)
open ZK60.Lib.SegmentRun.JTowerSound.W2HandJ (splitLast_concat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRA (t5_vSJR)

/-! ## 1. The pinned hand-off, generic -/

section Gen

variable {L : ℕ} {SrcC FP : Type}

/-- **`SBFvB.w2HandOf_rep` with the source evaluation**: an accepting hand-off on claims `hs ++ [bal]` evaluates the
source, decodes, binds, replays and hands off the replay's W2 root. -/
theorem w2HandOf_repS (H : HIn → Dig) (J : JParams SrcC FP) (aRoot hRoot : Dig) (ac hs : List Block.ZClaim)
    (bal : Block.ZClaim) (bytes : List UInt8) (t : Tr) (b2 : Batch) (w2Root : Dig) (tail : LaterTail)
    (h : ZK60.Lib.SegmentRun.JTower.w2HandOf H J aRoot hRoot ac (hs ++ [bal]) bytes t = some (b2, w2Root, tail)) :
    ∃ (sc : SrcC) (fp : FP) (tb : Tr) (parent : Dig) (ws : List Fp2), J.srcEval ac hs bal = some sc
      ∧ decodeTower J.cfg.later ((J.first sc).decode aRoot hRoot) bytes = some (fp, tail)
      ∧ bindBlock H J.cfg.kOpen t aRoot hRoot (ac.map Block.ZClaim.value) (hs.map Block.ZClaim.value ++ [Fp2.zero])
          J.cfg.allowZero = some (tb, parent, ws)
      ∧ (J.first sc).replay (context H J.cfg.kOpen J.cfg.later parent) ws aRoot hRoot fp = some b2
      ∧ w2Root = (J.first sc).w2Root fp := by
  unfold ZK60.Lib.SegmentRun.JTower.w2HandOf at h
  obtain ⟨⟨hs', bal'⟩, hsl, h⟩ := Option.bind_eq_some_iff.mp h
  rw [splitLast_concat] at hsl
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj hsl)
  subst e1 e2
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sc, hse, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨fp, tl⟩, hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨tb, parent, ws⟩, hbd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b2', hrp, h⟩ := Option.bind_eq_some_iff.mp h
  have h' : some (b2', (J.first sc).w2Root fp, tl) = some (b2, w2Root, tail) := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨hb, hw, ht⟩ := h'
  subst hb hw ht
  exact ⟨sc, fp, tb, parent, ws, hse, hd, hbd, hrp, rfl⟩

/-- **A PINNED HAND-OFF ON AN ACCEPTANCE IS THE ACCEPTANCE'S** (module header): the slot loop, the mask check and the
bytes are the acceptance's, the transcript is `runOps` of `vSJ` (`BatRA.t5_vSJR`), the source is the acceptance's. -/
theorem pinB_hand (LC : (HIn → Dig) → LaterCh) (key : Option Dig) (domain : List UInt8) (Jp : JParams SrcC FP)
    (f : SrcC → FirstBlock FP) (k hdrLen : ℕ) (A : OC (QB L) Dig JOut) (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2)
    (rs : List SlotRec) (acc : Acc) (pr : JMProf Jp) (lr : LeafRule)
    (hPm : Jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hd1 : ∀ i, i < (A.run G).2.slots.length → 1 ≤ (slotShape Jp.P i).2.2)
    (sc : SrcC) (hse : Jp.srcEval acc.claims.a acc.claims.h Jp.P.logupSumClaim = some sc)
    (hw : JAccWG LC key domain { Jp with first := f } k hdrLen G (A.run G) bga rs acc)
    (b2 : Batch) (w2Root : Dig) (tail : LaterTail) (hPin : PinB key domain { Jp with first := f } A G b2 w2Root tail) :
    ∃ (bytes : List UInt8) (fp : FP) (tb : Tr) (parent : Dig) (ws : List Fp2),
      (A.run G).1.2 = some bytes
      ∧ decodeTower Jp.cfg.later ((f sc).decode (A.run G).2.aRoot (A.run G).2.hRoot) bytes = some (fp, tail)
      ∧ bindBlock (liftH G) Jp.cfg.kOpen
          (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Link.stpsOps (vSJ pr (A.run G))))
          (A.run G).2.aRoot (A.run G).2.hRoot (acc.claims.a.map Block.ZClaim.value)
          (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]) Jp.cfg.allowZero = some (tb, parent, ws)
      ∧ (f sc).replay (context (liftH G) Jp.cfg.kOpen Jp.cfg.later parent) ws (A.run G).2.aRoot (A.run G).2.hRoot fp
          = some b2
      ∧ w2Root = (f sc).w2Root fp := by
  obtain ⟨-, hbga, t4, t5, bytes, -, hWl, -, hmv, hb, -⟩ := hw
  obtain ⟨rs', acc', t4', t5', bytes', hsl', hm', hb', hh⟩ := hPin
  subst hbga
  have e1 := hWl.symm.trans hsl'
  simp only [Except.ok.injEq, Prod.mk.injEq] at e1
  obtain ⟨er, ea, et⟩ := e1
  subst er ea et
  have e2 := hmv.symm.trans hm'
  simp only [Except.ok.injEq] at e2
  subst e2
  have e3 := hb.symm.trans hb'
  simp only [Option.some.injEq] at e3
  subst e3
  have h5 := t5_vSJR lr pr key domain G (A.run G) hPm hd1 _ rs acc t4 t5 hWl hmv
  subst h5
  obtain ⟨sc', fp, tb, parent, ws, hse', hd, hbd, hrp, hw2⟩ :=
    w2HandOf_repS (liftH G) { Jp with first := f } _ _ _ _ _ _ _ _ _ _ hh
  have hsc : sc = sc' := Option.some.inj (hse.symm.trans hse')
  subst hsc
  exact ⟨bytes, fp, tb, parent, ws, hb, hd, hbd, hrp, hw2⟩

end Gen

/-! ## 2. At S -/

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
/-- **THE PROVIDER'S LATER VALUES ARE THE RECORD'S** (module header): on every trace, every accepted block run and every
pinned hand-off with the two later replays and pins, the record of block `k` at `vOCSE2` is the tower steps, then the
later rungs at the pinned values. -/
theorem pinB_rec (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (T : TrGS Lq hL20 cfg sJ Pr G) (k : ℕ) (hk : k < blocks)
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k).jp with first := fHS cfg sJ (liftH G) } k
      (hdrLenS cfg sJ k) G ((BW k).A.run G) bga rs acc)
    (sc : BlockSrc) (hsc : (BW k).jp.srcEval acc.claims.a acc.claims.h (BW k).jp.P.logupSumClaim = some sc)
    (pv : Dig × Dig × Dig) (dfl : FirstRungP)
    (w2Root : Dig) (b2 : Batch) (tail : LaterTail) (b3 bB : Batch) (pt2 pt3 : Fp2)
    (gens2 gens3 : List (ℕ × Fp2 × Fp2))
    (hPin : PinB cfg.key cfg.domain { (BW k).jp with first := fHS cfg sJ (liftH G) } (BW k).A G b2 w2Root tail)
    (hR3 : replayR lrV2 (liftH G) (cfg.pubAt sJ).tags (cfg.pubAt sJ).nttLog ⟨laterV2.w2, laterV2.w3⟩ w2Root b2
      tail.second = some b3)
    (hR4 : replayR lrV2 (liftH G) (cfg.pubAt sJ).tags (cfg.pubAt sJ).nttLog ⟨laterV2.w3, laterV2.w4⟩
      tail.second.nextRoot b3 tail.third = some bB)
    (hP2 : PinR lrV2 (liftH G) (cfg.pubAt sJ).tags ⟨laterV2.w2, laterV2.w3⟩ w2Root b2 tail.second pt2 gens2)
    (hP3 : PinR lrV2 (liftH G) (cfg.pubAt sJ).tags ⟨laterV2.w3, laterV2.w4⟩ tail.second.nextRoot b3 tail.third pt3
      gens3) :
    w2Root = (oRC ((BW k).A.run G) acc pv sc (exS G) dfl).rung.w2Root
    ∧ ∃ (pk : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)),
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
      ∧ b3.tr = runOps (liftH G) b2.tr (Link.stpsOps (lStps ⟨laterV2.w2, laterV2.w3⟩ w2Root b2 tail.second
          (idxCnt laterV2.w2.checks laterV2.w2.checks) pt2 gens2 (1 + 2 * laterV2.w2.checks)))
      ∧ bB.tr = runOps (liftH G) b3.tr (Link.stpsOps (lStps ⟨laterV2.w3, laterV2.w4⟩ tail.second.nextRoot b3
          tail.third (idxCnt laterV2.w3.checks laterV2.w3.checks) pt3 gens3 (1 + 2 * laterV2.w3.checks)))
      ∧ ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G).2.getD k []
        = Link.stpsOps (towStps (PSk k) (oRC ((BW k).A.run G) acc pv sc (exS G) dfl)
            (cxJ (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
              (oRC ((BW k).A.run G) acc pv sc (exS G) dfl) pk) tgt pt gens)
          ++ (Link.stpsOps (lStps ⟨laterV2.w2, laterV2.w3⟩ w2Root b2 tail.second
                (idxCnt laterV2.w2.checks laterV2.w2.checks) pt2 gens2 (1 + 2 * laterV2.w2.checks))
            ++ (Link.stpsOps (lStps ⟨laterV2.w3, laterV2.w4⟩ tail.second.nextRoot b3 tail.third
                (idxCnt laterV2.w3.checks laterV2.w3.checks) pt3 gens3 (1 + 2 * laterV2.w3.checks))
              ++ Link.stpsOps (bStps laterV2.w4 tail.third.nextRoot bB tail.base
                (idxCnt laterV2.w4.checks laterV2.w4.checks)))) := by
  have e7 : (PSk k).G.k = 7 := BatHgS.gk7 _ _ _ _ _ _
  have h64W := BatHgS.h64W_S cfg cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k)
  -- the run conjuncts at the acceptance
  obtain ⟨sc', -, hsc', hfS, hsl1, hwT, pk, hpk, hsq, hdecR, hwB, -⟩ :=
    RDRc.runC_S Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 hL20 hL64
      (SBHs2.d0F_hd0 b0) h0 k hk
      G (laterChainR lrV2) hs hL bga rs acc hw 69 pv dfl
  have hss : sc' = sc := Option.some.inj (hsc'.symm.trans hsc)
  subst hss
  -- the header identification and the tower at the trace's block run
  obtain ⟨hS1, hS2, hS3, haR, hhR⟩ := BatSrcS.hdrT_S Lq hL20 cfg hhf sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE
    XE4 Rm
    ioIn ioOut msX h64 hL2 e2 G T k hk (laterChainR lrV2) (fHS cfg sJ (liftH G)) bga rs acc hw sc' hsc pv (exS G) dfl
  obtain ⟨hfr, htv, ⟨fp, tailT, hdT, hdD⟩, r, hr⟩ := BatTwT.tow_runG G (jpS cfg sJ) (laterChainR lrV2 (liftH G))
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
  have hd1 : fp = (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).rung := hdec fp tailT hdD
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
  obtain ⟨fp', tail', trial, parent, ws, b2v, term, hdc, hbd, hrp, hlc⟩ := SBRsB.tvG_full (liftH G) _ _ _ _ _ _ _ _ _ _ _ htv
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
  -- the pinned hand-off is the verifier's: the bytes, the decode, the bind on the trace's transcript, the replay
  obtain ⟨bytesP, fpP, tbP, parentP, wsP, hbP, hdP, hbdP, hrpP, hw2P⟩ :=
    pinB_hand (laterChainR lrV2) cfg.key cfg.domain (BW k).jp (fHS cfg sJ (liftH G)) k (hdrLenS cfg sJ k) (BW k).A G
      bga rs acc (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) lrV2 (SBHs2.prS_hPm cfg sJ k hk (BW k).jp rfl) hsl1 sc' hsc'
      hw b2 w2Root tail hPin
  have hbyt : bytesP = (T.blk k hk).proof := Option.some.inj (hbP.symm.trans hjo)
  subst hbyt
  rw [hfS] at hdP hrpP hw2P
  have hdP' : decodeTower (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later
      ((firstBlockR lrV2 (liftH G) (cfg.pubAt sJ).tags (PSk k).G (PSk k).kOpen (cfg.pubAt sJ).nttLog (PSk k).z
        (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).src (exS G)).decode
        (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).aRoot (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).hRoot)
      (T.blk k hk).proof = some (fpP, tail) := hdP
  obtain ⟨hfpP, htlP⟩ := Prod.mk.inj (Option.some.inj (hdD.symm.trans hdP'))
  subst hfpP htlP
  have hbdP' : bindBlock (liftH G) (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).kOpen (T.blk k hk).tM
      (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).aRoot (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).hRoot
      (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).va (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).vh
      (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).allowZero = some (tbP, parentP, wsP) := by
    rw [htM]
    exact hbdP
  have ebd := hbd.symm.trans hbdP'
  simp only [Option.some.injEq, Prod.mk.injEq] at ebd
  obtain ⟨etb, epa, ews⟩ := ebd
  subst etb epa ews
  have hrpP' : (firstBlockR lrV2 (liftH G) (cfg.pubAt sJ).tags (PSk k).G (PSk k).kOpen (cfg.pubAt sJ).nttLog (PSk k).z
      (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).src (exS G)).replay
      (context (liftH G) (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).kOpen
        (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later parent)
      ws (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).aRoot (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).hRoot
      (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).rung = some b2 := hrpP
  have eb2 : b2 = b2v := Option.some.inj (hrpP'.symm.trans hrp)
  subst eb2
  have hw2 : w2Root = (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).rung.w2Root := hw2P
  subst hw2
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
  obtain ⟨b3', b4', pt2', pt3', gens2', gens3', h3', h4', hr2', hr3', -, hp2', hp3', hsplit⟩ :=
    SBRsB.termT_towSplit G cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) lrV2OC (cfg.pubAt sJ).tags (PSk k)
      (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
      (cfg.pubAt sJ).nttLog (firstOCTA lrV2OC (cfg.pubAt sJ)) (BatTwR.hF_S cfg sJ (cntBS cfg k) 69 551) (nBS cfg sJ)
      k (T.blk k hk).fr (T.blk k hk).sc (T.blk k hk).tM hcap _ hdT rfl _ hr haR hhR hS1 hS2 hS3 htM hkO hGg hzB
      hwT pk hpk hsq hm2 hwB b2 hacc term hlc (SBNs.KsC (PSk k).kOpen)
      (SBPe.auK_leaf (PSk k).kOpen (cfg.pubAt sJ).tags (SBRsS.keySepB cfg sJ)) rfl
  -- the provider's later values are the split's (determinism of `replayR`, `SBBp.pinR_uniq`)
  have eb3 : b3' = b3 := Option.some.inj (hr2'.symm.trans hR3)
  subst eb3
  have ebB : b4' = bB := Option.some.inj (hr3'.symm.trans hR4)
  subst ebB
  obtain ⟨ept2, egn2⟩ := SBBp.pinR_uniq hp2' hP2
  obtain ⟨ept3, egn3⟩ := SBBp.pinR_uniq hp3' hP3
  subst ept2 egn2 ept3 egn3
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
  have hlen := SBRsS.towStps_len (PSk k) (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl)
    (cxJ (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
      (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) pk) tgt pt gens hkr hgl hwB
  have hops := BatHgG.ops_tow (PSk k) (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl)
    (cxJ (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
      (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) pk) tgt pt gens hkr
  have hcols : (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).rung.cols.length = 275 := by
    rw [hP.2] at hwB
    omega
  refine ⟨rfl, pk, tgt, pt, gens, hT, ?_, ?_, hok, htr, hdD, h3', h4', ?_⟩
  · rw [hlen]
    unfold mHS
    rw [e7, hP.2]
  · rw [hops, e7, hP.1, hP.2, hgl, hcols]
  · rw [BatPr.recT_SE2 Lq hL20 cfg hhf sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP G Pr T k hk]
    exact hrec

end AtS

/-! ## Non-vacuity -/

/-- `SBRsS`'s (S's first geometry has `G.k = 7`; failure control: it is not `8`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBRsS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBRsS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBPnB
