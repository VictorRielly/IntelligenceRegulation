/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlP.BlkFactsSG`), the record, part 2 (generic in the
leaf rule): **an accepting terminal twin's record at block `j` is the tower chain's steps, then the three later rungs'
operations**, and the first rung's batch carries the tower chain's transcript from the tower start.

* **`tvG_full`**: an accepting generic tower verifier decodes, binds, replays the first rung AND accepts the later
  chain at the decoded W2 root and tail (`BatAccG.towerVerifyG_first` with the later chain kept);
* **`termT_towSplit`**: at a leaf rule (`BatRecR.termT_towR`'s premises, the later chain's acceptance `laterChainR lr
  … = some t'` at the decoded W2 root and tail, the authenticator's keys `hau` and `Ks (some K_open)`), there are
  later values `b3 b4 pt2 pt3 gens2 gens3` meeting `replayR`, `verifyBaseR` and `PinR` such that, for every `TowVR lr`
  triple `(tgt, pt, gens)`, the terminal twin's record is `stpsOps (towStps P o (cxJ ..) tgt pt gens)` followed by
  W2's and W3's `lStps` operations and BASE's `bStps` operations, and the first rung's batch transcript is the
  tower chain's from `Tr.newKeyed firstOpeningProfile (some K_open)` (`frT_tr`);
* **`frT_tr`** / **`frT_key`**: the batch an accepting recording first rung returns carries the transcript its own
  record reaches from the tower start `Tr.newKeyed firstOpeningProfile (some K_open)` (`SWTlA.recF_firstT`), so its
  key is `some K_open`.

Premises: the run's own equations and the authenticator's keys. None carries a conclusion. No probability bound; the
constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SWTlA`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTlA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBTsB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRecR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatAccG
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRsB

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block (Core)
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT jcTermOCHT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (cxJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecT (ctx_cxJ bind_ws)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecR (frT_recR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (prj_firstReplayA laterChainA_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCp (PinR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh towerVerifyG)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule firstBlockReplayR replayR verifyBaseR laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirst (firstBlockReplayOC_run)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lStps)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd (bStps)

/-! ## 1. The generic tower verifier, the later chain kept -/

section Tv

variable (H : HIn → Dig) {FP : Type}

/-- **An accepting generic tower verifier decodes, binds, replays the first rung and accepts the later chain.** -/
theorem tvG_full (lc : LaterCh) (tags : Role → MTag) (C : BlockCfg) (first : FirstBlock FP) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) (t' : Tr)
    (h : towerVerifyG H lc tags C first outer aRoot hRoot va vh bytes = some t') :
    ∃ (fp : FP) (tail : LaterTail) (trial : Tr) (parent : Dig) (ws : List Fp2) (b2 : Batch) (term : Tr),
      decodeTower C.later (first.decode aRoot hRoot) bytes = some (fp, tail)
      ∧ bindBlock H C.kOpen outer aRoot hRoot va vh C.allowZero = some (trial, parent, ws)
      ∧ first.replay (context H C.kOpen C.later parent) ws aRoot hRoot fp = some b2
      ∧ lc tags C.nttLog C.later (first.w2Root fp) b2 tail = some term := by
  unfold towerVerifyG at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨fp, tail⟩, hd, ⟨trial, parent, ws⟩, hb, b2, hr, term, hl, -⟩ := h
  exact ⟨fp, tail, trial, parent, ws, b2, term, hd, hb, hr, hl⟩

end Tv

/-! ## 2. The first rung's batch transcript -/

section Fr

variable {L : ℕ} (Ks : Option Dig → Prop) [DecidablePred Ks] (H : QB L → Dig)

/-- **THE BATCH OF AN ACCEPTING RECORDING FIRST RUNG CARRIES ITS RECORD'S TRANSCRIPT FROM THE TOWER START** (module
header). -/
theorem frT_tr (au : AuOC L) (tags : Role → MTag) (hau : SBFa.AuK Ks au tags) (G : FirstGeo) (kOpen : Dig)
    (nttLog : ℕ) (allowZero : Bool) (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig)
    (p : FirstRungP) (hK : Ks (some kOpen)) (b2 : Batch)
    (h : ((jcFirstReplayOCT au tags G kOpen nttLog allowZero src parent ws aRoot hRoot p).run H).1 = some b2) :
    b2.tr = runOps (liftH H) (Tr.newKeyed (liftH H) (ascii firstOpeningProfile) (some kOpen))
      ((jcFirstReplayOCT au tags G kOpen nttLog allowZero src parent ws aRoot hRoot p).run H).2 := by
  rcases SWTlA.recF_firstT Ks H au tags hau G kOpen nttLog allowZero src parent ws aRoot hRoot p hK with
    ⟨-, -, hn⟩ | ⟨-, hv⟩
  · rw [h] at hn
    cases hn
  · rw [hv b2.tr (by rw [h]; rfl), jOpsOC_run, Replay.jcNewOC_run]

/-- **The batch's transcript is keyed by `K_open`.** -/
theorem frT_key (au : AuOC L) (tags : Role → MTag) (hau : SBFa.AuK Ks au tags) (G : FirstGeo) (kOpen : Dig)
    (nttLog : ℕ) (allowZero : Bool) (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig)
    (p : FirstRungP) (hK : Ks (some kOpen)) (b2 : Batch)
    (h : ((jcFirstReplayOCT au tags G kOpen nttLog allowZero src parent ws aRoot hRoot p).run H).1 = some b2) :
    b2.tr.key = some kOpen := by
  rw [frT_tr Ks H au tags hau G kOpen nttLog allowZero src parent ws aRoot hRoot p hK b2 h,
    FourCut.Pfx.runOps_key4]
  rfl

end Fr

/-! ## 3. The terminal twin's record at a leaf rule: tower steps, then the later rungs -/

section Tow

variable {L : ℕ} (Gr : QB L → Dig) (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP}
  (pr : ZK60.J.Blk.JMProf Jp) {lr : LeafRule} (lo : LeafOC lr L)

/-- **THE TERMINAL TWIN'S RECORD AT A LEAF RULE: THE TOWER STEPS, THEN THE THREE LATER RUNGS** (module header). -/
theorem termT_towSplit (tags : Role → MTag) (P : JSegP) (o : JHd) (cfg : BlockCfg) (nttLog : ℕ)
    (F : FirstOCT L BlockSrc FirstRungP)
    (hF : ∀ sc cx ws a h fp, F.repT sc cx ws a h fp
      = jcFirstReplayOCT (auLeaf lo.oc) tags P.G P.kOpen nttLog P.z sc cx ws a h fp)
    (nB : ℕ → ℕ) (j : ℕ) (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tM : Tr)
    (hcap : sc.2.1.length + sc.2.2.length ≤ nB j) (d : FirstRungP × LaterTail)
    (hd : (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run Gr = some d)
    (hd1 : d.1 = o.rung) (r : Tr × Dig × List Fp2)
    (hr : (jcBindBlockOC cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run Gr = some r)
    (haR : fr.1.aRoot = o.aRoot) (hhR : fr.1.hRoot = o.hRoot) (hsrc : sc.1 = o.src) (hva : sc.2.1 = o.va)
    (hvh : sc.2.2 = o.vh)
    (htM : tM = runOps (liftH Gr) (Tr.newKeyed (liftH Gr) domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hkO : cfg.kOpen = P.kOpen) (hGg : cfg.later = P.Gg) (hzB : cfg.allowZero = P.zB)
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH Gr) P o).counter = UInt64.ofNat P.cnt)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (hwB : P.wB = 1 + 2 * o.rung.cols.length) (b2 : Batch)
    (hacc : firstBlockReplayR lr (liftH Gr) tags P.G P.kOpen nttLog P.z o.src (cxJ (liftH Gr) domain pr P o pk)
      r.2.2 o.aRoot o.hRoot o.rung = some b2) (t' : Tr)
    (hlc : laterChainR lr (liftH Gr) tags cfg.nttLog cfg.later (F.w2 sc.1 d.1) b2 d.2 = some t')
    (Ks : Option Dig → Prop) [DecidablePred Ks] (hau : SBFa.AuK Ks (auLeaf lo.oc) tags) (hK : Ks (some P.kOpen)) :
    ∃ (b3 b4 : Batch) (pt2 pt3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
      b3.tr = runOps (liftH Gr) b2.tr (Link.stpsOps (lStps ⟨cfg.later.w2, cfg.later.w3⟩ (F.w2 sc.1 d.1) b2
        d.2.second (idxCnt cfg.later.w2.checks cfg.later.w2.checks) pt2 gens2 (1 + 2 * cfg.later.w2.checks)))
      ∧ b4.tr = runOps (liftH Gr) b3.tr (Link.stpsOps (lStps ⟨cfg.later.w3, cfg.later.w4⟩ d.2.second.nextRoot b3
        d.2.third (idxCnt cfg.later.w3.checks cfg.later.w3.checks) pt3 gens3 (1 + 2 * cfg.later.w3.checks)))
      ∧ replayR lr (liftH Gr) tags cfg.nttLog ⟨cfg.later.w2, cfg.later.w3⟩ (F.w2 sc.1 d.1) b2 d.2.second = some b3
      ∧ replayR lr (liftH Gr) tags cfg.nttLog ⟨cfg.later.w3, cfg.later.w4⟩ d.2.second.nextRoot b3 d.2.third
        = some b4
      ∧ verifyBaseR lr (liftH Gr) tags cfg.later.w4 d.2.third.nextRoot b4 d.2.base = some t'
      ∧ PinR lr (liftH Gr) tags ⟨cfg.later.w2, cfg.later.w3⟩ (F.w2 sc.1 d.1) b2 d.2.second pt2 gens2
      ∧ PinR lr (liftH Gr) tags ⟨cfg.later.w3, cfg.later.w4⟩ d.2.second.nextRoot b3 d.2.third pt3 gens3
      ∧ ∀ tgt pt gens, TowVR lr (liftH Gr) domain pr tags P o pk tgt pt gens →
        b2.tr = runOps (liftH Gr) (Tr.newKeyed (liftH Gr) (ascii firstOpeningProfile) (some P.kOpen))
          (Link.stpsOps (towStps P o (cxJ (liftH Gr) domain pr P o pk) tgt pt gens))
        ∧ ((jcTermOCHT (auLeaf lo.oc) tags cfg F nB j fr sc tM).run Gr).2
          = Link.stpsOps (towStps P o (cxJ (liftH Gr) domain pr P o pk) tgt pt gens)
            ++ (Link.stpsOps (lStps ⟨cfg.later.w2, cfg.later.w3⟩ (F.w2 sc.1 d.1) b2 d.2.second
                  (idxCnt cfg.later.w2.checks cfg.later.w2.checks) pt2 gens2 (1 + 2 * cfg.later.w2.checks))
              ++ (Link.stpsOps (lStps ⟨cfg.later.w3, cfg.later.w4⟩ d.2.second.nextRoot b3 d.2.third
                  (idxCnt cfg.later.w3.checks cfg.later.w3.checks) pt3 gens3 (1 + 2 * cfg.later.w3.checks))
                ++ Link.stpsOps (bStps cfg.later.w4 d.2.third.nextRoot b4 d.2.base
                  (idxCnt cfg.later.w4.checks cfg.later.w4.checks)))) := by
  -- the first rung's recording replay accepts at the context the bind's parent gives
  have hr' := hr
  rw [haR, hhR, hva, hvh, hkO, hzB, htM] at hr'
  have hctx : (jcContextOC cfg.kOpen cfg.later r.2.1).run Gr = cxJ (liftH Gr) domain pr P o pk := by
    rw [hkO, hGg]
    exact ctx_cxJ Gr domain pr P o _ rfl hwT pk hpk P.zB hsq r hr'
  have hw := bind_ws Gr domain pr P o _ rfl hwT P.zB r hr'
  have hacc' : ((jcFirstReplayOCT (auLeaf lo.oc) tags P.G P.kOpen nttLog P.z o.src (cxJ (liftH Gr) domain pr P o pk)
      r.2.2 o.aRoot o.hRoot o.rung).run Gr).1 = some b2 := by
    rw [prj_run, prj_firstReplayA lo, firstBlockReplayOC_run lo]
    exact hacc
  have hrep : ((F.repT sc.1 ((jcContextOC cfg.kOpen cfg.later r.2.1).run Gr) r.2.2 fr.1.aRoot fr.1.hRoot d.1).run
      Gr) = ((jcFirstReplayOCT (auLeaf lo.oc) tags P.G P.kOpen nttLog P.z o.src (cxJ (liftH Gr) domain pr P o pk)
      r.2.2 o.aRoot o.hRoot o.rung).run Gr) := by
    rw [hctx, hF, hsrc, haR, hhR, hd1]
  have hb2 : ((F.repT sc.1 ((jcContextOC cfg.kOpen cfg.later r.2.1).run Gr) r.2.2 fr.1.aRoot fr.1.hRoot d.1).run
      Gr).1 = some b2 := by
    rw [hrep]
    exact hacc'
  -- the later chain's recording run accepts
  have hch : ((jcLaterChainOCT (auLeaf lo.oc) tags cfg.nttLog cfg.later (F.w2 sc.1 d.1) b2 d.2).run Gr).1
      = some t' := by
    rw [prj_run, laterChainA_run lo]
    exact hlc
  -- the batch's key
  have hKb : Ks b2.tr.key := by
    rw [frT_key Ks Gr (auLeaf lo.oc) tags hau P.G P.kOpen nttLog P.z o.src _ r.2.2 o.aRoot o.hRoot o.rung hK b2
      hacc']
    exact hK
  obtain ⟨b3, b4, pt2, pt3, gens2, gens3, h3, h4, hr2, hr3, hB, hp2, hp3, hrec⟩ :=
    SBTsB.termT_splitP Gr lo tags cfg F nB j fr sc tM hcap d hd r hr b2 hb2 t' hch Ks hau hKb
  refine ⟨b3, b4, pt2, pt3, gens2, gens3, h3, h4, hr2, hr3, hB, hp2, hp3, fun tgt pt gens hV => ?_⟩
  obtain ⟨ws, tb, ts, eps, t2, point, t3, c', pos, t4, hws, hcb, hst, hfr, hpos, hold⟩ := hV
  rw [hws] at hw
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hw)
  have hfr' := frT_recR Gr lo tags P o nttLog P.z o.src _ _ hm2 hwB b2 hacc' tgt ts eps t2 point pt t3 c' pos t4 gens
    hcb hst hfr hpos hold
  refine ⟨?_, ?_⟩
  · rw [frT_tr Ks Gr (auLeaf lo.oc) tags hau P.G P.kOpen nttLog P.z o.src _ r.2.2 o.aRoot o.hRoot o.rung hK b2
      hacc', hfr']
  · rw [hrec, hrep, hfr']

end Tow

/-! ## Non-vacuity -/

/-- The component's non-vacuity: `SWTlA`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWTlA.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWTlA.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRsB
