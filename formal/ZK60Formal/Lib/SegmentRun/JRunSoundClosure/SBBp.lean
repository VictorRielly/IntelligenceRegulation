/-
Profile J v2 (D109), lane J7b, the later-facts provider (`SBXm.LaterFactsESG`), part 3: **the bridge from the facts
provider's pure values to the recording record** (the census window's heads are read off the recording census
replay `SBRb2.RbC2`; the provider `hFCen` receives the pure values of the run's joint verification).

* **`rpT_recP`**: `SBZc.rpT_recL` with the rung's challenge, fold, positions and columns kept (their run equations);
* **`pin_of_recP`** (at the leaf authenticator `auLeaf lo.oc`): those run equations ARE `SBCp.PinR` at the record's
  fold target and generators; **`pinR_uniq`**: `PinR` pins its target and generators (determinism);
* **`chainT_recP`** (at the leaf authenticator): an accepting recording later chain's record, with the three rungs'
  PURE equations (`replayR`, `replayR`, `verifyBaseR`) and `PinR` at both later rungs;
* **`jVerT_fst_leaf`**: the recording joint verification's result at the leaf authenticator is the pure first rung
  followed by the pure later chain (`firstJointOCA_run`, `SBAuS.laterChainA_run`);
* **`cenOps_ZcP`**: `SBZc.cenOps_Zc` with the later rungs pure and pinned;
* **`bridgeC`**: on the facts provider's premises (the run's replay returns `(outer, root, wc, fr, tail)`, the
  pure bind, first rung, both later rungs, BASE and `PinR` at rungs 2 and 3), the recording census replay's output
  is `(b, some (dropT x, some (trial, child, ws)), record)`, the record is accepting (terminal `terminal`), and the
  census operations are `Zc`'s at THE PROVIDER'S values (`b2`, `b3`, `bB`, `ptarget2/3`, `gens2/3`), with the
  first rung's pure run equations.

Premises: only the run's own equations, the site facts of the projected wide circuit and the leaf rule's
authenticator contract. None carries a conclusion. No probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBZc`'s (a two-run step list parses under `WfC [2, 1]`; failure
control: under `WfC [1, 1]` it is not whole-stepped).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBZc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPe
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFa
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBAuS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBOf
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBBp

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcDrawFieldOC jcFoldRoundsOC jcChIdxOC jcDrawFieldOC_run
  jcFoldRoundsOC_run jcChIdxOC_run jcOB_some)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOBind_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung (jcLaterT0Ops jcLaterT3Ops jcLaterT0_ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwHead (wBind_rec wBind_run1 wLift_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecJ (none_ne wBind_eq wOGuard_some wOBind_some wOps_run jcAbOCT_run
  wLift_fst foldOpsT foldT_rec chIdxT_rec drawsT_rec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFjT (firstJointOCAT firstJointOCAT_fst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (jVerT JRec PreOut2 dropT RbC2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRec (fjStpsC lStps_ops fjT_rec jVerT_rec jcLaterColsOCA_len bsT_rec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHdC (cenOps cenOps_some)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBZc (Zc nsCen WfC chIdxT_len parse_Zc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCp (PinR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (auLeaf_authOC laterColsA_eq prj_replayA prj_verifyBaseA
  laterChainA_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (OqF AuContract)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ (jcSrcColsOCA jcSrcColsOCA_run firstJointOCA_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjChSJ (firstJointR_decompose)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (laterColsOC_run replayOC_run verifyBaseOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule replayR verifyBaseR laterChainR firstJointR srcColsR)
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (drawField_eq)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (jointChildOps bindJointOC bindJointOC_run)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lStps lPre rsL lt3Stps rsLB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd (bStps bPre rsB0 bMsg rsB1)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)

/-! ## 1. The later rungs pinned -/

section Rung

variable {L : ℕ} (Gr : QB L → Dig)

/-- **THE RECORD OF AN ACCEPTING LATER RUNG WITH ITS RUN VALUES** (`SBZc.rpT_recL` with the challenge, the fold,
the positions and the columns kept). -/
theorem rpT_recP (au : AuOC L) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP)
    (b' : Batch) (h : ((jcReplayOCT au tags nttLog T root b p).run Gr).1 = some b') :
    ∃ (r1 : Fp2 × Tr) (r2 : List Fp2 × Fp2 × Tr × List Fp2) (r3 : List ℕ × Tr) (gens : List (ℕ × Fp2 × Fp2)),
      ((jcDrawFieldOCT (L := L) (runOps (liftH Gr) b.tr (jcLaterT0Ops T root b p)) b.allowZero).run Gr).1 = some r1
      ∧ ((jcFoldRoundsOCT (L := L) p.fold.rounds [] (p.fold.maskSum.add (r1.1.mul b.target)) r1.2
          (padded T.src b.weights)).run Gr).1 = some r2
      ∧ ((jcChIdxOCT (L := L) (r2.2.2.1.absorb (liftH Gr) (ascii "b6b-later-bind-next-before-old-positions")
          p.nextRoot.toList) T.src.checks T.src.domain).run Gr).1 = some r3
      ∧ (jcLaterColsOCA au tags T root r2.1 (List.zip r3.1 p.cols)).run Gr = some gens
      ∧ p.fold.rounds.length = T.src.rowVars ∧ gens.length = T.src.checks
      ∧ ((jcReplayOCT au tags nttLog T root b p).run Gr).2
          = Link.stpsOps (lStps T root b p (idxCnt T.src.checks T.src.checks) r2.2.1 gens (1 + 2 * T.src.checks)) := by
  unfold jcReplayOCT at h ⊢
  obtain ⟨g1, e1⟩ := wOGuard_some Gr _ _ h
  rw [e1] at h ⊢
  obtain ⟨-, e2⟩ := wOGuard_some Gr _ _ h
  rw [e2] at h ⊢
  obtain ⟨-, e3⟩ := wOGuard_some Gr _ _ h
  rw [e3] at h ⊢
  rw [wBind_eq Gr (wOps b.tr (jcLaterT0Ops T root b p)) _ _ _ (wOps_run Gr b.tr (jcLaterT0Ops T root b p))] at h ⊢
  generalize ht0 : runOps (liftH Gr) b.tr (jcLaterT0Ops T root b p) = t0 at h ⊢
  obtain ⟨r1, hr1, h, hrec1⟩ := wOBind_some Gr (jcDrawFieldOCT _ b.allowZero) _ h
  rw [hrec1, BatRecJ.jcDrawFieldOCT_snd]
  obtain ⟨-, e4⟩ := wOGuard_some Gr _ _ h
  rw [e4] at h ⊢
  obtain ⟨r2, hr2, h, hrec2⟩ := wOBind_some Gr _ _ h
  rw [hrec2, foldT_rec Gr _ _ _ _ _ r2 hr2]
  rw [wBind_eq Gr _ _ _ _ (jcAbOCT_run Gr _ _ _)] at h ⊢
  obtain ⟨r3, hr3, h, hrec3⟩ := wOBind_some Gr _ _ h
  rw [hrec3, chIdxT_rec Gr _ _ _ r3 hr3]
  obtain ⟨g5, e5⟩ := wOGuard_some Gr _ _ h
  rw [e5] at h ⊢
  obtain ⟨-, e6⟩ := wOGuard_some Gr _ _ h
  rw [e6] at h ⊢
  obtain ⟨gens, hg, h, hrec4⟩ := wOBind_some Gr _ _ h
  rw [hrec4, wLift_run]
  rw [wLift_fst] at hg
  obtain ⟨-, e7⟩ := wOGuard_some Gr _ _ h
  rw [e7] at h ⊢
  rw [wBind_eq Gr (wOps r3.2 _) _ _ _ (wOps_run Gr r3.2 _)] at h ⊢
  obtain ⟨r5, hr5, -, hrec5⟩ := wOBind_some Gr _ _ h
  rw [hrec5, drawsT_rec Gr _ _ _ _ _ r5 hr5]
  have hlen : gens.length = T.src.checks := by
    rw [jcLaterColsOCA_len Gr au tags T root r2.1 _ gens hg, List.length_zip, ← g5, Nat.min_self]
    exact chIdxT_len Gr _ _ _ r3 hr3
  refine ⟨r1, r2, r3, gens, hr1, hr2, hr3, hg, g1, hlen, ?_⟩
  rw [← hlen, lStps_ops]
  simp only [wRet, OC.run, List.append_nil, List.nil_append, List.cons_append]

/-- **AT THE LEAF AUTHENTICATOR THE RUNG'S RUN VALUES ARE `PinR`'s** at the record's fold target and generators. -/
theorem pin_of_recP {lr : LeafRule} (lo : LeafOC lr L) (tags : Role → MTag) (T : Trans) (root : Dig) (b : Batch)
    (p : LaterP) (r1 : Fp2 × Tr) (r2 : List Fp2 × Fp2 × Tr × List Fp2) (r3 : List ℕ × Tr)
    (gens : List (ℕ × Fp2 × Fp2))
    (h1 : ((jcDrawFieldOCT (L := L) (runOps (liftH Gr) b.tr (jcLaterT0Ops T root b p)) b.allowZero).run Gr).1
      = some r1)
    (h2 : ((jcFoldRoundsOCT (L := L) p.fold.rounds [] (p.fold.maskSum.add (r1.1.mul b.target)) r1.2
      (padded T.src b.weights)).run Gr).1 = some r2)
    (h3 : ((jcChIdxOCT (L := L) (r2.2.2.1.absorb (liftH Gr) (ascii "b6b-later-bind-next-before-old-positions")
      p.nextRoot.toList) T.src.checks T.src.domain).run Gr).1 = some r3)
    (h4 : (jcLaterColsOCA (auLeaf lo.oc) tags T root r2.1 (List.zip r3.1 p.cols)).run Gr = some gens) :
    PinR lr (liftH Gr) tags T root b p r2.2.1 gens := by
  rw [prj_run, prj_jcDrawFieldOCT, jcDrawFieldOC_run, ← jcLaterT0_ops] at h1
  obtain ⟨e1, e2⟩ := drawField_eq (liftH Gr) _ _ _ _ h1
  rw [prj_run, prj_jcFoldRoundsOCT, jcFoldRoundsOC_run, e1, e2] at h2
  rw [prj_run, prj_jcChIdxOCT, jcChIdxOC_run] at h3
  rw [auLeaf_authOC, laterColsA_eq, laterColsOC_run] at h4
  exact ⟨r2.1, r2.2.2.1, r2.2.2.2, r3.1, r3.2, h2, h3, h4⟩

/-- **`PinR` PINS ITS FOLD TARGET AND GENERATORS** (the fold, the positions and the columns are deterministic). -/
theorem pinR_uniq {lr : LeafRule} {H : HIn → Dig} {tags : Role → MTag} {T : Trans} {root : Dig} {b : Batch}
    {p : LaterP} {pt pt' : Fp2} {gens gens' : List (ℕ × Fp2 × Fp2)} (h : PinR lr H tags T root b p pt gens)
    (h' : PinR lr H tags T root b p pt' gens') : pt = pt' ∧ gens = gens' := by
  obtain ⟨point, t2, coeff, pos, t3, hf, hc, hg⟩ := h
  obtain ⟨point', t2', coeff', pos', t3', hf', hc', hg'⟩ := h'
  rw [hf] at hf'
  simp only [Option.some.injEq, Prod.mk.injEq] at hf'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hf'
  rw [hc] at hc'
  simp only [Option.some.injEq, Prod.mk.injEq] at hc'
  obtain ⟨rfl, rfl⟩ := hc'
  rw [hg] at hg'
  exact ⟨rfl, Option.some.inj hg'⟩

/-- **THE RECORD OF AN ACCEPTING RECORDING LATER CHAIN AT THE LEAF AUTHENTICATOR, PURE AND PINNED**: the three rungs'
pure equations, `PinR` at both later rungs at the record's targets and generators, the lengths and the record. -/
theorem chainT_recP {lr : LeafRule} (lo : LeafOC lr L) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo)
    (w2Root : Dig) (b2 : Batch) (tl : LaterTail) (t' : Tr)
    (h : ((jcLaterChainOCT (auLeaf lo.oc) tags nttLog Gm w2Root b2 tl).run Gr).1 = some t')
    (Ks : Option Dig → Prop) [DecidablePred Ks] (hau : SBFa.AuK Ks (auLeaf lo.oc) tags) (hK : Ks b2.tr.key) :
    ∃ (b3 b4 : Batch) (pt2 pt3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
      b3.tr = runOps (liftH Gr) b2.tr (Link.stpsOps (lStps ⟨Gm.w2, Gm.w3⟩ w2Root b2 tl.second
        (idxCnt Gm.w2.checks Gm.w2.checks) pt2 gens2 (1 + 2 * Gm.w2.checks)))
      ∧ b4.tr = runOps (liftH Gr) b3.tr (Link.stpsOps (lStps ⟨Gm.w3, Gm.w4⟩ tl.second.nextRoot b3 tl.third
        (idxCnt Gm.w3.checks Gm.w3.checks) pt3 gens3 (1 + 2 * Gm.w3.checks)))
      ∧ replayR lr (liftH Gr) tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 tl.second = some b3
      ∧ replayR lr (liftH Gr) tags nttLog ⟨Gm.w3, Gm.w4⟩ tl.second.nextRoot b3 tl.third = some b4
      ∧ verifyBaseR lr (liftH Gr) tags Gm.w4 tl.third.nextRoot b4 tl.base = some t'
      ∧ PinR lr (liftH Gr) tags ⟨Gm.w2, Gm.w3⟩ w2Root b2 tl.second pt2 gens2
      ∧ PinR lr (liftH Gr) tags ⟨Gm.w3, Gm.w4⟩ tl.second.nextRoot b3 tl.third pt3 gens3
      ∧ tl.second.fold.rounds.length = Gm.w2.rowVars ∧ gens2.length = Gm.w2.checks
      ∧ tl.third.fold.rounds.length = Gm.w3.rowVars ∧ gens3.length = Gm.w3.checks
      ∧ ((jcLaterChainOCT (auLeaf lo.oc) tags nttLog Gm w2Root b2 tl).run Gr).2
          = Link.stpsOps (lStps ⟨Gm.w2, Gm.w3⟩ w2Root b2 tl.second (idxCnt Gm.w2.checks Gm.w2.checks) pt2 gens2
              (1 + 2 * Gm.w2.checks))
            ++ (Link.stpsOps (lStps ⟨Gm.w3, Gm.w4⟩ tl.second.nextRoot b3 tl.third (idxCnt Gm.w3.checks Gm.w3.checks)
              pt3 gens3 (1 + 2 * Gm.w3.checks))
            ++ Link.stpsOps (bStps Gm.w4 tl.third.nextRoot b4 tl.base (idxCnt Gm.w4.checks Gm.w4.checks))) := by
  unfold jcLaterChainOCT at h ⊢
  obtain ⟨b3, hb3, h, hrec1⟩ := wOBind_some Gr _ _ h
  obtain ⟨b4, hb4, h, hrec2⟩ := wOBind_some Gr _ _ h
  obtain ⟨r1, r2, r3, gens2, a1, a2, a3, a4, l2, g2, hR2⟩ := rpT_recP Gr _ tags nttLog _ _ b2 _ b3 hb3
  obtain ⟨s1, s2, s3, gens3, c1, c2, c3, c4, l3, g3, hR3⟩ := rpT_recP Gr _ tags nttLog _ _ b3 _ b4 hb4
  have hp3 := hb3
  rw [prj_run, prj_replayA, replayOC_run] at hp3
  have hp4 := hb4
  rw [prj_run, prj_replayA, replayOC_run] at hp4
  have hpB := h
  rw [prj_run, prj_verifyBaseA, verifyBaseOC_run] at hpB
  have ht3 : b3.tr = (jOpsOC b2.tr ((jcReplayOCT (auLeaf lo.oc) tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2
      tl.second).run Gr).2).run Gr :=
    (SBFa.recW_rpT Ks Gr (auLeaf lo.oc) tags hau nttLog _ _ b2 _ hK).2 b3.tr (by rw [hb3]; rfl)
  have hK3 : Ks b3.tr.key := by rw [ht3, jOpsOC_run, FourCut.Pfx.runOps_key4]; exact hK
  have ht4 : b4.tr = (jOpsOC b3.tr ((jcReplayOCT (auLeaf lo.oc) tags nttLog ⟨Gm.w3, Gm.w4⟩ tl.second.nextRoot b3
      tl.third).run Gr).2).run Gr :=
    (SBFa.recW_rpT Ks Gr (auLeaf lo.oc) tags hau nttLog _ _ b3 _ hK3).2 b4.tr (by rw [hb4]; rfl)
  rw [hR2, jOpsOC_run] at ht3
  rw [hR3, jOpsOC_run] at ht4
  refine ⟨b3, b4, r2.2.1, s2.2.1, gens2, gens3, ht3, ht4, hp3, hp4, hpB,
    pin_of_recP Gr lo tags _ _ _ _ r1 r2 r3 gens2 a1 a2 a3 a4,
    pin_of_recP Gr lo tags _ _ _ _ s1 s2 s3 gens3 c1 c2 c3 c4, l2, g2, l3, g3, ?_⟩
  rw [hrec1, hrec2, hR2, hR3, bsT_rec Gr _ tags _ _ b4 _ t' h]

end Rung

/-! ## 2. The recording joint verification at the leaf authenticator -/

section Ver

variable {L : ℕ} (G : QB L → Dig)

/-- **THE RECORDING JOINT VERIFICATION'S RESULT IS THE PURE ONE** at the leaf authenticator (columns within the
check count, the attachment configuration). -/
theorem jVerT_fst_leaf {lr : LeafRule} (lo : LeafOC lr L) {oq : OqF L} (ac : AuContract (auLeaf lo.oc) lr oq)
    (tags : Role → MTag) (kJ : Dig) (nttLog nL : ℕ) (sites : List SiteJ) (child : Tr) (ws : List Fp2) (root : Dig)
    (fr : LaterP) (tail : LaterTail) (hcol : fr.cols.length ≤ sJ.checks) :
    ((jVerT (auLeaf lo.oc) tags (attachmentCfg kJ nttLog) nL shield3bOutJointGeo sites child ws root fr tail).run
        G).1
      = (firstJointR lr (liftH G) tags (attachmentCfg kJ nttLog) sites child ws root fr) >>= fun b2 =>
          laterChainR lr (liftH G) tags nL shield3bOutJointGeo.later fr.nextRoot b2 tail := by
  unfold jVerT
  rw [prj_run, prj_wOBind, SBFjT.prj_firstJointOCAT, jcOBind_run,
    firstJointOCA_run ac G tags (attachmentCfg kJ nttLog) sites child ws root fr ⟨hcol, rfl⟩]
  simp only [laterChainA_run]

/-- **An accepted pure first rung's columns number the source check count.** -/
theorem cols_of_fjR (lr : LeafRule) (tags : Role → MTag) (kJ : Dig) (nttLog : ℕ) (wc : List SiteJ) (child : Tr)
    (ws : List Fp2) (root : Dig) (fr : LaterP) (b2 : Batch)
    (h : firstJointR lr (liftH G) tags (attachmentCfg kJ nttLog) wc child ws root fr = some b2) :
    fr.cols.length = sJ.checks := by
  obtain ⟨tgt, ts, eps, t1, point, ptarget, t2, c', pos, t3', gens, -, hcb, hrd, -, hdf, hfl, hch, hpl, hsc, hbat⟩ :=
    firstJointR_decompose lr (liftH G) tags nttLog kJ wc child ws root fr b2 h
  rw [← hpl]
  exact SBOf.chIdx_len (liftH G) _ _ _ pos t3' hch

/-- **The pure later chain accepts** on its three accepting rungs. -/
theorem laterChainR_of (lr : LeafRule) (tags : Role → MTag) (nL : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 b3 b4 : Batch)
    (tail : LaterTail) (terminal : Tr)
    (h2 : replayR lr (liftH G) tags nL ⟨Gm.w2, Gm.w3⟩ w2Root b2 tail.second = some b3)
    (h3 : replayR lr (liftH G) tags nL ⟨Gm.w3, Gm.w4⟩ tail.second.nextRoot b3 tail.third = some b4)
    (hB : verifyBaseR lr (liftH G) tags Gm.w4 tail.third.nextRoot b4 tail.base = some terminal) :
    laterChainR lr (liftH G) tags nL Gm w2Root b2 tail = some terminal := by
  unfold laterChainR
  rw [h2]
  show (replayR lr (liftH G) tags nL ⟨Gm.w3, Gm.w4⟩ tail.second.nextRoot b3 tail.third >>= fun b4 =>
    verifyBaseR lr (liftH G) tags Gm.w4 tail.third.nextRoot b4 tail.base) = some terminal
  rw [h3]
  exact hB

end Ver

/-! ## 3. The census operations, later rungs pure and pinned -/

section Cen

variable {L : ℕ} (Gr : QB L → Dig)

/-- **`SBZc.cenOps_Zc` AT THE LEAF AUTHENTICATOR WITH THE LATER RUNGS PURE AND PINNED**: on an accepting recording
joint verification the census operations are a `Zc`'s, whose later-rung values satisfy the pure rung equations and
`PinR`. -/
theorem cenOps_ZcP {lr : LeafRule} (lo : LeafOC lr L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ) (kJ : Dig)
    (J : JointGeo) {σ : Type} (b : σ) (x : Tr × Dig × List SiteJ × LaterP) (z : Tr × Tr × List Fp2) (key : Dig)
    (hk : x.1.key = some key) (tl : LaterTail) (t' : Tr)
    (hacc : ((jVerT (auLeaf lo.oc) tags C nL J x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run Gr).1 = some t')
    (off : Option Dig → UInt64) (hoff : off (some kJ) = 0)
    (hG : 0 < sJ.checks ∧ 0 < J.later.w2.checks ∧ 0 < J.later.w3.checks ∧ 0 < J.later.w4.checks)
    (hs : (nsCen J.later).sum < 2 ^ 64)
    (Ks : Option Dig → Prop) [DecidablePred Ks] (hau : SBFa.AuK Ks (auLeaf lo.oc) tags) (hKc : Ks z.2.1.key) :
    ∃ (b2 : Batch) (tgt : Fp2) (ts : List WTerm) (r1 : Fp2 × Tr) (r2 : List Fp2 × Fp2 × Tr × List Fp2)
      (r3 : List ℕ × Tr) (gens : List (ℕ × Fp2 × Fp2)) (b3 b4 : Batch) (pt2 pt3 : Fp2)
      (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
      ((firstJointOCAT (auLeaf lo.oc) tags C x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2).run Gr).1 = some b2
      ∧ b2.tr = runOps (liftH Gr) z.2.1 (Link.stpsOps (fjStpsC x.2.2.2.fold.maskSum x.2.2.2.fold.rounds
          x.2.2.2.nextRoot tgt r2.2.1 gens))
      ∧ b3.tr = runOps (liftH Gr) b2.tr (Link.stpsOps (lStps ⟨J.later.w2, J.later.w3⟩ x.2.2.2.nextRoot b2 tl.second
          (idxCnt J.later.w2.checks J.later.w2.checks) pt2 gens2 (1 + 2 * J.later.w2.checks)))
      ∧ b4.tr = runOps (liftH Gr) b3.tr (Link.stpsOps (lStps ⟨J.later.w3, J.later.w4⟩ tl.second.nextRoot b3 tl.third
          (idxCnt J.later.w3.checks J.later.w3.checks) pt3 gens3 (1 + 2 * J.later.w3.checks)))
      ∧ claimBatch sJ.rowVars sJ.width true [(0, x.2.2.1.map fun c => (c.terms, c.value))] z.2.2 = some (tgt, ts)
      ∧ ((jcDrawFieldOCT (L := L) (runOps (liftH Gr) z.2.1
          [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
           .absorb (ascii "joint-classifier-fold-mask-sum") ([x.2.2.2.fold.maskSum].flatMap Fp2.toBytes)]) true).run
            Gr).1 = some r1
      ∧ ((jcFoldRoundsOCT (L := L) x.2.2.2.fold.rounds [] (x.2.2.2.fold.maskSum.add (r1.1.mul tgt)) r1.2 []).run
          Gr).1 = some r2
      ∧ ((jcChIdxOCT (L := L) (r2.2.2.1.absorb (liftH Gr) (ascii "joint-classifier-w2-root-before-source-columns")
          x.2.2.2.nextRoot.toList) sJ.checks sJ.domain).run Gr).1 = some r3
      ∧ (jcSrcColsOCA (auLeaf lo.oc) tags x.2.1 r2.1 (r3.1.zip x.2.2.2.cols)).run Gr = some gens
      ∧ replayR lr (liftH Gr) tags nL ⟨J.later.w2, J.later.w3⟩ x.2.2.2.nextRoot b2 tl.second = some b3
      ∧ replayR lr (liftH Gr) tags nL ⟨J.later.w3, J.later.w4⟩ tl.second.nextRoot b3 tl.third = some b4
      ∧ verifyBaseR lr (liftH Gr) tags J.later.w4 tl.third.nextRoot b4 tl.base = some t'
      ∧ PinR lr (liftH Gr) tags ⟨J.later.w2, J.later.w3⟩ x.2.2.2.nextRoot b2 tl.second pt2 gens2
      ∧ PinR lr (liftH Gr) tags ⟨J.later.w3, J.later.w4⟩ tl.second.nextRoot b3 tl.third pt3 gens3
      ∧ x.2.2.2.fold.rounds.length = sJ.rowVars ∧ gens.length = sJ.checks
      ∧ tl.second.fold.rounds.length = J.later.w2.rowVars ∧ gens2.length = J.later.w2.checks
      ∧ tl.third.fold.rounds.length = J.later.w3.rowVars ∧ gens3.length = J.later.w3.checks
      ∧ cenOps kJ J (b, some (x, some z), (jVerT (auLeaf lo.oc) tags C nL J x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run
          Gr)
        = Link.stpsOps (Zc kJ key J x.2.1 z.1 x.2.2.2.fold.maskSum x.2.2.2.fold.rounds x.2.2.2.nextRoot tgt r2.2.1
            gens b2 b3 b4 tl pt2 pt3 gens2 gens3)
      ∧ CBHdr.parseR (fun c => WfC (nsCen J.later) (c + off (some kJ)))
          (cenOps kJ J (b, some (x, some z), (jVerT (auLeaf lo.oc) tags C nL J x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2
            tl).run Gr))
        = Zc kJ key J x.2.1 z.1 x.2.2.2.fold.maskSum x.2.2.2.fold.rounds x.2.2.2.nextRoot tgt r2.2.1
            gens b2 b3 b4 tl pt2 pt3 gens2 gens3 := by
  obtain ⟨b2, hb2, hch, hrec⟩ := jVerT_rec Gr (auLeaf lo.oc) tags C nL J _ _ _ _ _ _ t' hacc
  obtain ⟨tgt, ts, r1, r2, r3, gens, hcb, hrl, hr1, hr2, hr3, g6, hg, hlen, hrecF⟩ :=
    fjT_rec Gr (auLeaf lo.oc) tags C _ _ _ _ _ b2 hb2
  have ht2 : b2.tr = (jOpsOC z.2.1 ((firstJointOCAT (auLeaf lo.oc) tags C x.2.2.1 z.2.1 z.2.2 x.2.1
      x.2.2.2).run Gr).2).run Gr :=
    (SBFa.recW_fjT Ks Gr (auLeaf lo.oc) tags hau C _ _ hKc _ _ _).2 b2.tr (by rw [hb2]; rfl)
  rw [hrecF, jOpsOC_run] at ht2
  have hK2 : Ks b2.tr.key := by rw [ht2, FourCut.Pfx.runOps_key4]; exact hKc
  obtain ⟨b3, b4, pt2, pt3, gens2, gens3, ht3, ht4, hb3, hb4, hbs, hP2, hP3, l2, g2, l3, g3, hrecC⟩ :=
    chainT_recP Gr lo tags nL J.later _ b2 tl t' hch Ks hau hK2
  have hgl : gens.length = sJ.checks := by
    rw [hlen, ← g6]
    exact chIdxT_len Gr _ _ _ r3 hr3
  have hops : cenOps kJ J (b, some (x, some z),
      (jVerT (auLeaf lo.oc) tags C nL J x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run Gr)
      = Link.stpsOps (Zc kJ key J x.2.1 z.1 x.2.2.2.fold.maskSum x.2.2.2.fold.rounds x.2.2.2.nextRoot tgt r2.2.1
          gens b2 b3 b4 tl pt2 pt3 gens2 gens3) := by
    rw [cenOps_some kJ J b x z _ key hk, hrec, hrecF, hrecC]
    simp only [Zc, Link.stpsOps_append, Link.stpsOps_opsStps]
  refine ⟨b2, tgt, ts, r1, r2, r3, gens, b3, b4, pt2, pt3, gens2, gens3, hb2, ht2, ht3, ht4, hcb, hr1, hr2, hr3, hg,
    hb3, hb4, hbs,
    hP2, hP3, hrl, hgl, l2, g2, l3, g3, hops, ?_⟩
  rw [hops]
  exact parse_Zc kJ key J _ _ _ _ _ _ _ _ b2 b3 b4 tl pt2 pt3 gens2 gens3 off hoff hrl hgl l2 l3 hG hs

end Cen

/-! ## 4. The bridge at the facts provider's premises -/

section Bridge

variable {L : ℕ} (G : QB L → Dig)

/-- **THE BRIDGE**: on the facts provider's premises (the run's replay returns `(outer, root, wc, fr, tail)`, the
projected wide circuit's site facts, the pure bind, first rung, both later rungs and BASE, `PinR` at rungs 2 and 3),
the recording census replay returns the bind and the record, the record accepts with terminal `terminal`, and the
census operations are `Zc`'s AT THE PROVIDER'S VALUES `b2 b3 bB ptarget2 ptarget3 gens2 gens3`, with the first
rung's pure run equations. -/
theorem bridgeC {lr : LeafRule} (lo : LeafOC lr L) {oq : OqF L} (ac : AuContract (auLeaf lo.oc) lr oq)
    (tags : Role → MTag) (kJ : Dig) (nttLog nL : ℕ) {σ : Type}
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (b : σ × List (List UInt8))
    (outer : Tr) (root : Dig) (wc : List SiteJ) (fr : LaterP) (tail : LaterTail)
    (hP : (P2 b).run G = some (outer, root, wc, fr, tail))
    (hwc : wc.length = 54 ∧ ∀ c ∈ wc, c.terms.length ≤ 3)
    (trial child : Tr) (ws : List Fp2) (b2 b3 bB : Batch) (terminal : Tr) (ptarget2 ptarget3 : Fp2)
    (gens2 gens3 : List (ℕ × Fp2 × Fp2))
    (hbind : bindJoint (liftH G) kJ shield3bOutJointGeo ZK60.J.sites outer root wc = some (trial, child, ws))
    (hfirst : firstJointR lr (liftH G) tags (attachmentCfg kJ nttLog) wc child ws root fr = some b2)
    (h2 : replayR lr (liftH G) tags nL ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ fr.nextRoot b2
      tail.second = some b3)
    (h3 : replayR lr (liftH G) tags nL ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩
      tail.second.nextRoot b3 tail.third = some bB)
    (hB : verifyBaseR lr (liftH G) tags shield3bOutJointGeo.later.w4 tail.third.nextRoot bB tail.base = some terminal)
    (hp2 : PinR lr (liftH G) tags ⟨shield3bOutJointGeo.later.w2, shield3bOutJointGeo.later.w3⟩ fr.nextRoot b2
      tail.second ptarget2 gens2)
    (hp3 : PinR lr (liftH G) tags ⟨shield3bOutJointGeo.later.w3, shield3bOutJointGeo.later.w4⟩ tail.second.nextRoot
      b3 tail.third ptarget3 gens3)
    (off : Option Dig → UInt64) (hoff : off (some kJ) = 0) (hau : SBFa.AuK (SBNs.KsC kJ) (auLeaf lo.oc) tags) :
    (RbC2 (auLeaf lo.oc) tags (attachmentCfg kJ nttLog) nL P2 kJ shield3bOutJointGeo b).run G
        = (b, some ((outer, root, wc, fr), some (trial, child, ws)),
            (jVerT (auLeaf lo.oc) tags (attachmentCfg kJ nttLog) nL shield3bOutJointGeo wc child ws root fr tail).run
              G)
      ∧ ((jVerT (auLeaf lo.oc) tags (attachmentCfg kJ nttLog) nL shield3bOutJointGeo wc child ws root fr tail).run
          G).1 = some terminal
      ∧ ∃ (key : Dig) (tgt : Fp2) (ts : List WTerm) (r1 : Fp2 × Tr) (r2 : List Fp2 × Fp2 × Tr × List Fp2)
          (r3 : List ℕ × Tr) (gens : List (ℕ × Fp2 × Fp2)),
        outer.key = some key
        ∧ child = runOps (liftH G) (Tr.newKeyed (liftH G) (ascii jointOpening) (some kJ))
            (jointChildOps kJ key shield3bOutJointGeo root trial)
        ∧ b2.tr = runOps (liftH G) child (Link.stpsOps (fjStpsC fr.fold.maskSum fr.fold.rounds fr.nextRoot tgt r2.2.1
            gens))
        ∧ b3.tr = runOps (liftH G) b2.tr (Link.stpsOps (lStps ⟨shield3bOutJointGeo.later.w2,
            shield3bOutJointGeo.later.w3⟩ fr.nextRoot b2 tail.second
            (idxCnt shield3bOutJointGeo.later.w2.checks shield3bOutJointGeo.later.w2.checks) ptarget2 gens2
            (1 + 2 * shield3bOutJointGeo.later.w2.checks)))
        ∧ bB.tr = runOps (liftH G) b3.tr (Link.stpsOps (lStps ⟨shield3bOutJointGeo.later.w3,
            shield3bOutJointGeo.later.w4⟩ tail.second.nextRoot b3 tail.third
            (idxCnt shield3bOutJointGeo.later.w3.checks shield3bOutJointGeo.later.w3.checks) ptarget3 gens3
            (1 + 2 * shield3bOutJointGeo.later.w3.checks)))
        ∧ claimBatch sJ.rowVars sJ.width true [(0, wc.map fun c => (c.terms, c.value))] ws = some (tgt, ts)
        ∧ drawField (liftH G) (runOps (liftH G) child
            [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
             .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)]) true
            = some r1
        ∧ foldRounds (liftH G) fr.fold.rounds [] (fr.fold.maskSum.add (r1.1.mul tgt)) r1.2 [] = some r2
        ∧ (r2.2.2.1.absorb (liftH G) (ascii "joint-classifier-w2-root-before-source-columns")
            fr.nextRoot.toList).challengeIndices (liftH G) sJ.checks sJ.domain = some r3
        ∧ srcColsR lr (liftH G) tags sJ root r2.1 r3.1 fr.cols = some gens
        ∧ fr.fold.rounds.length = sJ.rowVars ∧ gens.length = sJ.checks
        ∧ tail.second.fold.rounds.length = shield3bOutJointGeo.later.w2.rowVars
        ∧ gens2.length = shield3bOutJointGeo.later.w2.checks
        ∧ tail.third.fold.rounds.length = shield3bOutJointGeo.later.w3.rowVars
        ∧ gens3.length = shield3bOutJointGeo.later.w3.checks
        ∧ cenOps kJ shield3bOutJointGeo
            ((RbC2 (auLeaf lo.oc) tags (attachmentCfg kJ nttLog) nL P2 kJ shield3bOutJointGeo b).run G)
          = Link.stpsOps (Zc kJ key shield3bOutJointGeo root trial fr.fold.maskSum fr.fold.rounds fr.nextRoot tgt
              r2.2.1 gens b2 b3 bB tail ptarget2 ptarget3 gens2 gens3)
        ∧ CBHdr.parseR (fun c => WfC (nsCen shield3bOutJointGeo.later) (c + off (some kJ)))
            (cenOps kJ shield3bOutJointGeo
              ((RbC2 (auLeaf lo.oc) tags (attachmentCfg kJ nttLog) nL P2 kJ shield3bOutJointGeo b).run G))
          = Zc kJ key shield3bOutJointGeo root trial fr.fold.maskSum fr.fold.rounds fr.nextRoot tgt r2.2.1 gens b2 b3
              bB tail ptarget2 ptarget3 gens2 gens3 := by
  have hs54 : ZK60.J.sites = 54 := by decide
  have hz : (bindJointOC (L := L) kJ shield3bOutJointGeo 54 outer root wc).run G = some (trial, child, ws) := by
    rw [bindJointOC_run G kJ shield3bOutJointGeo 54 outer root wc ⟨rfl, hwc.1, hwc.2⟩, ← hs54]
    exact hbind
  have hRb := SBPe.RbC2_runSS (auLeaf lo.oc) tags (attachmentCfg kJ nttLog) nL P2 kJ shield3bOutJointGeo b G
    (outer, root, wc, fr, tail) (trial, child, ws) hP hz
  have hcol := cols_of_fjR G lr tags kJ nttLog wc child ws root fr b2 hfirst
  have hacc : ((jVerT (auLeaf lo.oc) tags (attachmentCfg kJ nttLog) nL shield3bOutJointGeo wc child ws root fr
      tail).run G).1 = some terminal := by
    rw [jVerT_fst_leaf G lo ac tags kJ nttLog nL wc child ws root fr tail hcol.le, hfirst, jcOB_some]
    exact laterChainR_of G lr tags nL _ fr.nextRoot b2 b3 bB tail terminal h2 h3 hB
  obtain ⟨key, hk, -, -, hch⟩ := SBPe.bindDec kJ shield3bOutJointGeo G outer root wc (trial, child, ws) hz
  rw [jOpsOC_run, jcNewOC_run] at hch
  change child = _ at hch
  have hKc : SBNs.KsC kJ child.key := by
    show child.key = some kJ
    rw [hch, FourCut.Pfx.runOps_key4]
    rfl
  refine ⟨hRb, hacc, ?_⟩
  obtain ⟨b2', tgt, ts, r1, r2, r3, gens, b3', b4', pt2, pt3, gens2', gens3', hb2', ht2, ht3, ht4, hcb, hr1, hr2, hr3,
    hg, hb3', hb4', -, hP2', hP3', hrl, hgl, l2, g2, l3, g3, hops, hparse⟩ :=
    cenOps_ZcP G lo tags (attachmentCfg kJ nttLog) nL kJ shield3bOutJointGeo b (outer, root, wc, fr)
      (trial, child, ws) key hk tail terminal hacc off hoff SBZc.geoS SBZc.sumS (SBNs.KsC kJ) hau hKc
  -- the record's values are the provider's
  have e2 : b2' = b2 := by
    rw [firstJointOCAT_fst, firstJointOCA_run ac G tags (attachmentCfg kJ nttLog) wc child ws root fr
      ⟨hcol.le, rfl⟩, hfirst] at hb2'
    exact (Option.some.inj hb2').symm
  subst e2
  have e3 : b3' = b3 := Option.some.inj (hb3'.symm.trans h2)
  subst e3
  have e4 : b4' = bB := Option.some.inj (hb4'.symm.trans h3)
  subst e4
  obtain ⟨rfl, rfl⟩ := pinR_uniq hP2' hp2
  obtain ⟨rfl, rfl⟩ := pinR_uniq hP3' hp3
  rw [prj_run, prj_jcDrawFieldOCT, jcDrawFieldOC_run] at hr1
  rw [prj_run, prj_jcFoldRoundsOCT, jcFoldRoundsOC_run] at hr2
  rw [prj_run, prj_jcChIdxOCT, jcChIdxOC_run] at hr3
  rw [jcSrcColsOCA_run ac] at hg
  rw [hRb]
  exact ⟨key, tgt, ts, r1, r2, r3, gens, hk, hch, ht2, ht3, ht4, hcb, hr1, hr2, hr3, hg, hrl, hgl, l2, g2, l3, g3, hops, hparse⟩

end Bridge

/-! ## Non-vacuity -/

/-- `SBZc`'s (a two-run step list parses under `WfC [2, 1]`; failure control: under `WfC [1, 1]` it is not
whole-stepped). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBZc.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBZc.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBBp
