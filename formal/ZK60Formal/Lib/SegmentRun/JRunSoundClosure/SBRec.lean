/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-hd1, the census window's step list, part 1: **the records of
an accepting recording joint verification**.

The census window's heads are the lifted heads of the census operations' whole-step parse (`SBHdC.cenOps`: the
child's eight header absorbs, then the record of `SBRb2.jVerT`). Here the record is identified with explicit step
lists on acceptance, so that the parse is a known step list (`CBHdr.parseR_eq`):

* **`fjStpsC`** (the joint first rung's steps: `SBHrC.s2C` at `m2 := idxCnt sJ.checks sJ.checks`, `t3StpsC`,
  `batStpsC (1 + 2·|gens|)`), **`fjT_rec`**: an accepting `SBFjT.firstJointOCAT` (any column authenticator) records
  `stpsOps (fjStpsC ..)` at its own batched target, fold result and generator list, with the run equations of its
  parts;
* **`rpT_rec`**: an accepting later rung `TwRung.jcReplayOCT` records `stpsOps (LaterRd.lStps T root b p m2 pt gens
  (1 + 2·|gens|))` at `m2 := idxCnt T.src.checks T.src.checks`;
* **`bsT_rec`**: an accepting `TwRung.jcVerifyBaseOCT` records `stpsOps (LaterBaseRd.bStps s root b p m2)`;
* **`chainT_rec`**: an accepting `TwRung.jcLaterChainOCT` records the two rungs' steps then BASE's;
* **`jVerT_rec`**: an accepting `SBRb2.jVerT` records the first rung's steps then the later chain's.

No premise. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the step-list identity at a concrete one-round, one-generator BASE-free
instance (`fx_ops`); failure control: a refused later rung records nothing past its guards (`fx_refuse`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRecJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRb2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHrC
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterBaseRd
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRec

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcDrawFieldOC jcFoldRoundsOC jcChIdxOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung (jcLaterT0Ops jcLaterT3Ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwHead (wBind_rec wBind_run1 wLift_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecJ (none_ne wBind_eq wOGuard_some wOBind_some wOps_run jcAbOCT_run
  wLift_fst foldOpsT foldT_rec chIdxT_rec drawsT_rec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFjT (firstJointOCAT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHrC (s2C t3StpsC batStpsC foldAbC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ (jcSrcColsOCA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (jVerT)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (jointT3Ops)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lStps lPre rsL lt3Stps rsLB rdStps_append)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd (bStps bPre rsB0 bMsg rsB1)

/-! ## 1. Step lists as operations -/

section Ops

theorem ops_sq (n : ℕ) : Link.stpsOps [Link.Stp.sq n] = List.replicate n Op.squeeze := by
  simp [Link.stpsOps, Link.Stp.ops]

theorem ops_ab (l x : List UInt8) : Link.stpsOps [Link.Stp.ab l x] = [Op.absorb l x] := by
  simp [Link.stpsOps, Link.Stp.ops]

theorem foldAbC_ops : ∀ ms : List (Fp2 × Fp2), Link.stpsOps (foldStps (foldAbC ms)) = foldOpsT ms
  | [] => rfl
  | m :: ms => by
    have ih := foldAbC_ops ms
    unfold foldAbC foldStps at ih ⊢
    rw [List.map_cons, List.flatMap_cons, Link.stpsOps_append, ih]
    unfold foldOpsT
    rw [List.flatMap_cons]
    rfl

theorem fRs_ops : ∀ ms : List (Fp2 × Fp2), Link.stpsOps (rdStps (fRs ms)) = foldOpsT ms
  | [] => rfl
  | m :: ms => by
    have ih := fRs_ops ms
    unfold fRs rdStps at ih ⊢
    rw [List.map_cons, List.flatMap_cons, Link.stpsOps_append, ih]
    unfold foldOpsT
    rw [List.flatMap_cons]
    rfl

theorem t3C_gops : ∀ gens : List (ℕ × Fp2 × Fp2),
    Link.stpsOps (gens.flatMap (fun g =>
      [Link.Stp.ab (ascii "joint-classifier-sampled-source-index") (le64 (UInt64.ofNat g.1)),
        Link.Stp.ab (ascii "joint-classifier-authenticated-source-and-u") (fpB [g.2.1, g.2.2])]))
      = gens.flatMap fun g => [Op.absorb (ascii "joint-classifier-sampled-source-index") (le64 (UInt64.ofNat g.1)),
        Op.absorb (ascii "joint-classifier-authenticated-source-and-u") ([g.2.1, g.2.2].flatMap Fp2.toBytes)]
  | [] => rfl
  | g :: gs => by
    rw [List.flatMap_cons, Link.stpsOps_append, t3C_gops gs, List.flatMap_cons]
    rfl

theorem t3C_ops (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : Link.stpsOps (t3StpsC pt gens) = jointT3Ops pt gens := by
  unfold t3StpsC jointT3Ops
  rw [Link.stpsOps_cons, t3C_gops]
  rfl

theorem lt3_gops : ∀ gens : List (ℕ × Fp2 × Fp2),
    Link.stpsOps (gens.flatMap (fun g =>
      [Link.Stp.ab (ascii "b6b-later-old-index") (le64 (UInt64.ofNat g.1)),
        Link.Stp.ab (ascii "b6b-later-old-targets") (fpB [g.2.1, g.2.2])]))
      = gens.flatMap fun g => [Op.absorb (ascii "b6b-later-old-index") (le64 (UInt64.ofNat g.1)),
        Op.absorb (ascii "b6b-later-old-targets") ([g.2.1, g.2.2].flatMap Fp2.toBytes)]
  | [] => rfl
  | g :: gs => by
    rw [List.flatMap_cons, Link.stpsOps_append, lt3_gops gs, List.flatMap_cons]
    rfl

theorem lt3C_opsR (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : Link.stpsOps (lt3Stps pt gens) = jcLaterT3Ops pt gens := by
  unfold lt3Stps jcLaterT3Ops
  rw [Link.stpsOps_cons, lt3_gops]
  rfl

/-- **The joint first rung's steps**: `s2C` (target, mask sum, `ε`, fold rounds, W2 root, positions), `jointT3`'s
absorbs, the BAT label and its draws. -/
def fjStpsC (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    List Link.Stp :=
  s2C ms rs w2 (idxCnt sJ.checks sJ.checks) tgt ++ (t3StpsC pt gens ++ batStpsC (1 + 2 * gens.length))

theorem fjStpsC_ops (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    Link.stpsOps (fjStpsC ms rs w2 tgt pt gens)
      = [Op.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
          Op.absorb (ascii "joint-classifier-fold-mask-sum") ([ms].flatMap Fp2.toBytes)]
        ++ ([Op.squeeze] ++ (foldOpsT rs ++ ([Op.absorb (ascii "joint-classifier-w2-root-before-source-columns")
          w2.toList] ++ (List.replicate (idxCnt sJ.checks sJ.checks) Op.squeeze ++ (jointT3Ops pt gens
        ++ (Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")
          :: List.replicate (1 + 2 * gens.length) Op.squeeze)))))) := by
  unfold fjStpsC s2C batStpsC
  rw [Link.stpsOps_append, Link.stpsOps_append, t3C_ops]
  simp only [Link.stpsOps_cons, Link.stpsOps_append, foldAbC_ops, Link.stpsOps_nil, Link.Stp.ops, List.append_nil,
    List.cons_append, List.nil_append, List.append_assoc, fpB, List.replicate_one, List.singleton_append]

theorem lStps_ops (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (m2 : ℕ) (pt : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) (wB : ℕ) :
    Link.stpsOps (lStps T root b p m2 pt gens wB)
      = jcLaterT0Ops T root b p ++ ([Op.squeeze] ++ (foldOpsT p.fold.rounds
        ++ ([Op.absorb (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList]
        ++ (List.replicate m2 Op.squeeze ++ (jcLaterT3Ops pt gens
        ++ (Op.absorb (ascii "b6b-later-bat-weights") (ascii "scalar,ordered-source-and-u")
          :: List.replicate wB Op.squeeze)))))) := by
  unfold lStps lPre rsL rsLB
  rw [Link.stpsOps_append, Link.stpsOps_append, Link.stpsOps_append, lt3C_opsR, rdStps_cons]
  simp only [Link.stpsOps_cons, Link.stpsOps_append, Link.stpsOps_nil, rdStps_append, fRs_ops]
  simp only [rdStps, List.flatMap_cons, List.flatMap_nil, Link.stpsOps_cons, Link.stpsOps_append, Link.stpsOps_nil,
    Link.Stp.ops, List.append_nil, List.cons_append, List.nil_append, List.append_assoc, fpB, jcLaterT0Ops,
    List.replicate_one]

theorem bStps_ops (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (m2 : ℕ) :
    Link.stpsOps (bStps s root b p m2)
      = [.absorb (ascii "b6b-base-geometry") s.bytes, .absorb (ascii "b6b-base-data-root") root.toList,
          .absorb (ascii "b6b-base-independent-mask-root") p.maskRoot.toList,
          .absorb (ascii "b6b-base-targets") ([b.target, p.maskTarget].flatMap Fp2.toBytes)]
        ++ ([Op.squeeze] ++ ([.absorb (ascii "b6b-base-masked-message") (p.msg.flatMap Fp2.toBytes),
          .absorb (ascii "b6b-base-masked-pads") (p.pads.flatMap Fp2.toBytes)]
        ++ List.replicate m2 Op.squeeze)) := by
  unfold bStps bPre rsB0 bMsg rsB1
  simp only [rdStps, List.flatMap_cons, List.flatMap_nil, Link.stpsOps_cons, Link.stpsOps_append, Link.stpsOps_nil,
    Link.Stp.ops, List.append_nil, List.cons_append, List.nil_append, List.append_assoc, fpB, List.replicate_one]

end Ops

/-! ## 2. The records -/

section Rec

variable {L : ℕ} (Gr : QB L → Dig)

theorem jcLaterColsOCA_len (au : AuOC L) (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × Opened)) (gens : List (ℕ × Fp2 × Fp2)),
      (jcLaterColsOCA au tags T root point xs).run Gr = some gens → gens.length = xs.length
  | [], gens, h => by
    have h' : (some [] : Option (List (ℕ × Fp2 × Fp2))) = some gens := h
    rw [← Option.some.inj h']
    rfl
  | x :: xs, gens, h => by
    rw [jcLaterColsOCA, OC.run_bind] at h
    split at h
    · exact (none_ne h).elim
    · rw [OC.run_bind] at h
      rcases hr : (jcLaterColsOCA au tags T root point xs).run Gr with _ | gs
      · rw [hr] at h
        exact (none_ne h).elim
      · rw [hr] at h
        have h' : (some (_ :: gs) : Option (List (ℕ × Fp2 × Fp2))) = some gens := h
        rw [← Option.some.inj h', List.length_cons, List.length_cons,
          jcLaterColsOCA_len au tags T root point xs gs hr]

theorem jcSrcColsOCA_len (au : AuOC L) (tags : Role → MTag) (root : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × Opened)) (gens : List (ℕ × Fp2 × Fp2)),
      (jcSrcColsOCA au tags root point xs).run Gr = some gens → gens.length = xs.length
  | [], gens, h => by
    have h' : (some [] : Option (List (ℕ × Fp2 × Fp2))) = some gens := h
    rw [← Option.some.inj h']
    rfl
  | x :: xs, gens, h => by
    rw [jcSrcColsOCA, OC.run_bind] at h
    split at h
    · exact (none_ne h).elim
    · rw [OC.run_bind] at h
      rcases hr : (jcSrcColsOCA au tags root point xs).run Gr with _ | gs
      · rw [hr] at h
        exact (none_ne h).elim
      · rw [hr] at h
        have h' : (some (_ :: gs) : Option (List (ℕ × Fp2 × Fp2))) = some gens := h
        rw [← Option.some.inj h', List.length_cons, List.length_cons,
          jcSrcColsOCA_len au tags root point xs gs hr]

/-- **THE RECORD OF AN ACCEPTING JOINT FIRST RUNG** (any column authenticator). -/
theorem fjT_rec (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ) (child : Tr)
    (ws : List Fp2) (root : Dig) (fr : LaterP) (b : Batch)
    (h : ((firstJointOCAT au tags C sites child ws root fr).run Gr).1 = some b) :
    ∃ (tgt : Fp2) (ts : List WTerm) (r1 : Fp2 × Tr) (r2 : List Fp2 × Fp2 × Tr × List Fp2) (r3 : List ℕ × Tr)
      (gens : List (ℕ × Fp2 × Fp2)),
      claimBatch sJ.rowVars sJ.width true [(0, sites.map fun c => (c.terms, c.value))] ws = some (tgt, ts)
      ∧ fr.fold.rounds.length = sJ.rowVars
      ∧ ((jcDrawFieldOCT (L := L) (runOps (liftH Gr) child
          [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
           .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)]) true).run Gr).1
          = some r1
      ∧ ((jcFoldRoundsOCT (L := L) fr.fold.rounds [] (fr.fold.maskSum.add (r1.1.mul tgt)) r1.2 []).run Gr).1
          = some r2
      ∧ ((jcChIdxOCT (L := L) (r2.2.2.1.absorb (liftH Gr) (ascii "joint-classifier-w2-root-before-source-columns")
          fr.nextRoot.toList) sJ.checks sJ.domain).run Gr).1 = some r3
      ∧ r3.1.length = fr.cols.length
      ∧ (jcSrcColsOCA au tags root r2.1 (r3.1.zip fr.cols)).run Gr = some gens
      ∧ gens.length = fr.cols.length
      ∧ ((firstJointOCAT au tags C sites child ws root fr).run Gr).2
          = Link.stpsOps (fjStpsC fr.fold.maskSum fr.fold.rounds fr.nextRoot tgt r2.2.1 gens) := by
  unfold firstJointOCAT at h ⊢
  obtain ⟨-, e1⟩ := wOGuard_some Gr _ _ h
  rw [e1] at h ⊢
  obtain ⟨-, e2⟩ := wOGuard_some Gr _ _ h
  rw [e2] at h ⊢
  revert h
  split
  · intro h
    exact (none_ne h).elim
  rename_i tgt ts hcb
  intro h
  obtain ⟨g3, e3⟩ := wOGuard_some Gr _ _ h
  rw [e3] at h ⊢
  obtain ⟨-, e4⟩ := wOGuard_some Gr _ _ h
  rw [e4] at h ⊢
  rw [wBind_eq Gr (wOps child _) _ _ _ (wOps_run Gr child _)] at h ⊢
  obtain ⟨r1, hr1, h, hrec1⟩ := wOBind_some Gr _ _ h
  rw [hrec1, BatRecJ.jcDrawFieldOCT_snd]
  obtain ⟨r2, hr2, h, hrec2⟩ := wOBind_some Gr _ _ h
  rw [hrec2, foldT_rec Gr _ _ _ _ _ r2 hr2]
  rw [wBind_eq Gr _ _ _ _ (jcAbOCT_run Gr _ _ _)] at h ⊢
  obtain ⟨r3, hr3, h, hrec3⟩ := wOBind_some Gr _ _ h
  rw [hrec3, chIdxT_rec Gr _ _ _ r3 hr3]
  obtain ⟨g6, e6⟩ := wOGuard_some Gr _ _ h
  rw [e6] at h ⊢
  obtain ⟨gens, hg, h, hrec4⟩ := wOBind_some Gr _ _ h
  rw [hrec4, wLift_run]
  rw [wLift_fst] at hg
  obtain ⟨-, e8⟩ := wOGuard_some Gr _ _ h
  rw [e8] at h ⊢
  rw [wBind_eq Gr (wOps r3.2 _) _ _ _ (wOps_run Gr r3.2 _)] at h ⊢
  obtain ⟨r5, hr5, -, hrec5⟩ := wOBind_some Gr _ _ h
  rw [hrec5, drawsT_rec Gr _ _ _ _ _ r5 hr5]
  have hlen : gens.length = fr.cols.length := by
    rw [jcSrcColsOCA_len Gr au tags root r2.1 _ gens hg, List.length_zip, g6, Nat.min_self]
  refine ⟨tgt, ts, r1, r2, r3, gens, hcb, g3, hr1, hr2, hr3, g6, hg, hlen, ?_⟩
  rw [fjStpsC_ops]
  simp only [wRet, OC.run, List.append_nil, List.nil_append, List.append_assoc, List.cons_append]

/-- **THE RECORD OF AN ACCEPTING LATER RUNG** (any column authenticator). -/
theorem rpT_rec (au : AuOC L) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP)
    (b' : Batch) (h : ((jcReplayOCT au tags nttLog T root b p).run Gr).1 = some b') :
    ∃ (r2 : List Fp2 × Fp2 × Tr × List Fp2) (gens : List (ℕ × Fp2 × Fp2)),
      p.fold.rounds.length = T.src.rowVars
      ∧ ((jcReplayOCT au tags nttLog T root b p).run Gr).2
          = Link.stpsOps (lStps T root b p (idxCnt T.src.checks T.src.checks) r2.2.1 gens (1 + 2 * gens.length)) := by
  unfold jcReplayOCT at h ⊢
  obtain ⟨g1, e1⟩ := wOGuard_some Gr _ _ h
  rw [e1] at h ⊢
  obtain ⟨-, e2⟩ := wOGuard_some Gr _ _ h
  rw [e2] at h ⊢
  obtain ⟨-, e3⟩ := wOGuard_some Gr _ _ h
  rw [e3] at h ⊢
  rw [wBind_eq Gr (wOps b.tr (jcLaterT0Ops T root b p)) _ _ _ (wOps_run Gr b.tr (jcLaterT0Ops T root b p))] at h ⊢
  generalize runOps (liftH Gr) b.tr (jcLaterT0Ops T root b p) = t0 at h ⊢
  obtain ⟨r1, -, h, hrec1⟩ := wOBind_some Gr (jcDrawFieldOCT _ b.allowZero) _ h
  rw [hrec1, BatRecJ.jcDrawFieldOCT_snd]
  obtain ⟨-, e4⟩ := wOGuard_some Gr _ _ h
  rw [e4] at h ⊢
  obtain ⟨r2, hr2, h, hrec2⟩ := wOBind_some Gr _ _ h
  rw [hrec2, foldT_rec Gr _ _ _ _ _ r2 hr2]
  rw [wBind_eq Gr _ _ _ _ (jcAbOCT_run Gr _ _ _)] at h ⊢
  obtain ⟨r3, hr3, h, hrec3⟩ := wOBind_some Gr _ _ h
  rw [hrec3, chIdxT_rec Gr _ _ _ r3 hr3]
  obtain ⟨-, e5⟩ := wOGuard_some Gr _ _ h
  rw [e5] at h ⊢
  obtain ⟨-, e6⟩ := wOGuard_some Gr _ _ h
  rw [e6] at h ⊢
  obtain ⟨gens, -, h, hrec4⟩ := wOBind_some Gr _ _ h
  rw [hrec4, wLift_run]
  obtain ⟨-, e7⟩ := wOGuard_some Gr _ _ h
  rw [e7] at h ⊢
  rw [wBind_eq Gr (wOps r3.2 _) _ _ _ (wOps_run Gr r3.2 _)] at h ⊢
  obtain ⟨r5, hr5, -, hrec5⟩ := wOBind_some Gr _ _ h
  rw [hrec5, drawsT_rec Gr _ _ _ _ _ r5 hr5]
  refine ⟨r2, gens, g1, ?_⟩
  rw [lStps_ops]
  simp only [wRet, OC.run, List.append_nil, List.nil_append, List.append_assoc, List.cons_append]

/-- **THE RECORD OF AN ACCEPTING BASE** (any column authenticator). -/
theorem bsT_rec (au : AuOC L) (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (t' : Tr)
    (h : ((jcVerifyBaseOCT au tags s root b p).run Gr).1 = some t') :
    ((jcVerifyBaseOCT au tags s root b p).run Gr).2 = Link.stpsOps (bStps s root b p (idxCnt s.checks s.checks)) := by
  unfold jcVerifyBaseOCT at h ⊢
  obtain ⟨-, e1⟩ := wOGuard_some Gr _ _ h
  rw [e1] at h ⊢
  obtain ⟨-, e2⟩ := wOGuard_some Gr _ _ h
  rw [e2] at h ⊢
  rw [wBind_eq Gr (wOps b.tr _) _ _ _ (wOps_run Gr b.tr _)] at h ⊢
  generalize runOps (liftH Gr) b.tr [.absorb (ascii "b6b-base-geometry") s.bytes,
    .absorb (ascii "b6b-base-data-root") root.toList,
    .absorb (ascii "b6b-base-independent-mask-root") p.maskRoot.toList,
    .absorb (ascii "b6b-base-targets") ([b.target, p.maskTarget].flatMap Fp2.toBytes)] = t1 at h ⊢
  obtain ⟨r1, -, h, hrec1⟩ := wOBind_some Gr (jcDrawFieldOCT _ b.allowZero) _ h
  rw [hrec1, BatRecJ.jcDrawFieldOCT_snd]
  obtain ⟨-, e3⟩ := wOGuard_some Gr _ _ h
  rw [e3] at h ⊢
  obtain ⟨-, e4⟩ := wOGuard_some Gr _ _ h
  rw [e4] at h ⊢
  rw [wBind_eq Gr (wOps r1.2 _) _ _ _ (wOps_run Gr r1.2 _)] at h ⊢
  obtain ⟨r3, hr3, h, hrec3⟩ := wOBind_some Gr _ _ h
  rw [hrec3, chIdxT_rec Gr _ _ _ r3 hr3]
  obtain ⟨-, e5⟩ := wOGuard_some Gr _ _ h
  rw [e5] at h ⊢
  obtain ⟨-, e6⟩ := wOGuard_some Gr _ _ h
  rw [e6] at h ⊢
  obtain ⟨-, e7⟩ := wOGuard_some Gr _ _ h
  rw [e7] at h ⊢
  obtain ⟨u, -, -, hrec4⟩ := wOBind_some Gr _ _ h
  rw [hrec4, wLift_run, bStps_ops]
  simp only [wRet, OC.run, List.append_nil, List.nil_append, List.append_assoc, List.cons_append]

/-- **THE RECORD OF AN ACCEPTING LATER CHAIN**: W2's rung steps, W3's, then BASE's. -/
theorem chainT_rec (au : AuOC L) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch)
    (tl : LaterTail) (t' : Tr) (h : ((jcLaterChainOCT au tags nttLog Gm w2Root b2 tl).run Gr).1 = some t') :
    ∃ (b3 b4 : Batch) (pt2 pt3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
      ((jcReplayOCT au tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 tl.second).run Gr).1 = some b3
      ∧ ((jcReplayOCT au tags nttLog ⟨Gm.w3, Gm.w4⟩ tl.second.nextRoot b3 tl.third).run Gr).1 = some b4
      ∧ ((jcVerifyBaseOCT au tags Gm.w4 tl.third.nextRoot b4 tl.base).run Gr).1 = some t'
      ∧ ((jcLaterChainOCT au tags nttLog Gm w2Root b2 tl).run Gr).2
          = Link.stpsOps (lStps ⟨Gm.w2, Gm.w3⟩ w2Root b2 tl.second (idxCnt Gm.w2.checks Gm.w2.checks) pt2 gens2
              (1 + 2 * gens2.length))
            ++ (Link.stpsOps (lStps ⟨Gm.w3, Gm.w4⟩ tl.second.nextRoot b3 tl.third (idxCnt Gm.w3.checks Gm.w3.checks)
              pt3 gens3 (1 + 2 * gens3.length))
            ++ Link.stpsOps (bStps Gm.w4 tl.third.nextRoot b4 tl.base (idxCnt Gm.w4.checks Gm.w4.checks))) := by
  unfold jcLaterChainOCT at h ⊢
  obtain ⟨b3, hb3, h, hrec1⟩ := wOBind_some Gr _ _ h
  obtain ⟨b4, hb4, h, hrec2⟩ := wOBind_some Gr _ _ h
  obtain ⟨r2, gens2, -, hR2⟩ := rpT_rec Gr au tags nttLog _ _ b2 _ b3 hb3
  obtain ⟨r3, gens3, -, hR3⟩ := rpT_rec Gr au tags nttLog _ _ b3 _ b4 hb4
  refine ⟨b3, b4, r2.2.1, r3.2.1, gens2, gens3, hb3, hb4, h, ?_⟩
  rw [hrec1, hrec2, hR2, hR3, bsT_rec Gr au tags _ _ b4 _ t' h]

/-- **THE RECORD OF AN ACCEPTING JOINT VERIFICATION**: the first rung's steps, then the later chain's. -/
theorem jVerT_rec (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ) (J : JointGeo) (sites : List SiteJ)
    (child : Tr) (ws : List Fp2) (root : Dig) (fr : LaterP) (tail : LaterTail) (t' : Tr)
    (h : ((jVerT au tags C nL J sites child ws root fr tail).run Gr).1 = some t') :
    ∃ b2 : Batch, ((firstJointOCAT au tags C sites child ws root fr).run Gr).1 = some b2
      ∧ ((jcLaterChainOCT au tags nL J.later fr.nextRoot b2 tail).run Gr).1 = some t'
      ∧ ((jVerT au tags C nL J sites child ws root fr tail).run Gr).2
        = ((firstJointOCAT au tags C sites child ws root fr).run Gr).2
          ++ ((jcLaterChainOCT au tags nL J.later fr.nextRoot b2 tail).run Gr).2 := by
  unfold jVerT at h ⊢
  obtain ⟨b2, hb2, h, hrec⟩ := wOBind_some Gr _ _ h
  exact ⟨b2, hb2, h, hrec⟩

end Rec

/-! ## Non-vacuity -/

section NonVac

/-- A one-round, one-generator step list. -/
def fxRcR : List (Fp2 × Fp2) := [(Fp2.zero, Fp2.zero)]

def fxRcG : List (ℕ × Fp2 × Fp2) := [(0, Fp2.zero, Fp2.zero)]

theorem fx_ops : Link.stpsOps (fjStpsC Fp2.zero fxRcR zeroDig Fp2.zero Fp2.zero fxRcG) ≠ [] := by
  rw [fjStpsC_ops]
  simp

theorem fx_refuse (G : QB 64 → Dig) (au : AuOC 64) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig)
    (b : Batch) (p : LaterP) (hp : ¬ p.fold.rounds.length = T.src.rowVars) :
    (jcReplayOCT au tags nttLog T root b p).run G = (none, []) := by
  unfold jcReplayOCT wOGuard
  rw [if_neg hp]
  rfl

/-- The component's non-vacuity: the joint first rung's step list at a concrete instance is nonempty and identified
with its operations (`fx_ops`); failure control: a later rung refused at its first guard records nothing
(`fx_refuse`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (Fp2 × Fp2) × List (ℕ × Fp2 × Fp2)
  premises x := x.1 = fxRcR ∧ x.2 = fxRcG
  honestAccepts x := Link.stpsOps (fjStpsC Fp2.zero x.1 zeroDig Fp2.zero Fp2.zero x.2) ≠ []
    ∧ (∀ (G : QB 64 → Dig) (au : AuOC 64) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch)
        (p : LaterP), ¬ p.fold.rounds.length = T.src.rowVars → (jcReplayOCT au tags nttLog T root b p).run G = (none, []))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(fxRcR, fxRcG), ⟨rfl, rfl⟩, fx_ops, fun G au tags nttLog T root b p hp => fx_refuse G au tags nttLog T root b p hp⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRec
