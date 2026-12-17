/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108; the coordinator's ruling on FINDING 23, option (a)), the record
prefix of `BatFstJ.towHd_rungHdG`, part 1: **an accepting first-rung twin records exactly the tower chain's steps**.

* **`frT_rec`**: when the first rung's recording replay `TwRung.jcFirstReplayOCT au …` (any column authenticator
  `au`, so the salted leaf of D109 too) accepts, its record IS `stpsOps (BatTwA.towStps P o parent tgt pt gens)` at its
  own batched target `tgt`, fold result `pt` and old-column pairs `gens`, and those values are the executable's
  (`claimBatch`, `firstStartT` after `firstT0` with `challengeFp2`, `foldRounds`, `challengeIndices`, the column loop at
  `au`), given the two profile counts `P.m2 = idxCnt checks checks` and `P.wB = 1 + 2 · |cols|` (the premises
  `hm2`/`hwB` that `BatFstJ.hbat_jBF` already carries);
* **`frT_recV`**: at the v1 authenticator, for EVERY `tgt`, `pt`, `gens` meeting the executable's equations (those of
  `BatTwJ.TowV` past the bind's draws, with `oldCols`), the record is `stpsOps (towStps … tgt pt gens)`;
* the records of the twin primitives on success: `wOGuard_some`, `wOBind_some`, `wOps_fst`, `jcChFp2OCT_run`,
  `foldT_rec`, `idxLoopT_rec`, `chIdxT_rec`, `drawStepT_rec`, `drawFoldT_rec`, `drawsT_rec`, `jcOldColsOCA_len`.

No premise carries a conclusion: `hm2`, `hwB` are the profile's fixed counts; acceptance is the replay's own value.
No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the index loop's record at the profile's position count is nonempty
(`idxCnt 4 4 = 1` squeeze), so `s2`'s position run is read; failure control: a refused draw fold records nothing
(`drawFoldT_none`), so the record of a refusal is not the accepting one.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTwA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwHead
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecJ

open ZK60.Sound
open ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwHead (wBind_rec wBind_run1 wLift_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towPre towStps)

/-! ## 1. The twin combinators on success -/

section W

variable {L : ℕ} (Gr : QB L → Dig) {α β : Type}

theorem none_ne {γ : Type} {b : γ} (h : (none : Option γ) = some b) : False := by
  cases h

/-- **A bind whose first part's run is known.** -/
theorem wBind_eq (A : OC (QB L) Dig (α × List Op)) (k : α → OC (QB L) Dig (β × List Op)) (a : α) (l : List Op)
    (hA : A.run Gr = (a, l)) : (wBind A k).run Gr = (((k a).run Gr).1, l ++ ((k a).run Gr).2) := by
  refine Prod.ext ?_ ?_
  · rw [wBind_run1, hA]
  · rw [wBind_rec, hA]

theorem wOGuard_some (p : Prop) [Decidable p] (k : OC (QB L) Dig (Option β × List Op)) {b : β}
    (h : ((wOGuard p k).run Gr).1 = some b) : p ∧ wOGuard p k = k := by
  unfold wOGuard at h ⊢
  by_cases hp : p
  · exact ⟨hp, if_pos hp⟩
  · rw [if_neg hp] at h
    exact (none_ne h).elim

theorem wOBind_some (A : OC (QB L) Dig (Option α × List Op)) (k : α → OC (QB L) Dig (Option β × List Op)) {b : β}
    (h : ((wOBind A k).run Gr).1 = some b) :
    ∃ a, (A.run Gr).1 = some a ∧ ((k a).run Gr).1 = some b
      ∧ ((wOBind A k).run Gr).2 = (A.run Gr).2 ++ ((k a).run Gr).2 := by
  unfold wOBind at h ⊢
  rw [wBind_run1] at h
  rw [wBind_rec]
  rcases hA : (A.run Gr).1 with _ | a
  · rw [hA] at h
    exact (none_ne h).elim
  · rw [hA] at h
    exact ⟨a, rfl, h, rfl⟩

theorem wOps_fst (t : Tr) (ops : List Op) : ((wOps (L := L) t ops).run Gr).1 = runOps (liftH Gr) t ops := by
  rw [prj_run, prj_wOps, jOpsOC_run]

theorem wOps_snd (t : Tr) (ops : List Op) : ((wOps (L := L) t ops).run Gr).2 = ops := by
  unfold wOps
  rw [OC.run_bind]
  rfl

theorem wOps_run (t : Tr) (ops : List Op) : (wOps (L := L) t ops).run Gr = (runOps (liftH Gr) t ops, ops) :=
  Prod.ext (wOps_fst Gr t ops) (wOps_snd Gr t ops)

theorem jcSqOCT_run (t : Tr) : (jcSqOCT (L := L) t).run Gr = ((jcSqOC t).run Gr, [Op.squeeze]) := by
  unfold jcSqOCT
  rw [OC.run_bind]
  rfl

theorem jcChFp2OCT_run (t : Tr) : (jcChFp2OCT (L := L) t).run Gr = (t.challengeFp2 (liftH Gr), [Op.squeeze]) := by
  refine Prod.ext ?_ ?_
  · rw [prj_run, prj_jcChFp2OCT, jcChFp2OC_run]
  · unfold jcChFp2OCT
    rw [wBind_eq Gr _ _ _ _ (jcSqOCT_run Gr t)]
    rfl

theorem jcFirstT0OCT_fst (kOpen : Dig) (G : FirstGeo) (parent : Dig) :
    ((jcFirstT0OCT (L := L) kOpen G parent).run Gr).1 = firstT0 (liftH Gr) kOpen G parent := by
  rw [prj_run, prj_jcFirstT0OCT, jcFirstT0OC_run]

theorem jcFirstT0OCT_run (kOpen : Dig) (G : FirstGeo) (parent : Dig) :
    (jcFirstT0OCT (L := L) kOpen G parent).run Gr = (firstT0 (liftH Gr) kOpen G parent, jcFirstT0Ops G parent) :=
  Prod.ext (jcFirstT0OCT_fst Gr kOpen G parent) (jcFirstT0OCT_rec Gr kOpen G parent)

theorem jcAbOCT_run (t : Tr) (l x : List UInt8) :
    (jcAbOCT (L := L) t l x).run Gr = (t.absorb (liftH Gr) l x, [Op.absorb l x]) := by
  refine Prod.ext ?_ (wOps_snd Gr t _)
  rw [jcAbOCT, wOps_fst]
  rfl

theorem wLift_fst (A : OC (QB L) Dig α) : ((wLift A).run Gr).1 = A.run Gr := by
  rw [wLift_run]

end W

/-! ## 2. The records of the twin loops on success -/

section Rec

variable {L : ℕ} (Gr : QB L → Dig)

/-- The fold rounds' operations: per round the message absorb and one squeeze. -/
def foldOpsT (ms : List (Fp2 × Fp2)) : List Op :=
  ms.flatMap fun m => [.absorb (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes), .squeeze]

theorem advT_run (m : Fp2 × Fp2) (tgt : Fp2) (t : Tr) (hc : (canon m.1 && canon m.2) = true) :
    (jcAdvanceOCT (L := L) m tgt t).run Gr
      = (jcAdvTail m tgt (challengeFp2Of ((jcSqOC (L := L) (t.absorb (liftH Gr) (ascii "b6b-source-fold-round")
          ([m.1, m.2].flatMap Fp2.toBytes))).run Gr).1, ((jcSqOC (L := L) (t.absorb (liftH Gr)
          (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes))).run Gr).2),
        [.absorb (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes), .squeeze]) := by
  unfold jcAdvanceOCT
  rw [if_pos hc, wBind_eq Gr _ _ _ _ (jcAbOCT_run Gr t _ _), wBind_eq Gr _ _ _ _ (jcSqOCT_run Gr _)]
  rfl

theorem foldT_rec : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2) (t : Tr) (c : List Fp2) x,
    ((jcFoldRoundsOCT (L := L) ms pt tgt t c).run Gr).1 = some x →
      ((jcFoldRoundsOCT (L := L) ms pt tgt t c).run Gr).2 = foldOpsT ms
  | [], _, _, _, _, _, _ => rfl
  | m :: ms, pt, tgt, t, c, x, h => by
    rw [jcFoldRoundsOCT] at h ⊢
    by_cases hc : (canon m.1 && canon m.2) = true
    · rw [wBind_eq Gr _ _ _ _ (advT_run Gr m tgt t hc)] at h ⊢
      generalize jcAdvTail m tgt _ = v at h ⊢
      rcases v with _ | ⟨x', tgt', t'⟩
      · exact (none_ne h).elim
      · dsimp only at h ⊢
        rw [foldT_rec ms _ _ _ _ x h]
        rfl
    · have ha : (jcAdvanceOCT (L := L) m tgt t).run Gr = (none, []) := by
        unfold jcAdvanceOCT
        rw [if_neg hc]
        rfl
      rw [wBind_eq Gr _ _ _ _ ha] at h
      exact (none_ne h).elim

theorem idxLoopT_rec (bound : ℕ) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ),
    ((jcIdxLoopOCT (L := L) bound fuel t rem acc).run Gr).2 = List.replicate (idxCnt fuel rem) Op.squeeze
  | 0, _, _, _ => rfl
  | fuel + 1, t, rem, acc => by
    rw [jcIdxLoopOCT]
    by_cases h0 : rem = 0
    · rw [if_pos h0, idxCnt, if_pos h0]
      rfl
    · rw [if_neg h0, wBind_eq Gr _ _ _ _ (jcSqOCT_run Gr t), idxCnt, if_neg h0]
      by_cases h4 : rem ≤ 4
      · rw [if_pos h4, if_pos h4]
        rfl
      · rw [if_neg h4, if_neg h4, idxLoopT_rec bound fuel, List.replicate_succ]
        rfl

theorem chIdxT_rec (t : Tr) (n bound : ℕ) x (h : ((jcChIdxOCT (L := L) t n bound).run Gr).1 = some x) :
    ((jcChIdxOCT (L := L) t n bound).run Gr).2 = List.replicate (idxCnt n n) Op.squeeze := by
  unfold jcChIdxOCT at h ⊢
  by_cases hp : isPow2 bound = true
  · rw [if_pos hp, wBind_rec, idxLoopT_rec]
    exact List.append_nil _
  · rw [if_neg hp] at h
    exact (none_ne h).elim

theorem jcDrawFieldOCT_snd (t : Tr) (z : Bool) : ((jcDrawFieldOCT (L := L) t z).run Gr).2 = [Op.squeeze] := by
  unfold jcDrawFieldOCT
  rw [wBind_eq Gr _ _ _ _ (jcSqOCT_run Gr t)]
  rfl

theorem jcDrawFieldOCT_pair (t : Tr) (z : Bool) :
    (jcDrawFieldOCT (L := L) t z).run Gr = (((jcDrawFieldOCT (L := L) t z).run Gr).1, [Op.squeeze]) :=
  Prod.ext rfl (jcDrawFieldOCT_snd Gr t z)

theorem drawStepT_rec (z : Bool) (acc : Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr)) (g : ℕ × Fp2 × Fp2) y
    (h : ((jcDrawStepOCT (L := L) z acc g).run Gr).1 = some y) :
    ((jcDrawStepOCT (L := L) z acc g).run Gr).2 = [Op.squeeze, Op.squeeze] := by
  rcases acc with _ | ⟨tg, ps, t⟩
  · exact (none_ne h).elim
  · rw [jcDrawStepOCT] at h ⊢
    have e1 := jcDrawFieldOCT_pair Gr t z
    generalize ((jcDrawFieldOCT (L := L) t z).run Gr).1 = o1 at e1
    rw [wBind_eq Gr _ _ _ _ e1] at h ⊢
    rcases o1 with _ | ⟨a, t1⟩
    · exact (none_ne h).elim
    · dsimp only at h ⊢
      have e2 := jcDrawFieldOCT_pair Gr t1 z
      generalize ((jcDrawFieldOCT (L := L) t1 z).run Gr).1 = o2 at e2
      rw [wBind_eq Gr _ _ _ _ e2] at h ⊢
      rcases o2 with _ | ⟨u, t2⟩
      · exact (none_ne h).elim
      · rfl

theorem drawFoldT_none (z : Bool) : ∀ gs : List (ℕ × Fp2 × Fp2),
    (jcDrawFoldOCT (L := L) z none gs).run Gr = (none, [])
  | [] => rfl
  | g :: gs => by
    have h0 : (jcDrawStepOCT (L := L) z none g).run Gr = (none, []) := rfl
    rw [jcDrawFoldOCT, wBind_eq Gr _ _ _ _ h0, drawFoldT_none z gs]
    rfl

theorem drawFoldT_rec (z : Bool) : ∀ (gs : List (ℕ × Fp2 × Fp2)) (acc : Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr)) x,
    ((jcDrawFoldOCT (L := L) z acc gs).run Gr).1 = some x →
      ((jcDrawFoldOCT (L := L) z acc gs).run Gr).2 = List.replicate (2 * gs.length) Op.squeeze
  | [], _, _, _ => rfl
  | g :: gs, acc, x, h => by
    rw [jcDrawFoldOCT] at h ⊢
    have e1 : (jcDrawStepOCT (L := L) z acc g).run Gr
        = (((jcDrawStepOCT (L := L) z acc g).run Gr).1, ((jcDrawStepOCT (L := L) z acc g).run Gr).2) := rfl
    rcases hs : ((jcDrawStepOCT (L := L) z acc g).run Gr).1 with _ | y
    · rw [hs] at e1
      rw [wBind_eq Gr _ _ _ _ e1, drawFoldT_none] at h
      exact (none_ne h).elim
    · rw [drawStepT_rec Gr z acc g y hs, hs] at e1
      rw [wBind_eq Gr _ _ _ _ e1] at h ⊢
      rw [drawFoldT_rec z gs (some y) x h, List.length_cons, Nat.mul_succ, Nat.add_comm, List.replicate_add]
      rfl

theorem drawsT_rec (t : Tr) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) x
    (h : ((jcDrawsOCT (L := L) t label target gens z).run Gr).1 = some x) :
    ((jcDrawsOCT (L := L) t label target gens z).run Gr).2
      = Op.absorb label (ascii "scalar,ordered-source-and-u") :: List.replicate (1 + 2 * gens.length) Op.squeeze := by
  unfold jcDrawsOCT at h ⊢
  rw [wBind_eq Gr _ _ _ _ (jcAbOCT_run Gr t _ _)] at h ⊢
  have e1 := jcDrawFieldOCT_pair Gr (t.absorb (liftH Gr) label (ascii "scalar,ordered-source-and-u")) z
  generalize ((jcDrawFieldOCT (L := L) (t.absorb (liftH Gr) label (ascii "scalar,ordered-source-and-u")) z).run
    Gr).1 = o1 at e1
  rw [wBind_eq Gr _ _ _ _ e1] at h ⊢
  rcases o1 with _ | ⟨sc, t2⟩
  · exact (none_ne h).elim
  · dsimp only at h ⊢
    have e2 : (jcDrawFoldOCT (L := L) z (some (target.mul sc, [], t2)) gens).run Gr
        = (((jcDrawFoldOCT (L := L) z (some (target.mul sc, [], t2)) gens).run Gr).1,
          ((jcDrawFoldOCT (L := L) z (some (target.mul sc, [], t2)) gens).run Gr).2) := rfl
    rcases hf : ((jcDrawFoldOCT (L := L) z (some (target.mul sc, [], t2)) gens).run Gr).1 with _ | r
    · rw [hf] at e2
      rw [wBind_eq Gr _ _ _ _ e2] at h
      exact (none_ne h).elim
    · rw [drawFoldT_rec Gr z gens _ r hf, hf] at e2
      rw [wBind_eq Gr _ _ _ _ e2, Nat.add_comm 1, List.replicate_succ]
      simp only [wRet, OC.run, List.append_nil]
      rfl

theorem jcOldColsOCA_len (au : AuOC L) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × OldCol)) (gens : List (ℕ × Fp2 × Fp2)),
      (jcOldColsOCA au tags G aRoot hRoot point xs).run Gr = some gens → gens.length = xs.length
  | [], gens, h => by
    have h' : (some [] : Option (List (ℕ × Fp2 × Fp2))) = some gens := h
    rw [← Option.some.inj h']
    rfl
  | x :: xs, gens, h => by
    rw [jcOldColsOCA, OC.run_bind, OC.run_bind] at h
    split at h
    · exact (none_ne h).elim
    · rw [OC.run_bind] at h
      rcases hr : (jcOldColsOCA au tags G aRoot hRoot point xs).run Gr with _ | gs
      · rw [hr] at h
        exact (none_ne h).elim
      · rw [hr] at h
        have h' : (some (_ :: gs) : Option (List (ℕ × Fp2 × Fp2))) = some gens := h
        rw [← Option.some.inj h', List.length_cons, List.length_cons, jcOldColsOCA_len au tags G aRoot hRoot point xs gs hr]

end Rec


/-! ## 3. The record of an accepting first-rung twin -/

section Main

variable {L : ℕ} (Gr : QB L → Dig)

theorem foldOps_eq (o : JHd) : Link.stpsOps (foldStps (foldAb o)) = foldOpsT o.rung.fold.rounds := by
  unfold foldAb foldOpsT
  induction o.rung.fold.rounds with
  | nil => rfl
  | cons m ms ih =>
    rw [List.map_cons, foldStps, List.flatMap_cons, Link.stpsOps_append, ← foldStps, ih, List.flatMap_cons]
    rfl

theorem towPre_ops (P : JSegP) (o : JHd) (cx : Dig) (tgt : Fp2) :
    Link.stpsOps (towPre P o cx) ++ [Op.absorb (ascii "b6b-source-fold-target") (fpB [tgt]),
      Op.absorb (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])]
      = jcFirstT0Ops P.G cx ++ jcFirstStartOps P.G o.aRoot o.hRoot tgt o.rung.fold.maskSum :=
  rfl

theorem s2_ops (P : JSegP) (o : JHd) (tgt : Fp2) :
    Link.stpsOps (s2 P o tgt) = [Op.absorb (ascii "b6b-source-fold-target") (fpB [tgt]),
      Op.absorb (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])]
      ++ (Op.squeeze :: (foldOpsT o.rung.fold.rounds
        ++ (Op.absorb (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList
          :: List.replicate P.m2 Op.squeeze))) := by
  unfold s2
  rw [Link.stpsOps_cons, Link.stpsOps_cons, Link.stpsOps_cons, Link.stpsOps_append, foldOps_eq]
  simp only [Link.stpsOps_cons, Link.stpsOps_nil, Link.Stp.ops, List.append_nil]
  rfl

theorem t3g_ops : ∀ gens : List (ℕ × Fp2 × Fp2),
    Link.stpsOps (gens.flatMap (fun g => [Link.Stp.ab (ascii "b6b-w2-old-index") (le64 (UInt64.ofNat g.1)),
      Link.Stp.ab (ascii "b6b-w2-old-targets") (fpB [g.2.1, g.2.2])]))
      = gens.flatMap fun g => [Op.absorb (ascii "b6b-w2-old-index") (le64 (UInt64.ofNat g.1)),
        Op.absorb (ascii "b6b-w2-old-targets") ([g.2.1, g.2.2].flatMap Fp2.toBytes)]
  | [] => rfl
  | g :: gs => by
    rw [List.flatMap_cons, Link.stpsOps_append, t3g_ops gs, List.flatMap_cons]
    rfl

theorem t3_ops (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : Link.stpsOps (t3Stps pt gens) = jcBlockT3Ops pt gens := by
  unfold t3Stps jcBlockT3Ops
  rw [Link.stpsOps_cons, t3g_ops]
  rfl

/-- **The tower chain's steps as the twin's operations**: `firstT0`'s five absorbs, `firstStartT`'s six, `ε`'s
squeeze, the fold rounds, the W2 root, the positions' `m2` squeezes, `blockT3`'s absorbs, the BAT label and its `wB`
squeezes. -/
theorem towStps_ops (P : JSegP) (o : JHd) (cx : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    Link.stpsOps (towStps P o cx tgt pt gens)
      = jcFirstT0Ops P.G cx ++ (jcFirstStartOps P.G o.aRoot o.hRoot tgt o.rung.fold.maskSum
        ++ (Op.squeeze :: (foldOpsT o.rung.fold.rounds
        ++ (Op.absorb (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList
          :: (List.replicate P.m2 Op.squeeze ++ (jcBlockT3Ops pt gens
        ++ (Op.absorb (ascii "b6b-w2-bat-weights") (ascii "scalar,ordered-source-and-u")
          :: List.replicate P.wB Op.squeeze))))))) := by
  unfold towStps
  rw [Link.stpsOps_append, Link.stpsOps_append, Link.stpsOps_append, s2_ops, t3_ops, List.append_assoc,
    ← List.append_assoc (Link.stpsOps (towPre P o cx)), towPre_ops, List.append_assoc]
  have hb : Link.stpsOps (batStps P.wB)
      = Op.absorb (ascii "b6b-w2-bat-weights") (ascii "scalar,ordered-source-and-u") :: List.replicate P.wB Op.squeeze := by
    simp only [batStps, Link.stpsOps_cons, Link.stpsOps_nil, Link.Stp.ops, List.append_nil]
    rfl
  rw [hb]
  simp only [List.cons_append, List.append_assoc]

/-- **THE RECORD OF AN ACCEPTING FIRST-RUNG TWIN** (module header), at any column authenticator. -/
theorem frT_rec (au : AuOC L) (tags : Role → MTag) (P : JSegP) (o : JHd) (nttLog : ℕ) (z : Bool) (src : BlockSrc)
    (parent : Dig) (ws : List Fp2) (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks)
    (hwB : P.wB = 1 + 2 * o.rung.cols.length) (b : Batch)
    (h : ((jcFirstReplayOCT au tags P.G P.kOpen nttLog z src parent ws o.aRoot o.hRoot o.rung).run Gr).1 = some b) :
    ∃ (tgt : Fp2) (ts : List WTerm) (eps : Fp2) (t2 : Tr) (point : List Fp2) (pt : Fp2) (t3 : Tr) (c' : List Fp2)
      (pos : List ℕ) (t4 : Tr) (gens : List (ℕ × Fp2 × Fp2)),
      claimBatch P.G.k P.G.a.width z [(0, src.a), (P.G.a.rows, src.h)] ws = some (tgt, ts)
      ∧ (firstStartT (liftH Gr) P.G (firstT0 (liftH Gr) P.kOpen P.G parent) o.aRoot o.hRoot tgt
          o.rung.fold.maskSum).challengeFp2 (liftH Gr) = (eps, t2)
      ∧ foldRounds (liftH Gr) o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 []
          = some (point, pt, t3, c')
      ∧ (t3.absorb (liftH Gr) (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices
          (liftH Gr) P.G.a.checks P.G.a.domain = some (pos, t4)
      ∧ (jcOldColsOCA au tags P.G o.aRoot o.hRoot point (List.zip pos o.rung.cols)).run Gr = some gens
      ∧ ((jcFirstReplayOCT au tags P.G P.kOpen nttLog z src parent ws o.aRoot o.hRoot o.rung).run Gr).2
          = Link.stpsOps (towStps P o parent tgt pt gens) := by
  unfold jcFirstReplayOCT at h ⊢
  obtain ⟨-, e1⟩ := wOGuard_some Gr _ _ h
  rw [e1] at h ⊢
  revert h
  rcases hcb : claimBatch P.G.k P.G.a.width z [(0, src.a), (P.G.a.rows, src.h)] ws with _ | ⟨tgt, ts⟩
  · intro h
    exact (none_ne h).elim
  intro h
  dsimp only at h ⊢
  obtain ⟨-, e2⟩ := wOGuard_some Gr _ _ h
  rw [e2] at h ⊢
  obtain ⟨-, e3⟩ := wOGuard_some Gr _ _ h
  rw [e3] at h ⊢
  obtain ⟨-, e4⟩ := wOGuard_some Gr _ _ h
  rw [e4] at h ⊢
  rw [wBind_eq Gr _ _ _ _ (jcFirstT0OCT_run Gr P.kOpen P.G parent)] at h ⊢
  rw [wBind_eq Gr _ _ _ _ (wOps_run Gr _ _)] at h ⊢
  rw [wBind_eq Gr _ _ _ _ (jcChFp2OCT_run Gr _)] at h ⊢
  revert h
  rcases he : (runOps (liftH Gr) (firstT0 (liftH Gr) P.kOpen P.G parent)
      (jcFirstStartOps P.G o.aRoot o.hRoot tgt o.rung.fold.maskSum)).challengeFp2 (liftH Gr) with ⟨eps, t2⟩
  intro h
  dsimp only at h ⊢
  obtain ⟨-, e5⟩ := wOGuard_some Gr _ _ h
  rw [e5] at h ⊢
  obtain ⟨r2, hr2, h, hrec2⟩ := wOBind_some Gr _ _ h
  rw [hrec2, foldT_rec Gr _ _ _ _ _ r2 hr2]
  rcases r2 with ⟨point, pt, t3, c'⟩
  dsimp only at h ⊢
  rw [wBind_eq Gr _ _ _ _ (jcAbOCT_run Gr _ _ _)] at h ⊢
  obtain ⟨r3, hr3, h, hrec3⟩ := wOBind_some Gr _ _ h
  rw [hrec3, chIdxT_rec Gr _ _ _ r3 hr3]
  rcases r3 with ⟨pos, t4⟩
  dsimp only at h ⊢
  obtain ⟨g6, e6⟩ := wOGuard_some Gr _ _ h
  rw [e6] at h ⊢
  obtain ⟨-, e7⟩ := wOGuard_some Gr _ _ h
  rw [e7] at h ⊢
  obtain ⟨gens, hg, h, hrec4⟩ := wOBind_some Gr _ _ h
  rw [hrec4, wLift_run]
  rw [wLift_fst] at hg
  obtain ⟨-, e8⟩ := wOGuard_some Gr _ _ h
  rw [e8] at h ⊢
  rw [wBind_eq Gr _ _ _ _ (wOps_run Gr _ _)] at h ⊢
  obtain ⟨r5, hr5, -, hrec5⟩ := wOBind_some Gr _ _ h
  rw [hrec5, drawsT_rec Gr _ _ _ _ _ r5 hr5]
  have hlen : gens.length = o.rung.cols.length := by
    rw [jcOldColsOCA_len Gr au tags P.G o.aRoot o.hRoot point _ gens hg, List.length_zip, g6, Nat.min_self]
  rw [prj_run, prj_jcFoldRoundsOCT, jcFoldRoundsOC_run] at hr2
  rw [prj_run, prj_jcChIdxOCT, jcChIdxOC_run] at hr3
  refine ⟨tgt, ts, eps, t2, point, pt, t3, c', pos, t4, gens, rfl, ?_, hr2, hr3, hg, ?_⟩
  · rw [jcFirstStart_ops]
    exact he
  · rw [towStps_ops, hm2, hwB, ← hlen]
    simp only [wRet, OC.run, List.append_nil, List.nil_append]
    rfl

/-- **AT THE v1 AUTHENTICATOR, EVERY EXECUTABLE VALUE TRIPLE GIVES THE RECORD**: for every `tgt`, `pt`, `gens` meeting
the executable's equations at the replay's inputs (those of `BatTwJ.TowV` past the bind's draws, with `oldCols`), an
accepting twin's record is `stpsOps (towStps P o parent tgt pt gens)`. -/
theorem frT_recV (tags : Role → MTag) (P : JSegP) (o : JHd) (nttLog : ℕ) (z : Bool) (src : BlockSrc)
    (parent : Dig) (ws : List Fp2) (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks)
    (hwB : P.wB = 1 + 2 * o.rung.cols.length) (b : Batch)
    (h : ((jcFirstReplayOCT jcAuthOC tags P.G P.kOpen nttLog z src parent ws o.aRoot o.hRoot o.rung).run Gr).1
      = some b)
    (tgt : Fp2) (ts : List WTerm) (eps : Fp2) (t2 : Tr) (point : List Fp2) (pt : Fp2) (t3 : Tr) (c' : List Fp2)
    (pos : List ℕ) (t4 : Tr) (gens : List (ℕ × Fp2 × Fp2))
    (hcb : claimBatch P.G.k P.G.a.width z [(0, src.a), (P.G.a.rows, src.h)] ws = some (tgt, ts))
    (hst : (firstStartT (liftH Gr) P.G (firstT0 (liftH Gr) P.kOpen P.G parent) o.aRoot o.hRoot tgt
      o.rung.fold.maskSum).challengeFp2 (liftH Gr) = (eps, t2))
    (hfr : foldRounds (liftH Gr) o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 []
      = some (point, pt, t3, c'))
    (hpos : (t3.absorb (liftH Gr) (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices
      (liftH Gr) P.G.a.checks P.G.a.domain = some (pos, t4))
    (hold : oldCols (liftH Gr) tags P.G o.aRoot o.hRoot point pos o.rung.cols = some gens) :
    ((jcFirstReplayOCT jcAuthOC tags P.G P.kOpen nttLog z src parent ws o.aRoot o.hRoot o.rung).run Gr).2
      = Link.stpsOps (towStps P o parent tgt pt gens) := by
  obtain ⟨tgt', ts', eps', t2', point', pt', t3', c'', pos', t4', gens', hcb', hst', hfr', hpos', hold', hrec⟩ :=
    frT_rec Gr jcAuthOC tags P o nttLog z src parent ws hm2 hwB b h
  have e1 := Option.some.inj (hcb.symm.trans hcb')
  simp only [Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2 := hst.symm.trans hst'
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  have e3 := Option.some.inj (hfr.symm.trans hfr')
  simp only [Prod.mk.injEq] at e3
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
  have e4 := Option.some.inj (hpos.symm.trans hpos')
  simp only [Prod.mk.injEq] at e4
  obtain ⟨rfl, rfl⟩ := e4
  rw [jcOldColsOCA_auth, jcOldColsOC_run'] at hold'
  obtain rfl := Option.some.inj (hold.symm.trans hold')
  exact hrec

end Main

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's oracle and transcript. -/
def nvG : QB 256 → Dig := fun _ => zeroDig

/-- **Witness**: at four positions the index loop records exactly one squeeze (`idxCnt 4 4 = 1`), so the positions'
run `s2` reads is nonempty. -/
theorem fxIdxT (t : Tr) : ((jcIdxLoopOCT (L := 256) 4 4 t 4 []).run nvG).2 = [Op.squeeze] := by
  rw [idxLoopT_rec]
  rfl

/-- **Failure control**: a refused draw fold records nothing, so its record is not an accepting fold's two squeezes. -/
theorem fxFold_fail : ((jcDrawFoldOCT (L := 256) false none [(0, Fp2.zero, Fp2.zero)]).run nvG).2
    ≠ List.replicate 2 Op.squeeze := by
  rw [drawFoldT_none]
  simp

/-- The component's non-vacuity (gate convention): `fxIdxT` at a concrete transcript; failure control `fxFold_fail`.
No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr
  premises _ := idxCnt 4 4 = 1
    ∧ ((jcDrawFoldOCT (L := 256) false none [(0, Fp2.zero, Fp2.zero)]).run nvG).2 ≠ List.replicate 2 Op.squeeze
  honestAccepts t := ((jcIdxLoopOCT (L := 256) 4 4 t 4 []).run nvG).2 = [Op.squeeze]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨Tr.newKeyed (liftH nvG) [] none, ⟨rfl, fxFold_fail⟩, fxIdxT _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecJ
