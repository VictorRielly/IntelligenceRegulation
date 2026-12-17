/-
The shared query-log model of the honest prover, part 9: a block's first-rung verifier at any leaf rule.

The block tower prover re-runs the first rung's verifier on its own proof (`produceBlockTowerR` calls
`firstBlockReplayR`, and `towerVerifyR` through `firstBlockR`). Here, at any `QLTree.LeafOC lr L`, with run EQUAL to the
leaf-generic twin under `liftH` on EVERY input and a budget fixed by the first-rung geometry (the lane-J7 computations
of `BridgeH.First` with the leaf generic):

* `oldColsOC` (`oldColsR lr`: per opened old column A's and H's `QLAuth.authOC`; budget `oldB bd G` per column);
* **`firstBlockReplayOC`** (`firstBlockReplayR lr`; budget `firstRepB bd G`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a first-rung source with no A claim is refused with no query
(`ncFirstRepR_refuses`), and the per-column budget at v2 is one leaf query per tree plus the two paths.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLAuth
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.First

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLFirst

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (authOC authOC_run authOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 authenticateR oldColsR firstBlockReplayR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First

/-! ## 1. The old columns -/

section Old

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

theorem oldStepR_eq (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2)
    (x : ℕ × OldCol) :
    (do
      guard (x.1 = x.2.pos)
      guard (authenticateR lr H tags G.a aRoot x.1 x.2.a = true)
      guard (authenticateR lr H tags G.h hRoot x.1 x.2.h = true)
      let fu ← srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
        (x.2.a.words ++ x.2.h.words)
      pure (x.1, fu.1, fu.2) : Option (ℕ × Fp2 × Fp2))
      = jcOldStep G point x (authenticateR lr H tags G.a aRoot x.1 x.2.a) (authenticateR lr H tags G.h hRoot x.1 x.2.h) := by
  unfold jcOldStep
  by_cases h1 : x.1 = x.2.pos
  · rw [jcOG_pos _ h1, ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : authenticateR lr H tags G.a aRoot x.1 x.2.a = true
    · rw [jcOG_pos _ h2, ite_eq_left_of_eq_true _ _ (eq_true h2)]
      by_cases h3 : authenticateR lr H tags G.h hRoot x.1 x.2.h = true
      · rw [jcOG_pos _ h3, ite_eq_left_of_eq_true _ _ (eq_true h3)]
        rcases srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
          (x.2.a.words ++ x.2.h.words) with _ | fu
        · rfl
        · rfl
      · rw [jcOG_neg _ h3, ite_eq_right_of_eq_false _ _ (eq_false h3)]
    · rw [jcOG_neg _ h2, ite_eq_right_of_eq_false _ _ (eq_false h2)]
  · rw [jcOG_neg _ h1, ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- **The old-column loop** (`oldCols`), each column's two Merkle checks asked. -/
def oldColsOC (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) :
    List (ℕ × OldCol) → OC (QB L) Dig (Option (List (ℕ × Fp2 × Fp2)))
  | [] => .ret (some [])
  | x :: xs =>
    (authOC lo tags G.a aRoot x.1 x.2.a).bind fun okA =>
      (authOC lo tags G.h hRoot x.1 x.2.h).bind fun okH =>
        match jcOldStep G point x okA okH with
        | none => .ret none
        | some y => (oldColsOC tags G aRoot hRoot point xs).bind fun r => .ret (r.map (y :: ·))

theorem oldColsOC_run_mapM (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig)
    (point : List Fp2) :
    ∀ (xs : List (ℕ × OldCol)), (oldColsOC lo tags G aRoot hRoot point xs).run Gr
      = xs.mapM fun x => do
          guard (x.1 = x.2.pos)
          guard (authenticateR lr (liftH Gr) tags G.a aRoot x.1 x.2.a = true)
          guard (authenticateR lr (liftH Gr) tags G.h hRoot x.1 x.2.h = true)
          let fu ← srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
            (x.2.a.words ++ x.2.h.words)
          pure (x.1, fu.1, fu.2)
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, oldStepR_eq, oldColsOC, OC.run_bind, authOC_run lo, OC.run_bind, authOC_run lo]
    rcases jcOldStep G point x (authenticateR lr (liftH Gr) tags G.a aRoot x.1 x.2.a)
        (authenticateR lr (liftH Gr) tags G.h hRoot x.1 x.2.h) with _ | y
    · rfl
    · rw [jcOB_some, OC.run_bind, oldColsOC_run_mapM Gr tags G aRoot hRoot point xs, jcRet_run]
      rcases xs.mapM (fun x => do
          guard (x.1 = x.2.pos)
          guard (authenticateR lr (liftH Gr) tags G.a aRoot x.1 x.2.a = true)
          guard (authenticateR lr (liftH Gr) tags G.h hRoot x.1 x.2.h = true)
          let fu ← srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
            (x.2.a.words ++ x.2.h.words)
          pure (x.1, fu.1, fu.2) : (ℕ × OldCol) → Option (ℕ × Fp2 × Fp2)) with _ | r
      · rfl
      · rfl

theorem oldColsOC_run (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig)
    (point : List Fp2) (pos : List ℕ) (cols : List OldCol) :
    (oldColsOC lo tags G aRoot hRoot point (List.zip pos cols)).run Gr
      = oldColsR lr (liftH Gr) tags G aRoot hRoot point pos cols := by
  rw [oldColsOC_run_mapM]
  rfl

/-- One old column's budget at leaf budget `bd`: A's and H's Merkle checks. -/
def oldB (bd : ℕ) (G : FirstGeo) : ℕ := (bd + G.a.codeLog) + (bd + G.h.codeLog)

theorem oldColsOC_bounded (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × OldCol)), (oldColsOC lo tags G aRoot hRoot point xs).Bounded (oldB lo.bd G * xs.length)
  | [] => trivial
  | x :: xs => by
    refine OC.Bounded.mono (q := (lo.bd + G.a.codeLog) + ((lo.bd + G.h.codeLog) + oldB lo.bd G * xs.length)) ?_
      (by simp only [oldB, List.length_cons, Nat.mul_succ]; omega)
    refine OC.Bounded.bind (authOC_bounded lo tags G.a aRoot x.1 x.2.a) fun okA => ?_
    refine OC.Bounded.bind (authOC_bounded lo tags G.h hRoot x.1 x.2.h) fun okH => ?_
    rcases jcOldStep G point x okA okH with _ | y
    · trivial
    · exact OC.Bounded.mono (OC.Bounded.bind (oldColsOC_bounded tags G aRoot hRoot point xs) fun _ => jcRetB _)
        (by omega)

end Old

/-! ## 2. The first-rung replay -/

section Replay

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **`firstBlockReplay` as an oracle computation.** -/
def firstBlockReplayOC (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
    (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    OC (QB L) Dig (Option Batch) :=
  jcOGuard (src.a ≠ [] ∧ src.h ≠ [] ∧ src.auditOk = true) <|
  match claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws with
  | none => .ret none
  | some (tgt, ts) =>
    jcOGuard (p.fold.rounds.length = G.k) <|
    jcOGuard (0 < G.a.checks ∧ G.a.checks ≤ G.a.pads ∧ G.a.pads ≤ G.a.width) <|
    jcOGuard (canon p.fold.maskSum = true) <|
    (jcFirstT0OC kOpen G parent).bind fun t0 =>
    (jOpsOC t0 (jcFirstStartOps G aRoot hRoot tgt p.fold.maskSum)).bind fun t1 =>
    (jcChFp2OC t1).bind fun e =>
    jcOGuard (canon e.1 = true ∧ (allowZero = true ∨ e.1.isZero = false)) <|
    jcOBind (jcFoldRoundsOC p.fold.rounds [] (p.fold.maskSum.add (e.1.mul tgt)) e.2 []) fun r2 =>
    (jcAbOC r2.2.2.1 (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList).bind fun t3 =>
    jcOBind (jcChIdxOC t3 G.a.checks G.a.domain) fun r3 =>
    jcOGuard (r3.1.length = p.cols.length) <|
    jcOGuard (r3.1.length ≤ G.a.checks) <|
    jcOBind (oldColsOC lo tags G aRoot hRoot r2.1 (List.zip r3.1 p.cols)) fun gens =>
    jcOGuard (gens.length ≤ G.a.checks) <|
    (jOpsOC r3.2 (jcBlockT3Ops r2.2.1 gens)).bind fun t4 =>
    jcOBind (jcDrawsOC t4 (ascii "b6b-w2-bat-weights") r2.2.1 gens allowZero) fun r5 =>
    .ret (jcBatTail nttLog G.a G.uWords G.w2 e.1 r2.1 ts allowZero r5)

theorem firstBlockReplayOC_run (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ)
    (allowZero : Bool) (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    (firstBlockReplayOC lo tags G kOpen nttLog allowZero src parent ws aRoot hRoot p).run Gr
      = firstBlockReplayR lr (liftH Gr) tags G kOpen nttLog allowZero src parent ws aRoot hRoot p := by
  unfold firstBlockReplayOC firstBlockReplayR
  by_cases g1 : src.a ≠ [] ∧ src.h ≠ [] ∧ src.auditOk = true
  swap
  · rw [jcOGuard_neg _ g1, jcOG_neg _ g1]
    rfl
  rw [jcOGuard_pos _ g1, jcOG_pos _ g1]
  dsimp only
  cases claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws with
  | none => rfl
  | some c =>
    obtain ⟨tgt, ts⟩ := c
    rw [jcOB_some]
    dsimp only
    by_cases g2 : p.fold.rounds.length = G.k
    swap
    · rw [jcOGuard_neg _ g2, jcOG_neg _ g2]
      rfl
    rw [jcOGuard_pos _ g2, jcOG_pos _ g2]
    by_cases g3 : 0 < G.a.checks ∧ G.a.checks ≤ G.a.pads ∧ G.a.pads ≤ G.a.width
    swap
    · rw [jcOGuard_neg _ g3, jcOG_neg _ g3]
      rfl
    rw [jcOGuard_pos _ g3, jcOG_pos _ g3]
    by_cases g4 : canon p.fold.maskSum = true
    swap
    · rw [jcOGuard_neg _ g4, jcOG_neg _ g4]
      rfl
    rw [jcOGuard_pos _ g4, jcOG_pos _ g4, OC.run_bind, jcFirstT0OC_run, OC.run_bind, jOpsOC_run,
      ← jcFirstStart_ops, OC.run_bind, jcChFp2OC_run]
    generalize (firstStartT (liftH Gr) G (firstT0 (liftH Gr) kOpen G parent) aRoot hRoot tgt
      p.fold.maskSum).challengeFp2 (liftH Gr) = ce
    obtain ⟨eps, t1⟩ := ce
    rw [jcOB_some]
    dsimp only
    by_cases g5 : canon eps = true ∧ (allowZero = true ∨ eps.isZero = false)
    swap
    · rw [jcOGuard_neg _ g5, jcOG_neg _ g5]
      rfl
    rw [jcOGuard_pos _ g5, jcOG_pos _ g5, jcOBind_run, jcFoldRoundsOC_run]
    cases foldRounds (liftH Gr) p.fold.rounds [] (p.fold.maskSum.add (eps.mul tgt)) t1 [] with
    | none => rfl
    | some r2 =>
      obtain ⟨point, ptarget, t2, coeff⟩ := r2
      rw [jcOB_some, jcOB_some]
      dsimp only
      rw [OC.run_bind, jcAbOC_run, jcOBind_run, jcChIdxOC_run]
      cases hc : (t2.absorb (liftH Gr) (ascii "b6b-bind-w2-before-old-positions")
          p.w2Root.toList).challengeIndices (liftH Gr) G.a.checks G.a.domain with
      | none => rfl
      | some r3 =>
        obtain ⟨pos, t3⟩ := r3
        have hpl := jcChIdx_length _ _ _ _ _ _ hc
        rw [jcOB_some, jcOB_some]
        dsimp only
        by_cases g6 : pos.length = p.cols.length
        swap
        · rw [jcOGuard_neg _ g6, jcOG_neg _ g6]
          rfl
        rw [jcOGuard_pos _ g6, jcOG_pos _ g6, jcOGuard_pos _ hpl, jcOBind_run, oldColsOC_run]
        cases hg : oldColsR lr (liftH Gr) tags G aRoot hRoot point pos p.cols with
        | none => rfl
        | some gens =>
          have hgl : gens.length ≤ G.a.checks := by
            have h1 := jcMapM_length _ _ _ hg
            rw [List.length_zip] at h1
            omega
          rw [jcOB_some, jcOB_some]
          rw [jcOGuard_pos _ hgl, OC.run_bind, jOpsOC_run, ← jcBlockT3_ops, jcOBind_run, jcDrawsOC_run,
            jcFirstBatchW_eq]
          cases draws (liftH Gr) (blockT3 (liftH Gr) t3 ptarget gens) (ascii "b6b-w2-bat-weights") ptarget gens
              allowZero with
          | none => rfl
          | some r5 => rfl

/-- **The first-rung replay's budget**, fixed by the geometry. -/
def firstRepB (bd : ℕ) (G : FirstGeo) : ℕ :=
  6 + (6 + (1 + (2 * G.k + (1 + (G.a.checks + (oldB bd G * G.a.checks
    + ((1 + 2 * G.a.checks) + ((2 + 2 * G.a.checks) + 0))))))))

theorem firstBlockReplayOC_bounded (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
    (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    (firstBlockReplayOC lo tags G kOpen nttLog allowZero src parent ws aRoot hRoot p).Bounded (firstRepB lo.bd G) := by
  unfold firstBlockReplayOC firstRepB
  refine jcOGuard_bounded _ fun _ => ?_
  cases claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws with
  | none => trivial
  | some c =>
    obtain ⟨tgt, ts⟩ := c
    dsimp only
    refine jcOGuard_bounded _ fun g2 => jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun _ => ?_
    refine OC.Bounded.bind (jcFirstT0OC_bounded (L := L) kOpen G parent) fun t0 => ?_
    refine OC.Bounded.bind (jOpsOC_bounded (L := L) t0 _ 6 (by simp [jcFirstStartOps])) fun t1 => ?_
    refine OC.Bounded.bind (jcChFp2OC_bounded (L := L) t1) fun e => ?_
    refine jcOGuard_bounded _ fun _ => ?_
    refine jcOBind_bounded (q := 2 * G.k) ?_ fun r2 => ?_
    · rw [← g2]
      exact jcFoldRoundsOC_bounded _ _ _ _ _
    refine OC.Bounded.bind (jcAbOC_bounded (L := L) _ _ _) fun t3 => ?_
    refine jcOBind_bounded (jcChIdxOC_bounded (L := L) t3 G.a.checks G.a.domain) fun r3 => ?_
    refine jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun hpl => ?_
    refine jcOBind_bounded (q := oldB lo.bd G * G.a.checks) ?_ fun gens => ?_
    · refine (oldColsOC_bounded lo tags G aRoot hRoot r2.1 (List.zip r3.1 p.cols)).mono ?_
      rw [List.length_zip]
      exact Nat.mul_le_mul_left _ (le_trans (min_le_left _ _) hpl)
    refine jcOGuard_bounded _ fun hgl => ?_
    refine OC.Bounded.bind (t := 1 + 2 * G.a.checks) ?_ fun t4 => ?_
    · exact jOpsOC_bounded _ _ _ (by rw [jcBlockT3Ops_length]; omega)
    refine jcOBind_bounded (q := 2 + 2 * G.a.checks) ?_ fun r5 => jcRetB _
    exact (jcDrawsOC_bounded (L := L) t4 _ r2.2.1 gens allowZero).mono (by omega)

end Replay

/-! ## 3. Non-vacuity -/

section NonVac

/-- **Failure fixture**: at v2 a first-rung source with no A claim is refused with no query. -/
theorem ncFirstRepR_refuses (tags : Role → MTag) (G : FirstGeo) (h : List (List TermJ × Fp2)) (ws : List Fp2)
    (p : FirstRungP) (Gr : QB 256 → Dig) :
    (firstBlockReplayOC (lrV2OC (L := 256)) tags G zeroDig 0 true ⟨[], h, true⟩ zeroDig ws zeroDig zeroDig p).run Gr
      = none := by
  have hn : ¬ (([] : List (List TermJ × Fp2)) ≠ [] ∧ h ≠ [] ∧ true = true) := by simp
  unfold firstBlockReplayOC
  rw [jcOGuard_neg _ hn]
  rfl

/-- At v2 one old column costs one leaf query per tree plus the two paths. -/
theorem oldB_v2 (G : FirstGeo) : oldB (lrV2OC (L := 256)).bd G = (1 + G.a.codeLog) + (1 + G.h.codeLog) := rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := FirstGeo
  premises G := G.a.codeLog = G.h.codeLog
  honestAccepts G := (∀ (tags : Role → MTag) (h : List (List TermJ × Fp2)) (ws : List Fp2) (p : FirstRungP)
      (Gr : QB 256 → Dig),
      (firstBlockReplayOC (lrV2OC (L := 256)) tags G zeroDig 0 true ⟨[], h, true⟩ zeroDig ws zeroDig zeroDig p).run Gr
        = none)
    ∧ oldB (lrV2OC (L := 256)).bd G = 2 * (1 + G.a.codeLog)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨ncFirstGeo, rfl, fun tags h ws p Gr => ncFirstRepR_refuses tags ncFirstGeo h ws p Gr, rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLFirst
