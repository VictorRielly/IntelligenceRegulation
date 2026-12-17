/-
The shared query-log model of the honest prover, part 6: the later tower rungs' verifier at any leaf rule.

The honest tower prover re-runs the verifier on its own proof (`proveLaterR` calls `replayR`, `proveBaseLineR` calls
`verifyBaseR`), so the query-log model needs the verifier's computations at the deployed leaf rule. Here, at any
`QLTree.LeafOC lr L` (the leaf's queries), with run EQUAL to the leaf-generic twin under `liftH` on EVERY input and a
budget fixed by the shapes:

* `authOC` (`authenticateR lr`: the shape checks, then the rule's leaf and the path; `bd + codeLog`);
* `laterColsOC` (`laterColsR lr`, one `authOC` per opened column), **`replayOC`** (`replayR lr`, budget `replayB`);
* `baseColsOC`, **`verifyBaseOC`** (`verifyBaseR lr`, budget `baseB`), **`laterChainOC`** (`laterChainR lr`, budget
  `chainB`).

The leaf-free transcript pieces are the lane-J7 computations (`TermPrim`, `TermRung`), reused unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the zero shapes a transition whose fold round count differs from the
proof's is refused with no query (`ncReplayR_refuses`), and the v2 authentication budget is one leaf query per column
plus the path (`authOC_v2_bd`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTree
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermBase

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLAuth

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC colLeafOC_run colLeafOC_bounded lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 authenticateR laterColsR replayR verifyBaseR
  laterChainR verifyColumnR colLeafR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermBase (jcBaseStep)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcAbOC jcAbOC_run jcAbOC_bounded)

/-! ## 1. Authentication at a leaf rule -/

section Auth

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **`authenticateR lr` by queries**: the shape checks, then (path of the tree's depth, column of the lanes) the
rule's leaf and the path. -/
def authOC (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) : OC (QB L) Dig Bool :=
  if (decide (pos < s.domain) && decide (c.words.length = s.lanes) && decide (c.path.length = s.codeLog)
      && c.words.all (fun w => decide (w.v.toNat < P64.toNat))) = true then
    if (decide (c.path.length = s.codeLog) && decide (c.words.length = s.lanes)) = true then
      (colLeafOC lo (tags s.role) c.words c.salt).bind fun lf =>
        (jcFoldPathOC (tags s.role) lf pos c.path).bind fun r => .ret (decide (r = root))
    else .ret false
  else .ret false

theorem authOC_run (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) :
    (authOC lo tags s root pos c).run G = authenticateR lr (liftH G) tags s root pos c := by
  unfold authOC authenticateR verifyColumnR verifyPath
  rw [apply_ite (OC.run G), apply_ite (OC.run G)]
  simp only [OC.run_bind, colLeafOC_run, jcFoldPathOC_run, OC.run]
  cases (decide (pos < s.domain) && decide (c.words.length = s.lanes) && decide (c.path.length = s.codeLog)
      && c.words.all (fun w => decide (w.v.toNat < P64.toNat))) <;>
    cases (decide (c.path.length = s.codeLog) && decide (c.words.length = s.lanes)) <;> rfl

theorem authOC_bounded (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) :
    (authOC lo tags s root pos c).Bounded (lo.bd + s.codeLog) := by
  unfold authOC
  split_ifs with h1 h2
  · have hp : c.path.length = s.codeLog := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact h2.1
    refine OC.Bounded.mono (q := lo.bd + (c.path.length + 0)) ?_ (by omega)
    exact OC.Bounded.bind (colLeafOC_bounded lo (tags s.role) c.words c.salt) fun lf =>
      OC.Bounded.bind (jcFoldPathOC_bounded (L := L) (tags s.role) lf pos c.path) fun r => jcRetB _
  · trivial
  · trivial

end Auth

/-! ## 2. One later rung -/

section Replay

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **The column loop** (`laterColsR lr`), each column's Merkle check asked. -/
def laterColsOC (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2) :
    List (ℕ × Opened) → OC (QB L) Dig (Option (List (ℕ × Fp2 × Fp2)))
  | [] => .ret (some [])
  | x :: xs =>
    (authOC lo tags T.src root x.1 x.2.col).bind fun ok =>
      match jcColStep T point x ok with
      | none => .ret none
      | some y => (laterColsOC tags T root point xs).bind fun r => .ret (r.map (y :: ·))

theorem colStepR_eq (H : HIn → Dig) (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2)
    (x : ℕ × Opened) :
    (do
      guard (x.1 = x.2.pos)
      guard (authenticateR lr H tags T.src root x.1 x.2.col = true)
      let fu ← genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows x.2.col
      pure (x.1, fu.1, fu.2) : Option (ℕ × Fp2 × Fp2))
      = jcColStep T point x (authenticateR lr H tags T.src root x.1 x.2.col) := by
  unfold jcColStep
  by_cases h1 : x.1 = x.2.pos
  · rw [jcOG_pos _ h1, ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : authenticateR lr H tags T.src root x.1 x.2.col = true
    · rw [jcOG_pos _ h2, ite_eq_left_of_eq_true _ _ (eq_true h2)]
      rcases genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows x.2.col with _ | fu
      · rfl
      · rfl
    · rw [jcOG_neg _ h2, ite_eq_right_of_eq_false _ _ (eq_false h2)]
  · rw [jcOG_neg _ h1, ite_eq_right_of_eq_false _ _ (eq_false h1)]

theorem laterColsOC_run_mapM (G : QB L → Dig) (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × Opened)), (laterColsOC lo tags T root point xs).run G
      = xs.mapM fun x => do
          guard (x.1 = x.2.pos)
          guard (authenticateR lr (liftH G) tags T.src root x.1 x.2.col = true)
          let fu ← genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows x.2.col
          pure (x.1, fu.1, fu.2)
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, colStepR_eq, laterColsOC, OC.run_bind, authOC_run]
    rcases jcColStep T point x (authenticateR lr (liftH G) tags T.src root x.1 x.2.col) with _ | y
    · rfl
    · rw [jcOB_some, OC.run_bind, laterColsOC_run_mapM G tags T root point xs, jcRet_run]
      rcases xs.mapM (fun x => do
          guard (x.1 = x.2.pos)
          guard (authenticateR lr (liftH G) tags T.src root x.1 x.2.col = true)
          let fu ← genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows x.2.col
          pure (x.1, fu.1, fu.2) : (ℕ × Opened) → Option (ℕ × Fp2 × Fp2)) with _ | r
      · rfl
      · rfl

theorem laterColsOC_run (G : QB L → Dig) (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2)
    (pos : List ℕ) (cols : List Opened) :
    (laterColsOC lo tags T root point (List.zip pos cols)).run G = laterColsR lr (liftH G) tags T root point pos cols := by
  rw [laterColsOC_run_mapM]
  rfl

theorem laterColsOC_bounded (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × Opened)),
      (laterColsOC lo tags T root point xs).Bounded ((lo.bd + T.src.codeLog) * xs.length)
  | [] => trivial
  | x :: xs => by
    refine OC.Bounded.mono (q := (lo.bd + T.src.codeLog) + (lo.bd + T.src.codeLog) * xs.length) ?_
      (by simp only [List.length_cons, Nat.mul_succ]; omega)
    refine OC.Bounded.bind (authOC_bounded lo tags T.src root x.1 x.2.col) fun ok => ?_
    rcases jcColStep T point x ok with _ | y
    · trivial
    · exact OC.Bounded.mono (OC.Bounded.bind (laterColsOC_bounded tags T root point xs) fun r => jcRetB _)
        (by omega)

/-- **`replayR lr` (one later rung) by queries.** -/
def replayOC (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
    OC (QB L) Dig (Option Batch) :=
  jcOGuard (p.fold.rounds.length = T.src.rowVars) <|
  jcOGuard (b.width = T.src.width ∧ b.rows = T.src.rows) <|
  jcOGuard (canon p.fold.maskSum = true) <|
  (jcLaterT0OC T root b p).bind fun t0 =>
  jcOBind (jcDrawFieldOC t0 b.allowZero) fun r1 =>
  jcOGuard (b.weights.length = T.src.rows * T.src.width) <|
  jcOBind (jcFoldRoundsOC p.fold.rounds [] (p.fold.maskSum.add (r1.1.mul b.target)) r1.2
    (padded T.src b.weights)) fun r2 =>
  (jcAbOC r2.2.2.1 (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).bind fun t3 =>
  jcOBind (jcChIdxOC t3 T.src.checks T.src.domain) fun r3 =>
  jcOGuard (r3.1.length = p.cols.length) <|
  jcOGuard (r3.1.length ≤ T.src.checks) <|
  jcOBind (laterColsOC lo tags T root r2.1 (List.zip r3.1 p.cols)) fun gens =>
  jcOGuard (gens.length ≤ T.src.checks) <|
  (jcLaterT3OC r3.2 r2.2.1 gens).bind fun t4 =>
  jcOBind (jcDrawsOC t4 (ascii "b6b-later-bat-weights") r2.2.1 gens b.allowZero) fun r5 =>
  .ret ((generatorWeights nttLog T.src T.src.maskWords T.nxt r5.2.2.1).map fun w =>
    ⟨T.nxt.rows, T.nxt.width, laterWeights T.src w r2.2.2.2 r2.1 r5.1 r1.1, r5.2.1, r5.2.2.2, b.allowZero⟩)

theorem replayOC_run (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch)
    (p : LaterP) : (replayOC lo tags nttLog T root b p).run G = replayR lr (liftH G) tags nttLog T root b p := by
  unfold replayOC replayR
  by_cases g1 : p.fold.rounds.length = T.src.rowVars
  swap
  · rw [jcOGuard_neg _ g1, jcOG_neg _ g1]
    rfl
  rw [jcOGuard_pos _ g1, jcOG_pos _ g1]
  by_cases g2 : b.width = T.src.width ∧ b.rows = T.src.rows
  swap
  · rw [jcOGuard_neg _ g2, jcOG_neg _ g2]
    rfl
  rw [jcOGuard_pos _ g2, jcOG_pos _ g2]
  by_cases g3 : canon p.fold.maskSum = true
  swap
  · rw [jcOGuard_neg _ g3, jcOG_neg _ g3]
    rfl
  rw [jcOGuard_pos _ g3, jcOG_pos _ g3, OC.run_bind, jcLaterT0OC_run, jcOBind_run, jcDrawFieldOC_run]
  cases drawField (liftH G) (laterT0 (liftH G) T root b p) b.allowZero with
  | none => simp only [jcOB_none]
  | some r1 =>
    obtain ⟨eps, t1⟩ := r1
    simp only [jcOB_some]
    by_cases g4 : b.weights.length = T.src.rows * T.src.width
    swap
    · rw [jcOGuard_neg _ g4, jcOG_neg _ g4]
      rfl
    rw [jcOGuard_pos _ g4, jcOG_pos _ g4, jcOBind_run, jcFoldRoundsOC_run]
    cases foldRounds (liftH G) p.fold.rounds [] (p.fold.maskSum.add (eps.mul b.target)) t1
        (padded T.src b.weights) with
    | none => simp only [jcOB_none]
    | some r2 =>
      obtain ⟨point, ptarget, t2, coeff⟩ := r2
      simp only [jcOB_some]
      rw [OC.run_bind, jcAbOC_run, jcOBind_run, jcChIdxOC_run]
      cases hc : (t2.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions")
          p.nextRoot.toList).challengeIndices (liftH G) T.src.checks T.src.domain with
      | none => simp only [jcOB_none]
      | some r3 =>
        obtain ⟨pos, t3⟩ := r3
        have hpl := jcChIdx_length _ _ _ _ _ _ hc
        simp only [jcOB_some]
        by_cases g5 : pos.length = p.cols.length
        swap
        · rw [jcOGuard_neg _ g5, jcOG_neg _ g5]
          rfl
        rw [jcOGuard_pos _ g5, jcOG_pos _ g5, jcOGuard_pos _ hpl, jcOBind_run, laterColsOC_run]
        cases hg : laterColsR lr (liftH G) tags T root point pos p.cols with
        | none => simp only [jcOB_none]
        | some gens =>
          have hgl : gens.length ≤ T.src.checks := by
            have h1 := jcMapM_length _ _ _ hg
            rw [List.length_zip] at h1
            omega
          simp only [jcOB_some]
          rw [jcOGuard_pos _ hgl, OC.run_bind, jcLaterT3OC_run, jcOBind_run, jcDrawsOC_run]
          cases draws (liftH G) (laterT3 (liftH G) t3 ptarget gens) (ascii "b6b-later-bat-weights") ptarget gens
              b.allowZero with
          | none => simp only [jcOB_none]
          | some r5 =>
            obtain ⟨sc, dtarget, pairs, t4⟩ := r5
            simp only [jcOB_some, jcRet_run]
            cases generatorWeights nttLog T.src T.src.maskWords T.nxt pairs with
            | none => rfl
            | some w => rfl

/-- **One later rung's budget** at leaf budget `bd`. -/
def replayB (bd : ℕ) (T : Trans) : ℕ :=
  5 + (1 + (2 * T.src.rowVars + (1 + (T.src.checks + ((bd + T.src.codeLog) * T.src.checks
    + ((1 + 2 * T.src.checks) + ((2 + 2 * T.src.checks) + 0)))))))

theorem replayOC_bounded (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
    (replayOC lo tags nttLog T root b p).Bounded (replayB lo.bd T) := by
  unfold replayOC replayB
  refine jcOGuard_bounded _ fun g1 => jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun _ => ?_
  refine OC.Bounded.bind (jcLaterT0OC_bounded (L := L) T root b p) fun t0 => ?_
  refine jcOBind_bounded (jcDrawFieldOC_bounded (L := L) t0 b.allowZero) fun r1 => ?_
  refine jcOGuard_bounded _ fun _ => ?_
  refine jcOBind_bounded (q := 2 * T.src.rowVars) ?_ fun r2 => ?_
  · rw [← g1]
    exact jcFoldRoundsOC_bounded _ _ _ _ _
  refine OC.Bounded.bind (jcAbOC_bounded (L := L) _ _ _) fun t3 => ?_
  refine jcOBind_bounded (jcChIdxOC_bounded (L := L) t3 T.src.checks T.src.domain) fun r3 => ?_
  refine jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun hpl => ?_
  refine jcOBind_bounded (q := (lo.bd + T.src.codeLog) * T.src.checks) ?_ fun gens => ?_
  · refine (laterColsOC_bounded lo tags T root r2.1 (List.zip r3.1 p.cols)).mono ?_
    rw [List.length_zip]
    exact Nat.mul_le_mul_left _ (le_trans (min_le_left _ _) hpl)
  refine jcOGuard_bounded _ fun hgl => ?_
  refine OC.Bounded.bind (t := 1 + 2 * T.src.checks) ?_ fun t4 => ?_
  · exact (jcLaterT3OC_bounded (L := L) r3.2 r2.2.1 gens).mono (by omega)
  refine jcOBind_bounded (q := 2 + 2 * T.src.checks) ?_ fun r5 => jcRetB _
  exact (jcDrawsOC_bounded (L := L) t4 _ r2.2.1 gens b.allowZero).mono (by omega)

end Replay

/-! ## 3. The BASE line and the later chain -/

section Base

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The BASE loop body as the leaf-generic twin writes it. -/
def baseBodyR (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig)
    (msg pads : List Fp2) : ℕ × BaseCol → Option Unit := fun (q, c) => do
  guard (q = c.pos)
  guard (authenticateR lr H tags s root q c.data = true)
  guard (authenticateR lr H tags (s.withRole .baseMask) maskRoot q c.mask = true)
  let d : Fp2 := ⟨c.data.words.getD 0 Fp.zero, c.data.words.getD 1 Fp.zero⟩
  let m : Fp2 := ⟨c.mask.words.getD 0 Fp.zero, c.mask.words.getD 1 Fp.zero⟩
  let r ← generatorAt msg pads s.codeLog q
  guard ((d.mul lam).add m = r)
  pure ()

theorem baseBodyR_eq (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig)
    (msg pads : List Fp2) (x : ℕ × BaseCol) :
    baseBodyR (lr := lr) H tags s root lam maskRoot msg pads x = jcBaseStep s lam msg pads x
      (authenticateR lr H tags s root x.1 x.2.data)
      (authenticateR lr H tags (s.withRole .baseMask) maskRoot x.1 x.2.mask) := by
  obtain ⟨q, c⟩ := x
  unfold baseBodyR jcBaseStep
  dsimp only
  by_cases h1 : q = c.pos
  · rw [jcOG_pos _ h1, ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : authenticateR lr H tags s root q c.data = true
    · rw [jcOG_pos _ h2, ite_eq_left_of_eq_true _ _ (eq_true h2)]
      by_cases h3 : authenticateR lr H tags (s.withRole .baseMask) maskRoot q c.mask = true
      · rw [jcOG_pos _ h3, ite_eq_left_of_eq_true _ _ (eq_true h3)]
        cases generatorAt msg pads s.codeLog q with
        | none => rfl
        | some r =>
          rw [jcOB_some]
          by_cases h4 : ((⟨c.data.words.getD 0 Fp.zero, c.data.words.getD 1 Fp.zero⟩ : Fp2).mul lam).add
              ⟨c.mask.words.getD 0 Fp.zero, c.mask.words.getD 1 Fp.zero⟩ = r
          · rw [jcOG_pos _ h4]
            exact (ite_eq_left_of_eq_true _ _ (eq_true h4)).symm
          · rw [jcOG_neg _ h4]
            exact (ite_eq_right_of_eq_false _ _ (eq_false h4)).symm
      · rw [jcOG_neg _ h3, ite_eq_right_of_eq_false _ _ (eq_false h3)]
    · rw [jcOG_neg _ h2, ite_eq_right_of_eq_false _ _ (eq_false h2)]
  · rw [jcOG_neg _ h1, ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- **The BASE loop**, both Merkle checks of each position asked. -/
def baseColsOC (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig) (msg pads : List Fp2) :
    List (ℕ × BaseCol) → OC (QB L) Dig (Option (List Unit))
  | [] => .ret (some [])
  | x :: xs =>
    (authOC lo tags s root x.1 x.2.data).bind fun ok1 =>
      (authOC lo tags (s.withRole .baseMask) maskRoot x.1 x.2.mask).bind fun ok2 =>
        match jcBaseStep s lam msg pads x ok1 ok2 with
        | none => .ret none
        | some y => (baseColsOC tags s root lam maskRoot msg pads xs).bind fun r => .ret (r.map (y :: ·))

theorem baseColsOC_run (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig)
    (msg pads : List Fp2) : ∀ (xs : List (ℕ × BaseCol)), (baseColsOC lo tags s root lam maskRoot msg pads xs).run G
      = xs.mapM (baseBodyR (lr := lr) (liftH G) tags s root lam maskRoot msg pads)
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, baseBodyR_eq, baseColsOC, OC.run_bind, authOC_run, OC.run_bind, authOC_run]
    rcases jcBaseStep s lam msg pads x (authenticateR lr (liftH G) tags s root x.1 x.2.data)
      (authenticateR lr (liftH G) tags (s.withRole .baseMask) maskRoot x.1 x.2.mask) with _ | y
    · rfl
    · rw [jcOB_some, OC.run_bind, baseColsOC_run G tags s root lam maskRoot msg pads xs, jcRet_run]
      rcases xs.mapM (baseBodyR (lr := lr) (liftH G) tags s root lam maskRoot msg pads) with _ | r
      · rfl
      · rfl

theorem baseColsOC_bounded (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig)
    (msg pads : List Fp2) : ∀ (xs : List (ℕ × BaseCol)),
      (baseColsOC lo tags s root lam maskRoot msg pads xs).Bounded ((2 * (lo.bd + s.codeLog)) * xs.length)
  | [] => trivial
  | x :: xs => by
    refine OC.Bounded.mono (q := (lo.bd + s.codeLog) + ((lo.bd + s.codeLog) + (2 * (lo.bd + s.codeLog)) * xs.length))
      ?_ (by simp only [List.length_cons, Nat.mul_succ]; omega)
    refine OC.Bounded.bind (authOC_bounded lo tags s root x.1 x.2.data) fun ok1 => ?_
    refine OC.Bounded.bind (authOC_bounded lo tags (s.withRole .baseMask) maskRoot x.1 x.2.mask) fun ok2 => ?_
    rcases jcBaseStep s lam msg pads x ok1 ok2 with _ | y
    · trivial
    · exact OC.Bounded.mono (OC.Bounded.bind (baseColsOC_bounded tags s root lam maskRoot msg pads xs) fun r =>
        jcRetB _) (by omega)

/-- **`verifyBaseR lr` by queries.** -/
def verifyBaseOC (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP) : OC (QB L) Dig (Option Tr) :=
  jcOGuard (s.role = .w4 ∧ s.rows = 1 ∧ b.rows = 1 ∧ b.width = s.width ∧ b.weights.length = s.width) <|
  jcOGuard (canon p.maskTarget = true) <|
  (jOpsOC b.tr [.absorb (ascii "b6b-base-geometry") s.bytes, .absorb (ascii "b6b-base-data-root") root.toList,
    .absorb (ascii "b6b-base-independent-mask-root") p.maskRoot.toList,
    .absorb (ascii "b6b-base-targets") ([b.target, p.maskTarget].flatMap Fp2.toBytes)]).bind fun t1 =>
  jcOBind (jcDrawFieldOC t1 b.allowZero) fun r1 =>
  jcOGuard (p.msg.length = s.width ∧ p.pads.length = s.pads) <|
  jcOGuard ((p.msg ++ p.pads).all canon = true) <|
  (jOpsOC r1.2 [.absorb (ascii "b6b-base-masked-message") (p.msg.flatMap Fp2.toBytes),
    .absorb (ascii "b6b-base-masked-pads") (p.pads.flatMap Fp2.toBytes)]).bind fun t2 =>
  jcOBind (jcChIdxOC t2 s.checks s.domain) fun r3 =>
  jcOGuard (r3.1.length = p.cols.length) <|
  jcOGuard (p.maskTarget.add (b.target.mul r1.1) = dot b.weights p.msg) <|
  jcOGuard (r3.1.length ≤ s.checks) <|
  jcOBind (baseColsOC lo tags s root r1.1 p.maskRoot p.msg p.pads (List.zip r3.1 p.cols)) fun _ =>
  .ret (some r3.2)

theorem verifyBaseR_mapM (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (p : BaseP)
    (pos : List ℕ) : ((List.zip pos p.cols).mapM fun (q, c) => do
      guard (q = c.pos)
      guard (authenticateR lr H tags s root q c.data = true)
      guard (authenticateR lr H tags (s.withRole .baseMask) p.maskRoot q c.mask = true)
      let d : Fp2 := ⟨c.data.words.getD 0 Fp.zero, c.data.words.getD 1 Fp.zero⟩
      let m : Fp2 := ⟨c.mask.words.getD 0 Fp.zero, c.mask.words.getD 1 Fp.zero⟩
      let r ← generatorAt p.msg p.pads s.codeLog q
      guard ((d.mul lam).add m = r)
      pure ())
      = (List.zip pos p.cols).mapM (baseBodyR (lr := lr) H tags s root lam p.maskRoot p.msg p.pads) := rfl

theorem verifyBaseOC_run (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP) :
    (verifyBaseOC lo tags s root b p).run G = verifyBaseR lr (liftH G) tags s root b p := by
  unfold verifyBaseOC verifyBaseR
  by_cases g1 : s.role = .w4 ∧ s.rows = 1 ∧ b.rows = 1 ∧ b.width = s.width ∧ b.weights.length = s.width
  swap
  · rw [jcOGuard_neg _ g1, jcOG_neg _ g1]
    rfl
  rw [jcOGuard_pos _ g1, jcOG_pos _ g1]
  by_cases g2 : canon p.maskTarget = true
  swap
  · rw [jcOGuard_neg _ g2, jcOG_neg _ g2]
    rfl
  rw [jcOGuard_pos _ g2, jcOG_pos _ g2, OC.run_bind, jOpsOC_run, jcOBind_run, jcDrawFieldOC_run]
  simp only [runOps, Tr.absorbFp2]
  cases drawField (liftH G) ((((b.tr.absorb (liftH G) (ascii "b6b-base-geometry") s.bytes).absorb (liftH G)
      (ascii "b6b-base-data-root") root.toList).absorb (liftH G) (ascii "b6b-base-independent-mask-root")
      p.maskRoot.toList).absorb (liftH G) (ascii "b6b-base-targets") ([b.target, p.maskTarget].flatMap Fp2.toBytes))
      b.allowZero with
  | none => simp only [jcOB_none]
  | some r1 =>
    obtain ⟨lam, t1⟩ := r1
    simp only [jcOB_some]
    by_cases g3 : p.msg.length = s.width ∧ p.pads.length = s.pads
    swap
    · rw [jcOGuard_neg _ g3, jcOG_neg _ g3]
      rfl
    rw [jcOGuard_pos _ g3, jcOG_pos _ g3]
    by_cases g4 : (p.msg ++ p.pads).all canon = true
    swap
    · rw [jcOGuard_neg _ g4, jcOG_neg _ g4]
      rfl
    rw [jcOGuard_pos _ g4, jcOG_pos _ g4, OC.run_bind, jOpsOC_run, jcOBind_run, jcChIdxOC_run]
    simp only [runOps]
    cases hc : ((t1.absorb (liftH G) (ascii "b6b-base-masked-message") (p.msg.flatMap Fp2.toBytes)).absorb (liftH G)
        (ascii "b6b-base-masked-pads") (p.pads.flatMap Fp2.toBytes)).challengeIndices (liftH G) s.checks s.domain with
    | none => simp only [jcOB_none]
    | some r3 =>
      obtain ⟨pos, t3⟩ := r3
      have hpl := jcChIdx_length _ _ _ _ _ _ hc
      simp only [jcOB_some]
      by_cases g5 : pos.length = p.cols.length
      swap
      · rw [jcOGuard_neg _ g5, jcOG_neg _ g5]
        rfl
      rw [jcOGuard_pos _ g5, jcOG_pos _ g5]
      by_cases g6 : p.maskTarget.add (b.target.mul lam) = dot b.weights p.msg
      swap
      · rw [jcOGuard_neg _ g6, jcOG_neg _ g6]
        rfl
      rw [jcOGuard_pos _ g6, jcOG_pos _ g6, jcOGuard_pos _ hpl, jcOBind_run, baseColsOC_run, verifyBaseR_mapM]
      cases (List.zip pos p.cols).mapM (baseBodyR (lr := lr) (liftH G) tags s root lam p.maskRoot p.msg p.pads) with
      | none => rfl
      | some u => rfl

/-- **The BASE budget** at leaf budget `bd`. -/
def baseB (bd : ℕ) (s : Shp) : ℕ := 4 + (1 + (2 + (s.checks + ((2 * (bd + s.codeLog)) * s.checks + 0))))

theorem verifyBaseOC_bounded (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP) :
    (verifyBaseOC lo tags s root b p).Bounded (baseB lo.bd s) := by
  unfold verifyBaseOC baseB
  refine jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun _ => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 4 (by simp)) fun t1 => ?_
  refine jcOBind_bounded (jcDrawFieldOC_bounded (L := L) t1 b.allowZero) fun r1 => ?_
  refine jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun _ => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 2 (by simp)) fun t2 => ?_
  refine jcOBind_bounded (jcChIdxOC_bounded (L := L) t2 s.checks s.domain) fun r3 => ?_
  refine jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun hpl => ?_
  refine jcOBind_bounded (q := (2 * (lo.bd + s.codeLog)) * s.checks) ?_ fun _ => jcRetB _
  refine (baseColsOC_bounded lo tags s root r1.1 p.maskRoot p.msg p.pads _).mono ?_
  rw [List.length_zip]
  exact Nat.mul_le_mul_left _ (le_trans (min_le_left _ _) hpl)

/-- **`laterChainR lr`**: W2 → W3, W3 → BASE, BASE. -/
def laterChainOC (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch) (p : LaterTail) :
    OC (QB L) Dig (Option Tr) :=
  jcOBind (replayOC lo tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 p.second) fun b3 =>
    jcOBind (replayOC lo tags nttLog ⟨Gm.w3, Gm.w4⟩ p.second.nextRoot b3 p.third) fun b4 =>
      verifyBaseOC lo tags Gm.w4 p.third.nextRoot b4 p.base

theorem laterChainOC_run (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig)
    (b2 : Batch) (p : LaterTail) :
    (laterChainOC lo tags nttLog Gm w2Root b2 p).run G = laterChainR lr (liftH G) tags nttLog Gm w2Root b2 p := by
  unfold laterChainOC laterChainR
  rw [jcOBind_run, replayOC_run]
  cases replayR lr (liftH G) tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 p.second with
  | none => rfl
  | some b3 =>
    rw [jcOB_some, jcOB_some, jcOBind_run, replayOC_run]
    cases replayR lr (liftH G) tags nttLog ⟨Gm.w3, Gm.w4⟩ p.second.nextRoot b3 p.third with
    | none => rfl
    | some b4 => rw [jcOB_some, jcOB_some, verifyBaseOC_run]

/-- The later chain's budget at leaf budget `bd`. -/
def chainB (bd : ℕ) (Gm : LaterGeo) : ℕ := replayB bd ⟨Gm.w2, Gm.w3⟩ + (replayB bd ⟨Gm.w3, Gm.w4⟩ + baseB bd Gm.w4)

theorem laterChainOC_bounded (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch)
    (p : LaterTail) : (laterChainOC lo tags nttLog Gm w2Root b2 p).Bounded (chainB lo.bd Gm) :=
  jcOBind_bounded (replayOC_bounded lo _ _ _ _ _ _) fun _ =>
    jcOBind_bounded (replayOC_bounded lo _ _ _ _ _ _) fun _ => verifyBaseOC_bounded lo _ _ _ _ _

end Base

/-! ## 4. Non-vacuity -/

section NonVac

/-- The fixture's transition: zero shapes (no rows: no row variable, no check). -/
def ncShpR : Shp := ⟨.w2, 0, 0, 0, 0, 0⟩

/-- **Failure fixture**: at v2, a proof with one fold round against a transition with no row variable is refused with
no query (by `replayOC_run` the twin `replayR lrV2` refuses it too). -/
theorem ncReplayR_refuses (b : Batch) (p : LaterP) (m : Fp2 × Fp2) (G : QB 256 → Dig) :
    (replayOC (lrV2OC (L := 256)) (fun _ => MTag.legacy) 0 ⟨ncShpR, ncShpR⟩ zeroDig b
      { p with fold := { p.fold with rounds := [m] } }).run G = none
    ∧ (replayOC (lrV2OC (L := 256)) (fun _ => MTag.legacy) 0 ⟨ncShpR, ncShpR⟩ zeroDig b
      { p with fold := { p.fold with rounds := [m] } }).Bounded 0 := by
  have h : ¬ ([m].length = (ncShpR).rowVars) := by
    simp [ncShpR, Shp.rowVars, ZK60.B6b.rowVars, ZK60.B6b.bitLen, ZK60.B6b.bitLenAux]
  simp only [replayOC]
  rw [jcOGuard_neg _ h]
  exact ⟨rfl, trivial⟩

/-- At v2 the authentication budget is one leaf query plus the path. -/
theorem authOC_v2_bd (L : ℕ) (s : Shp) : (lrV2OC (L := L)).bd + s.codeLog = 1 + s.codeLog := rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Batch × LaterP × (Fp2 × Fp2)
  premises x := x.2.2 = (Fp2.zero, Fp2.zero)
  honestAccepts x :=
    (∀ G : QB 256 → Dig, (replayOC (lrV2OC (L := 256)) (fun _ => MTag.legacy) 0 ⟨ncShpR, ncShpR⟩ zeroDig x.1
      { x.2.1 with fold := { x.2.1.fold with rounds := [x.2.2] } }).run G = none)
    ∧ replayB 1 ⟨ncShpR, ncShpR⟩ = 10

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(⟨0, 0, [], Fp2.zero, ⟨zeroDig, 0, none⟩, true⟩, ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩, (Fp2.zero, Fp2.zero)), rfl,
    fun G => (ncReplayR_refuses _ _ _ G).1,
    by simp [replayB, ncShpR, Shp.rowVars, ZK60.B6b.rowVars, ZK60.B6b.bitLen, ZK60.B6b.bitLenAux]⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLAuth
