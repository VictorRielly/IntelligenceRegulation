/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the H-INDEXED FIRST RUNG, part 2: **the block's installed
first-rung replay `firstBlockReplay` (`B6bFirstExec.lean`) as an oracle computation**, with run EQUAL to
`firstBlockReplay (liftH G) …` on EVERY input (`jcFirstReplayOC_run`) and a budget fixed by the first-rung geometry
(`jcFirstReplayOC_bounded`, `jcFirstRepB G`):
`Geometry::transcript` (`newTagged` and five absorbs: 6), `start`'s six absorbs, `ε` (one squeeze), two per fold round
(`2·k`; the replay checks the round count first), the W2 root's absorb and `checks` squeezes for the positions, per
opened old column A's and H's Merkle checks (`(2 + a.codeLog) + (2 + h.codeLog)`), the absorbs after the columns
(`1 + 2·|gens|`) and the BAT's draws (`2 + 2·|gens|`). The mirror carries two extra checks (`|pos| ≤ checks`,
`|gens| ≤ checks`) that the code always meets (`jcChIdx_length`, `jcMapM_length`), so the budget is uniform, as in
`TermReplay.jcReplayOC`.

* `jcFirstOC tags G kOpen nttLog allowZero expandOC`: the installed first rung (`firstBlock (liftH G) …` with the
  multiproof expansion `expandH`) as a `FirstOC`, given the expansion as an oracle computation `expandOC` with its run
  equation and budget (`FirstExpandOC`). The installed expansion `BlockFirstWire.decode H tags G` is NOT mirrored
  here: its oracle computation (the retained-frontier expansion) is the named open item of this piece.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a first-rung source with no A claim is refused by the mirror with no
query (`ncFirstRep_refuses`, the executable refuses it too: `src.a ≠ []`), and `jcFirstRepB` at the zero geometry is
`17` (`ncFirstRepB_zero`); failure fixture `ncChFp2_not_bounded0` (`ε`'s squeeze is asked).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
import ZK60Formal.B6bFirstExec
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First

open ZK60.Sound
open ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base

/-! ## 1. The transcript pieces as operations -/

section Ops

/-- `Geometry::transcript`'s five absorbs after `newTagged`. -/
def jcFirstT0Ops (G : FirstGeo) (parent : Dig) : List Op :=
  [.absorb (ascii "b6b-native-rung-parent") parent.toList, .absorb (ascii "b6b-a-geometry") G.a.bytes,
    .absorb (ascii "b6b-h-geometry") G.h.bytes,
    .absorb (ascii "b6b-u-coefficients-in-h") (le64 (UInt64.ofNat G.uWords)),
    .absorb (ascii "b6b-w2-geometry") G.w2.bytes]

theorem jcFirstT0_ops (H : HIn → Dig) (kOpen : Dig) (G : FirstGeo) (parent : Dig) :
    firstT0 H kOpen G parent = runOps H (Tr.newTagged H (ascii firstOpeningProfile) kOpen) (jcFirstT0Ops G parent) := by
  simp only [firstT0, jcFirstT0Ops, runOps, Tr.absorbU64]

/-- `start`'s six absorbs before `ε`. -/
def jcFirstStartOps (G : FirstGeo) (aRoot hRoot : Dig) (tgt maskSum : Fp2) : List Op :=
  [.absorb (ascii "b6b-source-fold-shape") (le64 (UInt64.ofNat G.a.rows) ++ le64 (UInt64.ofNat G.h.rows)
      ++ le64 (UInt64.ofNat G.a.width) ++ le64 (UInt64.ofNat G.a.pads) ++ le64 (UInt64.ofNat G.a.checks)),
    .absorb (ascii "b6b-source-fold-a") aRoot.toList, .absorb (ascii "b6b-source-fold-h") hRoot.toList,
    .absorb (ascii "b6b-source-fold-mask") hRoot.toList,
    .absorb (ascii "b6b-source-fold-target") ([tgt].flatMap Fp2.toBytes),
    .absorb (ascii "b6b-source-fold-mask-sum") ([maskSum].flatMap Fp2.toBytes)]

theorem jcFirstStart_ops (H : HIn → Dig) (G : FirstGeo) (t : Tr) (aRoot hRoot : Dig) (tgt maskSum : Fp2) :
    firstStartT H G t aRoot hRoot tgt maskSum = runOps H t (jcFirstStartOps G aRoot hRoot tgt maskSum) := by
  simp only [firstStartT, jcFirstStartOps, runOps, Tr.absorbFp2]

/-- The absorbs after the old columns as operations. -/
def jcBlockT3Ops (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : List Op :=
  .absorb (ascii "b6b-w2-scalar-target") ([ptarget].flatMap Fp2.toBytes) :: gens.flatMap fun g =>
    [.absorb (ascii "b6b-w2-old-index") (le64 (UInt64.ofNat g.1)),
      .absorb (ascii "b6b-w2-old-targets") ([g.2.1, g.2.2].flatMap Fp2.toBytes)]

theorem jcBlockT3_fold (H : HIn → Dig) : ∀ (gens : List (ℕ × Fp2 × Fp2)) (t : Tr),
    gens.foldl (fun t g => (t.absorbU64 H (ascii "b6b-w2-old-index") (UInt64.ofNat g.1)).absorbFp2 H
      (ascii "b6b-w2-old-targets") [g.2.1, g.2.2]) t
      = runOps H t (gens.flatMap fun g => [.absorb (ascii "b6b-w2-old-index") (le64 (UInt64.ofNat g.1)),
        .absorb (ascii "b6b-w2-old-targets") ([g.2.1, g.2.2].flatMap Fp2.toBytes)])
  | [], t => rfl
  | g :: gs, t => by
    rw [List.foldl_cons, jcBlockT3_fold H gs, List.flatMap_cons, runOps_append]
    simp only [runOps, Tr.absorbU64, Tr.absorbFp2]

theorem jcBlockT3_ops (H : HIn → Dig) (t : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    blockT3 H t ptarget gens = runOps H t (jcBlockT3Ops ptarget gens) := by
  rw [blockT3, jcBlockT3_fold, jcBlockT3Ops, runOps, Tr.absorbFp2]

theorem jcBlockT3Ops_length (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (jcBlockT3Ops ptarget gens).length = 1 + 2 * gens.length := by
  induction gens with
  | nil => simp [jcBlockT3Ops]
  | cons g gs ih =>
    simp only [jcBlockT3Ops, List.length_cons, List.flatMap_cons, List.length_append, List.length_nil] at ih ⊢
    omega

end Ops

/-! ## 2. The oracle computations of the pieces -/

section OCs

variable {L : ℕ}

/-- **`Geometry::transcript` by six queries.** -/
def jcFirstT0OC (kOpen : Dig) (G : FirstGeo) (parent : Dig) : OC (QB L) Dig Tr :=
  (jcNewOC (ascii firstOpeningProfile) (some kOpen)).bind fun t => jOpsOC t (jcFirstT0Ops G parent)

theorem jcFirstT0OC_run (Gr : QB L → Dig) (kOpen : Dig) (G : FirstGeo) (parent : Dig) :
    (jcFirstT0OC kOpen G parent).run Gr = firstT0 (liftH Gr) kOpen G parent := by
  rw [jcFirstT0OC, OC.run_bind, jcNewOC_run, jOpsOC_run, jcFirstT0_ops, Tr.newTagged]

theorem jcFirstT0OC_bounded (kOpen : Dig) (G : FirstGeo) (parent : Dig) :
    (jcFirstT0OC (L := L) kOpen G parent).Bounded 6 :=
  OC.Bounded.mono (q := 1 + 5) (OC.Bounded.bind (jcNewOC_bounded (L := L) _ _) fun t =>
    jOpsOC_bounded _ _ 5 (by simp [jcFirstT0Ops])) (by omega)

/-- **`challenge_fp2` by one query.** -/
def jcChFp2OC (t : Tr) : OC (QB L) Dig (Fp2 × Tr) :=
  (jcSqOC t).bind fun r => .ret (challengeFp2Of r.1, r.2)

theorem jcChFp2OC_run (Gr : QB L → Dig) (t : Tr) : (jcChFp2OC t).run Gr = t.challengeFp2 (liftH Gr) := by
  simp only [jcChFp2OC, OC.run_bind, jcSqOC_run, OC.run, Tr.challengeFp2]

theorem jcChFp2OC_bounded (t : Tr) : (jcChFp2OC (L := L) t).Bounded 1 :=
  OC.Bounded.mono (OC.Bounded.bind (jcSqOC_bounded (L := L) t) fun _ => jcRetB _) (by omega)

/-- One old column (`oldCols`' step): the position, A's and H's Merkle checks (asked), `srcCol`. -/
def jcOldStep (G : FirstGeo) (point : List Fp2) (x : ℕ × OldCol) (okA okH : Bool) : Option (ℕ × Fp2 × Fp2) :=
  if x.1 = x.2.pos then
    if okA = true then
      if okH = true then
        (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
          (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)
      else none
    else none
  else none

theorem jcOldStep_eq (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2)
    (x : ℕ × OldCol) :
    (do
      guard (x.1 = x.2.pos)
      guard (authenticate H tags G.a aRoot x.1 x.2.a = true)
      guard (authenticate H tags G.h hRoot x.1 x.2.h = true)
      let fu ← srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
        (x.2.a.words ++ x.2.h.words)
      pure (x.1, fu.1, fu.2) : Option (ℕ × Fp2 × Fp2))
      = jcOldStep G point x (authenticate H tags G.a aRoot x.1 x.2.a) (authenticate H tags G.h hRoot x.1 x.2.h) := by
  unfold jcOldStep
  by_cases h1 : x.1 = x.2.pos
  · rw [jcOG_pos _ h1, ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : authenticate H tags G.a aRoot x.1 x.2.a = true
    · rw [jcOG_pos _ h2, ite_eq_left_of_eq_true _ _ (eq_true h2)]
      by_cases h3 : authenticate H tags G.h hRoot x.1 x.2.h = true
      · rw [jcOG_pos _ h3, ite_eq_left_of_eq_true _ _ (eq_true h3)]
        rcases srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
          (x.2.a.words ++ x.2.h.words) with _ | fu
        · rfl
        · rfl
      · rw [jcOG_neg _ h3, ite_eq_right_of_eq_false _ _ (eq_false h3)]
    · rw [jcOG_neg _ h2, ite_eq_right_of_eq_false _ _ (eq_false h2)]
  · rw [jcOG_neg _ h1, ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- **The old-column loop** (`oldCols`), each column's two Merkle checks asked. -/
def jcOldColsOC (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) :
    List (ℕ × OldCol) → OC (QB L) Dig (Option (List (ℕ × Fp2 × Fp2)))
  | [] => .ret (some [])
  | x :: xs =>
    (jcAuthOC tags G.a aRoot x.1 x.2.a).bind fun okA =>
      (jcAuthOC tags G.h hRoot x.1 x.2.h).bind fun okH =>
        match jcOldStep G point x okA okH with
        | none => .ret none
        | some y => (jcOldColsOC tags G aRoot hRoot point xs).bind fun r => .ret (r.map (y :: ·))

theorem jcOldColsOC_run (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig)
    (point : List Fp2) :
    ∀ (xs : List (ℕ × OldCol)), (jcOldColsOC tags G aRoot hRoot point xs).run Gr
      = xs.mapM fun x => do
          guard (x.1 = x.2.pos)
          guard (authenticate (liftH Gr) tags G.a aRoot x.1 x.2.a = true)
          guard (authenticate (liftH Gr) tags G.h hRoot x.1 x.2.h = true)
          let fu ← srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
            (x.2.a.words ++ x.2.h.words)
          pure (x.1, fu.1, fu.2)
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, jcOldStep_eq, jcOldColsOC, OC.run_bind, jcAuthOC_run, OC.run_bind, jcAuthOC_run]
    rcases jcOldStep G point x (authenticate (liftH Gr) tags G.a aRoot x.1 x.2.a)
        (authenticate (liftH Gr) tags G.h hRoot x.1 x.2.h) with _ | y
    · rfl
    · rw [jcOB_some, OC.run_bind, jcOldColsOC_run Gr tags G aRoot hRoot point xs, jcRet_run]
      rcases xs.mapM (fun x => do
          guard (x.1 = x.2.pos)
          guard (authenticate (liftH Gr) tags G.a aRoot x.1 x.2.a = true)
          guard (authenticate (liftH Gr) tags G.h hRoot x.1 x.2.h = true)
          let fu ← srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
            (x.2.a.words ++ x.2.h.words)
          pure (x.1, fu.1, fu.2) : (ℕ × OldCol) → Option (ℕ × Fp2 × Fp2)) with _ | r
      · rfl
      · rfl

theorem jcOldColsOC_run' (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig)
    (point : List Fp2) (pos : List ℕ) (cols : List OldCol) :
    (jcOldColsOC tags G aRoot hRoot point (List.zip pos cols)).run Gr
      = oldCols (liftH Gr) tags G aRoot hRoot point pos cols := by
  rw [jcOldColsOC_run]
  rfl

/-- One old column's budget: A's and H's Merkle checks. -/
def jcOldB (G : FirstGeo) : ℕ := (2 + G.a.codeLog) + (2 + G.h.codeLog)

theorem jcOldColsOC_bounded (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × OldCol)), (jcOldColsOC (L := L) tags G aRoot hRoot point xs).Bounded (jcOldB G * xs.length)
  | [] => trivial
  | x :: xs => by
    refine OC.Bounded.mono (q := (2 + G.a.codeLog) + ((2 + G.h.codeLog) + jcOldB G * xs.length)) ?_
      (by simp only [jcOldB, List.length_cons, Nat.mul_succ]; omega)
    refine OC.Bounded.bind (jcAuthOC_bounded (L := L) tags G.a aRoot x.1 x.2.a) fun okA => ?_
    refine OC.Bounded.bind (jcAuthOC_bounded (L := L) tags G.h hRoot x.1 x.2.h) fun okH => ?_
    rcases jcOldStep G point x okA okH with _ | y
    · trivial
    · exact OC.Bounded.mono (OC.Bounded.bind (jcOldColsOC_bounded tags G aRoot hRoot point xs) fun _ => jcRetB _)
        (by omega)

end OCs

/-! ## 3. The first-rung replay -/

section Replay

variable {L : ℕ}

/-- `batch_next_with` after its draws (pure): the generator weights, the terms, the mask target. -/
def jcBatTail (nttLog : ℕ) (src : Shp) (maskWords : ℕ) (nxt : Shp) (eps : Fp2) (point : List Fp2)
    (ts : List WTerm) (allowZero : Bool) (r : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr) : Option Batch :=
  (generatorWeights nttLog src maskWords nxt r.2.2.1).map fun w =>
    let scale := r.1.mul eps
    let amt : List WTerm := ts.map fun m => (m.1, m.2.1, m.2.2.1, m.2.2.2.1, (scale.mul m.2.2.2.2).mul (eqW point m.1))
    let w := addTerms (w.take src.width) amt ++ w.drop src.width
    let w := w.take (src.width + src.pads) ++ addPrefix (w.drop (src.width + src.pads)) (maskTargetAdd point r.1)
    ⟨nxt.rows, nxt.width, w, r.2.1, r.2.2.2, allowZero⟩

theorem jcFirstBatchW_eq (H : HIn → Dig) (nttLog : ℕ) (src : Shp) (maskWords : ℕ) (nxt : Shp) (t : Tr)
    (label : List UInt8) (eps ptarget : Fp2) (point : List Fp2) (ts : List WTerm) (gens : List (ℕ × Fp2 × Fp2))
    (allowZero : Bool) :
    firstBatchW H nttLog src maskWords nxt t label eps ptarget point ts gens allowZero
      = (draws H t label ptarget gens allowZero) >>= jcBatTail nttLog src maskWords nxt eps point ts allowZero := by
  unfold firstBatchW
  cases draws H t label ptarget gens allowZero with
  | none => rfl
  | some r =>
    obtain ⟨sc, dt, pairs, t'⟩ := r
    rw [jcOB_some, jcOB_some]
    unfold jcBatTail
    dsimp only
    cases generatorWeights nttLog src maskWords nxt pairs with
    | none => rfl
    | some w => rfl

/-- **`firstBlockReplay` as an oracle computation.** -/
def jcFirstReplayOC (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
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
    jcOBind (jcOldColsOC tags G aRoot hRoot r2.1 (List.zip r3.1 p.cols)) fun gens =>
    jcOGuard (gens.length ≤ G.a.checks) <|
    (jOpsOC r3.2 (jcBlockT3Ops r2.2.1 gens)).bind fun t4 =>
    jcOBind (jcDrawsOC t4 (ascii "b6b-w2-bat-weights") r2.2.1 gens allowZero) fun r5 =>
    .ret (jcBatTail nttLog G.a G.uWords G.w2 e.1 r2.1 ts allowZero r5)

theorem jcFirstReplayOC_run (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ)
    (allowZero : Bool) (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    (jcFirstReplayOC tags G kOpen nttLog allowZero src parent ws aRoot hRoot p).run Gr
      = firstBlockReplay (liftH Gr) tags G kOpen nttLog allowZero src parent ws aRoot hRoot p := by
  unfold jcFirstReplayOC firstBlockReplay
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
        rw [jcOGuard_pos _ g6, jcOG_pos _ g6, jcOGuard_pos _ hpl, jcOBind_run, jcOldColsOC_run']
        cases hg : oldCols (liftH Gr) tags G aRoot hRoot point pos p.cols with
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
def jcFirstRepB (G : FirstGeo) : ℕ :=
  6 + (6 + (1 + (2 * G.k + (1 + (G.a.checks + (jcOldB G * G.a.checks
    + ((1 + 2 * G.a.checks) + ((2 + 2 * G.a.checks) + 0))))))))

theorem jcFirstReplayOC_bounded (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
    (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    (jcFirstReplayOC (L := L) tags G kOpen nttLog allowZero src parent ws aRoot hRoot p).Bounded (jcFirstRepB G) := by
  unfold jcFirstReplayOC jcFirstRepB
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
    refine jcOBind_bounded (q := jcOldB G * G.a.checks) ?_ fun gens => ?_
    · refine (jcOldColsOC_bounded (L := L) tags G aRoot hRoot r2.1 (List.zip r3.1 p.cols)).mono ?_
      rw [List.length_zip]
      exact Nat.mul_le_mul_left _ (le_trans (min_le_left _ _) hpl)
    refine jcOGuard_bounded _ fun hgl => ?_
    refine OC.Bounded.bind (t := 1 + 2 * G.a.checks) ?_ fun t4 => ?_
    · exact jOpsOC_bounded _ _ _ (by rw [jcBlockT3Ops_length]; omega)
    refine jcOBind_bounded (q := 2 + 2 * G.a.checks) ?_ fun r5 => jcRetB _
    exact (jcDrawsOC_bounded (L := L) t4 _ r2.2.1 gens allowZero).mono (by omega)

end Replay

/-! ## 4. The installed first rung as a `FirstOC` -/

section Inst

variable {L : ℕ}

/-- **The multiproof expansion as an oracle computation**: an oracle-indexed expansion `expandH` (installed:
`BlockFirstWire.decode H tags G`) with an oracle computation of run equal to it on every input, within budget `q`. -/
structure FirstExpandOC (L : ℕ) where
  expandH : (HIn → Dig) → Dig → Dig → List UInt8 → Option FirstRungP
  oc : Dig → Dig → List UInt8 → OC (QB L) Dig (Option FirstRungP)
  q : ℕ
  run_eq : ∀ (Gr : QB L → Dig) (a h : Dig) (b : List UInt8), (oc a h b).run Gr = expandH (liftH Gr) a h b
  bd : ∀ (a h : Dig) (b : List UInt8), (oc a h b).Bounded q

/-- **J's installed first rung as a `FirstOC`**: `firstBlock (liftH G) tags G kOpen nttLog allowZero src (E.expandH
(liftH G))` at every oracle, its decode `E.oc`, its replay `jcFirstReplayOC`, budgets `E.q` and `jcFirstRepB G`. -/
def jcFirstOC (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
    (E : FirstExpandOC L) : FirstOC L BlockSrc FirstRungP where
  fH H src := firstBlock H tags G kOpen nttLog allowZero src (E.expandH H)
  dec _ := E.oc
  rep src cx ws a h p := jcFirstReplayOC tags G kOpen nttLog allowZero src cx ws a h p
  w2 _ := FirstRungP.w2Root
  qd := E.q
  qr := jcFirstRepB G
  dec_run Gr _ a h b := E.run_eq Gr a h b
  rep_run Gr src cx ws a h p := jcFirstReplayOC_run Gr tags G kOpen nttLog allowZero src cx ws a h p
  w2_eq _ _ _ := rfl
  dec_bd _ a h b := E.bd a h b
  rep_bd src cx ws a h p := jcFirstReplayOC_bounded tags G kOpen nttLog allowZero src cx ws a h p

/-- An oracle-free expansion as a `FirstExpandOC` (budget `0`). -/
def FirstExpandOC.ofPure (e : Dig → Dig → List UInt8 → Option FirstRungP) : FirstExpandOC L where
  expandH _ := e
  oc a h b := .ret (e a h b)
  q := 0
  run_eq _ _ _ _ := rfl
  bd _ _ _ := trivial

end Inst

/-! ## 5. Non-vacuity -/

section NonVac

/-- The zero first-rung geometry. -/
def ncFirstGeo : FirstGeo := ⟨⟨.a, 0, 0, 0, 0, 0⟩, ⟨.h, 0, 0, 0, 0, 0⟩, ⟨.w2, 0, 0, 0, 0, 0⟩⟩

/-- **A source with no A claim is refused with no query** (the executable refuses it too). -/
theorem ncFirstRep_refuses (h : List (List TermJ × Fp2)) (ws : List Fp2) (p : FirstRungP) (Gr : QB 256 → Dig) :
    (jcFirstReplayOC (L := 256) (fun _ => MTag.legacy) ncFirstGeo zeroDig 0 true ⟨[], h, true⟩ zeroDig ws zeroDig
      zeroDig p).run Gr = none
    ∧ (jcFirstReplayOC (L := 256) (fun _ => MTag.legacy) ncFirstGeo zeroDig 0 true ⟨[], h, true⟩ zeroDig ws zeroDig
      zeroDig p).Bounded 0
    ∧ firstBlockReplay (liftH Gr) (fun _ => MTag.legacy) ncFirstGeo zeroDig 0 true ⟨[], h, true⟩ zeroDig ws zeroDig
      zeroDig p = none := by
  have hn : ¬ (([] : List (List TermJ × Fp2)) ≠ [] ∧ h ≠ [] ∧ true = true) := by simp
  refine ⟨?_, ?_, ?_⟩
  · unfold jcFirstReplayOC
    rw [jcOGuard_neg _ hn]
    rfl
  · unfold jcFirstReplayOC
    rw [jcOGuard_neg _ hn]
    trivial
  · rw [← jcFirstReplayOC_run]
    unfold jcFirstReplayOC
    rw [jcOGuard_neg _ hn]
    rfl

/-- The replay's budget at the zero geometry (no row variable, no check): `newTagged` and the eleven absorbs, `ε`, the
W2 root's absorb, the scalar target's absorb, the BAT's label absorb and scalar draw. -/
theorem ncFirstRepB_zero : jcFirstRepB ncFirstGeo = 17 := by
  decide

/-- **Failure fixture**: `ε`'s squeeze is asked (the 47-byte squeeze message fits `L = 256`). -/
theorem ncChFp2_not_bounded0 (t : Tr) : ¬ (jcChFp2OC (L := 256) t).Bounded 0 := by
  have h : (squeezeMsg t.state t.counter).length ≤ 256 := by
    simp only [squeezeMsg, List.length_append, le64_length, List.Vector.toList_length]
    simp [squeezeTag]
  simp [jcChFp2OC, jcSqOC, h, OC.bind, OC.Bounded]

/-- The component's non-vacuity (gate convention): a source with no A claim is refused, by the mirror with no query
and by the executable. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (List TermJ × Fp2) × List Fp2 × FirstRungP
  premises _ := jcFirstRepB ncFirstGeo = 17
  honestAccepts x := ∀ Gr : QB 256 → Dig,
    (jcFirstReplayOC (L := 256) (fun _ => MTag.legacy) ncFirstGeo zeroDig 0 true ⟨[], x.1, true⟩ zeroDig x.2.1 zeroDig
      zeroDig x.2.2).run Gr = none
    ∧ firstBlockReplay (liftH Gr) (fun _ => MTag.legacy) ncFirstGeo zeroDig 0 true ⟨[], x.1, true⟩ zeroDig x.2.1
      zeroDig zeroDig x.2.2 = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([], [], ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩), ncFirstRepB_zero, fun Gr =>
    ⟨(ncFirstRep_refuses _ _ _ Gr).1, (ncFirstRep_refuses _ _ _ Gr).2.2⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First
