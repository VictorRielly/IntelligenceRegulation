/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the per-block replay R2c (part 2a): **the later rung's
transcript pieces as oracle computations**: `start`'s absorbs (`laterT0`, five), the column loop (`laterCols`, the
Merkle `authenticate` asked per column), the absorbs after it (`laterT3`, `1 + 2·|gens|`) and the batching draws
(`draws`, `2 + 2·|gens|`), each with run EQUAL to the executable function under `liftH` on EVERY input and its query
budget. With `TermPrim.lean` these are the pieces of `Transition::replay` and `verify_base`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 256` one batching step with zero draws allowed has run
`drawStep`, is bounded by `2` and NOT by `1` (`ncDrawStep_not_bounded1`: both 47-byte squeezes are asked).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermPrim
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung

open ZK60.Sound
open ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim

section Ops

/-- `start`'s five absorbs as operations. -/
def jcLaterT0Ops (T : Trans) (root : Dig) (b : Batch) (p : LaterP) : List Op :=
  [.absorb (ascii "b6b-later-fold-source") T.src.bytes, .absorb (ascii "b6b-later-fold-destination") T.nxt.bytes,
    .absorb (ascii "b6b-later-fold-data-and-u-root") root.toList,
    .absorb (ascii "b6b-later-fold-batched-target") ([b.target].flatMap Fp2.toBytes),
    .absorb (ascii "b6b-later-fold-u-sum") ([p.fold.maskSum].flatMap Fp2.toBytes)]

theorem jcLaterT0_ops (H : HIn → Dig) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
    laterT0 H T root b p = runOps H b.tr (jcLaterT0Ops T root b p) := by
  simp only [laterT0, jcLaterT0Ops, runOps, Tr.absorbFp2]

/-- The absorbs after the columns as operations. -/
def jcLaterT3Ops (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : List Op :=
  .absorb (ascii "b6b-later-scalar-target") ([ptarget].flatMap Fp2.toBytes) :: gens.flatMap fun g =>
    [.absorb (ascii "b6b-later-old-index") (le64 (UInt64.ofNat g.1)),
      .absorb (ascii "b6b-later-old-targets") ([g.2.1, g.2.2].flatMap Fp2.toBytes)]

theorem jcLaterT3_fold (H : HIn → Dig) : ∀ (gens : List (ℕ × Fp2 × Fp2)) (t : Tr),
    gens.foldl (fun t g => (t.absorbU64 H (ascii "b6b-later-old-index") (UInt64.ofNat g.1)).absorbFp2 H
      (ascii "b6b-later-old-targets") [g.2.1, g.2.2]) t
      = runOps H t (gens.flatMap fun g => [.absorb (ascii "b6b-later-old-index") (le64 (UInt64.ofNat g.1)),
        .absorb (ascii "b6b-later-old-targets") ([g.2.1, g.2.2].flatMap Fp2.toBytes)])
  | [], t => rfl
  | g :: gs, t => by
    rw [List.foldl_cons, jcLaterT3_fold H gs, List.flatMap_cons, runOps_append]
    simp only [runOps, Tr.absorbU64, Tr.absorbFp2]

theorem jcLaterT3_ops (H : HIn → Dig) (t : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    laterT3 H t ptarget gens = runOps H t (jcLaterT3Ops ptarget gens) := by
  rw [laterT3, jcLaterT3_fold, jcLaterT3Ops, runOps, Tr.absorbFp2]

theorem jcLaterT3Ops_length (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (jcLaterT3Ops ptarget gens).length = 1 + 2 * gens.length := by
  induction gens with
  | nil => simp [jcLaterT3Ops]
  | cons g gs ih =>
    simp only [jcLaterT3Ops, List.length_cons, List.flatMap_cons, List.length_append, List.length_nil] at ih ⊢
    omega

end Ops

section OCs

variable {L : ℕ}

/-- **`start`'s absorbs by five queries.** -/
def jcLaterT0OC (T : Trans) (root : Dig) (b : Batch) (p : LaterP) : OC (QB L) Dig Tr :=
  jOpsOC b.tr (jcLaterT0Ops T root b p)

theorem jcLaterT0OC_run (G : QB L → Dig) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
    (jcLaterT0OC T root b p).run G = laterT0 (liftH G) T root b p := by
  rw [jcLaterT0OC, jOpsOC_run, jcLaterT0_ops]

theorem jcLaterT0OC_bounded (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
    (jcLaterT0OC (L := L) T root b p).Bounded 5 :=
  jOpsOC_bounded _ _ 5 (by simp [jcLaterT0Ops])

/-- **The absorbs after the columns by `1 + 2·|gens|` queries.** -/
def jcLaterT3OC (t : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : OC (QB L) Dig Tr :=
  jOpsOC t (jcLaterT3Ops ptarget gens)

theorem jcLaterT3OC_run (G : QB L → Dig) (t : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (jcLaterT3OC t ptarget gens).run G = laterT3 (liftH G) t ptarget gens := by
  rw [jcLaterT3OC, jOpsOC_run, jcLaterT3_ops]

theorem jcLaterT3OC_bounded (t : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (jcLaterT3OC (L := L) t ptarget gens).Bounded (1 + 2 * gens.length) :=
  jOpsOC_bounded _ _ _ (le_of_eq (jcLaterT3Ops_length ptarget gens))

/-- **One batching step by two queries** (`drawStep`). -/
def jcDrawStepOC (z : Bool) (acc : Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr)) (g : ℕ × Fp2 × Fp2) :
    OC (QB L) Dig (Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr)) :=
  match acc with
  | some (tg, ps, t) =>
    (jcDrawFieldOC t z).bind fun o =>
      match o with
      | some (a, t) =>
        (jcDrawFieldOC t z).bind fun o2 =>
          match o2 with
          | some (u, t) => .ret (some ((tg.add (a.mul g.2.1)).add (u.mul g.2.2), ps ++ [(g.1, a, u)], t))
          | none => .ret none
      | none => .ret none
  | none => .ret none

theorem jcDrawStepOC_run (G : QB L → Dig) (z : Bool) (acc : Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr))
    (g : ℕ × Fp2 × Fp2) : (jcDrawStepOC z acc g).run G = drawStep (liftH G) z acc g := by
  rcases acc with _ | ⟨tg, ps, t⟩
  · rfl
  · simp only [jcDrawStepOC, drawStep, OC.run_bind, jcDrawFieldOC_run]
    rcases drawField (liftH G) t z with _ | ⟨a, t1⟩
    · rfl
    · simp only [OC.run_bind, jcDrawFieldOC_run]
      rcases drawField (liftH G) t1 z with _ | ⟨u, t2⟩
      · rfl
      · rfl

theorem jcDrawStepOC_bounded (z : Bool) (acc : Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr)) (g : ℕ × Fp2 × Fp2) :
    (jcDrawStepOC (L := L) z acc g).Bounded 2 := by
  rcases acc with _ | ⟨tg, ps, t⟩
  · trivial
  · refine OC.Bounded.mono (q := 1 + 1) ?_ (by omega)
    refine OC.Bounded.bind (jcDrawFieldOC_bounded (L := L) t z) fun o => ?_
    rcases o with _ | ⟨a, t1⟩
    · trivial
    · refine OC.Bounded.mono (q := 1 + 0) ?_ (by omega)
      refine OC.Bounded.bind (jcDrawFieldOC_bounded (L := L) t1 z) fun o2 => ?_
      rcases o2 with _ | ⟨u, t2⟩
      · trivial
      · trivial

/-- **The batching loop** (`gens.foldl (drawStep z)`), two queries per position. -/
def jcDrawFoldOC (z : Bool) :
    Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr) → List (ℕ × Fp2 × Fp2) →
      OC (QB L) Dig (Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr))
  | acc, [] => .ret acc
  | acc, g :: gs => (jcDrawStepOC z acc g).bind fun acc' => jcDrawFoldOC z acc' gs

theorem jcDrawFoldOC_run (G : QB L → Dig) (z : Bool) : ∀ (acc : Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr))
    (gens : List (ℕ × Fp2 × Fp2)), (jcDrawFoldOC z acc gens).run G = gens.foldl (drawStep (liftH G) z) acc
  | acc, [] => rfl
  | acc, g :: gs => by
    rw [jcDrawFoldOC, OC.run_bind, jcDrawStepOC_run, jcDrawFoldOC_run G z _ gs, List.foldl_cons]

theorem jcDrawFoldOC_bounded (z : Bool) : ∀ (acc : Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr))
    (gens : List (ℕ × Fp2 × Fp2)), (jcDrawFoldOC (L := L) z acc gens).Bounded (2 * gens.length)
  | acc, [] => trivial
  | acc, g :: gs => by
    refine OC.Bounded.mono (q := 2 + 2 * gs.length) ?_ (by simp only [List.length_cons]; omega)
    exact OC.Bounded.bind (jcDrawStepOC_bounded (L := L) z acc g) fun acc' => jcDrawFoldOC_bounded z acc' gs

/-- **`draws`**: the label, the scalar, the batching loop. -/
def jcDrawsOC (t : Tr) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) :
    OC (QB L) Dig (Option (Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr)) :=
  (jcAbOC t label (ascii "scalar,ordered-source-and-u")).bind fun t1 =>
    (jcDrawFieldOC t1 z).bind fun o =>
      match o with
      | some (sc, t2) => (jcDrawFoldOC z (some (target.mul sc, [], t2)) gens).bind fun r =>
          .ret (r.map fun x => (sc, x.1, x.2.1, x.2.2))
      | none => .ret none

theorem jcDrawsOC_run (G : QB L → Dig) (t : Tr) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (z : Bool) : (jcDrawsOC t label target gens z).run G = draws (liftH G) t label target gens z := by
  simp only [jcDrawsOC, draws, OC.run_bind, jcAbOC_run, jcDrawFieldOC_run]
  rcases drawField (liftH G) (t.absorb (liftH G) label (ascii "scalar,ordered-source-and-u")) z with _ | ⟨sc, t2⟩
  · rfl
  · simp only [OC.run_bind, jcDrawFoldOC_run, jcRet_run]

theorem jcDrawsOC_bounded (t : Tr) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) :
    (jcDrawsOC (L := L) t label target gens z).Bounded (2 + 2 * gens.length) := by
  refine OC.Bounded.mono (q := 1 + (1 + (2 * gens.length + 0))) ?_ (by omega)
  refine OC.Bounded.bind (jcAbOC_bounded (L := L) t _ _) fun t1 => ?_
  refine OC.Bounded.bind (jcDrawFieldOC_bounded (L := L) t1 z) fun o => ?_
  rcases o with _ | ⟨sc, t2⟩
  · trivial
  · exact OC.Bounded.bind (jcDrawFoldOC_bounded (L := L) z _ gens) fun r => jcRetB _

/-- One opened column of a later rung (`laterCols`' step): the position, `authenticate` (asked), `genTarget`. -/
def jcColStep (T : Trans) (point : List Fp2) (x : ℕ × Opened) (ok : Bool) : Option (ℕ × Fp2 × Fp2) :=
  if x.1 = x.2.pos then
    if ok = true then (genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows x.2.col).map
      fun fu => (x.1, fu.1, fu.2)
    else none
  else none

/-- **The column loop** (`laterCols`), each column's Merkle check asked. -/
def jcLaterColsOC (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2) :
    List (ℕ × Opened) → OC (QB L) Dig (Option (List (ℕ × Fp2 × Fp2)))
  | [] => .ret (some [])
  | x :: xs =>
    (jcAuthOC tags T.src root x.1 x.2.col).bind fun ok =>
      match jcColStep T point x ok with
      | none => .ret none
      | some y => (jcLaterColsOC tags T root point xs).bind fun r => .ret (r.map (y :: ·))

theorem jcOG_pos {β : Type} (p : Prop) [Decidable p] (hp : p) (k : Unit → Option β) :
    ((guard p : Option Unit) >>= k) = k () := by
  simp [hp]

theorem jcOG_neg {β : Type} (p : Prop) [Decidable p] (hp : ¬ p) (k : Unit → Option β) :
    ((guard p : Option Unit) >>= k) = none := by
  simp [hp]

theorem jcColStep_eq (H : HIn → Dig) (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2)
    (x : ℕ × Opened) :
    (do
      guard (x.1 = x.2.pos)
      guard (authenticate H tags T.src root x.1 x.2.col = true)
      let fu ← genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows x.2.col
      pure (x.1, fu.1, fu.2) : Option (ℕ × Fp2 × Fp2))
      = jcColStep T point x (authenticate H tags T.src root x.1 x.2.col) := by
  unfold jcColStep
  by_cases h1 : x.1 = x.2.pos
  · rw [jcOG_pos _ h1, ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : authenticate H tags T.src root x.1 x.2.col = true
    · rw [jcOG_pos _ h2, ite_eq_left_of_eq_true _ _ (eq_true h2)]
      rcases genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows x.2.col with _ | fu
      · rfl
      · rfl
    · rw [jcOG_neg _ h2, ite_eq_right_of_eq_false _ _ (eq_false h2)]
  · rw [jcOG_neg _ h1, ite_eq_right_of_eq_false _ _ (eq_false h1)]

theorem jcLaterColsOC_run (G : QB L → Dig) (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × Opened)), (jcLaterColsOC tags T root point xs).run G
      = xs.mapM fun x => do
          guard (x.1 = x.2.pos)
          guard (authenticate (liftH G) tags T.src root x.1 x.2.col = true)
          let fu ← genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows x.2.col
          pure (x.1, fu.1, fu.2)
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, jcColStep_eq, jcLaterColsOC, OC.run_bind, jcAuthOC_run]
    rcases jcColStep T point x (authenticate (liftH G) tags T.src root x.1 x.2.col) with _ | y
    · rfl
    · rw [jcOB_some, OC.run_bind, jcLaterColsOC_run G tags T root point xs, jcRet_run]
      rcases xs.mapM (fun x => do
          guard (x.1 = x.2.pos)
          guard (authenticate (liftH G) tags T.src root x.1 x.2.col = true)
          let fu ← genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows x.2.col
          pure (x.1, fu.1, fu.2) : (ℕ × Opened) → Option (ℕ × Fp2 × Fp2)) with _ | r
      · rfl
      · rfl

theorem jcLaterColsOC_bounded (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × Opened)),
      (jcLaterColsOC (L := L) tags T root point xs).Bounded ((2 + T.src.codeLog) * xs.length)
  | [] => trivial
  | x :: xs => by
    refine OC.Bounded.mono (q := (2 + T.src.codeLog) + (2 + T.src.codeLog) * xs.length) ?_
      (by simp only [List.length_cons, Nat.mul_succ]; omega)
    refine OC.Bounded.bind (jcAuthOC_bounded (L := L) tags T.src root x.1 x.2.col) fun ok => ?_
    rcases jcColStep T point x ok with _ | y
    · trivial
    · exact OC.Bounded.mono (OC.Bounded.bind (jcLaterColsOC_bounded tags T root point xs) fun r => jcRetB _)
        (by omega)

end OCs

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: one batching step under the `allowZero` policy is NOT one query (both 47-byte squeezes are
asked: with zero draws allowed the first draw never refuses). -/
theorem ncDrawStep_not_bounded1 (tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t : Tr) (g : ℕ × Fp2 × Fp2) :
    ¬ (jcDrawStepOC (L := 256) true (some (tg, ps, t)) g).Bounded 1 := by
  have h1 : ∀ (st : Dig) (c : UInt64), (squeezeMsg st c).length ≤ 256 := by
    intro st c
    simp only [squeezeMsg, List.length_append, le64_length, List.Vector.toList_length]
    simp [squeezeTag]
  simp [jcDrawStepOC, jcDrawFieldOC, jcSqOC, h1, OC.bind, OC.Bounded]

/-- The component's non-vacuity (gate convention): at `L = 256` one batching step with zero draws allowed has run
`drawStep`, is bounded by `2` and not by `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fp2 × Tr × (ℕ × Fp2 × Fp2)
  premises _ := True
  honestAccepts x :=
    (∀ G : QB 256 → Dig, (jcDrawStepOC true (some (x.1, [], x.2.1)) x.2.2).run G
      = drawStep (liftH G) true (some (x.1, [], x.2.1)) x.2.2)
    ∧ (jcDrawStepOC (L := 256) true (some (x.1, [], x.2.1)) x.2.2).Bounded 2
    ∧ ¬ (jcDrawStepOC (L := 256) true (some (x.1, [], x.2.1)) x.2.2).Bounded 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(Fp2.zero, ⟨zeroDig, 0, none⟩, (0, Fp2.zero, Fp2.zero)), trivial, fun G => jcDrawStepOC_run G _ _ _,
    jcDrawStepOC_bounded _ _ _, ncDrawStep_not_bounded1 _ _ _ _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
