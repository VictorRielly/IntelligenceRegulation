/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the per-block replay R2c (part 1): **the block tower's
transcript and Merkle primitives as oracle computations**, each with its run EQUAL to the executable function under
`liftH` on EVERY input and its query budget. These are the pieces of the terminal part `termOC` that `BlkRep.lean`'s
`JcTermRep` asks for (the tower's terminal transcript `jTowerTerm`).

* `jcHOC q`: one hash input `q` by one query (`liftH G q`); the Merkle hashes and `Tr.newKeyed` are of this form.
* `jcDrawFieldOC` (`drawField`, 1), `jcDrawFieldsOC` (`drawFields`, `n`), `jcBindBlockOC` (`bindBlock`: four absorbs,
  `|va| + |vh|` draws, the anchor `newTagged` and three absorbs; `8 + |va| + |vh|`), `jcContextOC` (`context`, 4).
* `jcAdvanceOC` (`advance`, 2), `jcFoldRoundsOC` (`foldRounds`, `2·|rounds|`), `jcIdxLoopOC` (`idxLoop`, the fuel),
  `jcChIdxOC` (`Tr.challengeIndices`, `n`), with `jcIdxLoop_length` (the loop returns at most `|acc| + rem` indices).
* `jcFoldPathOC` (`foldPath`, `|path|`), `jcAuthOC` (`authenticate`: the shape checks, then the column digest, the
  salted leaf and the path; `2 + codeLog`). The Merkle queries are COUNTED, not skipped.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 256` a two-sibling path at position `0`: its run is `foldPath`, it is
bounded by `2` and NOT by `1` (`ncFoldPath_not_bounded1`: both 64-byte node hashes are asked).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SrcRep
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim

open ZK60.Sound
open ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep

theorem jcOB_some {α β : Type} (a : α) (f : α → Option β) : ((some a : Option α) >>= f) = f a := rfl

theorem jcOB_none {α β : Type} (f : α → Option β) : ((none : Option α) >>= f) = none := rfl

section Prim

variable {L : ℕ}

theorem jcRetB {α : Type} (a : α) : (OC.ret a : OC (QB L) Dig α).Bounded 0 := trivial

/-- **One hash input by one query** (`liftH`: past `L` bytes the zero digest, no query). -/
def jcHOC (q : HIn) : OC (QB L) Dig Dig :=
  if h : q.msg.length ≤ L then .ask (q.key, ⟨q.msg, h⟩) fun d => .ret d else .ret zeroDig

theorem jcHOC_run (G : QB L → Dig) (q : HIn) : (jcHOC q).run G = liftH G q := by
  unfold jcHOC liftH
  by_cases h : q.msg.length ≤ L
  · simp only [h, ↓reduceDIte, OC.run]
  · simp only [h, ↓reduceDIte, OC.run]

theorem jcHOC_bounded (q : HIn) : (jcHOC (L := L) q).Bounded 1 := by
  unfold jcHOC
  split_ifs
  · exact fun _ => trivial
  · trivial

/-! ### Draws, the bind, the child digest -/

/-- **`draw_field` by one query.** -/
def jcDrawFieldOC (t : Tr) (z : Bool) : OC (QB L) Dig (Option (Fp2 × Tr)) :=
  (jcSqOC t).bind fun r =>
    .ret (if !z && (challengeFp2Of r.1).isZero then none else some (challengeFp2Of r.1, r.2))

theorem jcDrawFieldOC_run (G : QB L → Dig) (t : Tr) (z : Bool) :
    (jcDrawFieldOC t z).run G = drawField (liftH G) t z := by
  simp only [jcDrawFieldOC, OC.run_bind, jcSqOC_run, OC.run, drawField, Tr.challengeFp2]
  split_ifs with hz <;> simp only [hz, ↓reduceIte, Bool.false_eq_true]

theorem jcDrawFieldOC_bounded (t : Tr) (z : Bool) : (jcDrawFieldOC (L := L) t z).Bounded 1 :=
  OC.Bounded.mono (OC.Bounded.bind (jcSqOC_bounded (L := L) t) fun r =>
    jcRetB _) (by omega)

/-- **`n` draws by `n` queries.** -/
def jcDrawFieldsOC : Tr → ℕ → Bool → OC (QB L) Dig (Option (List Fp2 × Tr))
  | t, 0, _ => .ret (some ([], t))
  | t, n + 1, z => (jcDrawFieldOC t z).bind fun o =>
    match o with
    | some (w, t) => (jcDrawFieldsOC t n z).bind fun r => .ret (r.map fun x => (w :: x.1, x.2))
    | none => .ret none

theorem jcDrawFieldsOC_run (G : QB L → Dig) : ∀ (t : Tr) (n : ℕ) (z : Bool),
    (jcDrawFieldsOC t n z).run G = drawFields (liftH G) t n z
  | t, 0, z => rfl
  | t, n + 1, z => by
    simp only [jcDrawFieldsOC, drawFields, OC.run_bind, jcDrawFieldOC_run]
    cases drawField (liftH G) t z with
    | none => rfl
    | some x =>
      obtain ⟨w, t'⟩ := x
      simp only [OC.run_bind, jcDrawFieldsOC_run G t' n z, OC.run]

theorem jcDrawFieldsOC_bounded : ∀ (t : Tr) (n : ℕ) (z : Bool), (jcDrawFieldsOC (L := L) t n z).Bounded n
  | t, 0, z => trivial
  | t, n + 1, z => by
    have h : (jcDrawFieldsOC (L := L) t (n + 1) z).Bounded (1 + n) :=
      OC.Bounded.bind (jcDrawFieldOC_bounded (L := L) t z) fun o => by
        rcases o with _ | ⟨w, t'⟩
        · trivial
        · exact OC.Bounded.mono (OC.Bounded.bind (jcDrawFieldsOC_bounded t' n z) fun r =>
            jcRetB _) (by omega)
    exact h.mono (by omega)

/-- **The block's bind** (`bindBlock`): four absorbs, the draws, the anchor and its three absorbs. -/
def jcBindBlockOC (kOpen : Dig) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (z : Bool) :
    OC (QB L) Dig (Option (Tr × Dig × List Fp2)) :=
  match outer.key with
  | none => .ret none
  | some key =>
    (jcAbOC outer (ascii "b6b-source-bat-a-root") aRoot.toList).bind fun t1 =>
      (jcAbOC t1 (ascii "b6b-source-bat-h-root") hRoot.toList).bind fun t2 =>
        (jcAbOC t2 (ascii "b6b-source-bat-a-values") (va.flatMap Fp2.toBytes)).bind fun t3 =>
          (jcAbOC t3 (ascii "b6b-source-bat-h-values") (vh.flatMap Fp2.toBytes)).bind fun t4 =>
            (jcDrawFieldsOC t4 (va.length + vh.length) z).bind fun o =>
              match o with
              | none => .ret none
              | some (ws, t) =>
                (jcNewOC (ascii "b6b-source-bat-outer-anchor") (some kOpen)).bind fun a0 =>
                  (jcAbOC a0 (ascii "b6b-outer-profile-key") key.toList).bind fun a1 =>
                    (jcAbOC a1 (ascii "b6b-outer-state") t.state.toList).bind fun a2 =>
                      (jcAbOC a2 (ascii "b6b-outer-counter") (le64 t.counter)).bind fun a3 =>
                        .ret (some (t, a3.state, ws))

theorem jcBindBlockOC_run (G : QB L → Dig) (kOpen : Dig) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2)
    (z : Bool) : (jcBindBlockOC kOpen outer aRoot hRoot va vh z).run G
      = bindBlock (liftH G) kOpen outer aRoot hRoot va vh z := by
  unfold jcBindBlockOC bindBlock
  cases outer.key with
  | none => rfl
  | some key =>
    simp only [jcOB_some, OC.run_bind, jcAbOC_run, jcDrawFieldsOC_run, Tr.absorbFp2]
    cases drawFields (liftH G) ((((outer.absorb (liftH G) (ascii "b6b-source-bat-a-root") aRoot.toList).absorb
        (liftH G) (ascii "b6b-source-bat-h-root") hRoot.toList).absorb (liftH G) (ascii "b6b-source-bat-a-values")
        (va.flatMap Fp2.toBytes)).absorb (liftH G) (ascii "b6b-source-bat-h-values") (vh.flatMap Fp2.toBytes))
        (va.length + vh.length) z with
    | none => rfl
    | some x =>
      obtain ⟨ws, t⟩ := x
      simp only [jcOB_some, OC.run_bind, jcNewOC_run, jcAbOC_run, OC.run, Tr.newTagged, Tr.absorbU64]
      rfl

theorem jcBindBlockOC_bounded (kOpen : Dig) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (z : Bool) :
    (jcBindBlockOC (L := L) kOpen outer aRoot hRoot va vh z).Bounded (8 + (va.length + vh.length)) := by
  unfold jcBindBlockOC
  cases outer.key with
  | none => trivial
  | some key =>
    have h := OC.Bounded.bind (jcAbOC_bounded (L := L) outer (ascii "b6b-source-bat-a-root") aRoot.toList) fun t1 =>
      OC.Bounded.bind (jcAbOC_bounded (L := L) t1 (ascii "b6b-source-bat-h-root") hRoot.toList) fun t2 =>
        OC.Bounded.bind (jcAbOC_bounded (L := L) t2 (ascii "b6b-source-bat-a-values") (va.flatMap Fp2.toBytes))
          fun t3 =>
          OC.Bounded.bind (jcAbOC_bounded (L := L) t3 (ascii "b6b-source-bat-h-values") (vh.flatMap Fp2.toBytes))
            fun t4 =>
            OC.Bounded.bind (jcDrawFieldsOC_bounded (L := L) t4 (va.length + vh.length) z) fun o =>
              (show (match o with
                | none => (OC.ret none : OC (QB L) Dig (Option (Tr × Dig × List Fp2)))
                | some (ws, t) =>
                  (jcNewOC (ascii "b6b-source-bat-outer-anchor") (some kOpen)).bind fun a0 =>
                    (jcAbOC a0 (ascii "b6b-outer-profile-key") key.toList).bind fun a1 =>
                      (jcAbOC a1 (ascii "b6b-outer-state") t.state.toList).bind fun a2 =>
                        (jcAbOC a2 (ascii "b6b-outer-counter") (le64 t.counter)).bind fun a3 =>
                          .ret (some (t, a3.state, ws))).Bounded 4 by
                rcases o with _ | ⟨ws, t⟩
                · trivial
                · exact OC.Bounded.bind (jcNewOC_bounded (L := L) _ _) fun a0 =>
                    OC.Bounded.bind (jcAbOC_bounded (L := L) a0 _ _) fun a1 =>
                      OC.Bounded.bind (jcAbOC_bounded (L := L) a1 _ _) fun a2 =>
                        OC.Bounded.bind (jcAbOC_bounded (L := L) a2 _ _) fun a3 =>
                          jcRetB _)
    exact h.mono (by omega)

/-- **The tower's child digest** (`context`): `newTagged` and three absorbs. -/
def jcContextOC (kOpen : Dig) (Gm : LaterGeo) (parent : Dig) : OC (QB L) Dig Dig :=
  (jcNewOC (ascii "b6b-native-tower-plan") (some kOpen)).bind fun t0 =>
    (jcAbOC t0 (ascii "b6b-tower-parent") parent.toList).bind fun t1 =>
      (jcAbOC t1 (ascii "b6b-tower-w3-geometry") Gm.w3.bytes).bind fun t2 =>
        (jcAbOC t2 (ascii "b6b-tower-w4-geometry") Gm.w4.bytes).bind fun t3 => .ret t3.state

theorem jcContextOC_run (G : QB L → Dig) (kOpen : Dig) (Gm : LaterGeo) (parent : Dig) :
    (jcContextOC kOpen Gm parent).run G = context (liftH G) kOpen Gm parent := by
  simp only [jcContextOC, OC.run_bind, jcNewOC_run, jcAbOC_run, OC.run, context, Tr.newTagged]

theorem jcContextOC_bounded (kOpen : Dig) (Gm : LaterGeo) (parent : Dig) :
    (jcContextOC (L := L) kOpen Gm parent).Bounded 4 :=
  OC.Bounded.bind (jcNewOC_bounded (L := L) _ _) fun t0 =>
    OC.Bounded.bind (jcAbOC_bounded (L := L) t0 _ _) fun t1 =>
      OC.Bounded.bind (jcAbOC_bounded (L := L) t1 _ _) fun t2 =>
        OC.Bounded.bind (jcAbOC_bounded (L := L) t2 _ _) fun _ =>
          jcRetB _

/-! ### The fold rounds and the positions -/

/-- `advance`'s tail after its challenge (the executable's text). -/
def jcAdvTail (m : Fp2 × Fp2) (target : Fp2) (r : Fp2 × Tr) : Option (Fp2 × Fp2 × Tr) :=
  if canon r.1 then
    let lin := (target.sub (dbl m.1)).sub m.2
    some (r.1, m.1.add (r.1.mul (lin.add (r.1.mul m.2))), r.2)
  else none

theorem jcAdvance_eq (H : HIn → Dig) (m : Fp2 × Fp2) (target : Fp2) (t : Tr) :
    advance H m target t = if canon m.1 && canon m.2 then
      jcAdvTail m target ((t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]).challengeFp2 H) else none := by
  unfold advance jcAdvTail
  rfl

/-- **`advance` by two queries.** -/
def jcAdvanceOC (m : Fp2 × Fp2) (target : Fp2) (t : Tr) : OC (QB L) Dig (Option (Fp2 × Fp2 × Tr)) :=
  if canon m.1 && canon m.2 then
    (jcAbOC t (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)).bind fun t1 =>
      (jcSqOC t1).bind fun r => .ret (jcAdvTail m target (challengeFp2Of r.1, r.2))
  else .ret none

theorem jcAdvanceOC_pos (m : Fp2 × Fp2) (target : Fp2) (t : Tr) (h : (canon m.1 && canon m.2) = true) :
    jcAdvanceOC (L := L) m target t = (jcAbOC t (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)).bind
      fun t1 => (jcSqOC t1).bind fun r => .ret (jcAdvTail m target (challengeFp2Of r.1, r.2)) := by
  unfold jcAdvanceOC
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem jcAdvanceOC_pos_run (G : QB L → Dig) (m : Fp2 × Fp2) (target : Fp2) (t : Tr) :
    ((jcAbOC t (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)).bind
      fun t1 => (jcSqOC t1).bind fun r => .ret (jcAdvTail m target (challengeFp2Of r.1, r.2))).run G
    = (OC.ret (jcAdvTail m target (challengeFp2Of ((t.absorb (liftH G) (ascii "b6b-source-fold-round")
        ([m.1, m.2].flatMap Fp2.toBytes)).squeeze (liftH G)).1, ((t.absorb (liftH G) (ascii "b6b-source-fold-round")
        ([m.1, m.2].flatMap Fp2.toBytes)).squeeze (liftH G)).2)) : OC (QB L) Dig _).run G := by
  rw [OC.run_bind, jcAbOC_run, OC.run_bind, jcSqOC_run]

theorem jcChFold_eq (H : HIn → Dig) (T : Tr) (a b : Fp2) :
    (challengeFp2Of ((T.absorb H (ascii "b6b-source-fold-round") ([a, b].flatMap Fp2.toBytes)).squeeze H).1,
      ((T.absorb H (ascii "b6b-source-fold-round") ([a, b].flatMap Fp2.toBytes)).squeeze H).2)
    = (T.absorbFp2 H (ascii "b6b-source-fold-round") [a, b]).challengeFp2 H := rfl

theorem jcRet_run {α : Type} (G : QB L → Dig) (x : α) : (OC.ret x : OC (QB L) Dig α).run G = x := rfl

theorem jcAdvanceOC_run_pos (G : QB L → Dig) (m : Fp2 × Fp2) (target : Fp2) (t : Tr) (h : (canon m.1 && canon m.2) = true) :
    (jcAdvanceOC m target t).run G = jcAdvTail m target
      ((t.absorbFp2 (liftH G) (ascii "b6b-source-fold-round") [m.1, m.2]).challengeFp2 (liftH G)) := by
  rw [jcAdvanceOC_pos m target t h, jcAdvanceOC_pos_run, jcRet_run, jcChFold_eq]

theorem jcAdvanceOC_run_neg (G : QB L → Dig) (m : Fp2 × Fp2) (target : Fp2) (t : Tr) (h : ¬ (canon m.1 && canon m.2) = true) :
    (jcAdvanceOC m target t).run G = none := by
  unfold jcAdvanceOC
  rw [ite_eq_right_of_eq_false _ _ (eq_false h), jcRet_run]

theorem jcAdvanceOC_run (G : QB L → Dig) (m : Fp2 × Fp2) (target : Fp2) (t : Tr) :
    (jcAdvanceOC m target t).run G = advance (liftH G) m target t := by
  rw [jcAdvance_eq]
  by_cases h : (canon m.1 && canon m.2) = true
  · rw [jcAdvanceOC_run_pos G m target t h, ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [jcAdvanceOC_run_neg G m target t h, ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem jcAdvanceOC_bounded (m : Fp2 × Fp2) (target : Fp2) (t : Tr) :
    (jcAdvanceOC (L := L) m target t).Bounded 2 := by
  unfold jcAdvanceOC
  split_ifs
  · refine OC.Bounded.mono (q := 1 + (1 + 0)) ?_ (by omega)
    exact OC.Bounded.bind (jcAbOC_bounded (L := L) t _ _) fun t1 =>
      OC.Bounded.bind (jcSqOC_bounded (L := L) t1) fun r => jcRetB _
  · trivial

/-- **The fold rounds by two queries per round.** -/
def jcFoldRoundsOC :
    List (Fp2 × Fp2) → List Fp2 → Fp2 → Tr → List Fp2 → OC (QB L) Dig (Option (List Fp2 × Fp2 × Tr × List Fp2))
  | [], pt, tgt, t, c => .ret (some (pt, tgt, t, c))
  | m :: ms, pt, tgt, t, c => (jcAdvanceOC m tgt t).bind fun o =>
    match o with
    | some (x, tgt', t') => jcFoldRoundsOC ms (pt ++ [x]) tgt' t' (shrink c x)
    | none => .ret none

theorem jcFoldRoundsOC_run (G : QB L → Dig) : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2) (t : Tr)
    (c : List Fp2), (jcFoldRoundsOC ms pt tgt t c).run G = foldRounds (liftH G) ms pt tgt t c
  | [], pt, tgt, t, c => rfl
  | m :: ms, pt, tgt, t, c => by
    simp only [jcFoldRoundsOC, foldRounds, OC.run_bind, jcAdvanceOC_run]
    cases advance (liftH G) m tgt t with
    | none => rfl
    | some x =>
      obtain ⟨x, tgt', t'⟩ := x
      exact jcFoldRoundsOC_run G ms (pt ++ [x]) tgt' t' (shrink c x)

theorem jcFoldRoundsOC_bounded : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2) (t : Tr) (c : List Fp2),
    (jcFoldRoundsOC (L := L) ms pt tgt t c).Bounded (2 * ms.length)
  | [], pt, tgt, t, c => trivial
  | m :: ms, pt, tgt, t, c => by
    have h : (jcFoldRoundsOC (L := L) (m :: ms) pt tgt t c).Bounded (2 + 2 * ms.length) :=
      OC.Bounded.bind (jcAdvanceOC_bounded (L := L) m tgt t) fun o => by
        rcases o with _ | ⟨x, tgt', t'⟩
        · trivial
        · exact jcFoldRoundsOC_bounded ms (pt ++ [x]) tgt' t' (shrink c x)
    exact h.mono (by simp only [List.length_cons]; omega)

/-- **`challenge_indices`' loop by one query per step.** -/
def jcIdxLoopOC (bound : ℕ) : ℕ → Tr → ℕ → List ℕ → OC (QB L) Dig (List ℕ × Tr)
  | 0, t, _, acc => .ret (acc, t)
  | fuel + 1, t, rem, acc =>
    if rem = 0 then .ret (acc, t)
    else (jcSqOC t).bind fun r =>
      if rem ≤ 4 then .ret (acc ++ ((chunks8 r.1).map (fun c => leNat c &&& (bound - 1))).take rem, r.2)
      else jcIdxLoopOC bound fuel r.2 (rem - 4) (acc ++ (chunks8 r.1).map (fun c => leNat c &&& (bound - 1)))

theorem jcIdxLoopOC_run (G : QB L → Dig) (bound : ℕ) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ),
    (jcIdxLoopOC bound fuel t rem acc).run G = idxLoop (liftH G) bound fuel t rem acc
  | 0, t, rem, acc => rfl
  | fuel + 1, t, rem, acc => by
    simp only [jcIdxLoopOC, idxLoop]
    by_cases h0 : rem = 0
    · simp only [h0, ↓reduceIte, OC.run]
    · simp only [h0, ↓reduceIte, OC.run_bind, jcSqOC_run]
      by_cases h4 : rem ≤ 4
      · simp only [h4, ↓reduceIte, OC.run]
      · simp only [h4, ↓reduceIte]
        exact jcIdxLoopOC_run G bound fuel _ (rem - 4) _

theorem jcIdxLoopOC_bounded (bound : ℕ) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ),
    (jcIdxLoopOC (L := L) bound fuel t rem acc).Bounded fuel
  | 0, t, rem, acc => trivial
  | fuel + 1, t, rem, acc => by
    by_cases h0 : rem = 0
    · simp only [jcIdxLoopOC, h0, ↓reduceIte]
      exact (jcRetB _).mono (Nat.zero_le _)
    · refine OC.Bounded.mono (q := 1 + fuel) ?_ (by omega)
      simp only [jcIdxLoopOC, h0, ↓reduceIte]
      refine OC.Bounded.bind (jcSqOC_bounded (L := L) t) fun r => ?_
      by_cases h4 : rem ≤ 4
      · simp only [h4, ↓reduceIte]
        exact (jcRetB _).mono (Nat.zero_le _)
      · simp only [h4, ↓reduceIte]
        exact jcIdxLoopOC_bounded bound fuel r.2 (rem - 4) _

/-- `idxLoop` returns at most `|acc| + rem` indices. -/
theorem jcIdxLoop_length (H : HIn → Dig) (bound : ℕ) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ),
    (idxLoop H bound fuel t rem acc).1.length ≤ acc.length + rem
  | 0, t, rem, acc => by simp [idxLoop]
  | fuel + 1, t, rem, acc => by
    simp only [idxLoop]
    split_ifs with h0 h4
    · simp
    · simp only [List.length_append, List.length_take]
      omega
    · have := jcIdxLoop_length H bound fuel (t.squeeze H).2 (rem - 4)
        (acc ++ (chunks8 (t.squeeze H).1).map (fun c => leNat c &&& (bound - 1)))
      have hc : (chunks8 (t.squeeze H).1).length = 4 := by simp [chunks8]
      rw [List.length_append, List.length_map, hc] at this
      omega

/-- **`challenge_indices(n, bound)` by `n` queries.** -/
def jcChIdxOC (t : Tr) (n bound : ℕ) : OC (QB L) Dig (Option (List ℕ × Tr)) :=
  if isPow2 bound then (jcIdxLoopOC bound n t n []).bind fun r => .ret (some r) else .ret none

theorem jcChIdxOC_run (G : QB L → Dig) (t : Tr) (n bound : ℕ) :
    (jcChIdxOC t n bound).run G = t.challengeIndices (liftH G) n bound := by
  unfold jcChIdxOC Tr.challengeIndices
  by_cases h : isPow2 bound = true
  · simp only [h, ↓reduceIte, OC.run_bind, jcIdxLoopOC_run, OC.run]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, OC.run]

theorem jcChIdxOC_bounded (t : Tr) (n bound : ℕ) : (jcChIdxOC (L := L) t n bound).Bounded n := by
  unfold jcChIdxOC
  split_ifs
  · exact OC.Bounded.mono (OC.Bounded.bind (jcIdxLoopOC_bounded (L := L) bound n t n []) fun r =>
      jcRetB _) (by omega)
  · trivial

/-! ### The Merkle checks -/

/-- **`verify_path_keyed`'s loop by one query per sibling.** -/
def jcFoldPathOC (tag : MTag) : Dig → ℕ → List Dig → OC (QB L) Dig Dig
  | cur, _, [] => .ret cur
  | cur, idx, sib :: rest =>
    (jcHOC (if idx &&& 1 = 0 then ⟨tag.node, cur.toList ++ sib.toList⟩ else ⟨tag.node, sib.toList ++ cur.toList⟩)).bind
      fun d => jcFoldPathOC tag d (idx >>> 1) rest

theorem jcFoldPathOC_run (G : QB L → Dig) (tag : MTag) : ∀ (cur : Dig) (idx : ℕ) (path : List Dig),
    (jcFoldPathOC tag cur idx path).run G = foldPath (liftH G) tag cur idx path
  | cur, idx, [] => rfl
  | cur, idx, sib :: rest => by
    simp only [jcFoldPathOC, foldPath, OC.run_bind, jcHOC_run]
    rw [jcFoldPathOC_run G tag _ (idx >>> 1) rest]
    by_cases hc : idx &&& 1 = 0
    · simp only [hc, ↓reduceIte, hashPair]
    · simp only [hc, ↓reduceIte, hashPair]

theorem jcFoldPathOC_bounded (tag : MTag) : ∀ (cur : Dig) (idx : ℕ) (path : List Dig),
    (jcFoldPathOC (L := L) tag cur idx path).Bounded path.length
  | cur, idx, [] => trivial
  | cur, idx, sib :: rest => by
    have h : (jcFoldPathOC (L := L) tag cur idx (sib :: rest)).Bounded (1 + rest.length) :=
      OC.Bounded.bind (jcHOC_bounded (L := L) _) fun d => jcFoldPathOC_bounded tag d (idx >>> 1) rest
    exact h.mono (by simp only [List.length_cons]; omega)

/-- **`authenticate` as an oracle computation**: the shape checks, then (path of the tree's depth, column of the
lanes) the column digest, the salted leaf and the path; the Merkle hashes are asked. -/
def jcAuthOC (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) : OC (QB L) Dig Bool :=
  if (decide (pos < s.domain) && decide (c.words.length = s.lanes) && decide (c.path.length = s.codeLog)
      && c.words.all (fun w => decide (w.v.toNat < P64.toNat))) = true then
    if (decide (c.path.length = s.codeLog) && decide (c.words.length = s.lanes)) = true then
      (jcHOC ⟨(tags s.role).col, colBytes c.words⟩).bind fun cd =>
        (jcHOC ⟨(tags s.role).leaf, cd.toList ++ c.salt.toList⟩).bind fun lf =>
          (jcFoldPathOC (tags s.role) lf pos c.path).bind fun r => .ret (decide (r = root))
    else .ret false
  else .ret false

theorem jcAuthOC_run (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) :
    (jcAuthOC tags s root pos c).run G = authenticate (liftH G) tags s root pos c := by
  unfold jcAuthOC authenticate verifyColumn verifyPath
  rw [apply_ite (OC.run G), apply_ite (OC.run G)]
  simp only [OC.run_bind, jcHOC_run, jcFoldPathOC_run, OC.run, colDigest, saltLeaf]
  cases (decide (pos < s.domain) && decide (c.words.length = s.lanes) && decide (c.path.length = s.codeLog)
      && c.words.all (fun w => decide (w.v.toNat < P64.toNat))) <;>
    cases (decide (c.path.length = s.codeLog) && decide (c.words.length = s.lanes)) <;> rfl

theorem jcAuthOC_bounded (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) :
    (jcAuthOC (L := L) tags s root pos c).Bounded (2 + s.codeLog) := by
  unfold jcAuthOC
  split_ifs with h1 h2
  · have hp : c.path.length = s.codeLog := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact h2.1
    refine OC.Bounded.mono (q := 1 + (1 + (c.path.length + 0))) ?_ (by omega)
    exact OC.Bounded.bind (jcHOC_bounded (L := L) ⟨(tags s.role).col, colBytes c.words⟩) fun cd =>
      OC.Bounded.bind (jcHOC_bounded (L := L) ⟨(tags s.role).leaf, cd.toList ++ c.salt.toList⟩) fun lf =>
        OC.Bounded.bind (jcFoldPathOC_bounded (L := L) (tags s.role) lf pos c.path) fun r => jcRetB _
  · trivial
  · trivial

end Prim

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: a two-sibling path is NOT one query (both node hashes, `64 ≤ 256` bytes, are asked). -/
theorem ncFoldPath_not_bounded1 (cur a b : Dig) :
    ¬ (jcFoldPathOC (L := 256) MTag.legacy cur 0 [a, b]).Bounded 1 := by
  have h1 : ∀ x y : Dig, (x.toList ++ y.toList).length ≤ 256 := by
    intro x y
    simp only [List.length_append, List.Vector.toList_length]
    omega
  simp [jcFoldPathOC, jcHOC, OC.bind, OC.Bounded]

/-- The component's non-vacuity (gate convention): at `L = 256` a two-sibling path's run is `foldPath`, it is
bounded by `2` and not by `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig × Dig × Dig
  premises _ := True
  honestAccepts x :=
    (∀ G : QB 256 → Dig, (jcFoldPathOC MTag.legacy x.1 0 [x.2.1, x.2.2]).run G
      = foldPath (liftH G) MTag.legacy x.1 0 [x.2.1, x.2.2])
    ∧ (jcFoldPathOC (L := 256) MTag.legacy x.1 0 [x.2.1, x.2.2]).Bounded 2
    ∧ ¬ (jcFoldPathOC (L := 256) MTag.legacy x.1 0 [x.2.1, x.2.2]).Bounded 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(zeroDig, zeroDig, zeroDig), trivial, fun G => jcFoldPathOC_run G _ _ _ _,
    jcFoldPathOC_bounded _ _ _ _, ncFoldPath_not_bounded1 _ _ _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
