/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the per-block replay R2c (part 2b): **`Transition::replay`
(one later rung) as an oracle computation** `jcReplayOC`, with run EQUAL to `replay` under `liftH` on EVERY input
(`jcReplayOC_run`) and a budget fixed by the transition's shapes (`jcReplayOC_bounded`, `jcReplayB T`): `start`'s five
absorbs, `ε`, two per fold round (`replay` checks the round count first), the positions' absorb and `checks` squeezes,
`2 + codeLog` per opened column, `1 + 2·|gens|` absorbs and `2 + 2·|gens|` draws. The mirror carries two extra checks
(`|pos| ≤ checks`, `|gens| ≤ checks`) that the code always meets (`jcChIdx_length`, `jcMapM_length`), so the budget is
uniform.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a transition whose fold round count differs from the proof's is refused
by the mirror with no query (`ncReplay_refuses`), and the mirror's budget at the zero shapes is `10`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermRung
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay

open ZK60.Sound
open ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung

/-! ## 1. Option binds and guards of oracle computations -/

section Comb

variable {L : ℕ}

/-- Bind an optional result (`none` stops with no further query). -/
def jcOBind {α β : Type} (o : OC (QB L) Dig (Option α)) (k : α → OC (QB L) Dig (Option β)) :
    OC (QB L) Dig (Option β) :=
  o.bind fun x =>
    match x with
    | none => .ret none
    | some a => k a

theorem jcOBind_run {α β : Type} (G : QB L → Dig) (o : OC (QB L) Dig (Option α)) (k : α → OC (QB L) Dig (Option β)) :
    (jcOBind o k).run G = ((o.run G) >>= fun a => (k a).run G) := by
  rw [jcOBind, OC.run_bind]
  cases o.run G with
  | none => rfl
  | some a => rfl

theorem jcOBind_bounded {α β : Type} {o : OC (QB L) Dig (Option α)} {k : α → OC (QB L) Dig (Option β)} {q r : ℕ}
    (ho : o.Bounded q) (hk : ∀ a, (k a).Bounded r) : (jcOBind o k).Bounded (q + r) :=
  OC.Bounded.bind ho fun x => by
    rcases x with _ | a
    · exact (jcRetB _).mono (Nat.zero_le _)
    · exact hk a

/-- A guard (`none` when it fails, with no query). -/
def jcOGuard {β : Type} (p : Prop) [Decidable p] (k : OC (QB L) Dig (Option β)) : OC (QB L) Dig (Option β) :=
  if p then k else .ret none

theorem jcOGuard_bounded {β : Type} (p : Prop) [Decidable p] {k : OC (QB L) Dig (Option β)} {r : ℕ}
    (hk : p → k.Bounded r) : (jcOGuard p k).Bounded r := by
  unfold jcOGuard
  split_ifs with hp
  · exact hk hp
  · exact (jcRetB _).mono (Nat.zero_le _)

theorem jcOGuard_pos {β : Type} (p : Prop) [Decidable p] (hp : p) (k : OC (QB L) Dig (Option β)) :
    jcOGuard p k = k := by
  unfold jcOGuard
  exact ite_eq_left_of_eq_true _ _ (eq_true hp)

theorem jcOGuard_neg {β : Type} (p : Prop) [Decidable p] (hp : ¬ p) (k : OC (QB L) Dig (Option β)) :
    jcOGuard p k = .ret none := by
  unfold jcOGuard
  exact ite_eq_right_of_eq_false _ _ (eq_false hp)

/-- `challenge_indices` returns at most `n` positions. -/
theorem jcChIdx_length (H : HIn → Dig) (t : Tr) (n bound : ℕ) (pos : List ℕ) (t' : Tr)
    (h : t.challengeIndices H n bound = some (pos, t')) : pos.length ≤ n := by
  unfold Tr.challengeIndices at h
  split_ifs at h
  have h1 := jcIdxLoop_length H bound n t n []
  simp only [Option.some.injEq] at h
  rw [h] at h1
  simpa using h1

/-- An accepted `mapM` keeps the length. -/
theorem jcMapM_length {α β : Type} (f : α → Option β) : ∀ (xs : List α) (ys : List β), xs.mapM f = some ys →
    ys.length = xs.length
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    rw [← h]
    rfl
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => rw [hx, jcOB_none] at h; cases h
    | some y =>
      rw [hx, jcOB_some] at h
      cases hxs : xs.mapM f with
      | none => rw [hxs, jcOB_none] at h; cases h
      | some zs =>
        rw [hxs, jcOB_some] at h
        simp only [pure, Option.some.injEq] at h
        rw [← h, List.length_cons, List.length_cons, jcMapM_length f xs zs hxs]

end Comb

/-! ## 2. One later rung -/

section Replay

variable {L : ℕ}

/-- **`Transition::replay` as an oracle computation.** -/
def jcReplayOC (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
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
  jcOBind (jcLaterColsOC tags T root r2.1 (List.zip r3.1 p.cols)) fun gens =>
  jcOGuard (gens.length ≤ T.src.checks) <|
  (jcLaterT3OC r3.2 r2.2.1 gens).bind fun t4 =>
  jcOBind (jcDrawsOC t4 (ascii "b6b-later-bat-weights") r2.2.1 gens b.allowZero) fun r5 =>
  .ret ((generatorWeights nttLog T.src T.src.maskWords T.nxt r5.2.2.1).map fun w =>
    ⟨T.nxt.rows, T.nxt.width, laterWeights T.src w r2.2.2.2 r2.1 r5.1 r1.1, r5.2.1, r5.2.2.2, b.allowZero⟩)

theorem jcLaterColsOC_run' (G : QB L → Dig) (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2)
    (pos : List ℕ) (cols : List Opened) :
    (jcLaterColsOC tags T root point (List.zip pos cols)).run G = laterCols (liftH G) tags T root point pos cols := by
  rw [jcLaterColsOC_run]
  rfl

theorem jcReplayOC_run (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch)
    (p : LaterP) : (jcReplayOC tags nttLog T root b p).run G = replay (liftH G) tags nttLog T root b p := by
  unfold jcReplayOC replay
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
        rw [jcOGuard_pos _ g5, jcOG_pos _ g5, jcOGuard_pos _ hpl, jcOBind_run, jcLaterColsOC_run']
        cases hg : laterCols (liftH G) tags T root point pos p.cols with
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

/-- **One later rung's budget.** -/
def jcReplayB (T : Trans) : ℕ :=
  5 + (1 + (2 * T.src.rowVars + (1 + (T.src.checks + ((2 + T.src.codeLog) * T.src.checks
    + ((1 + 2 * T.src.checks) + ((2 + 2 * T.src.checks) + 0)))))))

theorem jcReplayOC_bounded (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
    (jcReplayOC (L := L) tags nttLog T root b p).Bounded (jcReplayB T) := by
  unfold jcReplayOC jcReplayB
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
  refine jcOBind_bounded (q := (2 + T.src.codeLog) * T.src.checks) ?_ fun gens => ?_
  · refine (jcLaterColsOC_bounded (L := L) tags T root r2.1 (List.zip r3.1 p.cols)).mono ?_
    rw [List.length_zip]
    exact Nat.mul_le_mul_left _ (le_trans (min_le_left _ _) hpl)
  refine jcOGuard_bounded _ fun hgl => ?_
  refine OC.Bounded.bind (t := 1 + 2 * T.src.checks) ?_ fun t4 => ?_
  · exact (jcLaterT3OC_bounded (L := L) r3.2 r2.2.1 gens).mono (by omega)
  refine jcOBind_bounded (q := 2 + 2 * T.src.checks) ?_ fun r5 => jcRetB _
  exact (jcDrawsOC_bounded (L := L) t4 _ r2.2.1 gens b.allowZero).mono (by omega)

end Replay

/-! ## 3. Non-vacuity -/

section NonVac

/-- The fixture's transition: zero shapes (no rows: no row variable, no check). -/
def ncShp : Shp := ⟨.w2, 0, 0, 0, 0, 0⟩

/-- **Failure fixture**: a proof with one fold round against a transition with no row variable is refused by the
mirror with no query (by `jcReplayOC_run` the code refuses it too). -/
theorem ncReplay_refuses (b : Batch) (p : LaterP) (m : Fp2 × Fp2) (G : QB 256 → Dig) :
    (jcReplayOC (L := 256) (fun _ => MTag.legacy) 0 ⟨ncShp, ncShp⟩ zeroDig b
      { p with fold := { p.fold with rounds := [m] } }).run G = none
    ∧ (jcReplayOC (L := 256) (fun _ => MTag.legacy) 0 ⟨ncShp, ncShp⟩ zeroDig b
      { p with fold := { p.fold with rounds := [m] } }).Bounded 0 := by
  have h : ¬ ([m].length = (ncShp).rowVars) := by
    simp [ncShp, Shp.rowVars, ZK60.B6b.rowVars, ZK60.B6b.bitLen, ZK60.B6b.bitLenAux]
  simp only [jcReplayOC]
  rw [jcOGuard_neg _ h]
  exact ⟨rfl, trivial⟩

/-- The component's non-vacuity (gate convention): the mirror refuses a mismatched round count with no query, and
its budget at the zero shapes is `10` (`5 + 1 + 1 + 1 + 2`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Batch × LaterP × (Fp2 × Fp2)
  premises _ := True
  honestAccepts x :=
    (∀ G : QB 256 → Dig, (jcReplayOC (L := 256) (fun _ => MTag.legacy) 0 ⟨ncShp, ncShp⟩ zeroDig x.1
      { x.2.1 with fold := { x.2.1.fold with rounds := [x.2.2] } }).run G = none)
    ∧ jcReplayB ⟨ncShp, ncShp⟩ = 10

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(⟨0, 0, [], Fp2.zero, ⟨zeroDig, 0, none⟩, true⟩, ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩, (Fp2.zero, Fp2.zero)), trivial,
    fun G => (ncReplay_refuses _ _ _ G).1, by simp [jcReplayB, ncShp, Shp.rowVars, ZK60.B6b.rowVars, ZK60.B6b.bitLen, ZK60.B6b.bitLenAux]⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
