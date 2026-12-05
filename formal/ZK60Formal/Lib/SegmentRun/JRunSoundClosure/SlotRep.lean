/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the per-block replay R2b (part 1): **the transcript
primitives of the slot loop as oracle computations**: one squeeze (`jcSqOC`), one absorb (`jcAbOC`),
`challenge_fp2_vec` (`jcChVecOC`) and the sumcheck verifier's round loop (`jcScLoopOC`), each with its run equal to the
executable function under `liftH` on EVERY input and its query budget. These are the pieces of the source part
`srcOC` that `BlkRep.lean`'s `JcSrcRep` asks for (the slot loop's challenges and claim values).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 256` the two-challenge vector asks two queries, its run is
`challengeFp2Vec`, and it is NOT bounded by `1` (`ncChVec_not_bounded1`: both squeezes, 47 bytes each, are asked).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BlkRep
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J.Run

section Prim

variable {L : ℕ}

/-- **One squeeze by one query** (`Tr.squeeze` under `liftH`). -/
def jcSqOC (t : Tr) : OC (QB L) Dig (Dig × Tr) :=
  if h : (squeezeMsg t.state t.counter).length ≤ L then
    .ask (t.key, ⟨squeezeMsg t.state t.counter, h⟩) fun d => .ret (d, { t with state := d, counter := t.counter + 1 })
  else .ret (zeroDig, { t with state := zeroDig, counter := t.counter + 1 })

theorem jcSqOC_run (G : QB L → Dig) (t : Tr) : (jcSqOC t).run G = t.squeeze (liftH G) := by
  unfold jcSqOC Tr.squeeze
  by_cases h : (squeezeMsg t.state t.counter).length ≤ L
  · simp only [h, ↓reduceDIte, OC.run, liftH]
  · simp only [h, ↓reduceDIte, OC.run, liftH]

theorem jcSqOC_bounded (t : Tr) : (jcSqOC (L := L) t).Bounded 1 := by
  unfold jcSqOC
  split_ifs
  · exact fun _ => trivial
  · trivial

/-- **One absorb by at most one query** (`Tr.absorb` under `liftH`). -/
def jcAbOC (t : Tr) (l x : List UInt8) : OC (QB L) Dig Tr := jOpsOC t [.absorb l x]

theorem jcAbOC_run (G : QB L → Dig) (t : Tr) (l x : List UInt8) : (jcAbOC t l x).run G = t.absorb (liftH G) l x := by
  rw [jcAbOC, jOpsOC_run]
  rfl

theorem jcAbOC_bounded (t : Tr) (l x : List UInt8) : (jcAbOC (L := L) t l x).Bounded 1 :=
  jOpsOC_bounded t _ 1 (by simp)

/-- **`challenge_fp2_vec` by `n` queries.** -/
def jcChVecOC : Tr → ℕ → OC (QB L) Dig (List Fp2 × Tr)
  | t, 0 => .ret ([], t)
  | t, n + 1 => (jcSqOC t).bind fun r => (jcChVecOC r.2 n).bind fun rs => .ret (challengeFp2Of r.1 :: rs.1, rs.2)

theorem jcChVecOC_run (G : QB L → Dig) : ∀ (t : Tr) (n : ℕ), (jcChVecOC t n).run G = t.challengeFp2Vec (liftH G) n
  | t, 0 => rfl
  | t, n + 1 => by
    simp only [jcChVecOC, OC.run_bind, jcSqOC_run, jcChVecOC_run G _ n, OC.run, Tr.challengeFp2Vec, Tr.challengeFp2]

theorem jcChVecOC_bounded : ∀ (t : Tr) (n : ℕ), (jcChVecOC (L := L) t n).Bounded n
  | t, 0 => trivial
  | t, n + 1 => by
    have hret : ∀ (r : Dig × Tr) (rs : List Fp2 × Tr),
        (OC.ret (challengeFp2Of r.1 :: rs.1, rs.2) : OC (QB L) Dig (List Fp2 × Tr)).Bounded 0 := fun _ _ => trivial
    simp only [jcChVecOC]
    refine OC.Bounded.mono (OC.Bounded.bind (jcSqOC_bounded (L := L) t) fun r =>
      OC.Bounded.bind (jcChVecOC_bounded r.2 n) (hret r)) ?_
    omega

/-- **The sumcheck verifier's round loop** (`scLoop`): per accepted round one absorb and one squeeze. -/
def jcScLoopOC (degree : ℕ) :
    ℕ → Fp2 → List Fp2 → List (List Fp2) → Tr → OC (QB L) Dig (Except ScErr (Fp2 × List Fp2) × Tr)
  | _, claim, chs, [], t => .ret (.ok (claim, chs), t)
  | j, claim, chs, s :: ss, t =>
    if s.length ≠ degree + 1 then .ret (.error (.len j degree s.length), t)
    else
      match s[0]?, s[1]? with
      | some s0, some s1 =>
        if s0.add s1 ≠ claim then .ret (.error (.sum j), t)
        else
          (jcAbOC t scLabel (s.flatMap Fp2.toBytes)).bind fun t1 => (jcSqOC t1).bind fun r =>
            jcScLoopOC degree (j + 1) (interpolateEval s (challengeFp2Of r.1)) (chs ++ [challengeFp2Of r.1]) ss r.2
      | _, _ => .ret (.error (.panic j), t)

theorem jcScLoopOC_run (G : QB L → Dig) (degree : ℕ) :
    ∀ (j : ℕ) (claim : Fp2) (chs : List Fp2) (rounds : List (List Fp2)) (t : Tr),
      (jcScLoopOC degree j claim chs rounds t).run G = scLoop (liftH G) degree j claim chs rounds t
  | _, claim, chs, [], t => rfl
  | j, claim, chs, s :: ss, t => by
    simp only [jcScLoopOC, scLoop]
    by_cases h1 : s.length ≠ degree + 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1)]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1)]
      rcases h0 : s[0]? with _ | s0 <;> rcases h2 : s[1]? with _ | s1
      · rfl
      · rfl
      · rfl
      · dsimp only
        by_cases h3 : s0.add s1 ≠ claim
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h3), ite_eq_left_of_eq_true _ _ (eq_true h3)]
          rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false h3)]
          simp only [OC.run_bind, jcAbOC_run, jcSqOC_run]
          rw [jcScLoopOC_run G degree _ _ _ ss _]
          rfl

theorem jcScLoopOC_bounded (degree : ℕ) :
    ∀ (j : ℕ) (claim : Fp2) (chs : List Fp2) (rounds : List (List Fp2)) (t : Tr),
      (jcScLoopOC (L := L) degree j claim chs rounds t).Bounded (2 * rounds.length)
  | _, claim, chs, [], t => trivial
  | j, claim, chs, s :: ss, t => by
    simp only [jcScLoopOC]
    split_ifs with h1
    · trivial
    · split
      · split_ifs with h2
        · trivial
        · refine OC.Bounded.mono (OC.Bounded.bind (jcAbOC_bounded (L := L) t scLabel (s.flatMap Fp2.toBytes))
            fun t1 => OC.Bounded.bind (jcSqOC_bounded (L := L) t1) fun r =>
              jcScLoopOC_bounded degree (j + 1) (interpolateEval s (challengeFp2Of r.1))
                (chs ++ [challengeFp2Of r.1]) ss r.2) ?_
          simp only [List.length_cons]
          omega
      · trivial

end Prim

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: two challenges are NOT one query (both squeezes, `32 + 7 + 8 = 47 ≤ 256` bytes, are asked). -/
theorem ncChVec_not_bounded1 (t : Tr) : ¬ (jcChVecOC (L := 256) t 2).Bounded 1 := by
  have h1 : ∀ (st : Dig) (c : UInt64), (squeezeMsg st c).length ≤ 256 := by
    intro st c
    simp only [squeezeMsg, List.length_append, le64_length, List.Vector.toList_length]
    simp [squeezeTag]
  simp [jcChVecOC, jcSqOC, h1, OC.bind, OC.Bounded]

/-- The component's non-vacuity (gate convention): at `L = 256` the two-challenge vector's run is
`challengeFp2Vec`, it is bounded by `2` and not by `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr
  premises _ := True
  honestAccepts t := (∀ G : QB 256 → Dig, (jcChVecOC t 2).run G = t.challengeFp2Vec (liftH G) 2)
    ∧ (jcChVecOC (L := 256) t 2).Bounded 2 ∧ ¬ (jcChVecOC (L := 256) t 2).Bounded 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨zeroDig, 0, none⟩, trivial, fun G => jcChVecOC_run G _ 2, jcChVecOC_bounded _ 2, ncChVec_not_bounded1 _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
