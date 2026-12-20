import CounterNative

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

namespace SlotVerify.Counter

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open private bind_return from SlotConstHistory

private theorem sum_loop_counter {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (degree : Usize) (rounds : Slice (alloc.vec.Vec field.Fp2)) (remaining : Nat)
    (before after : Transcript) (claim finalClaim : field.Fp2)
    (challenges finalChallenges : alloc.vec.Vec field.Fp2) (refusal : Option Refusal) (i : Usize)
    (length : i.val + remaining = rounds.length)
    (run : sumcheck_loop hashFn hash before claim degree rounds challenges refusal i =
      ok (after, finalClaim, finalChallenges, none)) :
    refusal = none ∧ after.counter.val = before.counter.val + remaining := by
  let body := fun (state : Transcript × field.Fp2 × alloc.vec.Vec field.Fp2 × Option Refusal × Usize) =>
    sumcheck_loop.body hashFn hash degree rounds state.1 state.2.1 state.2.2.1 state.2.2.2.1 state.2.2.2.2
  change loop body (before, claim, challenges, refusal, i) = _ at run
  induction remaining generalizing before claim challenges refusal i with
  | zero =>
    have stop : ¬ i < rounds.len := by change ¬ i.val < rounds.length; omega
    have step : body (before, claim, challenges, refusal, i) = ok (done (before, claim, challenges, refusal)) := by
      simp only [body, sumcheck_loop.body, stop, ↓reduceIte]
    rw [loop] at run
    simp only [step, bind_ok] at run
    have same := Result.ok_injective run
    exact ⟨congrArg (fun state => state.2.2.2) same,
      by simpa only [Nat.add_zero] using (congrArg (fun state => state.1.counter.val) same).symm⟩
  | succ remaining ih =>
    have more : i < rounds.len := by change i.val < rounds.length; omega
    cases refusal with
    | some reason =>
      have step : body (before, claim, challenges, some reason, i) =
          ok (done (before, claim, challenges, some reason)) := by
        simp only [body, sumcheck_loop.body, more, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
      rw [loop] at run
      simp only [step, bind_ok] at run
      have impossible := congrArg (fun state => state.2.2.2) (Result.ok_injective run)
      cases impossible
    | none =>
      rw [loop] at run
      obtain ⟨step, ran, remainder⟩ := bind_return run
      simp only [body, sumcheck_loop.body, more, core.option.Option.is_none, Option.isNone, ↓reduceIte] at ran
      obtain ⟨row, _, ran⟩ := bind_return ran
      obtain ⟨nextRefusal, _, ran⟩ := bind_return ran
      cases nextRefusal with
      | some reason =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at ran
        obtain ⟨next, increment, ran⟩ := bind_return ran
        have exactStep := Result.ok_injective ran
        subst step
        have index := addition_value i 1#usize next increment
        have length' : next.val + remaining = rounds.length := by
          simp only [UScalar.ofNatCore_val_eq] at index
          omega
        have impossible := (ih before claim challenges (some reason) next length' remainder).1
        cases impossible
      | none =>
        simp only [↓reduceIte] at ran
        obtain ⟨⟨nextTr, nextClaim, nextChallenges⟩, advanced, ran⟩ := bind_return ran
        simp only [lift, bind_ok] at advanced
        obtain ⟨absorbed, absorbRun, advanced⟩ := bind_return advanced
        obtain ⟨⟨fresh, challenged⟩, challengeRun, advanced⟩ := bind_return advanced
        obtain ⟨pushed, _, advanced⟩ := bind_return advanced
        obtain ⟨interpolated, _, advanced⟩ := bind_return advanced
        have exactTr := congrArg (fun state => state.1.counter.val) (Result.ok_injective advanced)
        change challenged.counter.val = nextTr.counter.val at exactTr
        have stable := absorb_words_counter hashFn hash before absorbed _ row.deref absorbRun
        have changed := challenge_counter hashFn hash absorbed challenged fresh challengeRun
        have one : nextTr.counter.val = before.counter.val + 1 := by
          rw [stable] at changed
          omega
        obtain ⟨next, increment, ran⟩ := bind_return ran
        have exactStep := Result.ok_injective ran
        subst step
        have index := addition_value i 1#usize next increment
        have length' : next.val + remaining = rounds.length := by
          simp only [UScalar.ofNatCore_val_eq] at index
          omega
        have tail := (ih nextTr nextClaim nextChallenges none next length' remainder).2
        exact ⟨rfl, by omega⟩

theorem sumcheck_counter {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (before after : Transcript) (claim finalClaim : field.Fp2) (degree count : Usize)
    (rounds : Slice (alloc.vec.Vec field.Fp2)) (challenges : alloc.vec.Vec field.Fp2)
    (run : sumcheck hashFn hash before claim degree count rounds = ok (.Ok (finalClaim, challenges), after)) :
    after.counter.val = before.counter.val + count.val := by
  unfold sumcheck at run
  dsimp only at run
  split at run
  · have impossible := congrArg Prod.fst (Result.ok_injective run)
    cases impossible
  · rename_i rightLength
    have length : rounds.length = count.val := by simpa using rightLength
    obtain ⟨⟨ending, lastClaim, collected, refusal⟩, ran, run⟩ := bind_return run
    cases refusal with
    | some reason => simp at run
    | none =>
      have endingEq := congrArg (fun state => state.2.counter.val) (Result.ok_injective run)
      have counter := (sum_loop_counter hashFn hash degree rounds rounds.length before ending claim lastClaim
        (alloc.vec.Vec.new _) collected none 0#usize (by simp) ran).2
      rw [length] at counter
      exact endingEq.symm.trans counter

end SlotVerify.Counter

#print axioms SlotVerify.Counter.sumcheck_counter
