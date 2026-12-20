import SlotConstLoopHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

namespace SlotVerify.Counter

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open private bind_return from SlotConstHistory

theorem addition_value {ty : UScalarTy} (a b c : UScalar ty)
    (run : a + b = ok c) : c.val = a.val + b.val := by
  have fact := UScalar.add_equiv a b
  rw [run] at fact
  exact fact.2.1

theorem challenge_counter {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (before after : Transcript) (word : field.Fp2)
    (run : Transcript.challenge_fp2 hashFn before hash = ok (word, after)) :
    after.counter.val = before.counter.val + 1 := by
  simp only [Transcript.challenge_fp2, lift, bind_ok] at run
  obtain ⟨bytes, _, run⟩ := bind_return run
  obtain ⟨tagged, _, run⟩ := bind_return run
  obtain ⟨counterBytes, _, run⟩ := bind_return run
  obtain ⟨counter, increment, run⟩ := bind_return run
  obtain ⟨digest, _, run⟩ := bind_return run
  obtain ⟨⟨low, high⟩, _, run⟩ := bind_return run
  obtain ⟨lo, _, run⟩ := bind_return run
  obtain ⟨hi, _, run⟩ := bind_return run
  simp only [field.Fp2.new, bind_ok] at run
  have ending := congrArg (fun state => state.2.counter.val) (Result.ok_injective run)
  have changed := addition_value before.counter 1#u64 counter increment
  change counter.val = after.counter.val at ending
  simpa only [UScalar.ofNatCore_val_eq] using ending.symm.trans changed

theorem absorb_counter {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (before after : Transcript) (label data : Slice Std.U8)
    (run : Transcript.absorb hashFn before hash label data = ok after) :
    after.counter = before.counter := by
  simp only [Transcript.absorb, lift, bind_ok] at run
  obtain ⟨bytes, _, run⟩ := bind_return run
  obtain ⟨labelLengthBytes, _, run⟩ := bind_return run
  obtain ⟨labelBytes, _, run⟩ := bind_return run
  obtain ⟨dataLengthBytes, _, run⟩ := bind_return run
  obtain ⟨message, _, run⟩ := bind_return run
  obtain ⟨digest, _, run⟩ := bind_return run
  exact (congrArg Transcript.counter (Result.ok_injective run)).symm

theorem absorb_words_counter {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (before after : Transcript) (label : Slice Std.U8) (words : Slice field.Fp2)
    (run : Transcript.absorb_fp2 hashFn before hash label words = ok after) :
    after.counter = before.counter := by
  unfold Transcript.absorb_fp2 at run
  obtain ⟨bytes, _, run⟩ := bind_return run
  exact absorb_counter hashFn hash before after label bytes.deref run

private theorem draw_loop_counter {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (count : Usize) (remaining : Nat) (t after : Transcript)
    (initial final : alloc.vec.Vec field.Fp2) (i : Usize)
    (length : i.val + remaining = count.val)
    (run : slot_step.definition_draws_loop hashFn t hash count initial i = ok (final, after)) :
    after.counter.val = t.counter.val + remaining := by
  let body := fun (state : Transcript × alloc.vec.Vec field.Fp2 × Usize) =>
    slot_step.definition_draws_loop.body hashFn hash count state.1 state.2.1 state.2.2
  change loop body (t, initial, i) = _ at run
  induction remaining generalizing t initial i with
  | zero =>
    have stop : ¬ i < count := by change ¬ i.val < count.val; omega
    have step : body (t, initial, i) = ok (done (initial, t)) := by
      simp only [body, slot_step.definition_draws_loop.body, stop, ↓reduceIte]
    rw [loop] at run
    simp only [step, bind_ok] at run
    have ending := congrArg (fun state => state.2.counter.val) (Result.ok_injective run)
    change t.counter.val = after.counter.val at ending
    simpa only [Nat.add_zero] using ending.symm
  | succ remaining ih =>
    have more : i < count := by change i.val < count.val; omega
    rw [loop] at run
    obtain ⟨step, ran, remainder⟩ := bind_return run
    simp only [body, slot_step.definition_draws_loop.body, more, ↓reduceIte] at ran
    obtain ⟨⟨fresh, nextTr⟩, challenged, ran⟩ := bind_return ran
    obtain ⟨nextWords, _, ran⟩ := bind_return ran
    obtain ⟨nextIndex, increment, ran⟩ := bind_return ran
    have exactStep := Result.ok_injective ran
    subst step
    have index := addition_value i 1#usize nextIndex increment
    simp only [UScalar.ofNatCore_val_eq] at index
    have changed := challenge_counter hashFn hash t nextTr fresh challenged
    have tail := ih nextTr nextWords nextIndex (by omega) remainder
    omega

theorem draws_counter {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (before after : Transcript) (count : Usize) (words : alloc.vec.Vec field.Fp2)
    (run : slot_step.definition_draws hashFn before hash count = ok (words, after)) :
    after.counter.val = before.counter.val + count.val := by
  exact draw_loop_counter hashFn hash count count.val before after (alloc.vec.Vec.new _) words
    0#usize (by simp) run

end SlotVerify.Counter

#print axioms SlotVerify.Counter.addition_value
#print axioms SlotVerify.Counter.challenge_counter
#print axioms SlotVerify.Counter.absorb_counter
#print axioms SlotVerify.Counter.absorb_words_counter
#print axioms SlotVerify.Counter.draws_counter
