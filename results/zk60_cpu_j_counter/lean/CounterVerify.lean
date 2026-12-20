import CounterRounds

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

namespace SlotVerify.Counter

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open private bind_return from SlotConstHistory

/-- Successful native verification consumes one slot challenge and its declared rounds. -/
theorem verify_counter {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (before after : Transcript) (slot : Slot) (prior : Slice field.Fp2) (proof : Proof) (accepted : Verified)
    (run : verify hashFn hash before slot prior proof = ok (.Ok accepted, after)) :
    after.counter.val = before.counter.val + 1 + (slot.main_rounds.val + slot.extension_rounds.val) := by
  simp only [verify, lift, bind_ok] at run
  obtain ⟨first, absorbRun, run⟩ := bind_return run
  obtain ⟨⟨challenge, second⟩, challenged, run⟩ := bind_return run
  obtain ⟨zero, _, run⟩ := bind_return run
  split at run
  · have impossible := congrArg Prod.fst (Result.ok_injective run)
    cases impossible
  · obtain ⟨privateCount, _, run⟩ := bind_return run
    split at run
    · have impossible := congrArg Prod.fst (Result.ok_injective run)
      cases impossible
    · obtain ⟨third, scalarRun, run⟩ := bind_return run
      obtain ⟨claimed, _, run⟩ := bind_return run
      obtain ⟨count, counted, run⟩ := bind_return run
      obtain ⟨⟨decision, fourth⟩, checked, run⟩ := bind_return run
      cases decision with
      | Err reason =>
        have impossible := congrArg Prod.fst (Result.ok_injective run)
        cases impossible
      | Ok result =>
        rcases result with ⟨finalClaim, challenges⟩
        obtain ⟨tableValues, _, run⟩ := bind_return run
        obtain ⟨polynomial, _, run⟩ := bind_return run
        obtain ⟨difference, _, run⟩ := bind_return run
        obtain ⟨inverse, _, run⟩ := bind_return run
        obtain ⟨maskValue, _, run⟩ := bind_return run
        obtain ⟨degenerate, _, run⟩ := bind_return run
        split at run
        · have impossible := congrArg Prod.fst (Result.ok_injective run)
          cases impossible
        · obtain ⟨fifth, terminalRun, run⟩ := bind_return run
          have exactEnding := congrArg (fun result => result.2.counter.val) (Result.ok_injective run)
          change fifth.counter.val = after.counter.val at exactEnding
          have firstCounter := absorb_counter hashFn hash before first _ _ absorbRun
          have secondCounter := challenge_counter hashFn hash first second challenge challenged
          have thirdCounter := absorb_words_counter hashFn hash second third _ _ scalarRun
          have fourthCounter := sumcheck_counter hashFn hash third fourth claimed finalClaim slot.degree count
            proof.rounds.deref challenges checked
          have fifthCounter := absorb_words_counter hashFn hash fourth fifth _ _ terminalRun
          have countValue := addition_value slot.main_rounds slot.extension_rounds count counted
          rw [firstCounter] at secondCounter
          rw [thirdCounter] at fourthCounter
          rw [fifthCounter] at exactEnding
          omega

end SlotVerify.Counter

#print axioms SlotVerify.Counter.verify_counter
