import CounterVerify
import CounterShape
import SlotLoopRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

namespace SlotVerify.Counter

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotVerify.Ordered
open private bind_return from SlotConstHistory

private theorem checked_counter {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (before after : Transcript) (acc updated : accumulator.Accumulator) (schedule : accumulator.Schedule)
    (entry : slot_step.Entry) (definition : slot_step.DefinitionData) (route : Option routed_step.Lane)
    (proof : Proof) (draws : alloc.vec.Vec field.Fp2) (accepted : slot_step.Accepted)
    (records : alloc.vec.Vec (routed_step.Lane × routed_step.TermClaim))
    (run : routed_step.checked_routed hashFn before hash acc schedule entry definition route proof draws =
      ok (.Ok (accepted, records), after, updated)) :
    after.counter.val = before.counter.val + 1 +
      (definition.core.main_rounds.val + definition.core.extension_rounds.val) := by
  unfold routed_step.checked_routed at run
  obtain ⟨checked, _, run⟩ := bind_return run
  cases checked with
  | Err reason => simp at run
  | Ok _ =>
    obtain ⟨⟨verified, ending⟩, verifiedRun, run⟩ := bind_return run
    cases verified with
    | Err reason => simp at run
    | Ok value =>
      obtain ⟨⟨out, newAcc⟩, _, run⟩ := bind_return run
      have exactEnding := congrArg (fun result => result.2.1.counter.val) (Result.ok_injective run)
      change ending.counter.val = after.counter.val at exactEnding
      exact exactEnding.symm.trans (verify_counter hashFn hash before ending definition.core acc.scalars.deref
        proof value verifiedRun)

/-- Only the returned definition's two round counts are needed for native counter accounting. -/
theorem routed_counter {Backend Builder : Type} (program : Program Backend Builder)
    (before after : Transcript) (acc updated : accumulator.Accumulator) (history : slots_loop.History)
    (entry : slot_step.Entry) (proof : Proof) (accepted : slot_step.Accepted)
    (records : alloc.vec.Vec (routed_step.Lane × routed_step.TermClaim)) (rounds : Nat)
    (shape : ∀ (draws : Slice field.Fp2) (data : slot_step.DefinitionData),
      (slots_loop.AtHistory.Insts.Slot_ir_evalSlot_stepDefinitionBuilder program.builderFn).define
        ⟨program.builder, history⟩ entry.slot draws = ok (.Ok data) →
      data.core.main_rounds.val + data.core.extension_rounds.val = rounds)
    (run : atSlot program before acc history entry proof = ok (.Ok (accepted, records), after, updated)) :
    after.counter.val = before.counter.val + (entry.draw_count.val + 1 + rounds) := by
  unfold atSlot routed_step.step at run
  obtain ⟨⟨draws, afterDraws⟩, drawn, run⟩ := bind_return run
  obtain ⟨built, builtRun, run⟩ := bind_return run
  cases built with
  | Err reason => simp at run
  | Ok data =>
    obtain ⟨route, _, run⟩ := bind_return run
    obtain ⟨allowed, _, run⟩ := bind_return run
    split at run
    · have first := draws_counter program.hashFn program.hash before afterDraws entry.draw_count draws drawn
      have rest := checked_counter program.hashFn program.hash afterDraws after acc updated program.schedule
        entry data route proof draws accepted records run
      have counts := shape draws.deref data builtRun
      omega
    · simp at run

theorem body_counter {Backend Builder : Type} (program : Program Backend Builder)
    (before after : Transcript) (acc updated : accumulator.Accumulator) (history past : slots_loop.History)
    (completed prior : Completed) (i next : Usize) (cost : Nat)
    (inside : i.val < program.proofs.length) (scheduled : i.val < program.entries.length)
    (count : ∀ (ending : Transcript) (newAcc : accumulator.Accumulator) (accepted : slot_step.Accepted)
      (records : alloc.vec.Vec (routed_step.Lane × routed_step.TermClaim)),
      atSlot program before acc history program.entries.val[i.val] program.proofs.val[i.val] =
        ok (.Ok (accepted, records), ending, newAcc) →
      ending.counter.val = before.counter.val + cost)
    (run : bodyAt program before acc history completed i = ok (cont (after, updated, past, prior, none, next))) :
    next.val = i.val + 1 ∧ after.counter.val = before.counter.val + cost := by
  have more : i < program.proofs.len := inside
  simp only [bodyAt, slots_loop.run_loop.body, more, core.option.Option.is_none, Option.isNone,
    ↓reduceIte, SlotIrEval.slice_read program.entries i scheduled,
    SlotIrEval.slice_read program.proofs i inside, bind_ok] at run
  obtain ⟨⟨decision, ending, newAcc⟩, step, run⟩ := bind_return run
  cases decision with
  | Err reason =>
    obtain ⟨index, _, run⟩ := bind_return run
    have impossible := Result.ok_injective run
    simp at impossible
  | Ok acceptedWithRecords =>
    rcases acceptedWithRecords with ⟨accepted, records⟩
    have counter := count ending newAcc accepted records step
    obtain ⟨saved, _, run⟩ := bind_return run
    obtain ⟨newRows, _, run⟩ := bind_return run
    obtain ⟨newDone, _, run⟩ := bind_return run
    obtain ⟨index, increment, run⟩ := bind_return run
    have exactState := Result.ok_injective run
    injection exactState with exactState
    have exactIndex := congrArg (fun state => state.2.2.2.2.2.val) exactState
    have exactCounter := congrArg (fun state => state.1.counter.val) exactState
    change index.val = next.val at exactIndex
    change ending.counter.val = after.counter.val at exactCounter
    have moved := addition_value i 1#usize index increment
    simp only [UScalar.ofNatCore_val_eq] at moved
    exact ⟨by omega, by omega⟩

end SlotVerify.Counter

#print axioms SlotVerify.Counter.routed_counter
#print axioms SlotVerify.Counter.body_counter
