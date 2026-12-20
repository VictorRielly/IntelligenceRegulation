import SlotLoopModel

set_option autoImplicit false

namespace SlotVerify.Ordered

open Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (slice_read next_index toWord)
open SlotVerify.Accumulate (copy_tail_refines push)
open SlotVerify.Routed (NativeResult)

structure Program (Backend Builder : Type) where
  hashFn : StepHash Backend
  hash : Backend
  builderFn : slots_loop.BlockDefinitionBuilder Builder
  builder : Builder
  schedule : accumulator.Schedule
  entries : Slice slot_step.Entry
  routes : routed_step.Routes
  proofs : Slice Proof

abbrev NativeState :=
  Transcript × accumulator.Accumulator × slots_loop.History × Completed × Option slots_loop.LoopRefusal

def runFrom {Backend Builder : Type} (program : Program Backend Builder) (t : Transcript)
    (acc : accumulator.Accumulator) (history : slots_loop.History) (completed : Completed)
    (refusal : Option slots_loop.LoopRefusal) (i : Usize) : Result NativeState :=
  slots_loop.run_loop program.hashFn program.builderFn t program.hash program.builder program.schedule
    program.entries program.routes program.proofs acc history completed refusal i

def bodyAt {Backend Builder : Type} (program : Program Backend Builder) (t : Transcript)
    (acc : accumulator.Accumulator) (history : slots_loop.History) (completed : Completed)
    (i : Usize) :=
  slots_loop.run_loop.body program.hashFn program.builderFn program.hash program.builder program.schedule
    program.entries program.routes program.proofs t acc history completed none i

def atSlot {Backend Builder : Type} (program : Program Backend Builder) (t : Transcript)
    (acc : accumulator.Accumulator) (history : slots_loop.History) (entry : slot_step.Entry) (proof : Proof) :
    Result NativeResult :=
  routed_step.step program.hashFn
    (slots_loop.AtHistory.Insts.Slot_ir_evalSlot_stepDefinitionBuilder program.builderFn)
    t program.hash ⟨program.builder, history⟩ program.schedule entry program.routes proof acc

def finishRun (state : NativeState) :
    core.result.Result Completed slots_loop.LoopRefusal × Transcript × accumulator.Accumulator × slots_loop.History :=
  match state.2.2.2.2 with
  | none => (.Ok state.2.2.2.1, state.1, state.2.1, state.2.2.1)
  | some refusal => (.Err refusal, state.1, state.2.1, state.2.2.1)

theorem start_run {Backend Builder : Type} (program : Program Backend Builder) (t : Transcript)
    (acc : accumulator.Accumulator) (history : slots_loop.History) (state : NativeState)
    (ran : runFrom program t acc history (alloc.vec.Vec.new _) none 0#usize = ok state) :
    slots_loop.run program.hashFn program.builderFn t program.hash program.builder program.schedule
      program.entries program.routes program.proofs acc history = ok (finishRun state) := by
  have h := ran
  unfold runFrom at h
  simp only [slots_loop.run, h, bind_ok, finishRun]
  rcases state with ⟨ending, next, past, done, refusal⟩
  cases refusal <;> rfl

theorem done_run {Backend Builder : Type} (program : Program Backend Builder) (t : Transcript)
    (acc : accumulator.Accumulator) (history : slots_loop.History) (completed : Completed) (i : Usize)
    (last : program.proofs.length ≤ i.val) :
    runFrom program t acc history completed none i = ok (t, acc, history, completed, none) := by
  have stop : ¬ i < program.proofs.len := Nat.not_lt_of_ge last
  unfold runFrom slots_loop.run_loop
  rw [loop]
  simp only [slots_loop.run_loop.body, stop, ↓reduceIte, bind_ok]

theorem refused_run {Backend Builder : Type} (program : Program Backend Builder) (t : Transcript)
    (acc : accumulator.Accumulator) (history : slots_loop.History) (completed : Completed) (i : Usize)
    (refusal : slots_loop.LoopRefusal) :
    runFrom program t acc history completed (some refusal) i = ok (t, acc, history, completed, some refusal) := by
  unfold runFrom slots_loop.run_loop
  rw [loop]
  by_cases more : i < program.proofs.len <;>
    simp only [slots_loop.run_loop.body, more, core.option.Option.is_none, Option.isNone,
      Bool.false_eq_true, ↓reduceIte, bind_ok]

theorem refuse_next {Backend Builder : Type} (program : Program Backend Builder) (t t' : Transcript)
    (acc acc' : accumulator.Accumulator) (history : slots_loop.History) (completed : Completed) (i : Usize)
    (inside : i.val < program.proofs.length) (scheduled : i.val < program.entries.length)
    (reason : routed_step.RoutedRefusal)
    (refused : atSlot program t acc history program.entries.val[i.val] program.proofs.val[i.val] =
      ok (.Err reason, t', acc')) :
    runFrom program t acc history completed none i =
      ok (t', acc', history, completed, some ⟨program.entries.val[i.val].slot, reason⟩) := by
  have more : i < program.proofs.len := inside
  obtain ⟨next, shifted, _⟩ := next_index i program.proofs.length inside program.proofs.length_ineq
  let refusal : slots_loop.LoopRefusal := ⟨program.entries.val[i.val].slot, reason⟩
  have bound := refused
  unfold atSlot at bound
  have one :
      slots_loop.run_loop.body program.hashFn program.builderFn program.hash program.builder program.schedule
        program.entries program.routes program.proofs t acc history completed none i =
          ok (cont (t', acc', history, completed, some refusal, next)) := by
    simp only [slots_loop.run_loop.body, more, ↓reduceIte, core.option.Option.is_none, Option.isNone,
      slice_read program.entries i scheduled, slice_read program.proofs i inside, bind_ok, bound, shifted, refusal]
    rfl
  calc runFrom program t acc history completed none i =
      runFrom program t' acc' history completed (some refusal) next := by
        conv_lhs => unfold runFrom slots_loop.run_loop
        rw [loop]
        simp only [one, bind_ok]
        rfl
    _ = _ := refused_run program t' acc' history completed next refusal

theorem accept_next {Backend Builder : Type} (program : Program Backend Builder) (t t' : Transcript)
    (acc acc' : accumulator.Accumulator) (history : slots_loop.History) (completed : Completed) (i : Usize)
    (inside : i.val < program.proofs.length) (scheduled : i.val < program.entries.length)
    (pastRoom : history.draws.length < Usize.max) (recordRoom : completed.length < Usize.max)
    (last : slots_loop.CompletedSlot)
    (accepted : atSlot program t acc history program.entries.val[i.val] program.proofs.val[i.val] =
      ok (.Ok (last.accepted, last.records), t', acc')) :
    ∃ next past prior, next.val = i.val + 1 ∧
      modelHistory past = { (modelHistory history) with
        draws := (modelHistory history).draws ++ [last.accepted.draws.val.map toWord] } ∧
      prior.val = completed.val ++ [last] ∧
      bodyAt program t acc history completed i = ok (cont (t', acc', past, prior, none, next)) ∧
      runFrom program t acc history completed none i = runFrom program t' acc' past prior none next := by
  have more : i < program.proofs.len := inside
  obtain ⟨next, shifted, nextValue⟩ := next_index i program.proofs.length inside program.proofs.length_ineq
  obtain ⟨wordRow, copied, copyValue⟩ :=
    copy_tail_refines last.accepted.draws.deref 0#usize (by simp)
  obtain ⟨draws, added, drawsValue⟩ := push history.draws wordRow pastRoom
  obtain ⟨prior, acceptedSlot, prefixValue⟩ := push completed last recordRoom
  let past : slots_loop.History := { history with draws }
  have bound := accepted
  unfold atSlot at bound
  have record : ({ accepted := last.accepted, records := last.records } : slots_loop.CompletedSlot) = last := rfl
  have one :
      slots_loop.run_loop.body program.hashFn program.builderFn program.hash program.builder program.schedule
        program.entries program.routes program.proofs t acc history completed none i =
          ok (cont (t', acc', past, prior, none, next)) := by
    simp only [slots_loop.run_loop.body, more, ↓reduceIte, core.option.Option.is_none, Option.isNone,
      slice_read program.entries i scheduled, slice_read program.proofs i inside, bind_ok, bound]
    change (do
      let saved ← accumulator.copy_tail last.accepted.draws.deref 0#usize
      let previous ← alloc.vec.Vec.push history.draws saved
      let completed' ← alloc.vec.Vec.push completed ⟨last.accepted, last.records⟩
      let next ← i + 1#usize
      ok (cont (t', acc', { history with draws := previous }, completed', none, next))) = _
    simp only [copied, added, record, acceptedSlot, shifted, bind_tc_ok]
    rfl
  refine ⟨next, past, prior, nextValue, ?_, prefixValue, one, ?_⟩
  · simp only [modelHistory, past, drawsValue, List.map_append, List.map_singleton, copyValue,
      UScalar.ofNatCore_val_eq, List.drop_zero, alloc.vec.Vec.deref, Slice.from_val]
  · conv_lhs => unfold runFrom slots_loop.run_loop
    rw [loop]
    simp only [one, bind_ok]
    rfl

end SlotVerify.Ordered

#print axioms SlotVerify.Ordered.refuse_next
#print axioms SlotVerify.Ordered.accept_next
