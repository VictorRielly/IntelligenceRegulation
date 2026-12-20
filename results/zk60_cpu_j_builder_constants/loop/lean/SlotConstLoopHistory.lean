import SlotConstHistory
import SlotLoopInstalled

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.Ordered

open Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (HIn Dig Tr)
open ZK60.Exec.Block
open SlotIrEval (next_index slice_read toWord)
open SlotVerify.Whole (definition_draws_refines)
open private bind_return from SlotConstHistory

private theorem accepted_step_index {Backend Builder : Type} (program : Program Backend Builder)
    (before after : Transcript) (acc updated : accumulator.Accumulator) (history past : slots_loop.History)
    (completed prior : Completed) (i next : Usize)
    (run : bodyAt program before acc history completed i = ok (cont (after, updated, past, prior, none, next))) :
    i.val < program.proofs.length ∧ next.val = i.val + 1 := by
  by_cases more : i < program.proofs.len
  · simp only [bodyAt, slots_loop.run_loop.body, more, core.option.Option.is_none, Option.isNone,
      ↓reduceIte] at run
    obtain ⟨entry, _, run⟩ := bind_return run
    obtain ⟨proof, _, run⟩ := bind_return run
    obtain ⟨⟨decision, ending, state⟩, _, run⟩ := bind_return run
    cases decision with
    | Err reason =>
      obtain ⟨afterIndex, _, run⟩ := bind_return run
      have impossible := Result.ok_injective run
      simp at impossible
    | Ok accepted =>
      rcases accepted with ⟨accepted, records⟩
      obtain ⟨saved, _, run⟩ := bind_return run
      obtain ⟨newRows, _, run⟩ := bind_return run
      obtain ⟨newDone, _, run⟩ := bind_return run
      obtain ⟨afterIndex, increment, run⟩ := bind_return run
      have exactState := Result.ok_injective run
      injection exactState with exactState
      have exactIndex : afterIndex = next := congrArg (fun state => state.2.2.2.2.2) exactState
      obtain ⟨computed, stepped, val⟩ := next_index i program.proofs.length more program.proofs.length_ineq
      rw [increment] at stepped
      exact ⟨more, (congrArg UScalar.val (exactIndex.symm.trans (Result.ok_injective stepped))).trans val⟩
  · simp only [bodyAt, slots_loop.run_loop.body, more, ↓reduceIte] at run
    have impossible := Result.ok_injective run
    simp at impossible

private theorem challenge_vector_length (H : HIn → Dig) (n : Nat) (tr : Tr) :
    (tr.challengeFp2Vec H n).1.length = n := by
  induction n generalizing tr with
  | zero => rfl
  | succ n ih => simp [Tr.challengeFp2Vec, ih]

theorem native_draw_count {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees hashFn hash H)
    (tr ending : Transcript) (count : Usize) (room : tr.counter.val + count.val ≤ U64.max)
    (words : alloc.vec.Vec field.Fp2)
    (run : slot_step.definition_draws hashFn tr hash count = ok (words, ending)) :
    words.val.length = count.val := by
  obtain ⟨out, ran, modeled, _, _⟩ := definition_draws_refines hashFn hash H agrees tr count room
  rw [run] at ran
  rw [← Result.ok_injective ran] at modeled
  simpa [List.length_map, challenge_vector_length] using congrArg List.length modeled

theorem reached_history_row_sizes {Backend Builder : Type} (program : Program Backend Builder)
    (H : HIn → Dig) (agrees : HashAgrees program.hashFn program.hash H) (P : BlockParams)
    (initial : Transcript) (start : accumulator.Accumulator) (seed : slots_loop.History)
    (empty : seed.draws.val = []) (limits : ScheduleLimits program P)
    (bounded : ∀ j (inside : j < program.entries.length), program.entries.val[j].draw_count.val ≤ 64)
    (room : ∀ (i : Usize) (t : Transcript) (acc : accumulator.Accumulator) (history : slots_loop.History)
      (completed : Completed) (inside : i.val < program.entries.length),
      Reached program initial start seed i t acc history completed →
      t.counter.val + program.entries.val[i.val].draw_count.val ≤ U64.max)
    (i : Usize) (t : Transcript) (acc : accumulator.Accumulator) (history : slots_loop.History) (completed : Completed)
    (reached : Reached program initial start seed i t acc history completed) :
    history.draws.val.length = i.val ∧ ∀ row ∈ history.draws.val, row.val.length ≤ 64 := by
  have modeled : (modelHistory history).draws.length = i.val ∧
      ∀ row ∈ (modelHistory history).draws, row.length ≤ 64 := by
    induction reached with
    | initial => simp [modelHistory, empty]
    | @advance i next t t' acc after hist past done prior live advanced ih =>
      obtain ⟨readable, nextValue⟩ := accepted_step_index program t t' acc after hist past done prior i next advanced
      have inside : i.val < program.entries.length := limits.length.symm ▸ readable
      obtain ⟨entry, row, ending, read, drawn, nextHistory⟩ :=
        accepted_history program t t' acc after hist past done prior i next advanced
      have actual : program.entries.val[i.val] = entry := by
        have same := slice_read program.entries i inside
        rw [read] at same
        exact (Result.ok_injective same).symm
      have words := native_draw_count program.hashFn program.hash H agrees t ending entry.draw_count
        (by simpa only [actual] using room i t acc hist done inside live) row drawn
      have fits : row.val.length ≤ 64 := by
        rw [words, ← actual]
        exact bounded i.val inside
      rw [nextHistory]
      refine ⟨?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil, nextValue, ih.1]
      · intro items member
        rcases List.mem_append.mp member with earlier | last
        · exact ih.2 _ earlier
        · obtain rfl := List.mem_singleton.mp last
          simpa only [List.length_map] using fits
  refine ⟨by simpa [modelHistory] using modeled.1, ?_⟩
  intro row member
  have included : row.val.map toWord ∈ (modelHistory history).draws :=
    List.mem_map.mpr ⟨row, member, rfl⟩
  simpa only [List.length_map] using modeled.2 _ included

theorem shield_draw_count_bounded (entries : List slot_step.Entry) (exactEntries : entries = shieldEntries)
    (slot : Nat) (inside : slot < entries.length) : entries[slot].draw_count.val ≤ 64 := by
  subst entries
  have count : (shieldEntries.map (fun entry => entry.draw_count.val)).all (· ≤ 64) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp count _ (List.mem_map.mpr ⟨_, List.getElem_mem inside, rfl⟩))

end SlotVerify.Ordered

#print axioms SlotVerify.Ordered.reached_history_row_sizes
