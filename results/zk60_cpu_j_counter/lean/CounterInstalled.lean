import CounterRouted
import InstalledPublicStage

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

namespace SlotVerify.Counter

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec.Block
open SlotVerify.Ordered
open SlotVerify.Whole (InstalledNumbers)
open SlotVerify.TableBuilder (StageInputs)
open SlotVerify.TableBuilder.Native (StageBuilderData)
open private accepted_step_index from SlotConstLoopHistory

def slotCosts : List Nat := (List.range 23).map fun i =>
  W16R2.shieldDraws i + 1 +
    ((W16R2.shieldSlots.getD i (0, 0, 0)).1 + (W16R2.shieldSlots.getD i (0, 0, 0)).2.1)

def prefixCost (i : Nat) : Nat := (slotCosts.take i).sum

theorem costs_length : slotCosts.length = 23 := by simp [slotCosts]

theorem costs_total : slotCosts.sum = 819 := by decide +kernel

theorem entry_cost (P : BlockParams) (numbers : InstalledNumbers P) (i : Nat)
    (inside : i < shieldEntries.length) :
    shieldEntries[i].draw_count.val + 1 + ((slotShape P i).1 + (slotShape P i).2.1) =
      slotCosts[i]'(by rw [costs_length]; exact inside) := by
  have count := (shieldEntry_numbers P numbers i inside).2.1
  rw [count, numbers.draws]
  simp only [slotShape, numbers.shapes, slotCosts, List.getElem_map, List.getElem_range]

theorem prefix_step (i : Nat) (inside : i < slotCosts.length) :
    prefixCost (i + 1) = prefixCost i + slotCosts[i] := by
  simp only [prefixCost, List.take_succ_eq_append_getElem inside, List.sum_append, List.sum_singleton]

theorem prefix_le (i : Nat) : prefixCost i ≤ 819 := by
  have split := congrArg List.sum (List.take_append_drop i slotCosts)
  simp only [List.sum_append, costs_total] at split
  change (slotCosts.take i).sum ≤ 819
  omega

/-- Counter conservation at each successful prefix of the actual installed native stage. -/
theorem reached_counter {Backend Provider : Type} (hashFn : StepHash Backend) (hash : Backend)
    (provider : block_definition.PublicTableProvider Provider) (builder : block_definition.StageDefinition Provider)
    (entries : Slice slot_step.Entry) (routes : routed_step.Routes) (proofs : Slice Proof)
    (stage : StageInputs) (P : BlockParams) (numbers : InstalledNumbers P)
    (loaded : StageBuilderData builder stage P) (entriesMatch : entries.val = shieldEntries)
    (proofCount : proofs.length = 23) (initial : Transcript) (start : accumulator.Accumulator)
    (seed : slots_loop.History) (i : Usize) (now : Transcript) (acc : accumulator.Accumulator)
    (history : slots_loop.History) (completed : Completed)
    (live : Reached (stageLoop hashFn hash provider builder entries routes proofs)
      initial start seed i now acc history completed) :
    now.counter.val = initial.counter.val + prefixCost i.val ∧ i.val ≤ 23 := by
  let program := stageLoop hashFn hash provider builder entries routes proofs
  have limits : ScheduleLimits program P := shieldLimits program P numbers entriesMatch proofCount
  induction live with
  | initial => simp [prefixCost]
  | @advance i next before after acc updated history past completed prior live advanced ih =>
    obtain ⟨inside, nextValue⟩ :=
      accepted_step_index program before after acc updated history past completed prior i next advanced
    have scheduled : i.val < program.entries.length := limits.length.symm ▸ inside
    have shield : i.val < shieldEntries.length := by
      simpa only [entriesMatch] using (show i.val < entries.val.length from scheduled)
    have inside23 : i.val < 23 := by
      simpa only [proofCount] using (show i.val < proofs.length from inside)
    have ordinal : program.entries.val[i.val].slot.val = i.val := limits.ordinal i.val scheduled
    have count (ending : Transcript) (newAcc : accumulator.Accumulator) (accepted : slot_step.Accepted)
        (records : alloc.vec.Vec (routed_step.Lane × routed_step.TermClaim))
        (run : atSlot program before acc history program.entries.val[i.val] program.proofs.val[i.val] =
          ok (.Ok (accepted, records), ending, newAcc)) :
        ending.counter.val = before.counter.val + slotCosts[i.val]'(by rw [costs_length]; exact inside23) := by
      have raw := routed_counter program before ending acc newAcc history program.entries.val[i.val]
        program.proofs.val[i.val] accepted records ((slotShape P i.val).1 + (slotShape P i.val).2.1)
        (by
          intro draws data built
          have shape := stage_definition_shape provider builder stage P loaded program.entries.val[i.val].slot
            (by rw [ordinal]; exact inside23) history draws data built
          rw [ordinal] at shape
          rw [shape.1, shape.2]) run
      have cost := entry_cost P numbers i.val shield
      have selected : program.entries.val[i.val] = shieldEntries[i.val]'shield := by
        simp only [program, stageLoop, entriesMatch]
      rw [selected, cost] at raw
      exact raw
    have transition := body_counter program before after acc updated history past completed prior i next
      (slotCosts[i.val]'(by rw [costs_length]; exact inside23)) inside scheduled count advanced
    have pref := prefix_step i.val (by rw [costs_length]; exact inside23)
    refine ⟨?_, by omega⟩
    rw [transition.1, pref, transition.2, ih.1]
    omega

/-- One starting bound supplies the provider theorem's counter condition at every reached call. -/
theorem initial_counter_room {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (provider : block_definition.PublicTableProvider public_table_provider.InstalledPublicTables)
    (builder : SlotVerify.InstalledPublic.InstalledStage)
    (entries : Slice slot_step.Entry) (routes : routed_step.Routes) (proofs : Slice Proof)
    (stage : StageInputs) (P : BlockParams) (numbers : InstalledNumbers P)
    (loaded : StageBuilderData builder stage P) (entriesMatch : entries.val = shieldEntries)
    (proofCount : proofs.length = 23) (initial : Transcript) (start : accumulator.Accumulator)
    (seed : slots_loop.History) (room : initial.counter.val + 819 ≤ U64.max) :
    SlotVerify.InstalledPublic.StageCounterRoom
      (stageLoop hashFn hash provider builder entries routes proofs) P initial start seed := by
  intro i now acc history completed inside live
  have consumed := (reached_counter hashFn hash provider builder entries routes proofs stage P numbers loaded
    entriesMatch proofCount initial start seed i now acc history completed live).1
  have shield : i.val < shieldEntries.length := by
    simpa only [entriesMatch] using (show i.val < entries.val.length from inside)
  have below : i.val < slotCosts.length := by rw [costs_length]; exact shield
  have current := entry_cost P numbers i.val shield
  have next := prefix_step i.val below
  have bound := prefix_le (i.val + 1)
  change now.counter.val + entries.val[i.val].draw_count.val + 1 +
    ((slotShape P i.val).1 + (slotShape P i.val).2.1) ≤ U64.max
  have selected : entries.val[i.val] = shieldEntries[i.val]'shield := by simp only [entriesMatch]
  rw [selected]
  omega

end SlotVerify.Counter

#print axioms SlotVerify.Counter.costs_total
#print axioms SlotVerify.Counter.entry_cost
#print axioms SlotVerify.Counter.prefix_step
#print axioms SlotVerify.Counter.prefix_le
#print axioms SlotVerify.Counter.reached_counter
#print axioms SlotVerify.Counter.initial_counter_room
