import SourceSplitStep

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace ClaimSource

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open private splitDyadic from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
open SlotIrEval (toWord)

private theorem native_split_stop (layout : batch_claims.ClaimLayout) (part : accumulator.Part)
    (evaluation : Bool) (length i : Usize) (before : alloc.vec.Vec batch_claims.ClaimTerm)
    (ended : length.val ≤ i.val) :
    source_prepare.split_data_part_loop layout part evaluation length before i = ok before := by
  have inactive : ¬ i < length := Nat.not_lt.mpr ended
  have stop : source_prepare.split_data_part_loop.body layout part evaluation length before i = ok (done before) := by
    simp [source_prepare.split_data_part_loop.body, inactive]
  unfold source_prepare.split_data_part_loop
  rw [loop]
  dsimp only
  rw [stop, bind_ok]

/-- Every emitted dyadic piece is in the same order as the model's splitter. -/
theorem native_split_loop (g : SourceLayout) (layout : batch_claims.ClaimLayout) (part : accumulator.Part)
    (evaluation : Bool) (length : Usize) (input : SplitInput g layout part evaluation length) :
    ∀ fuel (i : Usize) (before : alloc.vec.Vec batch_claims.ClaimTerm),
      length.val ≤ i.val + fuel → before.val.length + (length.val - i.val) ≤ Usize.max →
      ∃ after, source_prepare.split_data_part_loop layout part evaluation length before i = ok after ∧
        after.val.map ClaimBind.sourceTerm = before.val.map ClaimBind.sourceTerm ++
          splitDyadic g part.offset.val part.log_size.val (toWord part.coefficient)
            (if evaluation then some (part.point.val.map toWord) else none) fuel i.val := by
  intro fuel
  induction fuel with
  | zero =>
    intro i before bound _
    have ended : length.val ≤ i.val := by omega
    exact ⟨before, native_split_stop layout part evaluation length i before ended, by simp [splitDyadic]⟩
  | succ fuel ih =>
    intro i before bound room
    by_cases live : i.val < length.val
    · have canPush : before.val.length < Usize.max := by omega
      obtain ⟨updated, next, step, ordinal, nextBound, terms, count⟩ :=
        native_split_step g layout part evaluation length i before input live canPush
      let chunk := chunkExponent g.packedLog (length.val - i.val) i.val (part.offset.val + i.val)
      have later : next.val ≥ i.val + 1 := by
        have positive := Nat.one_le_two_pow (n := chunk)
        change next.val = i.val + 2 ^ chunk at ordinal
        omega
      have afterRoom : updated.val.length + (length.val - next.val) ≤ Usize.max := by rw [count]; omega
      obtain ⟨after, tailRun, tailView⟩ := ih next updated (by omega) afterRoom
      refine ⟨after, ?_, ?_⟩
      · unfold source_prepare.split_data_part_loop
        rw [loop]
        dsimp only
        rw [step, bind_ok]
        exact tailRun
      · have liveModel : i.val < 2 ^ part.log_size.val := input.cubeLength ▸ live
        have modelStep := split_model_step g part.offset.val part.log_size.val (toWord part.coefficient)
          (if evaluation then some (part.point.val.map toWord) else none) fuel i.val liveModel
        rw [tailView, terms, List.append_assoc, List.singleton_append, modelStep, ordinal, input.cubeLength]
    · have ended : length.val ≤ i.val := Nat.le_of_not_gt live
      refine ⟨before, native_split_stop layout part evaluation length i before ended, ?_⟩
      rw [split_model_done _ _ _ _ _ _ _ (input.cubeLength ▸ ended), List.append_nil]

end ClaimSource

#print axioms ClaimSource.native_split_loop
