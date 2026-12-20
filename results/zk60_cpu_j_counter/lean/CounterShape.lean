import SlotConstStageBuilder
import SlotConstHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

namespace SlotVerify.Counter

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec.Block
open SlotVerify.TableBuilder (StageInputs)
open SlotVerify.TableBuilder.Native (StageBuilderData)
open SlotVerify.Accumulate (modelShape vec_read)
open private bind_return from SlotConstHistory

theorem adapt_shape (definition : table_builder.definition.Definition) (layout : table_adapter.StepLayout)
    (data : slot_step.DefinitionData) (run : table_adapter.adapt definition layout = ok (.Ok data)) :
    data.core.main_rounds = layout.shape.main ∧ data.core.extension_rounds = layout.shape.extension := by
  unfold table_adapter.adapt at run
  obtain ⟨fits, _, run⟩ := bind_return run
  split at run
  · obtain ⟨tableIter, _, run⟩ := bind_return run
    obtain ⟨⟨tables, privateTables⟩, _, run⟩ := bind_return run
    obtain ⟨nodeIter, _, run⟩ := bind_return run
    obtain ⟨nodes, _, run⟩ := bind_return run
    obtain ⟨termIter, _, run⟩ := bind_return run
    obtain ⟨terms, _, run⟩ := bind_return run
    have same := Result.ok_injective run
    injection same with exactData
    exact ⟨(congrArg (fun d : slot_step.DefinitionData => d.core.main_rounds) exactData).symm,
      (congrArg (fun d : slot_step.DefinitionData => d.core.extension_rounds) exactData).symm⟩
  · have impossible := Result.ok_injective run
    cases impossible

theorem define_step_shape (slot : Usize) (layout : table_adapter.StepLayout)
    (inputs : table_builder.Inputs) (draws : Slice field.Fp2)
    (provided : alloc.vec.Vec (Option (alloc.vec.Vec field.Fp2))) (data : slot_step.DefinitionData)
    (run : table_adapter.define_step slot layout inputs draws provided = ok (.Ok data)) :
    data.core.main_rounds = layout.shape.main ∧ data.core.extension_rounds = layout.shape.extension := by
  simp only [table_adapter.define_step, lift, bind_ok] at run
  split at run
  · have impossible := Result.ok_injective run
    cases impossible
  · obtain ⟨words, _, run⟩ := bind_return run
    cases words with
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok words =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨definition, _, run⟩ := bind_return run
      cases definition with
      | Err reason =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok definition =>
        simp only [bind_ok] at run
        exact adapt_shape definition layout data run

/-- The native builder itself fixes the round counts, independently of table contents. -/
theorem stage_definition_shape {Provider : Type} (provider : block_definition.PublicTableProvider Provider)
    (builder : block_definition.StageDefinition Provider) (stage : StageInputs) (P : BlockParams)
    (loaded : StageBuilderData builder stage P) (slot : Usize) (inside : slot.val < 23)
    (history : slots_loop.History) (draws : Slice field.Fp2) (data : slot_step.DefinitionData)
    (run : (block_definition.StageDefinition.Insts.Slot_ir_evalSlots_loopBlockDefinitionBuilder provider).define
      builder slot history draws = ok (.Ok data)) :
    data.core.main_rounds.val = (slotShape P slot.val).1 ∧
      data.core.extension_rounds.val = (slotShape P slot.val).2.1 := by
  have readable : slot.val < builder.slots.val.length := loaded.slots ▸ inside
  have openSlot : ¬ slot ≥ builder.slots.len := by
    change ¬ builder.slots.len.val ≤ slot.val
    exact Nat.not_le.mpr readable
  have selected := vec_read builder.slots slot readable
  change block_definition.StageDefinition.Insts.Slot_ir_evalSlots_loopBlockDefinitionBuilder.define
    provider builder slot history draws = _ at run
  simp only [block_definition.StageDefinition.Insts.Slot_ir_evalSlots_loopBlockDefinitionBuilder.define,
    openSlot, ↓reduceIte] at run
  obtain ⟨buffer, _, run⟩ := bind_return run
  cases buffer with
  | Err reason =>
    cases reason <;> simp at run
  | Ok buffer =>
    simp only [selected, lift, bind_ok] at run
    obtain ⟨tables, _, run⟩ := bind_return run
    obtain ⟨definition, built, run⟩ := bind_return run
    cases definition with
    | Err reason => cases reason <;> simp at run
    | Ok definition =>
      have same := Result.ok_injective run
      injection same with exactData
      subst definition
      have geometry := define_step_shape slot _ _ buffer.deref tables data built
      have pinned := (loaded.geometry slot.val readable).1
      have main := congrArg Prod.fst pinned
      have extension := congrArg (fun shape => shape.2.1) pinned
      change builder.slots.val[slot.val].1.main.val = (slotShape P slot.val).1 at main
      change builder.slots.val[slot.val].1.extension.val = (slotShape P slot.val).2.1 at extension
      exact ⟨(congrArg UScalar.val geometry.1).trans main,
        (congrArg UScalar.val geometry.2).trans extension⟩

end SlotVerify.Counter

#print axioms SlotVerify.Counter.adapt_shape
#print axioms SlotVerify.Counter.define_step_shape
#print axioms SlotVerify.Counter.stage_definition_shape
