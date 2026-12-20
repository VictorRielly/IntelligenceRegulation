import SlotConstNativeDrawBuffer
import SlotConstNativeSlotShape

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_ir_eval slot_ir_eval.table_builder
open ZK60.Exec.Block
open SlotIrEval (spec_success toWord)
open SlotVerify.Accumulate (modelShape modelKind vec_read)
open SlotVerify.Ordered (modelHistory)
open SlotVerify.Whole (DefinitionMatches modelDefinition)
open alloc.vec (Vec)

structure StageBuilderData {Provider : Type} (builder : block_definition.StageDefinition Provider)
    (stage : StageInputs) (P : BlockParams) : Prop where
  cnA : builder.cn_a.val = stage.calibration.cnA
  cnM : builder.cn_m.val = stage.calibration.cnM
  cnARange : 1 ≤ stage.calibration.cnA ∧ stage.calibration.cnA ≤ 2 ^ 20
  cnMRange : 1 ≤ stage.calibration.cnM ∧ stage.calibration.cnM ≤ 2 ^ 20
  rows : LayoutModels builder.rows stage
  slots : builder.slots.val.length = 23
  geometry : ∀ slot (inside : slot < builder.slots.val.length),
    modelShape builder.slots.val[slot].1 = slotShape P slot ∧
    modelKind builder.slots.val[slot].2 = P.kind slot

/-- The public provider supplies just the indices read on the current history and draws. -/
def StageProviderCall {Provider : Type} (provider : block_definition.PublicTableProvider Provider)
    (state : Provider) (stage : StageInputs) (expected : PubTabs)
    (slot : Usize) (history : slots_loop.History) (draws : Slice field.Fp2) : Prop :=
  ∃ tables, provider.tables state slot history draws = ok tables ∧
    ProviderMatches tables.slice (expected slot.val (modelHistory history) (draws.val.map toWord))
      (shieldSlot stage slot.val).tabs

def blockDefinitionFailure (code : U32) : String :=
  if code = block_definition.ZERO_BATCHING_CHALLENGE then "zero batching challenge; discard attempt"
  else "malformed slot table"

private def encodeDefinitionResult :
    core.result.Result slot_step.DefinitionData definition.BuildError →
      core.result.Result slot_step.DefinitionData U32
  | .Ok data => .Ok data
  | .Err .MalformedTable => .Err block_definition.MALFORMED_TABLE
  | .Err .ZeroBatchingChallenge => .Err block_definition.ZERO_BATCHING_CHALLENGE

private theorem encodeDefinitionResult_exact (result : core.result.Result slot_step.DefinitionData definition.BuildError) :
    modelDefinition blockDefinitionFailure (encodeDefinitionResult result) = stepDefinitionModel result := by
  cases result with
  | Ok data => rfl
  | Err reason =>
    cases reason with
    | MalformedTable =>
      have distinct : block_definition.MALFORMED_TABLE ≠ block_definition.ZERO_BATCHING_CHALLENGE := by
        rw [block_definition.MALFORMED_TABLE, block_definition.ZERO_BATCHING_CHALLENGE]
        decide +kernel
      simp [encodeDefinitionResult, modelDefinition, stepDefinitionModel, blockDefinitionFailure, distinct]
    | ZeroBatchingChallenge =>
      simp [encodeDefinitionResult, modelDefinition, stepDefinitionModel, blockDefinitionFailure]

/-- The extracted trait implementation uses the native draw buffer and the checked slot entry. -/
theorem native_stage_definition_matches {Provider : Type}
    (provider : block_definition.PublicTableProvider Provider) (builder : block_definition.StageDefinition Provider)
    (P : BlockParams) (stage : StageInputs) (stageData : StageBuilderData builder stage P)
    (slot : Usize) (scheduled : slot.val < 23)
    (history : slots_loop.History) (draws : Slice field.Fp2)
    (pastCount : history.draws.val.length ≤ slot.val) (past : ∀ row ∈ history.draws.val, row.val.length ≤ 64)
    (current : draws.val.length ≤ 64) (canonical : HistCanon (modelHistory history) (draws.val.map toWord))
    (expected : PubTabs) (source : StageProviderCall provider builder.provider stage expected slot history draws)
    (installed : P.define = defineS (stageProgram stage) expected) :
    ∃ result,
      (block_definition.StageDefinition.Insts.Slot_ir_evalSlots_loopBlockDefinitionBuilder provider).define
        builder slot history draws = ok result ∧
      DefinitionMatches P slot.val (modelHistory history) (draws.val.map toWord)
        (modelDefinition blockDefinitionFailure result) ∧
      ∀ data, result = .Ok data →
        SlotIrEval.modelIr data.core.ir =
          (shieldSlot stage slot.val).ir.map (Sym.eval (modelHistory history) slot.val (draws.val.map toWord)) := by
  obtain ⟨buffer, buffered, drawn⟩ := native_draw_buffer_matches slot history draws scheduled pastCount past current
  obtain ⟨tables, supplied, publicValues⟩ := source
  have inside : slot.val < builder.slots.val.length := stageData.slots ▸ scheduled
  have openSlot : ¬ slot ≥ alloc.vec.Vec.len builder.slots := by
    change ¬ (alloc.vec.Vec.len builder.slots).val ≤ slot.val
    simpa using Nat.not_le.mpr inside
  have fitOrdinal : slot.val ≤ UScalar.max .U64 := by
    have limit : 23 ≤ UScalar.max .U64 := by
      rw [UScalar.max_UScalarTy_U64_eq]
      simp [U64.max, U64.numBits, UScalarTy.numBits]
    omega
  obtain ⟨ordinal, converted, slotEq⟩ := spec_success (UScalar.cast_inBounds_spec .U64 slot fitOrdinal)
  let geometry := builder.slots.val[slot.val]
  have select : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (accumulator.SlotShape × accumulator.Kind)) builder.slots slot = ok geometry :=
    vec_read builder.slots slot inside
  let layout : table_adapter.StepLayout := ⟨builder.rows, ordinal, geometry.1, geometry.2⟩
  let inputs : Inputs := ⟨history.alpha, history.beta, history.gamma, builder.cn_a, builder.cn_m⟩
  have fields : InputFieldsMatch inputs stage.calibration (modelHistory history) :=
    ⟨rfl, rfl, rfl, stageData.cnA, stageData.cnM, stageData.cnARange, stageData.cnMRange⟩
  have ⟨shapeEq, kindEq⟩ := stageData.geometry slot.val inside
  obtain ⟨result, ran, matched⟩ :=
    shipped_step_definition_matches P stage slot scheduled (modelHistory history) (draws.val.map toWord)
      inputs buffer.deref fields drawn canonical layout stageData.rows tables expected expected publicValues
      (fun _ _ => rfl) installed slotEq shapeEq kindEq
  refine ⟨encodeDefinitionResult result, ?_, by simpa only [encodeDefinitionResult_exact] using matched, ?_⟩
  · change block_definition.StageDefinition.Insts.Slot_ir_evalSlots_loopBlockDefinitionBuilder.define
      provider builder slot history draws = _
    have didCast : lift (UScalar.cast .U64 slot) = ok ordinal := converted
    simp only [block_definition.StageDefinition.Insts.Slot_ir_evalSlots_loopBlockDefinitionBuilder.define,
      openSlot, ↓reduceIte, buffered, bind_ok, select, didCast, supplied]
    change Aeneas.Std.bind (table_adapter.define_step slot layout inputs buffer.deref tables) _ = _
    rw [ran, bind_ok]
    cases result with
    | Ok data => rfl
    | Err reason => cases reason <;> rfl
  · intro data successful
    cases result with
    | Err reason => cases reason <;> cases successful
    | Ok got =>
      have same : got = data := by injection successful
      subst got
      exact shipped_step_ir stage slot scheduled _ _ inputs buffer.deref fields drawn canonical layout
        stageData.rows tables expected publicValues slotEq data ran

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.native_stage_definition_matches
