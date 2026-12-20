import SlotConstAdapterStep
import SlotConstAdapterLoad
import SlotConstDefinitionShipped
import SlotConstDefinitionIndexBounds
import SlotConstHistory

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_ir_eval slot_ir_eval.table_builder
open ZK60.Exec ZK60.Exec.Block
open alloc.vec (Vec)
open SlotIrEval (spec_success)
open SlotVerify.Whole (DefinitionMatches DefinitionData)

def stepDefinitionModel : core.result.Result DefinitionData definition.BuildError → Except String DefinitionData
  | .Ok data => .ok data
  | .Err .ZeroBatchingChallenge => .error "zero batching challenge; discard attempt"
  | .Err .MalformedTable => .error "malformed slot table"

/-- The Rust slot-number entry point loads the installed chunks itself.
The adapter consumes the same validated program as the block model. -/
theorem shipped_step_definition_matches (P : BlockParams) (stage : StageInputs)
    (ordinal : Usize) (scheduled : ordinal.val < 23)
    (hist : Hist) (draws : List Fp2) (inputs : Inputs) (buffer : Slice field.Fp2)
    (fields : InputFieldsMatch inputs stage.calibration hist)
    (drawn : DrawBufferMatches buffer hist ordinal.val draws)
    (canonical : HistCanon hist draws)
    (layout : table_adapter.StepLayout) (rows : LayoutModels layout.tables stage)
    (provider : Vec (Option (Vec field.Fp2))) (provided expected : PubTabs)
    (supplied : ProviderMatches provider.slice (provided ordinal.val hist draws)
      (shieldSlot stage ordinal.val).tabs)
    (publicAgree : PublicTablesAgree stage ordinal.val hist draws provided expected)
    (installed : P.define = defineS (stageProgram stage) expected)
    (slotEq : layout.ordinal.val = ordinal.val)
    (shapeEq : SlotVerify.Accumulate.modelShape layout.shape = slotShape P ordinal.val)
    (kindEq : SlotVerify.Accumulate.modelKind layout.kind = P.kind ordinal.val) :
    ∃ result, table_adapter.define_step ordinal layout inputs buffer provider = ok result ∧
      DefinitionMatches P ordinal.val hist draws (stepDefinitionModel result) := by
  obtain ⟨chunks, reads, _⟩ := shippedRead_available stage ordinal scheduled
  obtain ⟨words, loaded, raw⟩ := shipped_slot_words ordinal scheduled chunks reads
  let ctx : EvaluationContext :=
    ⟨stage, alloc.vec.Vec.deref words, inputs, buffer, hist, ordinal.val, draws, fields, drawn, canonical⟩
  have sameWords : ctx.words.val = chunks.flatMap (·.val) := by simpa [ctx, alloc.vec.Vec.deref] using raw
  have fitOrdinal : ordinal.val ≤ UScalar.max .U64 := by
    have limit : 23 ≤ UScalar.max .U64 := by
      rw [UScalar.max_UScalarTy_U64_eq]
      simp [U64.max, U64.numBits, UScalarTy.numBits]
    omega
  obtain ⟨nativeOrdinal, converted, preserves⟩ := spec_success (UScalar.cast_inBounds_spec .U64 ordinal fitOrdinal)
  have matchesOrdinal : nativeOrdinal = layout.ordinal :=
    UScalar.eq_of_val_eq (preserves.trans slotEq.symm)
  obtain ⟨defined, ranDefinition, verified⟩ :=
    shippedDefine_models ctx layout.tables rows ordinal rfl scheduled chunks reads sameWords
      provider (provided ordinal.val hist draws) supplied
  have ran : definition.define (alloc.vec.Vec.deref words) layout.tables inputs buffer provider = ok defined :=
    ranDefinition
  cases defined with
  | Err reason =>
    cases reason with
    | MalformedTable => exact False.elim verified
    | ZeroBatchingChallenge =>
      exact ⟨.Err .ZeroBatchingChallenge, by
        simp [table_adapter.define_step, converted, matchesOrdinal, loaded, ran,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
        zero_definition_matches P ctx expected installed verified⟩
  | Ok result =>
    have fits := shippedDefinitionIndices_fit ctx result scheduled verified.2.ir
    have adapted := adapter_runs result layout fits
    exact ⟨.Ok (definitionData layout.ordinal layout.shape layout.kind result),
      by simp [table_adapter.define_step, converted, matchesOrdinal, loaded, ran, adapted,
        core.result.Result.Insts.CoreOpsTry.branch],
      built_data_matches P ctx provided expected result verified.2 layout.ordinal layout.shape layout.kind
        fits slotEq shapeEq kindEq installed publicAgree verified.1⟩

/-- At a reached loop step, the header premise and the native draw
operation supply the canonicality needed by the table evaluator. -/
theorem reached_step_definition_matches {Backend Builder : Type}
    (run : SlotVerify.Ordered.Program Backend Builder)
    (initial : Transcript) (start : accumulator.Accumulator) (seed : slots_loop.History)
    (header : SlotVerify.Ordered.HeaderCanonical seed) (empty : seed.draws.val = [])
    (ordinal : Usize) (scheduled : ordinal.val < 23) (now : Transcript)
    (acc : accumulator.Accumulator) (history : slots_loop.History) (completed : SlotVerify.Ordered.Completed)
    (reached : SlotVerify.Ordered.Reached run initial start seed ordinal now acc history completed)
    (count : Usize) (draws : Vec field.Fp2) (afterDraws : Transcript)
    (drawRun : slot_step.definition_draws run.hashFn now run.hash count = ok (draws, afterDraws))
    (P : BlockParams) (stage : StageInputs) (inputs : Inputs) (buffer : Slice field.Fp2)
    (fields : InputFieldsMatch inputs stage.calibration (SlotVerify.Ordered.modelHistory history))
    (drawn : DrawBufferMatches buffer (SlotVerify.Ordered.modelHistory history) ordinal.val (draws.val.map SlotIrEval.toWord))
    (layout : table_adapter.StepLayout) (rows : LayoutModels layout.tables stage)
    (provider : Vec (Option (Vec field.Fp2))) (provided expected : PubTabs)
    (supplied : ProviderMatches provider.slice
      (provided ordinal.val (SlotVerify.Ordered.modelHistory history) (draws.val.map SlotIrEval.toWord))
      (shieldSlot stage ordinal.val).tabs)
    (publicAgree : PublicTablesAgree stage ordinal.val (SlotVerify.Ordered.modelHistory history)
      (draws.val.map SlotIrEval.toWord) provided expected)
    (installed : P.define = defineS (stageProgram stage) expected)
    (slotEq : layout.ordinal.val = ordinal.val)
    (shapeEq : SlotVerify.Accumulate.modelShape layout.shape = slotShape P ordinal.val)
    (kindEq : SlotVerify.Accumulate.modelKind layout.kind = P.kind ordinal.val) :
    ∃ result, table_adapter.define_step ordinal layout inputs buffer provider = ok result ∧
      DefinitionMatches P ordinal.val (SlotVerify.Ordered.modelHistory history)
        (draws.val.map SlotIrEval.toWord) (stepDefinitionModel result) := by
  have oldCanonical := SlotVerify.Ordered.reached_history_canonical run initial start seed header empty
    ordinal now acc history completed reached
  have drawsCanonical := SlotVerify.Ordered.definition_draws_canonical run.hashFn run.hash now count draws
    afterDraws drawRun
  have canonical := SlotVerify.Ordered.histCanon_of_draws history (draws.val.map SlotIrEval.toWord)
    oldCanonical drawsCanonical
  exact shipped_step_definition_matches P stage ordinal scheduled _ _ inputs buffer fields drawn
    canonical layout rows provider provided expected supplied publicAgree installed slotEq shapeEq kindEq

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.shipped_step_definition_matches

#print axioms SlotVerify.TableBuilder.Native.reached_step_definition_matches
