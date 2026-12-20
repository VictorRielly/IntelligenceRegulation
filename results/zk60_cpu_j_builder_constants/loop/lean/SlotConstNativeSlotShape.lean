import SlotConstAdapterFinal

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_ir_eval slot_ir_eval.table_builder
open ZK60.Exec ZK60.Exec.Block ZK60.Exec.Slot
open SlotIrEval (spec_success)
open alloc.vec (Vec)
open private vecMap_val verifierNode_view verifierTerm_view from SlotConstDefinitionData

private theorem adapted_ir (ordinal : U64) (shape : accumulator.SlotShape) (kind : accumulator.Kind)
    (result : definition.Definition) (fits : DefinitionIndicesFit result) :
    SlotIrEval.modelIr (definitionData ordinal shape kind result).core.ir = modelIr result := by
  simp only [definitionData, SlotIrEval.modelIr, modelIr, vecMap_val, List.map_map, Ir.mk.injEq]
  constructor
  · apply List.map_congr_left
    intro node member
    exact verifierNode_view node (fits.nodes node member)
  · apply List.map_congr_left
    intro term member
    exact verifierTerm_view term (fits.terms term member)

/-- A successful slot definition preserves the full ordered IR of the symbolic program. -/
theorem shipped_step_ir (stage : StageInputs) (ordinal : Usize) (scheduled : ordinal.val < 23)
    (hist : Hist) (draws : List Fp2) (inputs : Inputs) (buffer : Slice field.Fp2)
    (fields : InputFieldsMatch inputs stage.calibration hist)
    (drawn : DrawBufferMatches buffer hist ordinal.val draws) (canonical : HistCanon hist draws)
    (layout : table_adapter.StepLayout) (rows : LayoutModels layout.tables stage)
    (provider : Vec (Option (Vec field.Fp2))) (expected : PubTabs)
    (supplied : ProviderMatches provider.slice (expected ordinal.val hist draws) (shieldSlot stage ordinal.val).tabs)
    (slotEq : layout.ordinal.val = ordinal.val) (data : slot_step.DefinitionData)
    (ran : table_adapter.define_step ordinal layout inputs buffer provider = ok (.Ok data)) :
    SlotIrEval.modelIr data.core.ir = (shieldSlot stage ordinal.val).ir.map (Sym.eval hist ordinal.val draws) := by
  obtain ⟨chunks, reads, _⟩ := shippedRead_available stage ordinal scheduled
  obtain ⟨words, loaded, raw⟩ := shipped_slot_words ordinal scheduled chunks reads
  let ctx : EvaluationContext :=
    ⟨stage, words.deref, inputs, buffer, hist, ordinal.val, draws, fields, drawn, canonical⟩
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
      provider (expected ordinal.val hist draws) supplied
  have definedExactly :
      definition.define words.deref layout.tables inputs buffer provider = ok defined := ranDefinition
  cases defined with
  | Err reason =>
    cases reason with
    | MalformedTable => exact False.elim verified
    | ZeroBatchingChallenge =>
      simp [table_adapter.define_step, converted, matchesOrdinal, loaded, definedExactly,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ran
  | Ok result =>
    have fits := shippedDefinitionIndices_fit ctx result scheduled verified.2.ir
    have adapted := adapter_runs result layout fits
    have exactCore :
        table_adapter.define_step ordinal layout inputs buffer provider =
          ok (.Ok (definitionData layout.ordinal layout.shape layout.kind result)) := by
      simp [table_adapter.define_step, converted, matchesOrdinal, loaded, definedExactly, adapted,
        core.result.Result.Insts.CoreOpsTry.branch]
    rw [exactCore] at ran
    have equal := Result.ok_injective ran
    injection equal with same
    rw [← same, adapted_ir _ _ _ _ fits]
    exact verified.2.ir

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.shipped_step_ir
