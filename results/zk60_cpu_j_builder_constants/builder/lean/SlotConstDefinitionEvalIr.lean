import SlotConstDefinitionIrReader
import SlotConstDefinitionRelMap
import SlotConstNativeDefinition

set_option autoImplicit false
set_option Elab.async false
set_option linter.auxLemma false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec ZK60.Exec.Block ZK60.Exec.Slot

structure EvaluationContext where
  stage : StageInputs
  words : Slice U64
  inputs : Inputs
  buffer : Slice field.Fp2
  hist : Hist
  slot : Nat
  draws : List Fp2
  fields : InputFieldsMatch inputs stage.calibration hist
  drawn : DrawBufferMatches buffer hist slot draws
  canonical : HistCanon hist draws

def EvaluationContext.value (ctx : EvaluationContext) (symbol : Sym) : Fp2 :=
  symbol.eval ctx.hist ctx.slot ctx.draws

theorem map_eq_of_related {α β γ : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (view : List.Forall₂ R xs ys) (f : α → γ) (g : β → γ)
    (element : ∀ input expected, R input expected → f input = g expected) :
    xs.map f = ys.map g := by
  induction view with
  | nil => rfl
  | cons head tail ih => simp [element _ _ head, ih]

theorem expression_evaluates (ctx : EvaluationContext) (native : definition.Expression) (model : Sym)
    (valid : ExpressionModels ctx.stage.calibration ctx.words native model) :
    ∃ value, definition.evaluate_expression ctx.words native ctx.inputs ctx.buffer = ok (.Ok value) ∧
      toWord value = ctx.value model := by
  exact ⟨fromWord (ctx.value model),
    evaluate_expression_checked ctx.words native ctx.inputs ctx.buffer ctx.stage.calibration ctx.hist ctx.slot
      ctx.draws ctx.fields ctx.drawn ctx.canonical valid.1 model valid.2, toWord_fromWord _⟩

private theorem factor_evaluated (factor : definition.FactorRef) (expected : Factor)
    (matchesModel : FactorModels factor expected) : modelFactor factor = expected := by
  cases factor <;> cases expected <;> simp_all [FactorModels, modelFactor]

macro "use_native_plain_map " nativeLoop:ident nativeBody:ident " from " trace:term : tactic =>
  `(tactic| (
    unfold $nativeLoop
    refine (congrArg (fun body => Aeneas.Std.loop body _) ?_).trans $trace
    funext state
    rcases state with ⟨out, index⟩
    unfold $nativeBody plainMapBody
    rfl))

macro "use_native_checked_map " nativeLoop:ident nativeBody:ident " from " trace:term : tactic =>
  `(tactic| (
    unfold $nativeLoop
    refine (congrArg (fun body => Aeneas.Std.loop body _) ?_).trans $trace
    funext state
    rcases state with ⟨out, index, failure⟩
    unfold $nativeBody checkedMapBody
    unfold_generated_matches
    rfl))

def modelSummand (term : definition.Summand field.Fp2) : SubTerm Fp2 :=
  ⟨toWord term.coefficient, term.factors.val.map modelFactor⟩

theorem summand_evaluates (ctx : EvaluationContext) (native : definition.Summand definition.Expression)
    (model : SubTerm Sym) (valid : SummandModels ctx.stage.calibration ctx.words native model) :
    ∃ value, definition.evaluate_summand ctx.words native ctx.inputs ctx.buffer = ok (.Ok value) ∧
      modelSummand value = model.map ctx.value := by
  obtain ⟨coef, evaluated, sameCoef⟩ := expression_evaluates ctx native.coefficient model.coef valid.1
  obtain ⟨factors, ran, folded⟩ := plainMap_run native.factors id
  have copied : definition.evaluate_summand_loop native.factors
      (alloc.vec.Vec.with_capacity definition.FactorRef (alloc.vec.Vec.len native.factors)) 0#usize =
      ok factors := by
    use_native_plain_map definition.evaluate_summand_loop definition.evaluate_summand_loop.body from ran
  have same : factors.val.map modelFactor = model.factors := by
    simpa [folded] using map_eq_of_related valid.2 modelFactor id factor_evaluated
  refine ⟨⟨coef, factors⟩, by simp [definition.evaluate_summand, evaluated, copied], ?_⟩
  simp [modelSummand, SubTerm.map, sameCoef, same]

def AffineEntryModels (ctx : EvaluationContext) (native : definition.Expression × Usize)
    (model : Sym × Nat) : Prop :=
  ExpressionModels ctx.stage.calibration ctx.words native.1 model.1 ∧ native.2.val = model.2

def evaluatedAffineEntry (entry : field.Fp2 × Usize) : Fp2 × Nat := (toWord entry.1, entry.2.val)

theorem affine_entry_evaluates (ctx : EvaluationContext) (native : definition.Expression × Usize)
    (model : Sym × Nat) (valid : AffineEntryModels ctx native model) :
    ∃ value, definition.evaluate_affine_entry ctx.words native ctx.inputs ctx.buffer = ok (.Ok value) ∧
      evaluatedAffineEntry value = (ctx.value model.1, model.2) := by
  obtain ⟨value, evaluated, sameValue⟩ := expression_evaluates ctx native.1 model.1 valid.1
  refine ⟨(value, native.2), ?_, by simp [evaluatedAffineEntry, sameValue, valid.2]⟩
  rcases native with ⟨expr, table⟩
  exact by simp [definition.evaluate_affine_entry, evaluated]

theorem node_evaluates (ctx : EvaluationContext) (native : definition.Node definition.Expression)
    (model : Body Sym) (valid : NodeModels ctx.stage.calibration ctx.words native model) :
    ∃ value, definition.evaluate_node ctx.words native ctx.inputs ctx.buffer = ok (.Ok value) ∧
      modelNode value = model.map ctx.value := by
  cases native with
  | Affine constant entries =>
    cases model with
    | sum => exact False.elim valid
    | affine symbolicConstant symbolicEntries =>
      obtain ⟨coef, evaluated, sameCoef⟩ := expression_evaluates ctx constant symbolicConstant valid.1
      obtain ⟨converted, ran, related⟩ := checkedMap_rel entries
        (fun entry => definition.evaluate_affine_entry ctx.words entry ctx.inputs ctx.buffer)
        (AffineEntryModels ctx) (fun native model => evaluatedAffineEntry native = (ctx.value model.1, model.2))
        (affine_entry_evaluates ctx) symbolicEntries valid.2
      have reads : definition.evaluate_node_loop0 ctx.words entries ctx.inputs ctx.buffer
          (alloc.vec.Vec.with_capacity (field.Fp2 × Usize) (alloc.vec.Vec.len entries)) 0#usize none =
          ok (converted, none) := by
        use_native_checked_map definition.evaluate_node_loop0 definition.evaluate_node_loop0.body from ran
      have values := map_eq_of_related related evaluatedAffineEntry
        (fun pair => (ctx.value pair.1, pair.2)) (fun _ _ eq => eq)
      exact ⟨.Affine coef converted, by simp [definition.evaluate_node, evaluated, reads],
        by
          change Body.affine (toWord coef) (converted.val.map evaluatedAffineEntry) =
            Body.affine (ctx.value symbolicConstant)
              (symbolicEntries.map fun pair => (ctx.value pair.1, pair.2))
          rw [sameCoef, values]⟩
  | Sum terms =>
    cases model with
    | affine => exact False.elim valid
    | sum symbolicTerms =>
      obtain ⟨converted, ran, related⟩ := checkedMap_rel terms
        (fun term => definition.evaluate_summand ctx.words term ctx.inputs ctx.buffer)
        (SummandModels ctx.stage.calibration ctx.words)
        (fun native model => modelSummand native = model.map ctx.value)
        (summand_evaluates ctx) symbolicTerms valid
      have reads : definition.evaluate_node_loop1 ctx.words terms ctx.inputs ctx.buffer
          (alloc.vec.Vec.with_capacity (definition.Summand field.Fp2) (alloc.vec.Vec.len terms))
          0#usize none = ok (converted, none) := by
        use_native_checked_map definition.evaluate_node_loop1 definition.evaluate_node_loop1.body from ran
      have values := map_eq_of_related related modelSummand (SubTerm.map ctx.value) (fun _ _ eq => eq)
      exact ⟨.Sum converted, by simp [definition.evaluate_node, reads],
        by
          change Body.sum (converted.val.map modelSummand) =
            Body.sum (symbolicTerms.map (SubTerm.map ctx.value))
          rw [values]⟩

theorem term_evaluates (ctx : EvaluationContext) (native : definition.Term definition.Expression)
    (model : Term Sym) (valid : TermModels ctx.stage.calibration ctx.words native model) :
    ∃ value, definition.evaluate_term ctx.words native ctx.inputs ctx.buffer = ok (.Ok value) ∧
      modelTerm value = model.map ctx.value := by
  obtain ⟨coef, evaluated, sameCoef⟩ := expression_evaluates ctx native.coefficient model.coef valid.1
  obtain ⟨wrapper, ranWrapper, wrapperValues⟩ := plainMap_run native.wrapper id
  obtain ⟨factors, ranFactors, factorValues⟩ := plainMap_run native.factors id
  have readsWrapper : definition.evaluate_term_loop0 native.wrapper
      (alloc.vec.Vec.with_capacity Usize (alloc.vec.Vec.len native.wrapper)) 0#usize = ok wrapper := by
    use_native_plain_map definition.evaluate_term_loop0 definition.evaluate_term_loop0.body from ranWrapper
  have readsFactors : definition.evaluate_term_loop1 native.factors
      (alloc.vec.Vec.with_capacity definition.FactorRef (alloc.vec.Vec.len native.factors)) 0#usize = ok factors := by
    use_native_plain_map definition.evaluate_term_loop1 definition.evaluate_term_loop1.body from ranFactors
  have sameWrapper : wrapper.val.map UScalar.val = model.wrapper := by
    simpa [wrapperValues] using map_eq_of_related valid.2.1 UScalar.val id (fun _ _ eq => eq)
  have sameFactors : factors.val.map modelFactor = model.inner := by
    simpa [factorValues] using map_eq_of_related valid.2.2 modelFactor id factor_evaluated
  exact ⟨⟨coef, wrapper, factors⟩, by simp [definition.evaluate_term, evaluated, readsWrapper, readsFactors],
    by simp [modelTerm, Term.map, sameCoef, sameWrapper, sameFactors]⟩

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.expression_evaluates
#print axioms SlotVerify.TableBuilder.Native.summand_evaluates
#print axioms SlotVerify.TableBuilder.Native.node_evaluates
#print axioms SlotVerify.TableBuilder.Native.term_evaluates
