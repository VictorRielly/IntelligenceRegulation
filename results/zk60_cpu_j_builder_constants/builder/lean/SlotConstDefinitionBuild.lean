import SlotConstDefinitionDecode
import SlotConstDefinitionGuard
import SlotConstDefinitionEvalTables

set_option autoImplicit false
set_option Elab.async false
set_option linter.auxLemma false
set_option maxHeartbeats 900000

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec ZK60.Exec.Block ZK60.Exec.Slot

def EvaluationContext.zeroChallenge (ctx : EvaluationContext) (program : SlotS) : Bool :=
  program.nonzero.any (fun expr => (ctx.value expr).isZero)

structure EvaluatedBodyModels (ctx : EvaluationContext) (runtime : definition.Body field.Fp2)
    (program : SlotS) : Prop where
  tables : List.Forall₂ (EvaluatedTableModels ctx) runtime.tables.val program.tabs
  nodes : runtime.nodes.val.map modelNode = program.ir.nodes.map (Body.map ctx.value)
  terms : runtime.terms.val.map modelTerm = program.ir.terms.map (Term.map ctx.value)
  hosted : runtime.hosted.val.map (fun (index, value) => (index.val, toWord value)) =
    program.hosted.map (fun (index, symbol) => (index, ctx.value symbol))

private theorem related_element {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (relation : List.Forall₂ R xs ys) (operand : α) (member : operand ∈ xs) :
    ∃ partner ∈ ys, R operand partner := by
  induction relation with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with same | inside
    · subst operand
      exact ⟨_, List.mem_cons_self, head⟩
    · obtain ⟨partner, found, paired⟩ := ih inside
      exact ⟨partner, List.mem_cons_of_mem _ found, paired⟩

theorem template_zero_evaluates (ctx : EvaluationContext) (template : definition.Template) (program : SlotS)
    (paired : List.Forall₂ (ExpressionModels ctx.stage.calibration ctx.words)
      template.nonzero.val program.nonzero) :
    definition.check_template ctx.words template ctx.inputs ctx.buffer =
      ok (if ctx.zeroChallenge program then .Err definition.BuildError.ZeroBatchingChallenge else .Ok ()) := by
  let readSymbol := fun expr : definition.Expression =>
    (checkedProgram ctx.stage.calibration (expr.end.val - expr.start.val)
      ((expressionWords ctx.words expr).map UScalar.val) []).getD Sym.zero
  let interpret := fun expr => fromWord (ctx.value (readSymbol expr))
  have symbolEq : ∀ native symbolic, ExpressionModels ctx.stage.calibration ctx.words native symbolic →
      readSymbol native = symbolic := by
    intro native symbolic valid
    simp [readSymbol, valid.2]
  have evaluates : ∀ expr ∈ template.nonzero.val,
      definition.evaluate_expression ctx.words expr ctx.inputs ctx.buffer = ok (.Ok (interpret expr)) := by
    intro expr belongs
    obtain ⟨symbolic, _, valid⟩ := related_element paired expr belongs
    have ran := evaluate_expression_checked ctx.words expr ctx.inputs ctx.buffer ctx.stage.calibration
      ctx.hist ctx.slot ctx.draws ctx.fields ctx.drawn ctx.canonical valid.1 symbolic valid.2
    simpa [interpret, symbolEq _ _ valid, EvaluationContext.value] using ran
  have mapped : template.nonzero.val.map (toWord ∘ interpret) = program.nonzero.map ctx.value := by
    apply map_eq_of_related paired
    intro native symbolic valid
    simp [interpret, symbolEq _ _ valid]
  rw [check_template_run ctx.words template ctx.inputs ctx.buffer interpret evaluates, mapped]
  simp [EvaluationContext.zeroChallenge, List.any_map, Function.comp_def]

def HostedModels (ctx : EvaluationContext) (native : Usize × definition.Expression)
    (symbolic : Nat × Sym) : Prop :=
  native.1.val = symbolic.1 ∧ ExpressionModels ctx.stage.calibration ctx.words native.2 symbolic.2

def modelEvaluatedHost (entry : Usize × field.Fp2) : Nat × Fp2 := (entry.1.val, toWord entry.2)

theorem hosted_evaluates (ctx : EvaluationContext) (native : Usize × definition.Expression)
    (symbolic : Nat × Sym) (matchesModel : HostedModels ctx native symbolic) :
    ∃ evaluated, definition.evaluate_host ctx.words native ctx.inputs ctx.buffer = ok (.Ok evaluated) ∧
      modelEvaluatedHost evaluated = (symbolic.1, ctx.value symbolic.2) := by
  obtain ⟨value, ran, related⟩ := expression_evaluates ctx native.2 symbolic.2 matchesModel.2
  refine ⟨(native.1, value), ?_, by simp [modelEvaluatedHost, matchesModel.1, related]⟩
  rcases native with ⟨index, expr⟩
  simp [definition.evaluate_host, ran]

def BuildModels (ctx : EvaluationContext) (program : SlotS) :
    core.result.Result (definition.Body field.Fp2) definition.BuildError → Prop
  | .Ok body => ctx.zeroChallenge program = false ∧ EvaluatedBodyModels ctx body program
  | .Err .ZeroBatchingChallenge => ctx.zeroChallenge program = true
  | .Err .MalformedTable => False

theorem build_models (ctx : EvaluationContext) (layout : definition.Layout) (program : SlotS)
    (template : definition.Template) (decoder : definition.decode ctx.words layout = ok (some template))
    (describes : TemplateModels ctx.stage.calibration ctx.words template program) :
    ∃ result, definition.build ctx.words layout ctx.inputs ctx.buffer = ok result ∧
      BuildModels ctx program result := by
  have zeroRun := template_zero_evaluates ctx template program describes.nonzero
  cases zero : ctx.zeroChallenge program with
  | true =>
    exact ⟨.Err .ZeroBatchingChallenge, by simp [definition.build, decoder, zeroRun, zero], zero⟩
  | false =>
    obtain ⟨tables, ranTables, tableView⟩ := checkedMap_rel template.body.tables
      (fun table => definition.evaluate_table ctx.words table ctx.inputs ctx.buffer)
      (TableModels ctx.stage.calibration ctx.words) (EvaluatedTableModels ctx) (table_evaluates ctx)
      program.tabs describes.tables
    obtain ⟨nodes, ranNodes, nodeView⟩ := checkedMap_rel template.body.nodes
      (fun node => definition.evaluate_node ctx.words node ctx.inputs ctx.buffer)
      (NodeModels ctx.stage.calibration ctx.words) (fun native symbolic => modelNode native = symbolic.map ctx.value)
      (node_evaluates ctx) program.ir.nodes describes.nodes
    obtain ⟨terms, ranTerms, termView⟩ := checkedMap_rel template.body.terms
      (fun term => definition.evaluate_term ctx.words term ctx.inputs ctx.buffer)
      (TermModels ctx.stage.calibration ctx.words) (fun native symbolic => modelTerm native = symbolic.map ctx.value)
      (term_evaluates ctx) program.ir.terms describes.terms
    obtain ⟨hosted, ranHosted, hostedView⟩ := checkedMap_rel template.body.hosted
      (fun entry => definition.evaluate_host ctx.words entry ctx.inputs ctx.buffer)
      (HostedModels ctx) (fun native symbolic => modelEvaluatedHost native = (symbolic.1, ctx.value symbolic.2))
      (hosted_evaluates ctx) program.hosted describes.hosted
    have evaluateTables : definition.build_loop0 ctx.words ctx.inputs ctx.buffer template.body.tables
        (alloc.vec.Vec.with_capacity (definition.TableEntry field.Fp2) (alloc.vec.Vec.len template.body.tables))
        0#usize none = ok (tables, none) := by
      use_native_checked_map definition.build_loop0 definition.build_loop0.body from ranTables
    have evaluateNodes : definition.build_loop1 ctx.words ctx.inputs ctx.buffer template.body.nodes
        (alloc.vec.Vec.with_capacity (definition.Node field.Fp2) (alloc.vec.Vec.len template.body.nodes))
        0#usize none = ok (nodes, none) := by
      use_native_checked_map definition.build_loop1 definition.build_loop1.body from ranNodes
    have evaluateTerms : definition.build_loop2 ctx.words ctx.inputs ctx.buffer template.body.terms
        (alloc.vec.Vec.with_capacity (definition.Term field.Fp2) (alloc.vec.Vec.len template.body.terms))
        0#usize none = ok (terms, none) := by
      use_native_checked_map definition.build_loop2 definition.build_loop2.body from ranTerms
    have evaluateHosted : definition.build_loop3 ctx.words ctx.inputs ctx.buffer template.body.hosted
        (alloc.vec.Vec.with_capacity (Usize × field.Fp2) (alloc.vec.Vec.len template.body.hosted))
        0#usize none = ok (hosted, none) := by
      use_native_checked_map definition.build_loop3 definition.build_loop3.body from ranHosted
    have exactNodes := map_eq_of_related nodeView modelNode (Body.map ctx.value) (fun _ _ eq => eq)
    have exactTerms := map_eq_of_related termView modelTerm (Term.map ctx.value) (fun _ _ eq => eq)
    have exactHosted := map_eq_of_related hostedView modelEvaluatedHost (fun (i, s) => (i, ctx.value s))
      (fun _ _ eq => eq)
    refine ⟨.Ok ⟨tables, nodes, terms, hosted⟩, ?_,
      ⟨zero, ⟨tableView, exactNodes, exactTerms, ?_⟩⟩⟩
    · simp [definition.build, decoder, zeroRun, zero, evaluateTables, evaluateNodes, evaluateTerms, evaluateHosted]
    · exact exactHosted

theorem checked_builder_models (ctx : EvaluationContext) (layout : definition.Layout)
    (rows : LayoutModels layout ctx.stage) (small : ReaderWordsFit ctx.words) (program : SlotS)
    (parsed : decodeCheckedSlot ctx.stage (ctx.words.val.map UScalar.val) = some program) :
    ∃ result, definition.build ctx.words layout ctx.inputs ctx.buffer = ok result ∧
      BuildModels ctx program result := by
  obtain ⟨template, decoder, describes⟩ := decode_template_view ctx.stage ctx.words small layout rows program parsed
  exact build_models ctx layout program template decoder describes

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.template_zero_evaluates
#print axioms SlotVerify.TableBuilder.Native.checked_builder_models
