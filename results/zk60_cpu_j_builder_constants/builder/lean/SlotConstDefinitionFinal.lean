import SlotConstDefinitionBuild
import SlotConstDefinitionResolve
import SlotConstDefinitionData
import SlotConstDefineModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec ZK60.Exec.Block ZK60.Exec.Slot
open alloc.vec (Vec)
open SlotVerify.Whole (DefinitionMatches DefinitionData)

structure DefinitionMatchesProgram (ctx : EvaluationContext) (expected : Nat → List Fp2)
    (program : SlotS) (result : definition.Definition) : Prop where
  tables : result.tables.val.map modelTable = program.tabs.map (TabS.eval ctx.value expected)
  ir : modelIr result = program.ir.map ctx.value
  hosted : modelHosted result = program.hosted.map (fun (i, s) => (i, ctx.value s))

def DefineModels (ctx : EvaluationContext) (expected : Nat → List Fp2) (program : SlotS) :
    core.result.Result definition.Definition definition.BuildError → Prop
  | .Ok result => ctx.zeroChallenge program = false ∧ DefinitionMatchesProgram ctx expected program result
  | .Err .ZeroBatchingChallenge => ctx.zeroChallenge program = true
  | .Err .MalformedTable => False

theorem define_models (ctx : EvaluationContext) (layout : definition.Layout) (rows : LayoutModels layout ctx.stage)
    (program : SlotS) (small : ReaderWordsFit ctx.words)
    (parsed : decodeCheckedSlot ctx.stage (ctx.words.val.map UScalar.val) = some program)
    (provider : Vec (Option (Vec field.Fp2))) (expected : Nat → List Fp2)
    (supplied : ProviderMatches provider.slice expected program.tabs)
    (unique : (publicIndices program.tabs).Nodup) :
    ∃ result, definition.define ctx.words layout ctx.inputs ctx.buffer provider = ok result ∧
      DefineModels ctx expected program result := by
  obtain ⟨built, ran, verified⟩ := checked_builder_models ctx layout rows small program parsed
  cases built with
  | Err reason =>
    cases reason with
    | MalformedTable => exact False.elim verified
    | ZeroBatchingChallenge =>
      exact ⟨.Err .ZeroBatchingChallenge, by simp [definition.define, ran], verified⟩
  | Ok body =>
    obtain ⟨evaluatedTables, resolved, evaluatedView⟩ :=
      resolve_loop_models ctx expected body.tables program.tabs provider
        (alloc.vec.Vec.with_capacity definition.ResolvedTable (alloc.vec.Vec.len body.tables)) 0#usize
        (by rfl) (by simpa using verified.2.tables) supplied unique
    let result : definition.Definition := ⟨evaluatedTables, body.nodes, body.terms, body.hosted⟩
    refine ⟨.Ok result, by simp [definition.define, ran, resolved, result], verified.1, ?_, ?_, ?_⟩
    · simpa [result, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using evaluatedView
    · exact congrArg₂ Ir.mk verified.2.nodes verified.2.terms
    · exact verified.2.hosted

theorem built_data_matches (P : BlockParams) (ctx : EvaluationContext) (provider expected : PubTabs)
    (result : definition.Definition) (matchesModel : DefinitionMatchesProgram ctx
      (provider ctx.slot ctx.hist ctx.draws) (shieldSlot ctx.stage ctx.slot) result)
    (ordinal : U64) (shape : slot_ir_eval.accumulator.SlotShape) (kind : slot_ir_eval.accumulator.Kind)
    (range : DefinitionIndicesFit result) (ordinalEq : ordinal.val = ctx.slot)
    (shapeEq : SlotVerify.Accumulate.modelShape shape = slotShape P ctx.slot)
    (kindEq : SlotVerify.Accumulate.modelKind kind = P.kind ctx.slot)
    (installed : P.define = defineS (stageProgram ctx.stage) expected)
    (publicAgree : PublicTablesAgree ctx.stage ctx.slot ctx.hist ctx.draws provider expected)
    (clear : ctx.zeroChallenge (shieldSlot ctx.stage ctx.slot) = false) :
    DefinitionMatches P ctx.slot ctx.hist ctx.draws (.ok (definitionData ordinal shape kind result)) := by
  let df : SlotDef :=
    ⟨(shieldSlot ctx.stage ctx.slot).tabs.map (TabS.eval ctx.value (provider ctx.slot ctx.hist ctx.draws)),
      irEvalW ((shieldSlot ctx.stage ctx.slot).ir.map ctx.value),
      (shieldSlot ctx.stage ctx.slot).hosted.map (fun (i, s) => (i, ctx.value s))⟩
  have definitionEq : defineS (stageProgram ctx.stage) provider ctx.slot ctx.hist ctx.draws = .ok df := by
    have current : (stageProgram ctx.stage).getD ctx.slot SlotS.empty = shieldSlot ctx.stage ctx.slot := rfl
    have check : ((shieldSlot ctx.stage ctx.slot).nonzero.any
        (fun s => (s.eval ctx.hist ctx.slot ctx.draws).isZero)) = false := clear
    simp only [defineS, current, ctx.canonical, ↓reduceIte, check, Bool.false_eq_true]
    all_goals rfl
  let replaced := { P with define := defineS (stageProgram ctx.stage) provider }
  have dataMatches := definitionData_matches replaced ctx.slot ordinal shape kind result df range ordinalEq shapeEq kindEq
    matchesModel.tables matchesModel.hosted (by
      intro values
      change irEvalW (modelIr result) values = irEvalW ((shieldSlot ctx.stage ctx.slot).ir.map ctx.value) values
      rw [matchesModel.ir])
  apply (definitionMatches_public P ctx.stage ctx.slot ctx.hist ctx.draws provider expected
    (.ok (definitionData ordinal shape kind result)) installed publicAgree).mp
  have installedAt : replaced.define ctx.slot ctx.hist ctx.draws = .ok df := definitionEq
  change DefinitionMatches replaced ctx.slot ctx.hist ctx.draws (.ok (definitionData ordinal shape kind result))
  unfold DefinitionMatches
  rw [installedAt]
  exact dataMatches

theorem zero_definition_matches (P : BlockParams) (ctx : EvaluationContext) (expected : PubTabs)
    (installed : P.define = defineS (stageProgram ctx.stage) expected)
    (zero : ctx.zeroChallenge (shieldSlot ctx.stage ctx.slot) = true) :
    DefinitionMatches P ctx.slot ctx.hist ctx.draws (.error "zero batching challenge; discard attempt") := by
  have current : (stageProgram ctx.stage).getD ctx.slot SlotS.empty = shieldSlot ctx.stage ctx.slot := rfl
  have check : ((shieldSlot ctx.stage ctx.slot).nonzero.any
      (fun s => (s.eval ctx.hist ctx.slot ctx.draws).isZero)) = true := zero
  have refuses : P.define ctx.slot ctx.hist ctx.draws = .error "zero batching challenge; discard attempt" := by
    simp only [installed, defineS, ctx.canonical, ↓reduceIte, current, check]
  unfold DefinitionMatches
  rw [refuses]

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.define_models
#print axioms SlotVerify.TableBuilder.Native.built_data_matches
#print axioms SlotVerify.TableBuilder.Native.zero_definition_matches
