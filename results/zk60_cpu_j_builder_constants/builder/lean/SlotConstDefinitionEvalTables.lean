import SlotConstDefinitionEvalIr
import SlotConstDefinitionTableReader

set_option autoImplicit false
set_option Elab.async false
set_option linter.auxLemma false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec ZK60.Exec.Block

def EvaluatedTableModels (ctx : EvaluationContext) : definition.TableEntry field.Fp2 → TabS → Prop
  | .Eq start point, .eq expected beginning =>
    start.val = beginning ∧ point.val.map toWord = expected.map ctx.value
  | .Public index, .pub expected => index.val = expected
  | .Private table, .priv expected => modelTable (.Private table) = .priv (expected.eval ctx.value)
  | _, _ => False

theorem coordinate_evaluates (ctx : EvaluationContext)
    (native : definition.TableCoordinate definition.Expression) (model : CoordS)
    (valid : CoordinateModels ctx.stage.calibration ctx.words native model) :
    ∃ value, definition.evaluate_coordinate ctx.words native ctx.inputs ctx.buffer = ok (.Ok value) ∧
      modelCoordinate value = model.eval ctx.value := by
  cases native <;> cases model <;> try solve | exact False.elim valid
  case Challenge.rho index expected =>
    exact ⟨.Challenge index, by simp [definition.evaluate_coordinate],
      by simp [modelCoordinate, CoordS.eval, show index.val = expected from valid]⟩
  case Complement.flip index expected =>
    exact ⟨.Complement index, by simp [definition.evaluate_coordinate],
      by simp [modelCoordinate, CoordS.eval, show index.val = expected from valid]⟩
  case Fixed.fixed expression symbol =>
    obtain ⟨value, ran, related⟩ := expression_evaluates ctx expression symbol valid
    exact ⟨.Fixed value, by simp [definition.evaluate_coordinate, ran],
      by simp [modelCoordinate, CoordS.eval, related]⟩

theorem table_evaluates (ctx : EvaluationContext) (native : definition.TableEntry definition.Expression)
    (model : TabS) (valid : TableModels ctx.stage.calibration ctx.words native model) :
    ∃ value, definition.evaluate_table ctx.words native ctx.inputs ctx.buffer = ok (.Ok value) ∧
      EvaluatedTableModels ctx value model := by
  cases native <;> cases model <;> try solve | exact False.elim valid
  case Eq.eq start point modelPoint modelStart =>
    obtain ⟨converted, ran, related⟩ := checkedMap_rel point
      (fun expression => definition.evaluate_expression ctx.words expression ctx.inputs ctx.buffer)
      (ExpressionModels ctx.stage.calibration ctx.words) (fun runtime model => toWord runtime = ctx.value model)
      (expression_evaluates ctx) modelPoint valid.2
    have evaluated : definition.evaluate_table_loop0 ctx.words point ctx.inputs ctx.buffer
        (alloc.vec.Vec.with_capacity field.Fp2 (alloc.vec.Vec.len point)) 0#usize none =
        ok (converted, none) := by
      use_native_checked_map definition.evaluate_table_loop0 definition.evaluate_table_loop0.body from ran
    exact ⟨.Eq start converted, by simp [definition.evaluate_table, evaluated], valid.1,
      map_eq_of_related related toWord ctx.value (fun _ _ equality => equality)⟩
  case Public.pub index modelIndex =>
    exact ⟨.Public index, by simp [definition.evaluate_table], valid⟩
  case Private.priv source expected =>
    obtain ⟨commitment, logSize, maskRow, extension, slicesView, pointView⟩ := valid
    obtain ⟨converted, ran, related⟩ := checkedMap_rel source.point
      (fun coordinate => definition.evaluate_coordinate ctx.words coordinate ctx.inputs ctx.buffer)
      (CoordinateModels ctx.stage.calibration ctx.words) (fun runtime model => modelCoordinate runtime = model.eval ctx.value)
      (coordinate_evaluates ctx) expected.coords pointView
    obtain ⟨slices, copied, rawSlices⟩ := plainMap_run source.slices id
    have evaluated : definition.evaluate_table_loop1 ctx.words ctx.inputs ctx.buffer source.point
        (alloc.vec.Vec.with_capacity (definition.TableCoordinate field.Fp2) (alloc.vec.Vec.len source.point))
        0#usize none = ok (converted, none) := by
      use_native_checked_map definition.evaluate_table_loop1 definition.evaluate_table_loop1.body from ran
    have copiedSlices : definition.evaluate_table_loop2 source.slices
        (alloc.vec.Vec.with_capacity (Usize × Bool) (alloc.vec.Vec.len source.slices)) 0#usize =
        ok slices := by
      use_native_plain_map definition.evaluate_table_loop2 definition.evaluate_table_loop2.body from copied
    have equalPoint : converted.val.map modelCoordinate = expected.coords.map (CoordS.eval ctx.value) :=
      map_eq_of_related related modelCoordinate (CoordS.eval ctx.value) (fun _ _ equality => equality)
    let actualSlice := fun (slice : Usize × Bool) => (slice.1.val, if slice.2 then fp2U else Fp2.one)
    let modelSlice := fun (slice : Nat × Bool) => (slice.1, if slice.2 then fp2U else Fp2.one)
    have equalSlices : slices.val.map actualSlice = expected.slices.map modelSlice := by
      rw [rawSlices]
      simp only [List.map_id_fun]
      apply map_eq_of_related slicesView
      intro runtime symbolic relation
      simp [actualSlice, modelSlice, relation.1, relation.2]
    refine ⟨.Private ⟨source.commitment, slices, source.log_size, converted, source.mask_row, source.extension_round⟩,
      by simp [definition.evaluate_table, evaluated, copiedSlices], ?_⟩
    change modelTable (.Private _) = .priv (expected.eval ctx.value)
    simp only [modelTable, PrivS.eval, commitment, logSize, maskRow, extension, equalPoint]
    exact congrArg (fun slices =>
      Tab.priv ⟨expected.cm, slices, expected.log, expected.coords.map (CoordS.eval ctx.value), expected.maskRow,
        expected.extRound⟩) equalSlices

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.coordinate_evaluates
#print axioms SlotVerify.TableBuilder.Native.table_evaluates
