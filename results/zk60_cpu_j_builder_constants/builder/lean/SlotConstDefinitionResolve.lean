import SlotConstDefinitionEvalTables
import SlotConstDefinitionPublic
import SlotConstDefinitionOrdinals

set_option autoImplicit false
set_option Elab.async false
set_option linter.auxLemma false

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result ControlFlow slot_table_eval
open SlotIrEval (spec_success next_index)
open ZK60.Exec ZK60.Exec.Block
open alloc.vec (Vec)

abbrev ProvidedTables := Slice (Option (Vec field.Fp2))

/-- Every ordinal that this invocation reads has a supplied vector. Its field
values represent the model provider at that reached invocation. -/
def ProviderMatches (provider : ProvidedTables) (expected : Nat → List Fp2) (tables : List TabS) : Prop :=
  ∀ index ∈ publicIndices tables, ∃ v, provider.val[index]? = some (some v) ∧ v.val.map toWord = expected index

private theorem copy_coordinates (coordinate : definition.TableCoordinate field.Fp2) :
    (match coordinate with
      | .Challenge index => definition.TableCoordinate.Challenge index
      | .Complement index => definition.TableCoordinate.Complement index
      | .Fixed word => definition.TableCoordinate.Fixed word) = coordinate := by
  cases coordinate <;> rfl

theorem resolve_table_models (ctx : EvaluationContext) (expected : Nat → List Fp2)
    (native : definition.TableEntry field.Fp2) (model : TabS)
    (related : EvaluatedTableModels ctx native model)
    (remaining : List TabS) (provider : ProvidedTables)
    (supplied : ProviderMatches provider expected (model :: remaining))
    (unique : (publicIndices (model :: remaining)).Nodup) :
    ∃ output after, definition.resolve_table native provider = ok (.Ok output, after) ∧
      modelTable output = model.eval ctx.value expected ∧ ProviderMatches after expected remaining := by
  have keep : ProviderMatches provider expected remaining := by
    intro index member
    apply supplied index
    have sub : publicIndices remaining ⊆ publicIndices (model :: remaining) := by
      cases model <;> simp [publicIndices]
    exact sub member
  cases native <;> cases model <;> try solve | exact False.elim related
  case Eq.eq start point modelPoint modelStart =>
    obtain ⟨copy, ran, values⟩ := plainMap_run point id
    have reads : definition.resolve_table_loop0 point
        (alloc.vec.Vec.with_capacity field.Fp2 (alloc.vec.Vec.len point)) 0#usize = ok copy := by
      use_native_plain_map definition.resolve_table_loop0 definition.resolve_table_loop0.body from ran
    refine ⟨.Eq start copy, provider, by simp [definition.resolve_table, reads], ?_, keep⟩
    simp [modelTable, TabS.eval, related.1, values, related.2]
  case Public.pub nativeIndex modelIndex =>
    have same : nativeIndex.val = modelIndex := related
    subst modelIndex
    obtain ⟨v, present, values⟩ := supplied nativeIndex.val (by simp [publicIndices])
    obtain ⟨within, input⟩ := List.getElem?_eq_some_iff.mp present
    have rejected : nativeIndex.val ∉ publicIndices remaining :=
      (List.nodup_cons.mp (by simpa [publicIndices] using unique)).1
    let after := provider.set nativeIndex none
    have presentAfter : ProviderMatches after expected remaining := by
      intro index appears
      obtain ⟨word, atIndex, eqValues⟩ := keep index appears
      have distinct : nativeIndex.val ≠ index := fun eq => rejected (by rwa [eq])
      exact ⟨word, by simpa [after, Slice.set_val_eq, distinct, Ne.symm distinct] using atIndex, eqValues⟩
    have takes := resolve_public_inside provider nativeIndex within
    rw [input] at takes
    exact ⟨.Public v, after, takes, by simp [modelTable, TabS.eval, values], presentAfter⟩
  case Private.priv native symbolic =>
    obtain ⟨slices, copySlices, lSlices⟩ := plainMap_run native.slices id
    let keepCoordinate := fun coordinate : definition.TableCoordinate field.Fp2 =>
      match coordinate with
      | .Challenge index => definition.TableCoordinate.Challenge index
      | .Complement index => definition.TableCoordinate.Complement index
      | .Fixed word => definition.TableCoordinate.Fixed word
    obtain ⟨coordinates, copyPoint, lPoint⟩ := plainMap_run native.point keepCoordinate
    have copiedSlices : definition.resolve_table_loop1 native.slices
        (alloc.vec.Vec.with_capacity (Usize × Bool) (alloc.vec.Vec.len native.slices)) 0#usize =
        ok slices := by
      use_native_plain_map definition.resolve_table_loop1 definition.resolve_table_loop1.body from copySlices
    have copiedPoint : definition.resolve_table_loop2 native.point
        (alloc.vec.Vec.with_capacity (definition.TableCoordinate field.Fp2) (alloc.vec.Vec.len native.point))
        0#usize = ok coordinates := by
      unfold definition.resolve_table_loop2
      refine (congrArg (fun body => Aeneas.Std.loop body _) ?_).trans copyPoint
      funext state
      rcases state with ⟨out, index⟩
      unfold definition.resolve_table_loop2.body plainMapBody
      unfold_generated_matches
      simp only
      by_cases inRange : index < alloc.vec.Vec.len native.point
      · simp only [inRange, ↓reduceIte]
        apply congrArg (Bind.bind (alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice (definition.TableCoordinate field.Fp2)) native.point index))
        funext coordinate
        cases coordinate <;> rfl
      · simp [inRange]
    have slicesEq : slices = native.slices := alloc.vec.Vec.ext _ _ (by simpa using lSlices)
    have pointEq : coordinates = native.point := by
      apply alloc.vec.Vec.ext
      have identity : keepCoordinate = id := funext copy_coordinates
      rw [lPoint, identity, List.map_id_fun]
      rfl
    refine ⟨.Private native, provider, ?_, related, keep⟩
    simp [definition.resolve_table, copiedSlices, copiedPoint, slicesEq, pointEq]

theorem resolve_loop_models (ctx : EvaluationContext) (expected : Nat → List Fp2)
    (source : Vec (definition.TableEntry field.Fp2)) (remaining : List TabS)
    (provider : Vec (Option (Vec field.Fp2))) (out : Vec definition.ResolvedTable) (index : Usize)
    (size : out.val.length = index.val)
    (suffix : List.Forall₂ (EvaluatedTableModels ctx) (source.val.drop index.val) remaining)
    (supplied : ProviderMatches provider.slice expected remaining) (unique : (publicIndices remaining).Nodup) :
    ∃ result, definition.define_loop provider source out index none = ok (result, none) ∧
      result.val.map modelTable = out.val.map modelTable ++ remaining.map (TabS.eval ctx.value expected) := by
  induction remaining generalizing provider out index with
  | nil =>
    have atEnd : source.val.length ≤ index.val := by
      have length := suffix.length_eq
      rw [List.length_drop, List.length_nil] at length
      omega
    refine ⟨out, ?_, by simp⟩
    rw [definition.define_loop, loop]
    simp [definition.define_loop.body, Nat.not_lt.mpr atEnd]
  | cons model tail ih =>
    have inside : index.val < source.val.length := by
      have length := suffix.length_eq
      rw [List.length_drop, List.length_cons] at length
      omega
    rw [List.drop_eq_getElem_cons inside] at suffix
    obtain ⟨headModel, tailModel⟩ := List.forall₂_cons.mp suffix
    obtain ⟨output, after, resolved, same, more⟩ :=
      resolve_table_models ctx expected source.val[index.val] model headModel tail provider.slice supplied unique
    have room : out.val.length < Usize.max := by
      have limit := source.property
      omega
    obtain ⟨added, pushed, appended⟩ := spec_success (alloc.vec.Vec.push_spec out output room)
    obtain ⟨next, increment, moved⟩ := next_index index source.val.length inside source.property
    have loaded : alloc.vec.Vec.index_usize source index = ok source.val[index.val] := by
      simpa only [alloc.vec.Vec.index_slice_index] using definition_vec_read source index inside
    let afterVec : Vec (Option (Vec field.Fp2)) := ⟨after⟩
    have step : definition.define_loop.body source provider out index none =
        ok (cont (afterVec, added, next, none)) := by
      simp [definition.define_loop.body, inside, loaded, alloc.vec.Vec.deref_mut, lift, resolved,
        pushed, increment, afterVec]
    have size' : added.val.length = next.val := by simp [appended, size, moved]
    have suffix' : List.Forall₂ (EvaluatedTableModels ctx) (source.val.drop next.val) tail := by rwa [moved]
    have unique' : (publicIndices tail).Nodup := by
      cases model <;> simp [publicIndices] at unique ⊢ <;> tauto
    obtain ⟨result, ran, viewed⟩ := ih afterVec added next size' suffix' more unique'
    refine ⟨result, ?_, ?_⟩
    · rw [definition.define_loop, loop]
      simpa only [step, bind_ok, definition.define_loop] using ran
    · simp [viewed, appended, same, List.append_assoc]

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.resolve_table_models

#print axioms SlotVerify.TableBuilder.Native.resolve_loop_models
