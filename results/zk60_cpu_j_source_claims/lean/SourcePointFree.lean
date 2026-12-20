import SourceChecks
import SlotAccModel

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace ClaimSource

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotVerify.Accumulate (modelPart)

private def noPoint (part : accumulator.Part) : Bool := decide (part.point.val.length = 0)

private theorem empty_points {T : Type} (coords : List T) :
    decide (coords.length = 0) = coords.isEmpty := by
  cases coords <;> rfl

private theorem point_free_loop (parts : Slice accumulator.Part) :
    ∀ remaining (i : Usize) (empty : Bool), i.val + remaining = parts.val.length →
      source_prepare.point_free_loop parts i empty =
        ok (empty && (parts.val.drop i.val).all noPoint) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i empty doneIndex
    have index : i.val = parts.val.length := by omega
    have inactive : ¬ i < parts.len := by change ¬ i.val < parts.val.length; omega
    have stops : source_prepare.point_free_loop.body parts i empty = ok (done empty) := by
      simp [source_prepare.point_free_loop.body, inactive]
    unfold source_prepare.point_free_loop
    rw [loop]
    dsimp only
    rw [stops, bind_ok]
    simp [index]
  | succ remaining ih =>
    intro i empty total
    have live : i.val < parts.val.length := by omega
    have active : i < parts.len := live
    cases empty with
    | false =>
      have stops : source_prepare.point_free_loop.body parts i false = ok (done false) := by
        simp [source_prepare.point_free_loop.body, active]
      unfold source_prepare.point_free_loop
      rw [loop]
      dsimp only
      rw [stops, bind_ok]
      rfl
    | true =>
      obtain ⟨part, read, picked⟩ := SlotVerify.spec_success (Slice.index_usize_spec parts i live)
      obtain ⟨next, increment, ordinal⟩ := SlotIrEval.next_index i parts.val.length live parts.property
      have emptyRun : alloc.vec.Vec.is_empty part.point = ok (noPoint part) := by
        rfl
      have step : source_prepare.point_free_loop.body parts i true = ok (cont (next, noPoint part)) := by
        simp [source_prepare.point_free_loop.body, active, read, increment, emptyRun]
      have rest := ih next (noPoint part) (by omega)
      have tail := List.drop_eq_getElem_cons live
      rw [← picked] at tail
      unfold source_prepare.point_free_loop
      rw [loop]
      dsimp only
      rw [step, bind_ok, tail]
      simpa only [source_prepare.point_free_loop, ordinal, List.all_cons, Bool.true_and] using rest

/-- The H balance is scanned in the original part order and has no evaluation point. -/
theorem native_point_free (parts : Slice accumulator.Part) :
    source_prepare.point_free parts =
      ok ((parts.val.map modelPart).all (fun part => part.point.isEmpty)) := by
  have run := point_free_loop parts parts.val.length 0#usize true (by simp)
  have decisions : (parts.val.all noPoint) = ((parts.val.map modelPart).all fun part => part.point.isEmpty) := by
    simp only [List.all_map, Function.comp_def, modelPart, List.isEmpty_map]
    congr 1
    funext part
    exact empty_points part.point.val
  simpa only [source_prepare.point_free, show (0#usize).val = 0 from rfl, List.drop_zero,
    Bool.true_and, decisions] using run

end ClaimSource

#print axioms ClaimSource.native_point_free
