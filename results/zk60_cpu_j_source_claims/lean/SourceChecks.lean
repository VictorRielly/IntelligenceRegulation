import ClaimWeightStep

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace ClaimSource

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.B6b.TowerExec (canon)
open SlotIrEval (toWord)

/-- The source adapter checks the same two native field limbs. -/
theorem native_source_canon (value : field.Fp2) : source_prepare.canonical value = ok (canon (toWord value)) := by
  change batch_claims.canonical value = _
  exact ClaimBind.native_canon value

/-- The point scan either keeps the cube length or returns the first canonical-word refusal. -/
theorem point_scan (coords : alloc.vec.Vec field.Fp2) (length start : Usize)
    (available : start.val ≤ coords.val.length) :
    source_prepare.check_data_part_loop coords length start =
      ok (if ((coords.val.drop start.val).map toWord).all canon then .Ok length else .Err .NonCanonical) := by
  have scan : ∀ missing : Nat, ∀ i : Usize, i.val + missing = coords.val.length →
      source_prepare.check_data_part_loop coords length i =
        ok (if ((coords.val.drop i.val).map toWord).all canon then .Ok length else .Err .NonCanonical) := by
    intro missing
    induction missing with
    | zero =>
      intro i finished
      have index : i.val = coords.val.length := by omega
      have inactive : ¬ i < coords.len := by
        change ¬ i.val < coords.val.length
        omega
      have doneAt : source_prepare.check_data_part_loop.body coords length i = ok (done (.Ok length)) := by
        simp [source_prepare.check_data_part_loop.body, inactive]
      unfold source_prepare.check_data_part_loop
      rw [loop, doneAt, bind_ok]
      simp [index]
    | succ missing ih =>
      intro i total
      have live : i.val < coords.val.length := by omega
      have active : i < coords.len := live
      obtain ⟨coord, read, index⟩ := SlotVerify.spec_success (alloc.vec.Vec.index_usize_spec coords i live)
      change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp2) coords i = ok coord at read
      have tail := List.drop_eq_getElem_cons live
      rw [← index] at tail
      cases valid : canon (toWord coord) with
      | false =>
        have step : source_prepare.check_data_part_loop.body coords length i = ok (done (.Err .NonCanonical)) := by
          simp [source_prepare.check_data_part_loop.body, active, read, native_source_canon, valid]
        unfold source_prepare.check_data_part_loop
        rw [loop, step, bind_ok, tail]
        simp [valid]
      | true =>
        obtain ⟨next, increment, ordinal⟩ := SlotIrEval.next_index i coords.val.length live coords.property
        have step : source_prepare.check_data_part_loop.body coords length i = ok (cont next) := by
          simp [source_prepare.check_data_part_loop.body, active, read, native_source_canon, valid, increment]
        have rest := ih next (by omega)
        unfold source_prepare.check_data_part_loop
        rw [loop, step, bind_ok, tail]
        simpa only [ordinal, List.map_cons, List.all_cons, valid, Bool.true_and,
          source_prepare.check_data_part_loop] using rest
  exact scan (coords.val.length - start.val) start (by omega)

end ClaimSource

#print axioms ClaimSource.native_source_canon
#print axioms ClaimSource.point_scan
