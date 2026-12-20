import FrontierPositionModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPositions

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (slice_read next_index)

theorem contains_from (positions : Slice Usize) (key : Usize) (remaining : Nat) (i : Usize)
    (distance : i.val + remaining = positions.val.length) :
    frontier_positions.contains_loop positions key i = ok (decide (key ∈ positions.val.drop i.val)) := by
  let body := fun j => frontier_positions.contains_loop.body positions key j
  change loop body i = _
  induction remaining generalizing i with
  | zero =>
    have ending : i.val = positions.val.length := by omega
    have stop : ¬ i < positions.len := by change ¬ i.val < positions.val.length; omega
    have step : body i = ok (done false) := by
      simp only [body, frontier_positions.contains_loop.body, stop, ↓reduceIte]
    rw [loop, step, bind_ok, ending, List.drop_length]
    simp
  | succ remaining ih =>
    have inside : i.val < positions.val.length := by omega
    have more : i < positions.len := inside
    let current := positions.val[i.val]
    have readCurrent : Slice.index_usize positions i = ok current := slice_read positions i inside
    by_cases found : current = key
    · have step : body i = ok (done true) := by
        simp only [body, frontier_positions.contains_loop.body, more, ↓reduceIte,
          readCurrent, bind_ok, found]
      have hit : key ∈ positions.val.drop i.val := by
        rw [List.drop_eq_getElem_cons inside]
        exact List.mem_cons.mpr (Or.inl found.symm)
      rw [loop, step, bind_ok]
      simp only [hit, decide_true]
    · obtain ⟨next, inc, moved⟩ := next_index i positions.val.length inside positions.length_ineq
      have step : body i = ok (cont next) := by
        simp only [body, frontier_positions.contains_loop.body, more, ↓reduceIte,
          readCurrent, bind_ok, found, inc]
      rw [loop, step, bind_ok]
      have reverse : key ≠ positions.val[i.val] := Ne.symm found
      have membership : key ∈ positions.val.drop i.val ↔ key ∈ positions.val.drop next.val := by
        have dropped := List.drop_eq_getElem_cons inside
        constructor
        · intro h
          rw [dropped] at h
          rcases List.mem_cons.mp h with eq | rest
          · exact False.elim (reverse eq)
          · simpa only [moved] using rest
        · intro h
          rw [dropped]
          exact List.mem_cons.mpr (Or.inr (by simpa only [moved] using h))
      simpa only [membership] using ih next (by omega)

theorem contains_refines (positions : Slice Usize) (key : Usize) :
    frontier_positions.contains positions key = ok (decide (key.val ∈ positions.val.map UScalar.val)) := by
  have ran := contains_from positions key positions.val.length 0#usize (by simp)
  have member : key.val ∈ positions.val.map UScalar.val ↔ key ∈ positions.val := by
    constructor
    · intro h
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp h
      have same : x = key := UScalar.eq_of_val_eq eq
      simpa only [same] using hx
    · intro h
      exact List.mem_map.mpr ⟨key, h, rfl⟩
  simpa only [frontier_positions.contains, show (0#usize).val = 0 from rfl,
    List.drop_zero, member] using ran

end SlotVerify.FrontierPositions

#print axioms SlotVerify.FrontierPositions.contains_from
#print axioms SlotVerify.FrontierPositions.contains_refines
