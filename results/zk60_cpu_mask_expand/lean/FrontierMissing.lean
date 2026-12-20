import FrontierSelected
import FrontierContains
import FrontierMissingModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPositions

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (indexed_loop slice_read next_index)

theorem missing_siblings_refines (selected : Slice Usize) :
    ∃ out, frontier_positions.missing_siblings selected = ok out ∧
      out.val.map UScalar.val = modelMissing (selected.val.map UScalar.val) ∧
      out.val.length ≤ selected.val.length := by
  let ps := selected.val.map UScalar.val
  let body := fun s : alloc.vec.Vec Usize × Usize =>
    frontier_positions.missing_siblings_loop.body selected s.1 s.2
  let inv := fun j (out : alloc.vec.Vec Usize) (m : List Nat) =>
    out.val.length ≤ j ∧ out.val.map UScalar.val = m
  have atEnd (out : alloc.vec.Vec Usize) (i : Usize) (ending : i.val = selected.val.length) :
      body (out, i) = ok (done out) := by
    have stop : ¬ i < selected.len := by change ¬ i.val < selected.val.length; omega
    simp only [body, frontier_positions.missing_siblings_loop.body, stop, ↓reduceIte]
  have advance (out : alloc.vec.Vec Usize) (i : Usize) (m : List Nat)
      (within : i.val < selected.val.length) (valid : inv i.val out m) :
      ∃ next j, body (out, i) = ok (cont (next, j)) ∧ j.val = i.val + 1 ∧
        inv j.val next (missingStep ps m selected.val[i.val].val) := by
    let sibling := selected.val[i.val] ^^^ 1#usize
    have siblingValue : sibling.val = selected.val[i.val].val ^^^ 1 := by
      simp only [sibling, UScalar.val_xor, show (1#usize).val = 1 from rfl]
    have oldBound : out.val.length ≤ i.val := valid.1
    have limit : selected.val.length ≤ Usize.max := selected.length_ineq
    obtain ⟨j, inc, moved⟩ := next_index i selected.val.length within limit
    have more : i < selected.len := within
    have containsRun := contains_refines selected sibling
    simp only [sibling] at containsRun
    by_cases present : sibling.val ∈ ps
    · have cond : decide (sibling.val ∈ ps) = true := by simp [present]
      refine ⟨out, j, ?_, moved, ?_, ?_⟩
      · simp only [body, frontier_positions.missing_siblings_loop.body, more, ↓reduceIte,
          slice_read selected i within, lift, bind_ok]
        rw [containsRun]
        simp only [sibling, ps] at cond
        simp only [bind_ok, cond, ↓reduceIte, inc]
      · omega
      · simp only [missingStep, ← siblingValue, List.contains_iff_mem, present, ↓reduceIte]
        exact valid.2
    · have cond : decide (sibling.val ∈ ps) = false := by simp [present]
      obtain ⟨next, pushed, values⟩ := push_value out sibling (by omega)
      refine ⟨next, j, ?_, moved, ?_, ?_⟩
      · simp only [body, frontier_positions.missing_siblings_loop.body, more, ↓reduceIte,
          slice_read selected i within, lift, bind_ok]
        rw [containsRun]
        simp only [sibling, ps] at cond
        simp only [sibling] at pushed
        simp only [bind_ok, cond, Bool.false_eq_true, ↓reduceIte, pushed, inc]
      · simp only [values, List.length_append, List.length_singleton, moved]
        omega
      · simp only [missingStep, ← siblingValue, List.contains_iff_mem, present, ↓reduceIte,
          values, List.map_append, List.map_singleton, valid.2]
  have initial : inv 0 (alloc.vec.Vec.new Usize) [] := by
    simp [inv, alloc.vec.Vec.new, alloc.vec.Vec.from_val]
  obtain ⟨out, ran, bounded, view⟩ := indexed_loop selected.val
    (fun m x => missingStep ps m x.val) body inv atEnd advance selected.val.length
    (alloc.vec.Vec.new Usize) 0#usize [] (by simp) initial
  refine ⟨out, ?_, ?_, bounded⟩
  · simpa only [frontier_positions.missing_siblings, frontier_positions.missing_siblings_loop, body] using ran
  · rw [missing_model]
    simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, List.foldl_map, ps] using view

end SlotVerify.FrontierPositions

#print axioms SlotVerify.FrontierPositions.missing_siblings_refines
