import MaskWeightModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskWeights

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (toWord spec_success indexed_loop next_index)
open ZK60.Exec (Fp2)

def modelRows (rows : List (alloc.vec.Vec field.Fp2)) : List (List Fp2) :=
  rows.map (fun row => row.val.map toWord)

private theorem append_replicate {A : Type} (n : Nat) (start : List A) (a : A) :
    (List.replicate n ()).foldl (fun xs _ => xs ++ [a]) start = start ++ List.replicate n a := by
  induction n generalizing start with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, List.append_assoc]

theorem zero_rows_refines (count : Usize) :
    ∃ rows, mask_weights.zero_rows count = ok rows ∧ rows.length = count.val ∧
      modelRows rows.val = List.replicate count.val (List.replicate 512 Fp2.zero) := by
  let xs := List.replicate count.val ()
  let zeros := List.replicate 512 Fp2.zero
  let body := fun state : alloc.vec.Vec (alloc.vec.Vec field.Fp2) × Usize =>
    mask_weights.zero_rows_loop.body count state.1 state.2
  let inv := fun i (rows : alloc.vec.Vec (alloc.vec.Vec field.Fp2)) (value : List (List Fp2)) =>
    rows.val.length = i ∧ modelRows rows.val = value
  have atEnd (rows : alloc.vec.Vec (alloc.vec.Vec field.Fp2)) (i : Usize) (ending : i.val = xs.length) :
      body (rows, i) = ok (done rows) := by
    have stop : ¬ i < count := by change ¬ i.val < count.val; simpa [xs] using ending.ge
    simp only [body, mask_weights.zero_rows_loop.body, stop, ↓reduceIte]
  have advance (rows : alloc.vec.Vec (alloc.vec.Vec field.Fp2)) (i : Usize) (value : List (List Fp2))
      (within : i.val < xs.length) (valid : inv i.val rows value) :
      ∃ next k, body (rows, i) = ok (cont (next, k)) ∧ k.val = i.val + 1 ∧
        inv k.val next (value ++ [zeros]) := by
    obtain ⟨length, view⟩ := valid
    have active : i < count := by simpa [xs] using within
    obtain ⟨zeroRow, makeRow, rowValue, _⟩ := spec_success
      (alloc.vec.from_elem_global_spec field.Fp2.Insts.CoreCloneClone field.Fp2.ZERO 512#usize rfl)
    have width : (512#usize).val = 512 := by scalar_tac
    have zeroView : zeroRow.val.map toWord = zeros := by
      simp only [rowValue, List.map_replicate, SlotIrEval.toWord_zero, width, zeros]
    obtain ⟨next, pushed, nextVal⟩ := spec_success (alloc.vec.Vec.push_spec rows zeroRow (by scalar_tac))
    obtain ⟨k, inc, moved⟩ := next_index i count.val active (by scalar_tac)
    refine ⟨next, k, ?_, moved, ?_, ?_⟩
    · simp only [body, mask_weights.zero_rows_loop.body, active, ↓reduceIte, makeRow, pushed, inc, bind_ok]
    · change next.val.length = k.val
      rw [nextVal, List.length_append]
      change rows.val.length + 1 = k.val
      omega
    · simp only [modelRows, nextVal, List.map_append, List.map_cons, List.map_nil, zeroView]
      exact congrArg (fun previous => previous ++ [zeros]) view
  obtain ⟨rows, run, length, view⟩ := indexed_loop xs (fun value _ => value ++ [zeros]) body inv
    atEnd advance count.val (alloc.vec.Vec.new _) 0#usize [] (by simp [xs]) (by simp [inv, modelRows])
  refine ⟨rows, ?_, ?_, ?_⟩
  · simpa only [mask_weights.zero_rows, mask_weights.zero_rows_loop, body] using run
  · simpa [xs] using length
  · have zeroIndex : (0#usize).val = 0 := by scalar_tac
    simpa only [xs, zeroIndex, List.drop_zero, append_replicate, List.nil_append, zeros] using view

end SlotVerify.MaskWeights

#print axioms SlotVerify.MaskWeights.zero_rows_refines
