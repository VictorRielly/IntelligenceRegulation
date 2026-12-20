import MaskDirectField

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskDirect

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open SlotIrEval (spec_success next_index slice_read indexed_loop)

private theorem fold_append_map {α β : Type} (f : α → β) (xs : List α) (acc : List β) :
    xs.foldl (fun a x => a ++ [f x]) acc = acc ++ xs.map f := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, List.map_cons, List.append_assoc,
      List.singleton_append]

theorem mulPair_zip (left right : List ZK60.Exec.Fp) :
    ZK60.Exec.mulPair left right = (left.zip right).map (fun p => p.1.mul p.2) := by
  induction left generalizing right with
  | nil => simp [ZK60.Exec.mulPair]
  | cons x xs ih => cases right <;> simp [ZK60.Exec.mulPair, ih]

theorem mul_pair_refines (left right : Slice field.Fp) :
    ∃ out, mask_direct.mul_pair left right = ok out ∧
      out.val.map toExecFp = ZK60.Exec.mulPair (left.val.map toExecFp) (right.val.map toExecFp) := by
  let xs := left.val.zip right.val
  let step := fun (acc : List ZK60.Exec.Fp) (p : field.Fp × field.Fp) =>
    acc ++ [(toExecFp p.1).mul (toExecFp p.2)]
  let body := fun state : alloc.vec.Vec field.Fp × Usize =>
    mask_direct.mul_pair_loop.body left right state.1 state.2
  let inv := fun j (out : alloc.vec.Vec field.Fp) (a : List ZK60.Exec.Fp) =>
    out.val.length = j ∧ out.val.map toExecFp = a
  have limit : xs.length ≤ Usize.max := by
    have bound := left.length_ineq
    change left.val.length ≤ Usize.max at bound
    simp only [xs, List.length_zip]
    omega
  have atEnd (out : alloc.vec.Vec field.Fp) (j : Usize) (ending : j.val = xs.length) :
      body (out, j) = ok (done out) := by
    have atMin : j.val = min left.val.length right.val.length := by
      simpa only [xs, List.length_zip] using ending
    by_cases more : j < left.len
    · have stop : ¬ j < right.len := by
        change j.val < left.val.length at more
        change ¬ j.val < right.val.length
        omega
      simp only [body, mask_direct.mul_pair_loop.body, more, stop, ↓reduceIte]
    · simp only [body, mask_direct.mul_pair_loop.body, more, ↓reduceIte]
  have advance (out : alloc.vec.Vec field.Fp) (j : Usize) (a : List ZK60.Exec.Fp)
      (within : j.val < xs.length) (valid : inv j.val out a) :
      ∃ next k, body (out, j) = ok (cont (next, k)) ∧ k.val = j.val + 1 ∧
        inv k.val next (step a xs[j.val]) := by
    obtain ⟨length, view⟩ := valid
    have inside : j.val < left.val.length ∧ j.val < right.val.length := by
      simpa only [xs, List.length_zip, Nat.lt_min] using within
    have ll : j < left.len := inside.1
    have rl : j < right.len := inside.2
    let word := ofExecFp ((toExecFp left.val[j.val]).mul (toExecFp right.val[j.val]))
    obtain ⟨pushed, pushRun, pushEq⟩ := spec_success
      (alloc.vec.Vec.push_spec out word (by omega))
    obtain ⟨k, inc, moved⟩ := next_index j xs.length within limit
    refine ⟨pushed, k, ?_, moved, ?_, ?_⟩
    · simp only [body, mask_direct.mul_pair_loop.body, ll, rl, ↓reduceIte,
        slice_read left j inside.1, slice_read right j inside.2,
        SlotVerify.fp_mul, bind_ok, inc]
      change Std.bind (alloc.vec.Vec.push out word) (fun s => ok (cont (s, k))) = _
      rw [pushRun, bind_ok]
    · simp only [pushEq, List.length_append, List.length_singleton, moved, length]
    · simp only [pushEq, List.map_append, List.map_cons, List.map_nil, word,
        toExecFp_ofExecFp, view, step, xs, List.getElem_zip]
      rfl
  obtain ⟨out, ran, _, view⟩ := indexed_loop xs step body inv atEnd advance xs.length
    (alloc.vec.Vec.with_capacity field.Fp left.len) 0#usize [] (by simp)
    (by simp [inv, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val])
  refine ⟨out, ran, ?_⟩
  rw [view]
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, step, fold_append_map, List.nil_append, mulPair_zip,
    List.zip_map, List.map_map, xs, Prod.map, Function.comp_def]

end SlotVerify.MaskDirect

#print axioms SlotVerify.MaskDirect.mulPair_zip
#print axioms SlotVerify.MaskDirect.mul_pair_refines
