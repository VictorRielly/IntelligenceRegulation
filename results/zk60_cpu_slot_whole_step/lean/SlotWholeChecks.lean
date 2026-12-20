import SlotWholeModel
import SlotAccWeights

set_option autoImplicit false

namespace SlotVerify.Whole

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec.Block (slotShape slotTerms slotDefChecks SlotDef Tab Priv SlotKind BlockParams)
open SlotIrEval (next_index slice_read values)
open SlotVerify.Accumulate (modelPrivate privateTables modelAcc modelKind shift_one)

private abbrev CheckBody := Bool → Usize → Result (ControlFlow (Bool × Usize) Bool)

private theorem all_loop {α : Type} (tables : Slice α) (predicate : α → Bool) (body : CheckBody)
    (more : ∀ i (hi : i.val < tables.length) j, i + 1#usize = ok j →
      body true i = ok (cont (predicate tables.val[i.val], j)))
    (stop : ∀ valid i, (valid = false ∨ ¬i.val < tables.length) → body valid i = ok (done valid)) :
    ∀ left valid i, i.val + left = tables.length →
      loop (fun state => body state.1 state.2) (valid, i) =
        ok (valid && (tables.val.drop i.val).all predicate) := by
  intro left
  induction left with
  | zero =>
    intro valid i finish
    have exhausted : tables.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using finish.symm.le)
    have done : ¬i.val < tables.length := by omega
    rw [loop]
    dsimp only
    rw [stop valid i (Or.inr done)]
    simp only [bind_ok, exhausted, List.all_nil, Bool.and_true]
  | succ left ih =>
    intro valid i progress
    have canRead : i.val < tables.length := by omega
    cases valid with
    | false =>
      rw [loop]
      dsimp only
      rw [stop false i (Or.inl rfl)]
      simp only [bind_ok, Bool.false_and]
    | true =>
      obtain ⟨next, inc, nextVal⟩ := next_index i tables.length canRead tables.length_ineq
      have tail := ih (predicate tables.val[i.val]) next (by omega)
      have drop : tables.val.drop i.val = tables.val[i.val] :: tables.val.drop next.val := by
        rw [nextVal, ← List.drop_eq_getElem_cons canRead]
      rw [loop]
      dsimp only
      rw [more i canRead next inc]
      simp only [bind_ok]
      rw [tail, drop]
      rfl

private theorem usize_eq (a b : Usize) : a = b ↔ a.val = b.val := by scalar_tac

private def private_ok (ext : Usize) (t : accumulator.PrivateTable) : Bool :=
  decide (t.extension_round.val < ext.val) && decide (t.point.val.length = t.log_size.val)

private theorem private_one (ext : Usize) (row : accumulator.PrivateTable) :
    (if row.extension_round < ext then ok (decide (row.point.len = row.log_size)) else ok false) =
      ok (private_ok ext row) := by
  change (if row.extension_round.val < ext.val then ok (decide (row.point.len = row.log_size)) else ok false) = _
  by_cases he : row.extension_round.val < ext.val
  · simp only [private_ok, he, ↓reduceIte, decide_true, Bool.true_and, usize_eq]
    rfl
  · simp only [private_ok, he, ↓reduceIte, decide_false, Bool.false_and]

theorem private_shape_refines (tables : Slice accumulator.PrivateTable) (ext : Usize) :
    slot_step.private_shape_ok tables ext = ok (tables.val.all (private_ok ext)) := by
  unfold slot_step.private_shape_ok slot_step.private_shape_ok_loop
  have scan := all_loop tables (private_ok ext) (slot_step.private_shape_ok_loop.body tables ext)
  have active (i : Usize) (hi : i.val < tables.length) (j : Usize) (inc : i + 1#usize = ok j) :
      slot_step.private_shape_ok_loop.body tables ext true i =
        ok (cont (private_ok ext tables.val[i.val], j)) := by
    let row := tables.val[i.val]
    have below : i < Slice.len tables := hi
    have read : Slice.index_usize tables i = ok row := slice_read tables i hi
    have flag := private_one ext row
    unfold slot_step.private_shape_ok_loop.body
    simp only [below, ↓reduceIte, read, bind_ok, flag, inc]
    rfl
  have stop (valid : Bool) (i : Usize) (endAt : valid = false ∨ ¬ i.val < tables.length) :
      slot_step.private_shape_ok_loop.body tables ext valid i = ok (done valid) := by
    rcases endAt with h | finish
    · subst valid
      simp [slot_step.private_shape_ok_loop.body]
    · have h : ¬ i < Slice.len tables := finish
      simp [slot_step.private_shape_ok_loop.body, h]
  have iz : (0#usize).val = 0 := by simp
  simpa only [iz, List.drop_zero, Bool.true_and] using scan active stop tables.length true 0#usize
    (by simp)

private def public_ok (main : Usize) : Table → Bool
  | .Public words => decide (words.val.length = 2 ^ main.val)
  | _ => true

theorem public_lengths_refine (tables : Slice Table) (main : Usize) (shift : main.val < UScalarTy.Usize.numBits) :
    slot_step.public_lengths_ok tables main = ok (tables.val.all (public_ok main)) := by
  unfold slot_step.public_lengths_ok slot_step.public_lengths_ok_loop
  have scan := all_loop tables (public_ok main) (slot_step.public_lengths_ok_loop.body tables main)
  obtain ⟨size, sizeRun, sizeVal⟩ := shift_one (1#usize) rfl main shift
  have active (i : Usize) (hi : i.val < tables.length) (j : Usize) (inc : i + 1#usize = ok j) :
      slot_step.public_lengths_ok_loop.body tables main true i =
        ok (cont (public_ok main tables.val[i.val], j)) := by
    have below : i < Slice.len tables := hi
    have read := slice_read tables i hi
    unfold slot_step.public_lengths_ok_loop.body
    simp only [below, ↓reduceIte, read, bind_ok]
    cases ht : tables.val[i.val] with
    | Eq point start => simp only [public_ok, bind_ok, inc]
    | Private => simp only [public_ok, bind_ok, inc]
    | Public words =>
      simp only [sizeRun, bind_ok, inc, public_ok, usize_eq, sizeVal]
      rfl
  have stop (valid : Bool) (i : Usize) (endAt : valid = false ∨ ¬ i.val < tables.length) :
      slot_step.public_lengths_ok_loop.body tables main valid i = ok (done valid) := by
    rcases endAt with h | finish
    · subst valid
      simp [slot_step.public_lengths_ok_loop.body]
    · have h : ¬ i < Slice.len tables := finish
      simp [slot_step.public_lengths_ok_loop.body, h]
  have iz : (0#usize).val = 0 := by simp
  simpa only [iz, List.drop_zero, Bool.true_and] using scan active stop tables.length true 0#usize
    (by simp)

end SlotVerify.Whole

#print axioms SlotVerify.Whole.private_shape_refines
#print axioms SlotVerify.Whole.public_lengths_refine
