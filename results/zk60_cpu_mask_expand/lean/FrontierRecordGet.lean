import FrontierBackward

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierTables

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (spec_success slice_read)

theorem record_get_native (records : Slice (Usize × alloc.vec.Vec U8)) (key : Usize) :
    frontier_tables.record_get records key =
      ok ((records.val.reverse.find? (fun e => decide (e.1 = key))).map
        (fun e => alloc.vec.Vec.deref e.2)) := by
  let body := frontier_tables.record_get_loop.body records key
  have zero : ∀ i, i.val = 0 → body i = ok (done none) := by
    intro i atZero
    have stop : ¬ i > 0#usize := by change ¬ i.val > 0; omega
    simp only [body, frontier_tables.record_get_loop.body, stop, ↓reduceIte]
  have step : ∀ i, 0 < i.val → i.val ≤ records.val.length →
      ∃ (j : Usize) (inside : j.val < records.val.length), j.val + 1 = i.val ∧
        body i = ok (if decide (records.val[j.val].1 = key) then
          done (some (alloc.vec.Vec.deref records.val[j.val].2)) else cont j) := by
    intro i positive bound
    obtain ⟨j, decrement, moved, _⟩ := spec_success
      (Usize.sub_spec (x := i) (y := 1#usize) (by change 1 ≤ i.val; omega))
    change j.val = i.val - 1 at moved
    have inside : j.val < records.val.length := by omega
    rcases entryEq : records.val[j.val] with ⟨entryKey, payload⟩
    have readEntry := slice_read records j inside
    rw [entryEq] at readEntry
    have more : i > 0#usize := positive
    refine ⟨j, inside, by omega, ?_⟩
    simp only [body, frontier_tables.record_get_loop.body, more, ↓reduceIte,
      decrement, bind_ok, readEntry, uncurry_apply_pair, entryEq, decide_eq_true_eq]
    by_cases found : entryKey = key <;> simp [found]
  have ran := backward_find records.val (fun e => decide (e.1 = key))
    (fun e => alloc.vec.Vec.deref e.2) body zero step records.val.length records.len rfl (by omega)
  simpa only [frontier_tables.record_get, frontier_tables.record_get_loop,
    body, List.take_length] using ran

end SlotVerify.FrontierTables

#print axioms SlotVerify.FrontierTables.record_get_native
