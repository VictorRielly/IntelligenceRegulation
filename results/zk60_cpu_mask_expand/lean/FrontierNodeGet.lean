import FrontierBackward

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierTables

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (spec_success slice_read)

theorem node_get_native (nodes : Slice (Usize × Usize × Array U8 32#usize))
    (level position : Usize) :
    frontier_tables.node_get nodes level position =
      ok ((nodes.val.reverse.find? (fun e => decide (e.1 = level ∧ e.2.1 = position))).map
        (fun e => e.2.2)) := by
  let body := frontier_tables.node_get_loop.body nodes level position
  have zero : ∀ i, i.val = 0 → body i = ok (done none) := by
    intro i atZero
    have stop : ¬ i > 0#usize := by change ¬ i.val > 0; omega
    simp only [body, frontier_tables.node_get_loop.body, stop, ↓reduceIte]
  have step : ∀ i, 0 < i.val → i.val ≤ nodes.val.length →
      ∃ (j : Usize) (inside : j.val < nodes.val.length), j.val + 1 = i.val ∧
        body i = ok (if decide (nodes.val[j.val].1 = level ∧ nodes.val[j.val].2.1 = position)
          then done (some nodes.val[j.val].2.2) else cont j) := by
    intro i positive bound
    obtain ⟨j, decrement, moved, _⟩ := spec_success
      (Usize.sub_spec (x := i) (y := 1#usize) (by change 1 ≤ i.val; omega))
    change j.val = i.val - 1 at moved
    have inside : j.val < nodes.val.length := by omega
    rcases entryEq : nodes.val[j.val] with ⟨entryLevel, entryPosition, digest⟩
    have readEntry := slice_read nodes j inside
    rw [entryEq] at readEntry
    have more : i > 0#usize := positive
    refine ⟨j, inside, by omega, ?_⟩
    simp only [body, frontier_tables.node_get_loop.body, more, ↓reduceIte,
      decrement, bind_ok, readEntry, uncurry_apply_pair, entryEq, decide_eq_true_eq]
    by_cases sameLevel : entryLevel = level <;>
      by_cases samePosition : entryPosition = position <;> simp [sameLevel, samePosition]
  have ran := backward_find nodes.val (fun e => decide (e.1 = level ∧ e.2.1 = position))
    (fun e => e.2.2) body zero step nodes.val.length nodes.len rfl (by omega)
  simpa only [frontier_tables.node_get, frontier_tables.node_get_loop,
    body, List.take_length] using ran

end SlotVerify.FrontierTables

#print axioms SlotVerify.FrontierTables.node_get_native
