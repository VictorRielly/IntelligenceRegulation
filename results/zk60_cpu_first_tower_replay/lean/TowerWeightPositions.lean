import SlotIrEvalBridge

set_option autoImplicit false
set_option Elab.async false

namespace TowerWeights

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (next_index slice_read)

abbrev WeightedSample := Usize × field.Fp2 × field.Fp2

def positionFits (domain : Usize) (x : WeightedSample) : Bool := decide (x.1.val < domain.val)

theorem positions_fit_refines (pairs : Slice WeightedSample) (domain : Usize) :
    generator_message.positions_fit pairs domain = ok (pairs.val.all (positionFits domain)) := by
  have run (remaining : Nat) : ∀ (i : Usize), i.val + remaining = pairs.length →
      generator_message.positions_fit_loop pairs domain i =
        ok ((pairs.val.drop i.val).all (positionFits domain)) := by
    induction remaining with
    | zero =>
      intro i done
      have stop : ¬ i < pairs.len := by
        change ¬ i.val < pairs.length
        omega
      have empty : pairs.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using done.ge)
      unfold generator_message.positions_fit_loop
      rw [loop]
      simp [generator_message.positions_fit_loop.body, stop, empty]
    | succ remaining ih =>
      intro i active
      have valid : i.val < pairs.length := by omega
      have live : i < pairs.len := valid
      let item := pairs.val[i.val]
      have read : Slice.index_usize pairs i = ok item := slice_read pairs i valid
      have peel : pairs.val.drop i.val = item :: pairs.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons valid
      generalize item = sample at read peel
      obtain ⟨pos, a, u⟩ := sample
      by_cases reject : pos ≥ domain
      · have fail : ¬ pos.val < domain.val := by exact Nat.not_lt_of_ge reject
        have rejected : domain.val ≤ pos.val := reject
        unfold generator_message.positions_fit_loop
        rw [loop]
        simp [generator_message.positions_fit_loop.body, live, read, rejected, peel, positionFits, fail]
      · have pass : pos.val < domain.val := by exact Nat.lt_of_not_ge reject
        obtain ⟨j, inc, jVal⟩ := next_index i pairs.length valid pairs.length_ineq
        have body : generator_message.positions_fit_loop.body pairs domain i = ok (cont j) := by
          simp [generator_message.positions_fit_loop.body, live, read, Nat.not_le_of_lt pass, inc]
        unfold generator_message.positions_fit_loop
        rw [loop]
        simp only [body, bind_ok]
        change generator_message.positions_fit_loop pairs domain j = _
        rw [ih j (by omega), jVal, peel]
        simp [positionFits, pass]
  have zero : (0#usize).val = 0 := rfl
  have start : (0#usize).val + pairs.length = pairs.length := by rw [zero, Nat.zero_add]
  simpa only [generator_message.positions_fit, zero, List.drop_zero] using run pairs.length 0#usize start

#print axioms positions_fit_refines

end TowerWeights
