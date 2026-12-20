import TowerTargetAssembly

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 155000
set_option maxRecDepth 128

namespace TowerLater

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (addPrefix vadd)
open SlotIrEval (toWord fromWord toWord_fromWord next_index slice_read spec_success)

theorem update_data_refines (weights coefficients : Slice field.Fp2) (amount : field.Fp2)
    (fits : coefficients.length ≤ weights.length) :
    ∃ out, later_rung.update_weights_loop weights coefficients amount 0#usize = ok out ∧
      out.length = weights.length ∧
      out.val.map toWord = addPrefix (weights.val.map toWord)
        (coefficients.val.map fun c => (toWord c).mul (toWord amount)) := by
  let delta := fun c : field.Fp2 => (toWord c).mul (toWord amount)
  have pass (rem : Nat) : ∀ (start : Slice field.Fp2) (i : Usize),
      i.val + rem = coefficients.length → coefficients.length ≤ start.length →
      ∃ out, later_rung.update_weights_loop start coefficients amount i = ok out ∧
        out.length = start.length ∧
        out.val.map toWord = (start.val.take i.val).map toWord ++
          addPrefix ((start.val.drop i.val).map toWord) ((coefficients.val.drop i.val).map delta) := by
    induction rem with
    | zero =>
      intro start i finished _
      have stop : ¬ i < coefficients.len := by change ¬ i.val < coefficients.length; omega
      have dropped : coefficients.val.drop i.val = [] := List.drop_eq_nil_of_le (by
        change coefficients.length ≤ i.val
        omega)
      refine ⟨start, ?_, rfl, ?_⟩
      · unfold later_rung.update_weights_loop
        rw [loop]
        simp [later_rung.update_weights_loop.body, stop]
      · simp [dropped, addPrefix, vadd, ← List.map_append]
    | succ rem ih =>
      intro start i active contained
      have present : i.val < coefficients.length := by omega
      have activeWeights : i.val < start.length := by omega
      have live : i < coefficients.len := present
      let weight := start.val[i.val]
      let coeff := coefficients.val[i.val]
      let newWeight := fromWord ((toWord weight).add (delta coeff))
      let updated := start.set i newWeight
      have readOld : Slice.index_usize start i = ok weight := slice_read start i activeWeights
      have readCoeff : Slice.index_usize coefficients i = ok coeff := slice_read coefficients i present
      obtain ⟨dest, ran, content⟩ := spec_success (Slice.update_spec start i newWeight activeWeights)
      have update : Slice.update start i newWeight = ok updated := ran.trans (congrArg Result.ok content)
      have setVal : updated.val = start.val.set i.val newWeight := Slice.set_val_eq _ _ _
      have sameSize : updated.length = start.length := by
        change updated.val.length = start.val.length
        rw [setVal, List.length_set]
      obtain ⟨j, inc, jVal⟩ := next_index i coefficients.length present coefficients.length_ineq
      obtain ⟨out, tailResult, size, returned⟩ := ih updated j (by omega) (by rwa [sameSize])
      have body : later_rung.update_weights_loop.body coefficients amount start i = ok (cont (updated, j)) := by
        simp only [later_rung.update_weights_loop.body, live, if_true, readOld, readCoeff, SlotIrEval.mul_run,
          SlotIrEval.add_run, toWord_fromWord, inc, bind_ok]
        change (do let next ← Slice.update start i newWeight; ok (cont (next, j))) = _
        simp only [update, bind_tc_ok]
      refine ⟨out, ?_, size.trans sameSize, ?_⟩
      · unfold later_rung.update_weights_loop
        rw [loop]
        simp only [body, bind_ok]
        exact tailResult
      · have taken : updated.val.take j.val = start.val.take i.val ++ [newWeight] := by
          have inUpdated : i.val < updated.val.length := by change i.val < updated.length; rwa [sameSize]
          have kept : updated.val.take i.val = start.val.take i.val := by
            rw [setVal, List.take_set_of_le (Nat.le_refl _)]
          have replaced : updated.val[i.val] = newWeight := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem inUpdated, setVal, List.getElem?_set_self activeWeights]
          rw [jVal, List.take_succ_eq_append_getElem inUpdated, kept, replaced]
        have dropped : updated.val.drop j.val = start.val.drop (i.val + 1) := by
          rw [jVal, setVal, List.drop_set_of_lt (Nat.lt_succ_self _)]
        have oldWeights : start.val.drop i.val = weight :: start.val.drop (i.val + 1) :=
          List.drop_eq_getElem_cons activeWeights
        have oldCoefficients : coefficients.val.drop i.val = coeff :: coefficients.val.drop (i.val + 1) :=
          List.drop_eq_getElem_cons present
        rw [returned, taken, dropped, jVal, oldWeights, oldCoefficients]
        simp only [addPrefix, vadd, List.map_append, List.map_singleton, List.map_cons, List.zipWith_cons_cons,
          List.cons_append, List.singleton_append, List.append_assoc, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
          List.map_nil, List.nil_append,
          newWeight, toWord_fromWord]
  obtain ⟨out, run, size, rendered⟩ := pass coefficients.length weights 0#usize (by simp) fits
  refine ⟨out, run, size, ?_⟩
  simpa only [show (0#usize).val = 0 from rfl, List.take_zero, List.map_nil, List.nil_append, List.drop_zero, delta]
    using rendered

#print axioms update_data_refines

end TowerLater
