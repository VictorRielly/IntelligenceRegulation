import MaskWeightModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskWeights

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (toWord fromWord spec_success indexed_loop slice_read next_index)
open ZK60.Exec (addPrefix)

theorem add_prefix_refines (row weights : Slice field.Fp2) (scale : field.Fp2)
    (fits : weights.length ≤ row.length) :
    ∃ result, mask_weights.add_prefix row weights scale = ok result ∧
      result.length = row.length ∧
      result.val.map toWord = addPrefix (toWord scale) (row.val.map toWord) (weights.val.map toWord) := by
  change weights.val.length ≤ row.val.length at fits
  let body := fun state : Slice field.Fp2 × Usize =>
    mask_weights.add_prefix_loop.body weights scale state.1 state.2
  let inv := fun j (current : Slice field.Fp2) (_ : Unit) =>
    current.val.length = row.val.length ∧ current.val.map toWord =
      addPrefix (toWord scale) (row.val.map toWord) ((weights.val.map toWord).take j)
  have atEnd (current : Slice field.Fp2) (j : Usize) (ending : j.val = weights.val.length) :
      body (current, j) = ok (done current) := by
    have stopped : ¬ j < weights.len := by change ¬ j.val < weights.val.length; omega
    simp only [body, mask_weights.add_prefix_loop.body, stopped, ↓reduceIte]
  have advance (current : Slice field.Fp2) (j : Usize) (a : Unit)
      (within : j.val < weights.val.length) (valid : inv j.val current a) :
      ∃ next k, body (current, j) = ok (cont (next, k)) ∧ k.val = j.val + 1 ∧ inv k.val next a := by
    obtain ⟨sameLength, view⟩ := valid
    have atCurrent : j.val < current.val.length := by omega
    have active : j < weights.len := within
    have nativeWord : toWord current.val[j.val] = (row.val.map toWord)[j.val]'(by simp; omega) := by
      have tail := addPrefix_after (toWord scale) (row.val.map toWord)
        ((weights.val.map toWord).take j.val) j.val (by simp) (by simp; omega)
      have atView := congrArg (fun xs : List ZK60.Exec.Fp2 => xs[j.val]?) view
      rw [List.getElem?_eq_getElem (by simpa using atCurrent),
        List.getElem?_eq_getElem (by rw [addPrefix_length]; simp; omega)] at atView
      simpa only [List.getElem_map] using (Option.some.inj atView).trans tail
    let word := fromWord ((toWord current.val[j.val]).add ((toWord scale).mul (toWord weights.val[j.val])))
    have update : Slice.update current j word = ok (current.set j word) := by
      obtain ⟨out, run, value⟩ := spec_success (Slice.update_spec current j word atCurrent)
      simpa only [value] using run
    obtain ⟨k, inc, moved⟩ := next_index j weights.length within weights.length_ineq
    refine ⟨current.set j word, k, ?_, moved, ?_⟩
    · simp only [body, mask_weights.add_prefix_loop.body, active, ↓reduceIte,
        slice_read current j atCurrent, slice_read weights j within,
        SlotIrEval.mul_run, SlotIrEval.add_run, SlotIrEval.toWord_fromWord, bind_ok,
        inc]
      change Std.bind (Slice.update current j word) (fun s => ok (cont (s, k))) = _
      rw [update, bind_ok]
    · constructor
      · simpa using sameLength
      · have wordView : toWord word =
            ((row.val.map toWord)[j.val]'(by simp; omega)).add
              ((toWord scale).mul ((weights.val.map toWord)[j.val]'(by simpa using within))) := by
          simp only [word, SlotIrEval.toWord_fromWord, nativeWord, List.getElem_map]
          rfl
        have setView : (current.set j word).val.map toWord =
            (addPrefix (toWord scale) (row.val.map toWord) ((weights.val.map toWord).take j.val)).set j.val
              (((row.val.map toWord)[j.val]'(by simp; omega)).add
                ((toWord scale).mul ((weights.val.map toWord)[j.val]'(by simpa using within)))) := by
          simp only [Slice.set_val_eq, List.map_set, view, wordView]
        change (current.set j word).val.map toWord = _
        rw [setView, moved]
        exact (addPrefix_take_next (toWord scale) (row.val.map toWord) (weights.val.map toWord) j.val
          (by simpa using within) (by simpa using fits)).symm
  obtain ⟨out, run, length, view⟩ := indexed_loop weights.val (fun (a : Unit) _ => a) body inv
    atEnd advance weights.length row 0#usize () (by simp) (by simp [inv, addPrefix])
  refine ⟨out, ?_, length, ?_⟩
  · simpa only [mask_weights.add_prefix, mask_weights.add_prefix_loop, body] using run
  · have all : (weights.val.map toWord).take weights.val.length = weights.val.map toWord :=
      List.take_of_length_le (by simp)
    rw [all] at view
    exact view

end SlotVerify.MaskWeights

#print axioms SlotVerify.MaskWeights.add_prefix_refines
