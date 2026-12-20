import LookupEntry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result ControlFlow slot_weight_fold
open ZK60.Exec (Fp2)
open SlotIrEval (indexed_loop next_index spec_success)
open alloc.vec (Vec)

theorem native_lookup_table (input : lookup_tables.LookupInputs) (table : Usize)
    (exp : Int → Int) (act : Nat → Int → Int) (placed : LookupRowsPlaced input exp act)
    (tableFits : table.val < 25) :
    ∃ output, lookup_tables.lookup_table input table = ok (.Ok output) ∧
      output.val.map toWord = (List.range 16384).map (fun idx =>
        lookupEntryModel exp act input.groups.val table.val idx (toWord input.beta) (toWord input.gamma)) := by
  let size := 16384#usize
  have sizeVal : size.val = 16384 := by dsimp [size]; scalar_tac
  have width : (4096#usize).val = 4096 := by scalar_tac
  have room : 16384 ≤ UScalar.max .Usize := by rw [UScalar.max_USize_eq]; scalar_tac
  have bound := placed.groupsFit
  obtain ⟨entries, sizeRun, entriesVal⟩ :=
    spec_success (UScalar.mul_spec (x := input.groups) (y := 4096#usize) (by rw [width]; omega))
  rw [width] at entriesVal
  let beta2 := fromWord ((toWord input.beta).mul (toWord input.beta))
  have betaRun : field.Fp2.mul input.beta input.beta = ok beta2 := mul_run _ _
  have square : toWord beta2 = (toWord input.beta).mul (toWord input.beta) := toWord_fromWord _
  let indices := List.range 16384
  let entry := fun idx => lookupEntryModel exp act input.groups.val table.val idx (toWord input.beta) (toWord input.gamma)
  let body := fun (state : Vec field.Fp2 × Usize) =>
    lookup_tables.lookup_table_loop1.body input.exp input.activation input.groups input.beta input.gamma
      table entries beta2 state.1 state.2
  let inv := fun (index : Nat) (output : Vec field.Fp2) (model : List Fp2) =>
    output.val.map toWord = model ∧ output.val.length = index
  have count : indices.length = 16384 := List.length_range
  have atEnd (out : Vec field.Fp2) (index : Usize) (finished : index.val = indices.length) :
      body (out, index) = ok (done out) := by
    have stopped : ¬ index < size := by
      change ¬ index.val < size.val
      rw [finished, count, sizeVal]
      exact Nat.lt_irrefl _
    simp only [body, lookup_tables.lookup_table_loop1.body, show size = 16384#usize from rfl] at stopped ⊢
    simp only [stopped, ite_false]
  have advance (out : Vec field.Fp2) (index : Usize) (expected : List Fp2)
      (inside : index.val < indices.length) (before : inv index.val out expected) :
      ∃ updated next, body (out, index) = ok (cont (updated, next)) ∧ next.val = index.val + 1 ∧
        inv next.val updated (expected ++ [entry indices[index.val]]) := by
    have within : index.val < 16384 := by simpa only [count] using inside
    have limit : 16384 ≤ Usize.max := by simpa only [UScalar.max_USize_eq] using room
    obtain ⟨next, moved, nextVal⟩ := next_index index 16384 within limit
    let data := fromWord (entry index.val)
    have eta : lookup_tables.LookupInputs.mk input.exp input.activation input.groups input.beta input.gamma =
        input := by cases input; rfl
    have computed : lookup_tables.lookup_entry input entries table index beta2 = ok data :=
      native_lookup_entry input entries table index beta2 exp act placed entriesVal tableFits within square
    have capacity : out.val.length < Usize.max := by have old := before.2; omega
    obtain ⟨updated, pushed, updatedValues⟩ := spec_success (Vec.push_spec out data capacity)
    have active : index < 16384#usize := by change index.val < size.val; rwa [sizeVal]
    refine ⟨updated, next, ?_, nextVal, ?_⟩
    · simp only [body, lookup_tables.lookup_table_loop1.body, active, ↓reduceIte, eta, computed, pushed, moved, bind_ok]
    · exact ⟨by simp [updatedValues, before.1, data, indices], by simp [updatedValues, before.2, nextVal]⟩
  obtain ⟨output, ran, words, _⟩ := indexed_loop indices (fun acc index => acc ++ [entry index]) body inv
    atEnd advance indices.length (Vec.with_capacity field.Fp2 size) 0#usize []
    (by simp) (by simp [inv, Vec.with_capacity, Vec.new])
  have loopRun : lookup_tables.lookup_table_loop1 input.exp input.activation input.groups input.beta input.gamma
      table entries beta2 (Vec.with_capacity field.Fp2 16384#usize) 0#usize = ok output := by
    change loop body (Vec.with_capacity field.Fp2 size, 0#usize) = _
    exact ran
  have indexOk : ¬ table ≥ 25#usize := by
    change ¬ (25#usize).val ≤ table.val
    rw [show (25#usize).val = 25 by scalar_tac]
    exact Nat.not_le.mpr tableFits
  have groupsPositive : input.groups ≠ 0#usize := by
    intro no
    have positive := placed.groupsNonzero
    rw [no] at positive
    simp at positive
  have groupsFit : ¬ input.groups > 4#usize := by
    change ¬ (4#usize).val < input.groups.val
    rw [show (4#usize).val = 4 by scalar_tac]
    exact Nat.not_lt.mpr placed.groupsFit
  have expLen : Slice.len input.exp = 256#usize := UScalar.eq_of_val_eq (by
    rw [Slice.len_val, show (256#usize).val = 256 by scalar_tac]
    exact placed.expSize)
  have actLen : Slice.len input.activation = entries := UScalar.eq_of_val_eq (by
    rw [Slice.len_val, entriesVal]
    exact placed.actSize)
  refine ⟨output, ?_, ?_⟩
  · simp only [lookup_tables.lookup_table, indexOk, groupsPositive, groupsFit, expLen, actLen,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, sizeRun, bind_ok, betaRun,
      native_lookup_centers input exp act placed, loopRun]
  · have mapFold (xs : List Nat) (initial : List Fp2) :
        xs.foldl (fun acc index => acc ++ [entry index]) initial = initial ++ xs.map entry := by
      induction xs generalizing initial with
      | nil => simp
      | cons index rest ih => simp [ih, List.append_assoc]
    simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, mapFold, List.nil_append, indices, entry] using words

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.native_lookup_table
