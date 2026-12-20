import HostIndex

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result ControlFlow slot_weight_fold
open ZK60.Exec (Fp Fp2)
open D102.FieldBridge (toExecFp ofExecFp ofExecFp_toExecFp toExecFp_ofExecFp)
open SlotIrEval (indexed_loop next_index slice_read spec_success)
open alloc.vec (Vec)
open host_tables (HostTable)

private theorem native_padded (values : Slice field.Fp) (column width : Usize)
    (fits : width.val ≤ values.val.length) :
    host_tables.padded_value values column width =
      ok (ofExecFp (hostPadded (values.val.map toExecFp) column.val width.val)) := by
  by_cases live : column < width
  · have within : column.val < width.val := live
    have inside := within.trans_le fits
    simp only [host_tables.padded_value, live, ↓reduceIte, slice_read values column inside,
      hostPadded, within, mapped_field_at values column.val inside, ofExecFp_toExecFp]
  · have outside : ¬ column.val < width.val := live
    have zero : ofExecFp Fp.zero = field.Fp.ZERO := fp_zero_word ▸ ofExecFp_toExecFp field.Fp.ZERO
    simp only [host_tables.padded_value, live, ↓reduceIte, hostPadded, outside, zero]

private theorem native_rotary (values : Slice field.Fp) (index stride : Usize) (sine : Bool)
    (positive : stride.val ≠ 0) (tokenFits : index.val / stride.val < 128) (fits : 8192 ≤ values.val.length) :
    host_tables.rotary_value values index stride sine =
      ok (ofExecFp (hostRotary (values.val.map toExecFp) index.val stride.val sine)) := by
  have n128 : (128#usize).val = 128 := by scalar_tac
  have n64 : (64#usize).val = 64 := by scalar_tac
  obtain ⟨dimension, dimRun, dimVal⟩ :=
    spec_success (UScalar.rem_spec index (y := 128#usize) (by rw [n128]; decide))
  obtain ⟨token, tokenRun, tokenVal⟩ := UScalar.div_spec index (y := stride) positive
  obtain ⟨half, halfRun, halfVal⟩ :=
    spec_success (UScalar.rem_spec dimension (y := 64#usize) (by rw [n64]; decide))
  have tokenSmall : token.val < 128 := by rw [tokenVal]; exact tokenFits
  have halfSmall : half.val < 64 := by rw [halfVal, n64]; exact Nat.mod_lt _ (by decide)
  have limit : 8192 ≤ UScalar.max .Usize := by rw [UScalar.max_USize_eq]; scalar_tac
  obtain ⟨offset, offsetRun, offsetVal⟩ :=
    spec_success (UScalar.mul_spec (x := token) (y := 64#usize) (by rw [n64]; omega))
  obtain ⟨address, addressRun, addressVal⟩ :=
    spec_success (UScalar.add_spec (x := offset) (y := half) (by rw [offsetVal, n64]; omega))
  have inside : address.val < values.val.length := by rw [addressVal, offsetVal, n64]; omega
  let value := values.val[address.val]
  have read : Slice.index_usize values address = ok value := slice_read values address inside
  have addressExact : address.val = index.val / stride.val * 64 + index.val % 128 % 64 := by
    rw [addressVal, offsetVal, halfVal, tokenVal, dimVal, n128, n64]
  have exactValue : (values.val.map toExecFp).getD (index.val / stride.val * 64 + index.val % 128 % 64)
      Fp.zero = toExecFp value := by rw [← addressExact]; exact mapped_field_at values address.val inside
  have negated : field.Fp.sub field.Fp.ZERO value = ok (ofExecFp (Fp.zero.sub (toExecFp value))) := by
    simpa only [fp_zero_word] using fp_sub_run field.Fp.ZERO value
  have flip : dimension < 64#usize ↔ index.val % 128 < 64 := by
    change dimension.val < (64#usize).val ↔ _
    rw [dimVal, n128, n64]
  simp only [host_tables.rotary_value, dimRun, tokenRun, offsetRun, halfRun, addressRun, read, bind_ok,
    negated, flip, hostRotary, exactValue]
  cases sine with
  | false => simp
  | true => by_cases h : index.val % 128 < 64 <;> simp [h]

private theorem mod_index (index divisor : Usize) (positive : divisor.val ≠ 0) :
    ∃ residue, index % divisor = ok residue ∧ residue.val = index.val % divisor.val :=
  spec_success (UScalar.rem_spec index positive)

private theorem host_entry_runs (table : HostTable) (values : Slice field.Fp) (index : Usize)
    (fits : hostInputSize table ≤ values.val.length) (inside : index.val < hostSize table) :
    host_tables.host_entry table values index = ok (fromWord (hostEntry table (values.val.map toExecFp) index.val)) := by
  cases table with
  | SupportD =>
    obtain ⟨column, ran, col⟩ := mod_index index 4096#usize (by scalar_tac)
    have flag : column < 3072#usize ↔ index.val % 4096 < 3072 := by
      change column.val < (3072#usize).val ↔ _
      rw [col, show (4096#usize).val = 4096 by scalar_tac, show (3072#usize).val = 3072 by scalar_tac]
    simp only [host_tables.host_entry, ran, bind_ok, flag, native_indicator, native_from_base,
      toExecFp_ofExecFp, decide_eq_true_eq, hostEntry]
  | SupportL =>
    obtain ⟨limb, ran, limbVal⟩ := UScalar.div_spec index (y := 128#usize) (by scalar_tac)
    have flag : limb < 9#usize ↔ index.val / 128 < 9 := by
      change limb.val < (9#usize).val ↔ _
      rw [limbVal, show (128#usize).val = 128 by scalar_tac, show (9#usize).val = 9 by scalar_tac]
    simp only [host_tables.host_entry, ran, bind_ok, flag, native_indicator, native_from_base,
      toExecFp_ofExecFp, decide_eq_true_eq, hostEntry]
  | SupportF =>
    obtain ⟨column, ran, col⟩ := mod_index index 16384#usize (by scalar_tac)
    have flag : column < 9216#usize ↔ index.val % 16384 < 9216 := by
      change column.val < (9216#usize).val ↔ _
      rw [col, show (16384#usize).val = 16384 by scalar_tac, show (9216#usize).val = 9216 by scalar_tac]
    simp only [host_tables.host_entry, ran, bind_ok, flag, native_indicator, native_from_base,
      toExecFp_ofExecFp, decide_eq_true_eq, hostEntry]
  | CausalMask =>
    have n128 : (128#usize).val = 128 := by scalar_tac
    have positive : (128#usize).val ≠ 0 := by rw [n128]; decide
    obtain ⟨key, keyRun, keyVal⟩ := mod_index index 128#usize positive
    obtain ⟨block, blockRun, blockVal⟩ := UScalar.div_spec index (y := 128#usize) positive
    obtain ⟨query, queryRun, queryVal⟩ := mod_index block 128#usize positive
    have flag : key ≤ query ↔ index.val % 128 ≤ index.val / 128 % 128 := by
      change key.val ≤ query.val ↔ _
      rw [keyVal, queryVal, blockVal, n128]
    simp only [host_tables.host_entry, keyRun, blockRun, queryRun, bind_ok, flag, native_indicator,
      native_from_base, toExecFp_ofExecFp, decide_eq_true_eq, hostEntry]
  | Gamma =>
    obtain ⟨column, ran, col⟩ := mod_index index 4096#usize (by scalar_tac)
    have width : (3072#usize).val = 3072 := by scalar_tac
    have padded := native_padded values column 3072#usize (by simpa only [width, hostInputSize] using fits)
    simp only [host_tables.host_entry, ran, bind_ok, padded, native_from_base, toExecFp_ofExecFp,
      hostEntry, col, width, show (4096#usize).val = 4096 by scalar_tac]
  | Group =>
    obtain ⟨column, ran, col⟩ := mod_index index 16384#usize (by scalar_tac)
    have width : (9216#usize).val = 9216 := by scalar_tac
    have padded := native_padded values column 9216#usize (by simpa only [width, hostInputSize] using fits)
    simp only [host_tables.host_entry, ran, bind_ok, padded, native_from_base, toExecFp_ofExecFp,
      hostEntry, col, width, show (16384#usize).val = 16384 by scalar_tac]
  | QueryCosine | QuerySine =>
    simp only [hostInputSize, hostSize] at fits inside
    have stride : (4096#usize).val = 4096 := by scalar_tac
    have tokens : index.val / (4096#usize).val < 128 := by rw [stride]; omega
    simp only [host_tables.host_entry, native_rotary values index 4096#usize _ (by scalar_tac) tokens fits,
      bind_ok, native_from_base, toExecFp_ofExecFp, hostEntry, stride]
  | KeyCosine | KeySine =>
    simp only [hostInputSize, hostSize] at fits inside
    have stride : (1024#usize).val = 1024 := by scalar_tac
    have tokens : index.val / (1024#usize).val < 128 := by rw [stride]; omega
    simp only [host_tables.host_entry, native_rotary values index 1024#usize _ (by scalar_tac) tokens fits,
      bind_ok, native_from_base, toExecFp_ofExecFp, hostEntry, stride]
  | Ones =>
    simp only [host_tables.host_entry, bind_ok, native_from_base, host_fp_one, hostEntry]

theorem native_host_table (table : HostTable) (values : Slice field.Fp)
    (fits : hostInputSize table ≤ values.val.length) :
    ∃ output, host_tables.host_table table values = ok (.Ok output) ∧
      output.val.map toWord = hostValues table (values.val.map toExecFp) := by
  obtain ⟨len, lenRun, lenVal⟩ := host_len_runs table
  obtain ⟨minimum, minimumRun, minimumVal⟩ := host_input_len_runs table
  let indices := List.range len.val
  let entry := hostEntry table (values.val.map toExecFp)
  let body := fun (state : Vec field.Fp2 × Usize) =>
    host_tables.host_table_loop.body table values len state.1 state.2
  let inv := fun (index : Nat) (output : Vec field.Fp2) (model : List Fp2) =>
    output.val.map toWord = model ∧ output.val.length = index
  have count : indices.length = len.val := by simp [indices]
  have atEnd (out : Vec field.Fp2) (index : Usize) (finished : index.val = indices.length) :
      body (out, index) = ok (done out) := by
    have stopped : ¬ index < len := by change ¬ index.val < len.val; simp [count, finished]
    simp only [body, host_tables.host_table_loop.body, stopped, ite_false]
  have advance (out : Vec field.Fp2) (index : Usize) (expected : List Fp2)
      (inside : index.val < indices.length) (before : inv index.val out expected) :
      ∃ updated next, body (out, index) = ok (cont (updated, next)) ∧ next.val = index.val + 1 ∧
        inv next.val updated (expected ++ [entry indices[index.val]]) := by
    have within : index.val < len.val := by simpa only [count] using inside
    have limit : len.val ≤ Usize.max := by scalar_tac
    obtain ⟨next, moved, nextVal⟩ := next_index index len.val within limit
    let data := fromWord (entry index.val)
    have computed : host_tables.host_entry table values index = ok data :=
      host_entry_runs table values index fits (by simpa only [lenVal] using within)
    have room : out.val.length < Usize.max := by have old := before.2; omega
    obtain ⟨updated, pushed, updatedValues⟩ := spec_success (Vec.push_spec out data room)
    have active : index < len := within
    refine ⟨updated, next, ?_, nextVal, ?_⟩
    · simp only [body, host_tables.host_table_loop.body, active, ↓reduceIte, computed, pushed, moved, bind_ok]
    · exact ⟨by simp [updatedValues, before.1, data, indices], by simp [updatedValues, before.2, nextVal]⟩
  obtain ⟨output, ran, words, _⟩ := indexed_loop indices (fun acc index => acc ++ [entry index]) body inv
    atEnd advance indices.length (Vec.with_capacity field.Fp2 len) 0#usize []
    (by simp) (by simp [inv, Vec.with_capacity, Vec.new])
  have allowed : ¬ Slice.len values < minimum := by
    change ¬ (Slice.len values).val < minimum.val
    rw [Slice.len_val, minimumVal]
    exact Nat.not_lt.mpr fits
  refine ⟨output, ?_, ?_⟩
  · simp only [host_tables.host_table, minimumRun, bind_ok, allowed, ite_false, lenRun, host_tables.host_table_loop]
    rw [ran, bind_ok]
  · have mapFold (xs : List Nat) (out : List Fp2) :
        xs.foldl (fun acc index => acc ++ [entry index]) out = out ++ xs.map entry := by
      induction xs generalizing out with
      | nil => simp
      | cons index rest ih => simp [ih, List.append_assoc]
    simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, mapFold, List.nil_append,
      hostValues, indices, lenVal, entry] using words

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.native_host_table
