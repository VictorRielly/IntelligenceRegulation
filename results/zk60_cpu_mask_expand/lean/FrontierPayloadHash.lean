import FrontierCanonicalNative
import SlotVerifyBytes

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPayload

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig)
open D102.TranscriptBridge (toExecBytes toExecBytes_append toExecDig_toList)

abbrev NativeDigest := Array U8 32#usize

theorem salt_input_refines (salt : NativeDigest) (words : Slice U8)
    (room : 32 + words.length ≤ Usize.max) :
    ∃ input, frontier_payload.salt_input salt words = ok input ∧
      input.val = salt.val ++ words.val := by
  let empty := alloc.vec.Vec.new U8
  have emptyLength : empty.length = 0 := rfl
  have saltLength : salt.to_slice.length = 32 := Array.length_to_slice salt
  obtain ⟨first, firstRun, firstValues⟩ := extend_bytes empty salt.to_slice (by omega)
  have firstLength : first.length = 32 := by
    simp only [alloc.vec.Vec.length, firstValues, List.length_append]
    change empty.length + salt.to_slice.length = 32
    omega
  obtain ⟨input, inputRun, values⟩ := extend_bytes first words (by omega)
  refine ⟨input, ?_, ?_⟩
  · simp only [frontier_payload.salt_input, lift, firstRun, bind_ok, inputRun, empty]
  · simp only [values, firstValues, empty, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
      List.nil_append, Array.val_to_slice]

theorem leaf_hash_steps {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (key : Option NativeDigest)
    (rows : Usize) (payload : Slice U8) (salt : NativeDigest)
    (present : 32 + 8 * rows.val ≤ payload.length) :
    ∃ width words input digest,
      rows * 8#usize = ok width ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        payload ⟨width⟩ = ok words ∧
      frontier_payload.salt_input salt words = ok input ∧
      step.digest hash key input.deref = ok digest ∧
      toExecDig digest = H ⟨key.map toExecDig,
        (toExecDig salt).toList ++ (toExecBytes payload.val).take (8 * rows.val)⟩ := by
  have capacity : payload.length ≤ Usize.max := payload.length_ineq
  obtain ⟨width, widthRun, widthValue⟩ := SlotIrEval.spec_success
    (Usize.mul_spec (x := rows) (y := 8#usize) (by change rows.val * 8 ≤ Usize.max; omega))
  have widthExact : width.val = 8 * rows.val := by
    change width.val = rows.val * 8 at widthValue
    omega
  obtain ⟨words, wordsRun, wordsValues, wordsLength⟩ := SlotIrEval.spec_success
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨width⟩ payload
      (by change width.val ≤ payload.length; omega))
  have wordContents : words.val = payload.val.take (8 * rows.val) := by
    simpa only [List.slice, List.drop_zero, widthExact, Nat.sub_zero] using wordsValues
  have wordLength : words.length = 8 * rows.val := by simpa only [widthExact] using wordsLength
  obtain ⟨input, inputRun, inputValues⟩ := salt_input_refines salt words (by omega)
  obtain ⟨digest, digestRun, digestValue⟩ := agrees key input.deref
  refine ⟨width, words, input, digest, widthRun, wordsRun, inputRun, digestRun, ?_⟩
  rw [digestValue]
  simp only [alloc.vec.Vec.deref, Slice.from_val, inputValues,
    toExecDig_toList, wordContents, toExecBytes, List.map_append, List.map_take]

end SlotVerify.FrontierPayload

#print axioms SlotVerify.FrontierPayload.salt_input_refines
#print axioms SlotVerify.FrontierPayload.leaf_hash_steps
