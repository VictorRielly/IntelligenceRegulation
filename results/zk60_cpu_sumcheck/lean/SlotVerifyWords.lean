import SlotVerifyBytes
import SlotIrEval.Loop

set_option autoImplicit false

namespace SlotIrEval

abbrev values (s : Aeneas.Std.Slice slot_ir_eval.field.Fp2) : List Word := s.val.map toWord

end SlotIrEval

namespace SlotVerify

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (HIn Dig Tr)
open D102.TranscriptBridge (toExecBytes toExecBytes_append toExecBytes_nil)
open SlotIrEval (toWord fromWord next_index slice_read)

private theorem bytes_of_word (word : field.Fp2) :
    ∃ bytes, field.Fp2.to_bytes word = ok bytes ∧ toExecBytes bytes.val = (toWord word).toBytes := by
  rcases word with ⟨lo, hi⟩
  exact D102.TranscriptBridge.field_fp2_to_bytes_eq (⟨lo, hi⟩ : transcript_spike.field.Fp2)

private def encoded (values : List field.Fp2) : List UInt8 :=
  values.flatMap fun word => (toWord word).toBytes

private theorem buffer_loop (values : Slice field.Fp2) (remaining : Nat) :
    ∀ (buffer : ByteVec) (i : Std.Usize), i.val + remaining = values.length →
      buffer.length + 16 * remaining ≤ Usize.max →
      ∃ result, slot_ir_eval.Transcript.absorb_fp2_loop values buffer i = ok result ∧
        result.length = buffer.length + 16 * remaining ∧
        toExecBytes result.val = toExecBytes buffer.val ++ encoded (values.val.drop i.val) := by
  induction remaining with
  | zero =>
    intro buffer i size _
    have stop : ¬ i < values.len := by change ¬ i.val < values.length; omega
    have endList : values.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using size.ge)
    refine ⟨buffer, ?_, by simp, by simp [endList, encoded]⟩
    unfold slot_ir_eval.Transcript.absorb_fp2_loop
    rw [loop]
    simp [slot_ir_eval.Transcript.absorb_fp2_loop.body, stop]
  | succ remaining ih =>
    intro buffer i size fit
    have more : i < values.len := by change i.val < values.length; omega
    have index : i.val < values.length := more
    let word := values.val[i.val]
    have read : Slice.index_usize values i = ok word := slice_read values i index
    obtain ⟨bytes, serialize, serialized⟩ := bytes_of_word word
    have width : bytes.to_slice.length = 16 := Array.length_to_slice _
    obtain ⟨nextBuffer, append, appended⟩ := extend_bytes buffer bytes.to_slice (by omega)
    have bufferSize : nextBuffer.length = buffer.length + 16 := by
      change nextBuffer.val.length = buffer.val.length + 16
      change bytes.to_slice.val.length = 16 at width
      rw [appended, List.length_append, width]
    obtain ⟨next, inc, nextIndex⟩ := next_index i values.length index values.length_ineq
    have run : slot_ir_eval.Transcript.absorb_fp2_loop.body values buffer i = ok (cont (nextBuffer, next)) := by
      simp only [slot_ir_eval.Transcript.absorb_fp2_loop.body, more, ↓reduceIte, lift, read, serialize, append,
        inc, bind_ok]
    obtain ⟨result, rest, resultSize, resultContent⟩ := ih nextBuffer next (by omega) (by omega)
    refine ⟨result, ?_, by omega, ?_⟩
    · unfold slot_ir_eval.Transcript.absorb_fp2_loop
      rw [loop]
      simp only [run, bind_ok]
      exact rest
    · have peel : values.val.drop i.val = word :: values.val.drop (i.val + 1) := List.drop_eq_getElem_cons index
      rw [resultContent, appended, toExecBytes_append, Array.val_to_slice, serialized, nextIndex, peel]
      simp [encoded, List.append_assoc]

theorem absorb_fp2_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : slot_ir_eval.Transcript)
    (label : Slice Std.U8) (values : Slice field.Fp2)
    (fits : 32 + 8 + label.length + 8 + 16 * values.length ≤ Usize.max) :
    slot_ir_eval.Transcript.absorb_fp2 step t hash label values =
      ok (nativeTr ((modelTr t).absorbFp2 H (toExecBytes label.val) (values.val.map toWord))) := by
  let empty := alloc.vec.Vec.new Std.U8
  have emptySize : empty.length = 0 := rfl
  obtain ⟨result, run, size, content⟩ := buffer_loop values values.length empty 0#usize (by simp) (by omega)
  have len : (alloc.vec.Vec.deref result).length = 16 * values.length := by
    have same : (alloc.vec.Vec.deref result).length = result.length := by
      simp [alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.length]
    omega
  unfold slot_ir_eval.Transcript.absorb_fp2
  rw [run, bind_ok, absorb_refines step hash H agrees t label _ (by omega)]
  simp only [alloc.vec.Vec.deref, Slice.from_val, content, show empty.val = [] from rfl,
    show (0#usize).val = 0 from rfl, List.drop_zero, toExecBytes_nil, List.nil_append,
    Tr.absorbFp2, encoded, List.flatMap_map]

end SlotVerify

#print axioms SlotVerify.absorb_fp2_refines
