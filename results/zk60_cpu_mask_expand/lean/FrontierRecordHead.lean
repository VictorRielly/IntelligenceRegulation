import FrontierPathBytes

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierRestore

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (le64)
open D102.TranscriptBridge (toExecBytes toExecBytes_append)

theorem append_record_head (out : alloc.vec.Vec U8) (position : Usize) (payload : Slice U8)
    (room : out.val.length + 8 + payload.val.length ≤ Usize.max) :
    ∃ middle next,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out
        (core.num.U64.to_le_bytes (UScalar.cast .U64 position)).to_slice = ok middle ∧
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 middle payload = ok next ∧
      toExecBytes next.val = toExecBytes out.val ++ le64 (UInt64.ofNat position.val) ++ toExecBytes payload.val ∧
      next.val.length = out.val.length + 8 + payload.val.length := by
  let encoded := core.num.U64.to_le_bytes (UScalar.cast .U64 position)
  have encodedSize : encoded.val.length = 8 := encoded.property
  have sliceSize : encoded.to_slice.length = 8 := Array.length_to_slice encoded
  obtain ⟨middle, firstRun, firstValues⟩ := SlotVerify.extend_bytes out encoded.to_slice (by
    change out.val.length + encoded.to_slice.length ≤ Usize.max
    rw [sliceSize]
    omega)
  simp only [Array.val_to_slice] at firstValues
  have middleSize : middle.val.length = out.val.length + 8 := by
    rw [firstValues, List.length_append, encodedSize]
  obtain ⟨next, nextRun, nextValues⟩ := SlotVerify.extend_bytes middle payload (by
    change middle.val.length + payload.val.length ≤ Usize.max
    rw [middleSize]
    exact room)
  refine ⟨middle, next, firstRun, nextRun, ?_, ?_⟩
  · rw [nextValues, toExecBytes_append, firstValues, toExecBytes_append]
    have view : toExecBytes encoded.val = le64 (UInt64.ofNat position.val) := position_bytes position
    rw [view, List.append_assoc]
  · rw [nextValues, List.length_append, middleSize]

end SlotVerify.FrontierRestore

#print axioms SlotVerify.FrontierRestore.append_record_head
