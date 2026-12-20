import FrontierInitialOne
import SlotVerifyBytes

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes toExecBytes_append)

theorem payload_buffers (header aPayload hPayload : Slice U8)
    (aRoom : header.val.length + aPayload.val.length ≤ Usize.max)
    (hRoom : header.val.length + hPayload.val.length ≤ Usize.max) :
    ∃ base aWire hWire,
      alloc.slice.Slice.to_vec core.clone.CloneU8 header = ok base ∧
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 base aPayload = ok aWire ∧
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 base hPayload = ok hWire ∧
      toExecBytes aWire.val = toExecBytes header.val ++ toExecBytes aPayload.val ∧
      toExecBytes hWire.val = toExecBytes header.val ++ toExecBytes hPayload.val := by
  obtain ⟨base, copied, baseValues⟩ := FrontierInitial.bytes_to_vec header
  obtain ⟨aWire, aRun, aValues⟩ := SlotVerify.extend_bytes base aPayload (by
    change base.val.length + aPayload.val.length ≤ Usize.max
    rw [baseValues]
    exact aRoom)
  obtain ⟨hWire, hRun, hValues⟩ := SlotVerify.extend_bytes base hPayload (by
    change base.val.length + hPayload.val.length ≤ Usize.max
    rw [baseValues]
    exact hRoom)
  exact ⟨base, aWire, hWire, copied, aRun, hRun,
    by rw [aValues, baseValues, toExecBytes_append],
    by rw [hValues, baseValues, toExecBytes_append]⟩

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.payload_buffers
