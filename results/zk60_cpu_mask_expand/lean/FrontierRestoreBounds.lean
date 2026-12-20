import FrontierPathLoop
import FrontierRecordHead
import FrontierRestorationModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierRestore

open Aeneas Aeneas.Std
open D102.TranscriptBridge (toExecBytes)

def recordWidth (rows depth : Nat) : Nat := 8 + (8 * rows + 32) + 32 * depth

abbrev RestoreState := alloc.vec.Vec U8 × Usize

def RestoreInv (width index : Nat) (state : RestoreState) (bytes : List UInt8) : Prop :=
  state.2.val = index ∧ toExecBytes state.1.val = bytes ∧ state.1.val.length = index * width

theorem next_record_room (cap width count index size : Nat)
    (within : index < count) (sized : size = index * width) (room : count * width ≤ cap) :
    size + width ≤ cap := by
  have reserve := Nat.mul_le_mul_right width (show index + 1 ≤ count by omega)
  rw [Nat.add_mul, Nat.one_mul] at reserve
  omega

end SlotVerify.FrontierRestore

#print axioms SlotVerify.FrontierRestore.next_record_room
