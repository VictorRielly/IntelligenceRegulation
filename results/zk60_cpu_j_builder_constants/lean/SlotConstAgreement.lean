import SlotConstCodec
import SlotConstPilot.Funs

set_option autoImplicit false

namespace SlotVerify.TableBuilder

open Aeneas.Std Result

def flatWords (chunks : List (Slice U64)) : List Nat :=
  chunks.flatMap (fun slice => slice.val.map (fun word => word.val))

/-- Read in chunk order, requiring the getter to report the end of the program. -/
def readProgram (slot : Usize) (index : Nat) : Nat → Result (Option (List (Slice U64)))
  | 0 => ok none
  | fuel + 1 =>
    if h : index < 32 then
      let fits : index ≤ UScalar.cMax .Usize :=
        Nat.le_trans (Nat.le_of_lt h) (by decide : 32 ≤ UScalar.cMax .Usize)
      do
        let found ← slot_const_pilot.slot_chunk slot (Usize.ofNat index fits)
        match found with
        | none => ok (some [])
        | some slice =>
          let tail ← readProgram slot (index + 1) fuel
          ok (tail.map (slice :: ·))
    else ok none

end SlotVerify.TableBuilder
