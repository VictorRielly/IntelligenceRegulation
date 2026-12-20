import SlotConstAgreement
import SlotLayouts.Captured

set_option autoImplicit false

open Aeneas.Std SlotLayouts SlotVerify.TableBuilder slot_const_pilot

private def compareSlot (capture : Capture) (slot : Nat) (fits : slot ≤ UScalar.cMax .Usize) :
    Except String Unit := do
  let .ok (some chunks) := (readProgram (Usize.ofNat slot fits) 0 32).match
    | .error "slot data did not end within the chunk limit"
  let stage : StageInputs := ⟨⟨capture.cnA, capture.cnM⟩, capture.ioIn, capture.ioOut⟩
  let some expected := decodeSlot stage (flatWords chunks)
    | .error "slot data did not decode"
  match capture.diffProgramAt slot expected with
  | none => pure ()
  | some reason => .error reason

private def audit : IO Unit := do
  unless captures.map Capture.layer == List.range 26 do
    throw (IO.userError "expected the 26 installed calibrations in layer order")
  for capture in captures do
    unless capture.layerMatches do
      throw (IO.userError s!"layer {capture.layer}: recorded calibration differs from the approved export")
    for h : slot in [:23] do
      have lt : slot < 23 := h.2.1
      have fits : slot ≤ UScalar.cMax .Usize :=
        Nat.le_trans (by omega) (by decide : 22 ≤ UScalar.cMax .Usize)
      match compareSlot capture slot fits with
      | .ok () => IO.println s!"layer {capture.layer}, slot {slot}: matches"
      | .error reason => throw (IO.userError s!"layer {capture.layer}, slot {slot}: {reason}")

#eval audit
