import SlotConstCodec

open SlotVerify.TableBuilder

private def line (index : Nat) : String :=
  let program := encodeSlot (shieldSlot ⟨calibrationMarker, 0, 0⟩ index)
  String.intercalate " " (toString index :: program.map toString)

#eval IO.println (String.intercalate "\n" ((List.range 23).map line))
