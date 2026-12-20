import SlotLayouts.Captured

open SlotLayouts

def auditSlotLayouts : IO Unit := do
  for cap in [observed3, observed4] do
    for slot in List.range 23 do
      if let some error := cap.diffAt slot then
        throw (IO.userError s!"group count {cap.groups}, layer {cap.layer}, slot {slot}: {error}")
      IO.println s!"group count {cap.groups}, layer {cap.layer}, slot {slot}: matches"

#eval auditSlotLayouts
