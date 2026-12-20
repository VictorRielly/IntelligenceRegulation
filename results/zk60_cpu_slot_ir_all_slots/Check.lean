import SlotLayouts.Captured

open SlotLayouts

def auditSlotLayouts : IO Unit := do
  unless captures.map Capture.layer == List.range 26 do
    throw (IO.userError "expected all 26 installed calibrations in layer order")
  for cap in captures do
    unless cap.layerMatches do
      throw (IO.userError s!"layer {cap.layer}: calibration differs from shieldExportU1")
    for slot in List.range 23 do
      if let some error := cap.diffAt slot then
        throw (IO.userError s!"group count {cap.groups}, layer {cap.layer}, slot {slot}: {error}")
      IO.println s!"group count {cap.groups}, layer {cap.layer}, slot {slot}: matches"

#eval auditSlotLayouts
