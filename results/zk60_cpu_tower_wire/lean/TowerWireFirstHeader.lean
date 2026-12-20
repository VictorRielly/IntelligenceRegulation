import TowerWireFirstNative
import TowerWireHeaderNative

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (spec_success)
open D102.TranscriptBridge (toExecBytes)
open ZK60.B6b.TowerExec
open ZK60.Exec (HIn Dig MTag)

def firstHeaderModel (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot root : Dig) (fold : FoldP) (bytes : List UInt8) : Option FirstRungP := do
  let (header, rest) ← rdTake (G.a.checks * 8) bytes
  let (positions, ending) ← rdMany (rdIndex G.a.cols) G.a.checks header
  if ending = [] then firstAfterHeaderModel H tags G aRoot hRoot root fold header positions rest
  else none

theorem first_header_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (platform : System.Platform.numBits = 64)
    (tags : Role → MTag) (g : tower_first.Geometry) (G : FirstGeo)
    (aPin : colsOf g.a = G.a.cols) (hPin : colsOf g.h = G.h.cols)
    (aBounds : ColumnBounds g.a) (hBounds : ColumnBounds g.h)
    (counts : g.a.count.val = g.h.count.val) (depths : g.a.depth.val = g.h.depth.val)
    (aRoot hRoot root : Array U8 32#usize) (fold : tower_read.Fold) (wire : Slice U8) :
    ValueRefines (firstHeaderNative step hash g (tags G.a.role) (tags G.h.role)
      aRoot hRoot root fold wire) firstOf
      (firstHeaderModel H tags G (toExecDig aRoot) (toExecDig hRoot) (toExecDig root)
        (foldOf fold) (toExecBytes wire.val)) := by
  obtain ⟨aCountPin, _, _⟩ := geometry_fields g.a G.a aPin
  obtain ⟨length, multiplied, lengthValue⟩ := spec_success
    (Usize.mul_spec (x := g.a.count) (y := 8#usize) (geometry_header_room g.a aBounds))
  have lengthModel : length.val = G.a.checks * 8 := by
    simpa only [show (8#usize).val = 8 from rfl, aCountPin] using lengthValue
  unfold firstHeaderNative firstHeaderModel
  rw [multiplied, bind_ok, ← lengthModel]
  refine bind_value_refines_reached _ _
    (fun pair : Slice U8 × Slice U8 => (toExecBytes pair.1.val, toExecBytes pair.2.val))
    firstOf _ (fun headerCut => do
      let (positions, ending) ← rdMany (rdIndex G.a.cols) G.a.checks headerCut.1
      if ending = [] then
        firstAfterHeaderModel H tags G (toExecDig aRoot) (toExecDig hRoot)
          (toExecDig root) (foldOf fold) headerCut.1 positions headerCut.2
      else none)
    (take_refines wire length) ?_
  intro headerCut headerRun
  rcases headerCut with ⟨header, rest⟩
  have cutFacts := take_run_parts wire length header rest headerRun
  have room : header.val.length + rest.val.length ≤ Usize.max := by
    rw [cutFacts.2]
    exact wire.length_ineq
  refine bind_value_refines_reached _ _
    (fun pair : alloc.vec.Vec Usize × Slice U8 =>
      (pair.1.val.map UScalar.val, toExecBytes pair.2.val)) firstOf _
    (fun positionsCut => if positionsCut.2 = [] then
      firstAfterHeaderModel H tags G (toExecDig aRoot) (toExecDig hRoot)
        (toExecDig root) (foldOf fold) (toExecBytes header.val) positionsCut.1 (toExecBytes rest.val)
      else none) ?_ ?_
  · simpa only [ValueRefines, readView, indexReader, aPin, aCountPin] using positions_refines g.a aBounds.depth header
  · intro positionsCut positionsRun
    rcases positionsCut with ⟨positions, ending⟩
    obtain ⟨count, valid⟩ := positions_run_facts g.a aBounds.depth header positions ending positionsRun
    by_cases empty : toExecBytes ending.val = []
    · simp only [FrontierPayload.slice_empty_refines, empty, List.isEmpty_nil, bind_ok, ↓reduceIte]
      exact first_payload_refines step hash H agrees platform tags g G aPin hPin aBounds hBounds
        aRoot hRoot root fold positions header rest room count (count.trans counts) valid
        (by simpa only [← depths] using valid)
    · have test := List.isEmpty_eq_false_iff.mpr empty
      simp only [FrontierPayload.slice_empty_refines, test, bind_ok, Bool.false_eq_true, empty, ↓reduceIte]
      exact value_refused .PayloadExtent firstOf

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.first_header_refines
