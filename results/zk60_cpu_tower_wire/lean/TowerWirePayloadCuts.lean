import TowerWireFirstModel
import TowerWireGeometry

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes toExecBytes_length)
open ZK60.B6b.TowerExec
open ZK60.Exec (HIn Dig MTag)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)

theorem take_run_parts (wire : Slice U8) (len : Usize) (head rest : Slice U8)
    (ran : frontier_read.take wire len = ok (.Ok (head, rest))) :
    head.val.length = len.val ∧ head.val.length + rest.val.length = wire.val.length := by
  obtain ⟨out, run, same⟩ := take_refines wire len
  have outEq : out = .Ok (head, rest) := Result.ok_injective (run.symm.trans ran)
  subst out
  have parts := rdTake_parts len.val (toExecBytes wire.val) (toExecBytes head.val)
    (toExecBytes rest.val) same.symm
  simp only [toExecBytes_length] at parts
  exact ⟨parts.1, by omega⟩

def firstPayloadEndNative {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (g : tower_first.Geometry) (aTag hTag : MTag) (aRoot hRoot root : Array U8 32#usize)
    (fold : tower_read.Fold) (positions : alloc.vec.Vec Usize)
    (header aPayload hPayload ending : Slice U8) :
    Result (core.result.Result tower_first.First frontier_read.Refusal) := do
  let empty ← core.slice.Slice.is_empty ending
  if empty then
    firstExpandedNative step hash g aTag hTag aRoot hRoot root fold positions
      header aPayload hPayload
  else ok (.Err .PayloadExtent)

theorem first_payload_end_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (platform : System.Platform.numBits = 64)
    (g : tower_first.Geometry) (aTag hTag : MTag) (aRoot hRoot root : Array U8 32#usize)
    (fold : tower_read.Fold) (positions : alloc.vec.Vec Usize)
    (header aPayload hPayload ending : Slice U8)
    (aRoom : header.val.length + aPayload.val.length ≤ Usize.max)
    (hRoom : header.val.length + hPayload.val.length ≤ Usize.max)
    (aDepth : g.a.depth.val ≤ 30) (hDepth : g.h.depth.val ≤ 30) :
    ValueRefines (firstPayloadEndNative step hash g aTag hTag aRoot hRoot root fold positions
      header aPayload hPayload ending) firstOf
      (if toExecBytes ending.val = [] then
        firstExpandedModel H aTag hTag (colsOf g.a) (colsOf g.h)
          (toExecDig aRoot) (toExecDig hRoot) (toExecDig root) (foldOf fold)
          (positions.val.map UScalar.val) (toExecBytes header.val)
          (toExecBytes aPayload.val) (toExecBytes hPayload.val)
      else none) := by
  by_cases empty : toExecBytes ending.val = []
  · simp only [firstPayloadEndNative, FrontierPayload.slice_empty_refines, empty,
      List.isEmpty_nil, bind_ok, ↓reduceIte]
    exact first_expanded_refines step hash H agrees platform g aTag hTag aRoot hRoot root fold
      positions header aPayload hPayload aRoom hRoom aDepth hDepth
  · have test := List.isEmpty_eq_false_iff.mpr empty
    simp only [firstPayloadEndNative, FrontierPayload.slice_empty_refines, test, bind_ok,
      Bool.false_eq_true, empty, ↓reduceIte]
    exact value_refused .PayloadExtent firstOf

def firstPayloadNative {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (g : tower_first.Geometry) (aTag hTag : MTag) (aRoot hRoot root : Array U8 32#usize)
    (fold : tower_read.Fold) (positions : alloc.vec.Vec Usize) (header wire : Slice U8) :=
  bindValue (tower_first.extent g.a positions.deref) fun aLength =>
    bindValue (frontier_read.take wire aLength) fun aCut =>
      bindValue (tower_first.extent g.h positions.deref) fun hLength =>
        bindValue (frontier_read.take aCut.2 hLength) fun hCut =>
          firstPayloadEndNative step hash g aTag hTag aRoot hRoot root fold positions
            header aCut.1 hCut.1 hCut.2

theorem first_payload_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (platform : System.Platform.numBits = 64)
    (tags : Role → MTag) (g : tower_first.Geometry) (G : FirstGeo)
    (aPin : colsOf g.a = G.a.cols) (hPin : colsOf g.h = G.h.cols)
    (aBounds : ColumnBounds g.a) (hBounds : ColumnBounds g.h)
    (aRoot hRoot root : Array U8 32#usize) (fold : tower_read.Fold)
    (positions : alloc.vec.Vec Usize) (header wire : Slice U8)
    (room : header.val.length + wire.val.length ≤ Usize.max)
    (aCount : positions.val.length = g.a.count.val) (hCount : positions.val.length = g.h.count.val)
    (aValid : ∀ value ∈ positions.val, value.val < 2 ^ g.a.depth.val)
    (hValid : ∀ value ∈ positions.val, value.val < 2 ^ g.h.depth.val) :
    ValueRefines (firstPayloadNative step hash g (tags G.a.role) (tags G.h.role)
      aRoot hRoot root fold positions header wire) firstOf
      (firstAfterHeaderModel H tags G (toExecDig aRoot) (toExecDig hRoot) (toExecDig root)
        (foldOf fold) (toExecBytes header.val) (positions.val.map UScalar.val) (toExecBytes wire.val)) := by
  obtain ⟨aLength, aRun, aValue⟩ := extent_shape_refines g.a G.a aPin aBounds positions.deref
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using aCount)
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using aValid)
  obtain ⟨hLength, hRun, hValue⟩ := extent_shape_refines g.h G.h hPin hBounds positions.deref
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hCount)
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hValid)
  simp only [alloc.vec.Vec.deref, Slice.from_val] at aValue hValue
  unfold firstPayloadNative firstAfterHeaderModel
  rw [aRun]
  simp only [bindValue, bind_ok, thenResult]
  change ValueRefines (bindValue (frontier_read.take wire aLength) _) firstOf _
  rw [← aValue, ← hValue]
  refine bind_value_refines_reached _ _
    (fun pair : Slice U8 × Slice U8 => (toExecBytes pair.1.val, toExecBytes pair.2.val))
    firstOf _ (fun aCut => do
      let (hPayload, ending) ← rdTake hLength.val aCut.2
      if ending = [] then
        firstExpandedModel H (tags G.a.role) (tags G.h.role) G.a.cols G.h.cols
          (toExecDig aRoot) (toExecDig hRoot) (toExecDig root) (foldOf fold)
          (positions.val.map UScalar.val) (toExecBytes header.val) aCut.1 hPayload
      else none)
    (take_refines wire aLength) ?_
  intro aCut aTaken
  rcases aCut with ⟨aPayload, rest⟩
  have aParts := take_run_parts wire aLength aPayload rest aTaken
  rw [hRun]
  simp only [bindValue, bind_ok, thenResult]
  change ValueRefines (bindValue (frontier_read.take rest hLength) _) firstOf _
  refine bind_value_refines_reached _ _
    (fun pair : Slice U8 × Slice U8 => (toExecBytes pair.1.val, toExecBytes pair.2.val))
    firstOf _ (fun hCut => if hCut.2 = [] then
      firstExpandedModel H (tags G.a.role) (tags G.h.role) G.a.cols G.h.cols
        (toExecDig aRoot) (toExecDig hRoot) (toExecDig root) (foldOf fold)
        (positions.val.map UScalar.val) (toExecBytes header.val) (toExecBytes aPayload.val) hCut.1
      else none) (take_refines rest hLength) ?_
  intro hCut hTaken
  rcases hCut with ⟨hPayload, ending⟩
  have hParts := take_run_parts rest hLength hPayload ending hTaken
  simpa only [aPin, hPin] using
    first_payload_end_refines step hash H agrees platform g (tags G.a.role) (tags G.h.role)
      aRoot hRoot root fold positions header aPayload hPayload ending
      (by omega) (by omega) aBounds.depth hBounds.depth

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.take_run_parts
#print axioms SlotVerify.TowerWire.first_payload_end_refines
#print axioms SlotVerify.TowerWire.first_payload_refines
