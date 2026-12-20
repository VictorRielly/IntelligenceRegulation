import TowerWireFirstFinish
import TowerWirePayloadBuffers
import FrontierExpandNative

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes)
open ZK60.B6b.TowerExec
open ZK60.Exec (HIn Dig MTag)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandR)

def bytesOf (wire : alloc.vec.Vec U8) : List UInt8 := toExecBytes wire.val

theorem expand_value_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (platform : System.Platform.numBits = 64)
    (tag : MTag) (shape : tower_read.Columns) (root : Array U8 32#usize) (wire : Slice U8) :
    ValueRefines (frontier_expand.expand step hash (tag.leaf.map ofExecDig) (tag.node.map ofExecDig)
      shape.count shape.rows shape.depth root wire) bytesOf
      ((expandR lrV2 H tag ⟨shape.count.val, shape.rows.val, shape.depth.val⟩
        (toExecDig root) (toExecBytes wire.val)).toOption) := by
  obtain ⟨result, ran, same⟩ := FrontierExpand.expand_refines step hash H agrees platform tag
    shape.count shape.rows shape.depth root wire
  refine ⟨result, ran, ?_⟩
  rw [observe_toOption]
  exact congrArg Except.toOption same

def firstExpandedNative {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (g : tower_first.Geometry) (aTag hTag : MTag) (aRoot hRoot root : Array U8 32#usize)
    (fold : tower_read.Fold) (positions : alloc.vec.Vec Usize) (header aPayload hPayload : Slice U8) :
    Result (core.result.Result tower_first.First frontier_read.Refusal) := do
  let base ← alloc.slice.Slice.to_vec core.clone.CloneU8 header
  let aWire ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 base aPayload
  let hWire ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 base hPayload
  bindValue (frontier_expand.expand step hash (aTag.leaf.map ofExecDig) (aTag.node.map ofExecDig)
    g.a.count g.a.rows g.a.depth aRoot aWire.deref) fun aPlain =>
      bindValue (frontier_expand.expand step hash (hTag.leaf.map ofExecDig) (hTag.node.map ofExecDig)
        g.h.count g.h.rows g.h.depth hRoot hWire.deref) fun hPlain =>
          firstFinishNative g root fold positions.deref aPlain.deref hPlain.deref

def firstExpandedModel (H : HIn → Dig) (aTag hTag : MTag) (aShape hShape : Cols)
    (aRoot hRoot root : Dig) (fold : FoldP) (positions : List Nat)
    (header aPayload hPayload : List UInt8) : Option FirstRungP := do
  let aPlain ← (expandR lrV2 H aTag ⟨aShape.count, aShape.rows, aShape.depth⟩
    aRoot (header ++ aPayload)).toOption
  let hPlain ← (expandR lrV2 H hTag ⟨hShape.count, hShape.rows, hShape.depth⟩
    hRoot (header ++ hPayload)).toOption
  firstFinishModel aShape hShape root fold positions aPlain hPlain

theorem first_expanded_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (platform : System.Platform.numBits = 64)
    (g : tower_first.Geometry) (aTag hTag : MTag) (aRoot hRoot root : Array U8 32#usize)
    (fold : tower_read.Fold) (positions : alloc.vec.Vec Usize) (header aPayload hPayload : Slice U8)
    (aRoom : header.val.length + aPayload.val.length ≤ Usize.max)
    (hRoom : header.val.length + hPayload.val.length ≤ Usize.max)
    (aDepth : g.a.depth.val ≤ 30) (hDepth : g.h.depth.val ≤ 30) :
    ValueRefines (firstExpandedNative step hash g aTag hTag aRoot hRoot root fold positions
      header aPayload hPayload) firstOf
      (firstExpandedModel H aTag hTag (colsOf g.a) (colsOf g.h)
        (toExecDig aRoot) (toExecDig hRoot) (toExecDig root) (foldOf fold) (positions.val.map UScalar.val)
        (toExecBytes header.val) (toExecBytes aPayload.val) (toExecBytes hPayload.val)) := by
  obtain ⟨base, aWire, hWire, copied, aRun, hRun, aValues, hValues⟩ :=
    payload_buffers header aPayload hPayload aRoom hRoom
  unfold firstExpandedNative firstExpandedModel
  rw [copied, bind_ok, aRun, bind_ok, hRun, bind_ok]
  rw [← aValues, ← hValues]
  refine bind_value_refines _ _ bytesOf firstOf _ (fun aPlain => do
    let hPlain ← (expandR lrV2 H hTag ⟨g.h.count.val, g.h.rows.val, g.h.depth.val⟩
      (toExecDig hRoot) (toExecBytes hWire.val)).toOption
    firstFinishModel (colsOf g.a) (colsOf g.h) (toExecDig root) (foldOf fold)
      (positions.val.map UScalar.val) aPlain hPlain) ?_ ?_
  · simpa only [colsOf, alloc.vec.Vec.deref, Slice.from_val] using
      expand_value_refines step hash H agrees platform aTag g.a aRoot aWire.deref
  · intro aPlain
    refine bind_value_refines _ _ bytesOf firstOf _ (fun hPlain =>
      firstFinishModel (colsOf g.a) (colsOf g.h) (toExecDig root) (foldOf fold)
        (positions.val.map UScalar.val) (bytesOf aPlain) hPlain) ?_ ?_
    · simpa only [alloc.vec.Vec.deref, Slice.from_val] using
        expand_value_refines step hash H agrees platform hTag g.h hRoot hWire.deref
    · intro hPlain
      simpa only [alloc.vec.Vec.deref, Slice.from_val, bytesOf] using
        first_finish_refines g root fold positions.deref aPlain.deref hPlain.deref aDepth hDepth

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.expand_value_refines
#print axioms SlotVerify.TowerWire.first_expanded_refines
