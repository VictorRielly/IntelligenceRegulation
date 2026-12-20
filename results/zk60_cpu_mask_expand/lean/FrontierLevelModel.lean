import FrontierMissingRead
import FrontierParentLoop
import FrontierMissing

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierLevel

open Aeneas Aeneas.Std Result slot_ir_eval
open FrontierTables
open ZK60.Exec (HIn Dig MTag)
open D102.TranscriptBridge (toExecBytes)
open private Nodes missingSiblings sortedUnique readParentLevel from
  ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

abbrev NativeOutput := alloc.vec.Vec Usize × alloc.vec.Vec NativeNode × Slice U8
abbrev ModelState := List Nat × Nodes × List UInt8

def LevelOutput (selectedCount nodeCount : Nat) (native : NativeOutput) (model : ModelState) : Prop :=
  native.1.val.map UScalar.val = model.1 ∧
    NodesMatch (native.2.1.val.map nodeView) model.2.1 ∧
    toExecBytes native.2.2.val = model.2.2 ∧
    native.1.val.length ≤ selectedCount ∧ native.2.1.val.length ≤ nodeCount + 2 * selectedCount

def levelModel (H : HIn → Dig) (tag : MTag) (level : Nat) (state : ModelState) :
    Except String ModelState := do
  let (full, rest) ← (missingSiblings state.1).foldlM
    (FrontierMissingRead.missingStep level) (state.2.1, state.2.2)
  let parents := sortedUnique (state.1.map (fun i => i / 2))
  let next ← parents.foldlM (FrontierParentsRead.parentStep H tag level) full
  .ok (parents, next, rest)

theorem readParentLevel_model (H : HIn → Dig) (tag : MTag) (level : Nat) (state : ModelState) :
    readParentLevel H tag level state = levelModel H tag level state := by
  rfl

end SlotVerify.FrontierLevel

#print axioms SlotVerify.FrontierLevel.readParentLevel_model
