import FrontierRestoreLoop
import CpuMerkleAuthenticateBridge

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierFinish

open Aeneas Aeneas.Std Result slot_ir_eval
open FrontierTables
open ZK60.Exec (Dig)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open private Nodes Records node readRestored from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

def finishNative (depth : Usize) (positions : alloc.vec.Vec Usize)
    (records : alloc.vec.Vec NativeRecord) (nodes : alloc.vec.Vec NativeNode)
    (ending : Slice U8) (root : NativeDigest) :
    Result (core.result.Result (alloc.vec.Vec U8) frontier_read.Refusal) := do
  let found ← frontier_tables.node_get nodes.deref depth 0#usize
  match found with
  | none => ok (.Err .MissingNode)
  | some actual =>
    let empty ← core.slice.Slice.is_empty ending
    if empty then
      let different ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 actual root
      if different then ok (.Err .RootOrExtent)
      else frontier_expand.restore depth positions.deref records.deref nodes.deref
    else ok (.Err .RootOrExtent)

def finishModel (D : Columns) (positions : List Nat) (records : Records) (tree : Nodes)
    (ending : List UInt8) (root : Dig) : Except String (List UInt8) := do
  let actual ← node tree D.depth 0
  if !ending.isEmpty || actual ≠ root then .error "compact proof extent or commitment root differs"
  else
    let restored ← positions.mapM (readRestored D records tree)
    .ok restored.flatten

end SlotVerify.FrontierFinish
