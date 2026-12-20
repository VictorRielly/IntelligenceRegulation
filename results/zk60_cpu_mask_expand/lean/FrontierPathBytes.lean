import FrontierPathModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierRestore

open Aeneas Aeneas.Std Result slot_ir_eval
open FrontierTables
open D102.TranscriptBridge (toExecBytes toExecBytes_append toExecDig_toList u64_to_le_bytes_eq)
open ZK60.Exec (Dig le64)
open private Nodes node from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private SlotVerify.cast_usize from SlotVerifyBytes

theorem append_native_digest (out : alloc.vec.Vec U8) (digest : NativeDigest)
    (room : out.val.length + 32 ≤ Usize.max) :
    ∃ next, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out digest.to_slice = ok next ∧
      next.val = out.val ++ digest.val := by
  have size : digest.to_slice.length = 32 := Array.length_to_slice digest
  obtain ⟨next, ran, values⟩ := SlotVerify.extend_bytes out digest.to_slice (by
    change out.val.length + digest.to_slice.length ≤ Usize.max
    rwa [size])
  exact ⟨next, ran, by simpa only [Array.val_to_slice] using values⟩

theorem node_slice_read (nodes : Slice NativeNode) (level position : Usize)
    (tree : Nodes) (same : NodesMatch (nodes.val.map nodeView) tree) :
    ∃ value, frontier_tables.node_get nodes level position = ok value ∧
      node tree level.val position.val =
        match value with
        | none => .error "missing frontier node"
        | some digest => .ok (toExecDig digest) := by
  obtain ⟨value, ran, view⟩ := node_get_refines nodes level position tree same
  refine ⟨value, ran, ?_⟩
  unfold node
  change value.map toExecDig = tree.get? (level.val, position.val) at view
  rw [← view]
  cases value <;> rfl

theorem position_bytes (position : Usize) :
    toExecBytes (core.num.U64.to_le_bytes (UScalar.cast .U64 position)).val =
      le64 (UInt64.ofNat position.val) := by
  rw [u64_to_le_bytes_eq, SlotVerify.cast_usize]

end SlotVerify.FrontierRestore

#print axioms SlotVerify.FrontierRestore.append_native_digest
#print axioms SlotVerify.FrontierRestore.node_slice_read
#print axioms SlotVerify.FrontierRestore.position_bytes
