import FrontierTableViews

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierTables

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes)
open SlotIrEval (spec_success)
open private Nodes from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

abbrev NativeDigest := Array U8 32#usize

theorem record_put_refines (records : alloc.vec.Vec NativeRecord) (key : Usize)
    (payload : alloc.vec.Vec U8) (model : Std.TreeMap Nat (List UInt8))
    (same : RecordsMatch (records.val.map recordView) model)
    (room : records.val.length < Usize.max) :
    ∃ out, frontier_tables.record_put records key payload = ok out ∧
      out.val = records.val ++ [(key, payload)] ∧
      RecordsMatch (out.val.map recordView) (model.insert key.val (toExecBytes payload.val)) := by
  obtain ⟨out, ran, values⟩ := spec_success (alloc.vec.Vec.push_spec records (key, payload) room)
  refine ⟨out, ran, values, ?_⟩
  rw [values, List.map_append, List.map_singleton]
  exact records_insert (records.val.map recordView) model same key.val (toExecBytes payload.val)

theorem node_put_refines (nodes : alloc.vec.Vec NativeNode) (level position : Usize)
    (digest : NativeDigest) (model : Nodes)
    (same : NodesMatch (nodes.val.map nodeView) model) (room : nodes.val.length < Usize.max) :
    ∃ out, frontier_tables.node_put nodes level position digest = ok out ∧
      out.val = nodes.val ++ [(level, position, digest)] ∧
      NodesMatch (out.val.map nodeView) (model.insert (level.val, position.val) (toExecDig digest)) := by
  obtain ⟨out, ran, values⟩ := spec_success
    (alloc.vec.Vec.push_spec nodes (level, position, digest) room)
  refine ⟨out, ran, values, ?_⟩
  rw [values, List.map_append, List.map_singleton]
  exact nodes_insert (nodes.val.map nodeView) model same (level.val, position.val) (toExecDig digest)

theorem empty_records_match :
    RecordsMatch ((alloc.vec.Vec.new NativeRecord).val.map recordView) ∅ := records_empty

theorem empty_nodes_match :
    NodesMatch ((alloc.vec.Vec.new NativeNode).val.map nodeView) ∅ := nodes_empty

end SlotVerify.FrontierTables

#print axioms SlotVerify.FrontierTables.record_put_refines
#print axioms SlotVerify.FrontierTables.node_put_refines
#print axioms SlotVerify.FrontierTables.empty_records_match
#print axioms SlotVerify.FrontierTables.empty_nodes_match
