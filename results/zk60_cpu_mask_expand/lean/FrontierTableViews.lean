import FrontierRecordGet
import FrontierNodeGet
import FrontierNodeModel
import TranscriptBridge

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierTables

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes)
open ZK60.Exec (Dig)
open private Nodes from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

abbrev NativeRecord := Usize × alloc.vec.Vec U8
abbrev NativeNode := Usize × Usize × Array U8 32#usize

def recordView (entry : NativeRecord) : Nat × List UInt8 :=
  (entry.1.val, toExecBytes entry.2.val)

def nodeView (entry : NativeNode) : (Nat × Nat) × Dig :=
  ((entry.1.val, entry.2.1.val), toExecDig entry.2.2)

theorem latest_map {A K V : Type} [BEq K] (entries : List A)
    (keyOf : A → K) (valueOf : A → V) (key : K) :
    latest (entries.map (fun e => (keyOf e, valueOf e))) key =
      (entries.reverse.find? (fun e => keyOf e == key)).map valueOf := by
  simp only [latest, ← List.map_reverse, List.find?_map, Option.map_map, Function.comp_def]

theorem usize_value_eq (a b : Usize) : a.val = b.val ↔ a = b :=
  ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩

theorem record_find_view (entries : List NativeRecord) (key : Usize) :
    latest (entries.map recordView) key.val =
      ((entries.reverse.find? (fun e => decide (e.1 = key))).map
        (fun e => alloc.vec.Vec.deref e.2)).map (fun s => toExecBytes s.val) := by
  have predicate : (fun e : NativeRecord => e.1.val == key.val) =
      (fun e => decide (e.1 = key)) := by
    funext e
    simp only [Bool.beq_eq_decide_eq, usize_value_eq]
  change latest (entries.map (fun e => (e.1.val, toExecBytes e.2.val))) key.val = _
  rw [latest_map, predicate]
  simp only [Option.map_map, Function.comp_def, alloc.vec.Vec.deref, Slice.from_val]

theorem node_find_view (entries : List NativeNode) (level position : Usize) :
    latest (entries.map nodeView) (level.val, position.val) =
      ((entries.reverse.find? (fun e => decide (e.1 = level ∧ e.2.1 = position))).map
        (fun e => e.2.2)).map toExecDig := by
  have predicate : (fun e : NativeNode => (e.1.val, e.2.1.val) == (level.val, position.val)) =
      (fun e => decide (e.1 = level ∧ e.2.1 = position)) := by
    funext e
    simp only [Bool.beq_eq_decide_eq, Prod.mk.injEq, usize_value_eq]
  change latest (entries.map (fun e => ((e.1.val, e.2.1.val), toExecDig e.2.2)))
    (level.val, position.val) = _
  rw [latest_map, predicate]
  simp only [Option.map_map, Function.comp_def]

theorem record_get_refines (records : Slice NativeRecord) (key : Usize)
    (model : Std.TreeMap Nat (List UInt8))
    (same : RecordsMatch (records.val.map recordView) model) :
    ∃ out, frontier_tables.record_get records key = ok out ∧
      out.map (fun s => toExecBytes s.val) = model[key.val]? := by
  refine ⟨_, record_get_native records key, ?_⟩
  rw [← record_find_view]
  exact same key.val

theorem node_get_refines (nodes : Slice NativeNode) (level position : Usize)
    (model : Nodes) (same : NodesMatch (nodes.val.map nodeView) model) :
    ∃ out, frontier_tables.node_get nodes level position = ok out ∧
      out.map toExecDig = model[(level.val, position.val)]? := by
  refine ⟨_, node_get_native nodes level position, ?_⟩
  rw [← node_find_view]
  exact same (level.val, position.val)

end SlotVerify.FrontierTables

#print axioms SlotVerify.FrontierTables.latest_map
#print axioms SlotVerify.FrontierTables.usize_value_eq
#print axioms SlotVerify.FrontierTables.record_find_view
#print axioms SlotVerify.FrontierTables.node_find_view
#print axioms SlotVerify.FrontierTables.record_get_refines
#print axioms SlotVerify.FrontierTables.node_get_refines
