import FrontierPathAdvance

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierRestore

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open FrontierTables FrontierLoop
open D102.TranscriptBridge (toExecBytes)
open private Nodes from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem restore_path_refines (depth position : Usize) (nodes : Slice NativeNode) (tree : Nodes)
    (same : NodesMatch (nodes.val.map nodeView) tree) (out : alloc.vec.Vec U8)
    (room : out.val.length + 32 * depth.val ≤ Usize.max) :
    ∃ result, frontier_expand.restore_path depth position nodes out = ok result ∧
      ResultsMatch (PathOutput (out.val.length + 32 * depth.val)) result
        ((List.range depth.val).foldlM (pathStep tree position.val) (toExecBytes out.val)) := by
  let body := fun state : PathState =>
    frontier_expand.restore_path_loop.body depth nodes state.1 state.2.1 state.2.2
  have atEnd (state : PathState) (bytes : List UInt8)
      (valid : PathInv out.val.length position.val (List.range depth.val).length state bytes) :
      ∃ value, body state = ok (done (.Ok value)) ∧
        PathOutput (out.val.length + 32 * depth.val) value bytes := by
    have indexEq : state.2.2.val = depth.val := by simpa only [List.length_range] using valid.1
    have stop : ¬ state.2.2 < depth := by change ¬ state.2.2.val < depth.val; omega
    refine ⟨state.1, ?_, valid.2.2.1, ?_⟩
    · simp only [body, frontier_expand.restore_path_loop.body, stop, ↓reduceIte]
    · simpa only [List.length_range] using valid.2.2.2
  have advance (index : Nat) (state : PathState) (bytes : List UInt8)
      (within : index < (List.range depth.val).length) (valid : PathInv out.val.length position.val index state bytes) :
      (∃ error, body state = ok (done (.Err error)) ∧
        pathStep tree position.val bytes (List.range depth.val)[index] = .error (FrontierRead.message error)) ∨
      (∃ next newBytes, body state = ok (cont next) ∧
        pathStep tree position.val bytes (List.range depth.val)[index] = .ok newBytes ∧
        PathInv out.val.length position.val (index + 1) next newBytes) := by
    have below : index < depth.val := by simpa only [List.length_range] using within
    simpa only [List.getElem_range] using
      path_body_advance depth nodes tree same out.val.length position.val room index state bytes below valid
  have initial : PathInv out.val.length position.val 0 (out, position, 0#usize) (toExecBytes out.val) := by
    refine ⟨rfl, ?_, rfl, ?_⟩ <;> simp
  obtain ⟨result, ran, related⟩ := indexed_try_loop (List.range depth.val) (pathStep tree position.val)
    body (PathInv out.val.length position.val) (PathOutput (out.val.length + 32 * depth.val))
    atEnd advance depth.val 0 (out, position, 0#usize) (toExecBytes out.val) (by simp) initial
  refine ⟨result, ?_, ?_⟩
  · simpa only [frontier_expand.restore_path, frontier_expand.restore_path_loop, body] using ran
  · simpa only [List.drop_zero] using related

end SlotVerify.FrontierRestore

#print axioms SlotVerify.FrontierRestore.restore_path_refines
