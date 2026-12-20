import FrontierInitialLoop

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierMissingRead

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (slice_read next_index)
open FrontierTables FrontierLoop
open FrontierRead (observe message digest_refines)
open D102.TranscriptBridge (toExecBytes)
open ZK60.Exec (Dig)
open private Nodes nativeDig from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

abbrev NativeState := alloc.vec.Vec NativeNode × Slice U8 × Usize
abbrev NativeOutput := alloc.vec.Vec NativeNode × Slice U8
abbrev ModelState := Nodes × List UInt8

def missingStep (level : Nat) (model : ModelState) (position : Nat) : Except String ModelState := do
  let (digest, rest) ← nativeDig model.2
  .ok (model.1.insert (level, position) digest, rest)

def MissingInv (base index : Nat) (state : NativeState) (model : ModelState) : Prop :=
  state.2.2.val = index ∧ NodesMatch (state.1.val.map nodeView) model.1 ∧
    toExecBytes state.2.1.val = model.2 ∧ state.1.val.length = base + index

def MissingOutput (size : Nat) (native : NativeOutput) (model : ModelState) : Prop :=
  NodesMatch (native.1.val.map nodeView) model.1 ∧
    toExecBytes native.2.val = model.2 ∧ native.1.val.length = size

theorem missing_body_advance (level : Usize) (missing : Slice Usize) (base : Nat)
    (room : base + missing.val.length ≤ Usize.max)
    (index : Nat) (state : NativeState) (model : ModelState)
    (within : index < missing.val.length) (valid : MissingInv base index state model) :
    (∃ error, frontier_expand.missing_nodes_loop.body level missing state.1 state.2.1 state.2.2 =
        ok (done (.Err error)) ∧ missingStep level.val model missing.val[index].val = .error (message error)) ∨
    (∃ next newModel, frontier_expand.missing_nodes_loop.body level missing state.1 state.2.1 state.2.2 =
        ok (cont next) ∧ missingStep level.val model missing.val[index].val = .ok newModel ∧
      MissingInv base (index + 1) next newModel) := by
  rcases valid with ⟨indexEq, nodesEq, wireEq, nodeSize⟩
  let position := missing.val[index]
  have inside : state.2.2.val < missing.val.length := by omega
  have more : state.2.2 < missing.len := inside
  have readCurrent : Slice.index_usize missing state.2.2 = ok position := by
    simpa only [indexEq] using slice_read missing state.2.2 inside
  obtain ⟨read, readRun, readModel⟩ := digest_refines state.2.1
  rw [wireEq] at readModel
  cases read with
  | Err error =>
    refine Or.inl ⟨error, ?_, ?_⟩
    · simp only [frontier_expand.missing_nodes_loop.body, more, ↓reduceIte, readCurrent,
        bind_ok, readRun, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · rw [missingStep, ← readModel]
      rfl
  | Ok pair =>
    rcases pair with ⟨digest, rest⟩
    obtain ⟨newNodes, putNode, nodeValues, newNodesEq⟩ :=
      node_put_refines state.1 level position digest model.1 nodesEq (by omega)
    obtain ⟨j, inc, moved⟩ := next_index state.2.2 missing.val.length inside missing.length_ineq
    let newModel : ModelState := (model.1.insert (level.val, position.val) (toExecDig digest), toExecBytes rest.val)
    refine Or.inr ⟨(newNodes, rest, j), newModel, ?_, ?_, ?_⟩
    · simp only [frontier_expand.missing_nodes_loop.body, more, ↓reduceIte, readCurrent,
        bind_ok, readRun, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, putNode, inc]
    · rw [missingStep, ← readModel]
      rfl
    · refine ⟨by change j.val = index + 1; omega, newNodesEq, rfl, ?_⟩
      simp only [nodeValues, List.length_append, List.length_singleton, nodeSize]
      omega

theorem missing_nodes_refines (level : Usize) (missing : Slice Usize)
    (nodes : alloc.vec.Vec NativeNode) (wire : Slice U8) (tree : Nodes)
    (same : NodesMatch (nodes.val.map nodeView) tree)
    (room : nodes.val.length + missing.val.length ≤ Usize.max) :
    ∃ result, frontier_expand.missing_nodes level missing nodes wire = ok result ∧
      ResultsMatch (MissingOutput (nodes.val.length + missing.val.length)) result
        ((missing.val.map UScalar.val).foldlM (missingStep level.val) (tree, toExecBytes wire.val)) := by
  let body := fun state : NativeState =>
    frontier_expand.missing_nodes_loop.body level missing state.1 state.2.1 state.2.2
  let modelStep := fun model (position : Usize) => missingStep level.val model position.val
  have atEnd (state : NativeState) (model : ModelState)
      (valid : MissingInv nodes.val.length missing.val.length state model) :
      ∃ value, body state = ok (done (.Ok value)) ∧
        MissingOutput (nodes.val.length + missing.val.length) value model := by
    have indexEq := valid.1
    have stop : ¬ state.2.2 < missing.len := by change ¬ state.2.2.val < missing.val.length; omega
    refine ⟨(state.1, state.2.1), ?_, valid.2.1, valid.2.2.1, valid.2.2.2⟩
    simp only [body, frontier_expand.missing_nodes_loop.body, stop, ↓reduceIte]
  have advance (index : Nat) (state : NativeState) (model : ModelState)
      (within : index < missing.val.length) (valid : MissingInv nodes.val.length index state model) :=
    missing_body_advance level missing nodes.val.length room index state model within valid
  have initial : MissingInv nodes.val.length 0 (nodes, wire, 0#usize) (tree, toExecBytes wire.val) :=
    ⟨rfl, same, rfl, by change nodes.val.length = nodes.val.length + 0; omega⟩
  obtain ⟨result, ran, related⟩ := indexed_try_loop missing.val modelStep body
    (MissingInv nodes.val.length) (MissingOutput (nodes.val.length + missing.val.length))
    atEnd advance missing.val.length 0 (nodes, wire, 0#usize) (tree, toExecBytes wire.val) (by simp) initial
  refine ⟨result, ?_, ?_⟩
  · simpa only [frontier_expand.missing_nodes, frontier_expand.missing_nodes_loop, body] using ran
  · rw [FrontierInitial.foldlM_map]
    simpa only [List.drop_zero] using related

end SlotVerify.FrontierMissingRead

#print axioms SlotVerify.FrontierMissingRead.missing_body_advance
#print axioms SlotVerify.FrontierMissingRead.missing_nodes_refines
