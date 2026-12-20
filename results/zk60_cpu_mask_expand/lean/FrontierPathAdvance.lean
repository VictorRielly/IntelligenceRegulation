import FrontierPathBytes

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierRestore

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (next_index)
open FrontierTables
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (sibling_eq_xor)
open D102.TranscriptBridge (toExecBytes toExecBytes_append toExecDig_toList)
open private Nodes node sibling from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

abbrev PathState := alloc.vec.Vec U8 × Usize × Usize

def PathInv (base position index : Nat) (state : PathState) (bytes : List UInt8) : Prop :=
  state.2.2.val = index ∧ state.2.1.val = position / 2^index ∧
    toExecBytes state.1.val = bytes ∧ state.1.val.length = base + 32 * index

def PathOutput (size : Nat) (out : alloc.vec.Vec U8) (bytes : List UInt8) : Prop :=
  toExecBytes out.val = bytes ∧ out.val.length = size

theorem path_body_advance (depth : Usize) (nodes : Slice NativeNode) (tree : Nodes)
    (same : NodesMatch (nodes.val.map nodeView) tree)
    (base position : Nat) (room : base + 32 * depth.val ≤ Usize.max)
    (index : Nat) (state : PathState) (bytes : List UInt8)
    (within : index < depth.val) (valid : PathInv base position index state bytes) :
    (∃ error, frontier_expand.restore_path_loop.body depth nodes state.1 state.2.1 state.2.2 =
        ok (done (.Err error)) ∧ pathStep tree position bytes index = .error (FrontierRead.message error)) ∨
    (∃ next newBytes, frontier_expand.restore_path_loop.body depth nodes state.1 state.2.1 state.2.2 =
        ok (cont next) ∧ pathStep tree position bytes index = .ok newBytes ∧
      PathInv base position (index + 1) next newBytes) := by
  rcases valid with ⟨indexEq, ancestorEq, bytesEq, sizeEq⟩
  have inside : state.2.2.val < depth.val := by omega
  have more : state.2.2 < depth := inside
  let neighbor := state.2.1 ^^^ 1#usize
  have neighborEq : neighbor.val = sibling (position / 2^index) := by
    simp only [neighbor, UScalar.val_xor, show (1#usize).val = 1 from rfl, ancestorEq, sibling_eq_xor]
  obtain ⟨found, foundRun, foundModel⟩ := node_slice_read nodes state.2.2 neighbor tree same
  simp only [neighbor] at foundRun
  rw [indexEq, neighborEq] at foundModel
  cases found with
  | none =>
    refine Or.inl ⟨.MissingNode, ?_, ?_⟩
    · simp only [frontier_expand.restore_path_loop.body, more, ↓reduceIte, lift, bind_ok, foundRun]
    · rw [pathStep, foundModel]
      rfl
  | some digest =>
    obtain ⟨out, appendRun, appendValues⟩ := append_native_digest state.1 digest (by omega)
    obtain ⟨ancestor, divide, divided⟩ := UScalar.div_spec state.2.1 (y := 2#usize) (by decide)
    have quotient : ancestor.val = position / 2^(index + 1) := by
      change ancestor.val = state.2.1.val / 2 at divided
      rw [divided, ancestorEq, Nat.div_div_eq_div_mul, Nat.pow_succ]
    obtain ⟨j, inc, moved⟩ := next_index state.2.2 depth.val inside (by scalar_tac)
    let nextBytes := bytes ++ (toExecDig digest).toList
    refine Or.inr ⟨(out, ancestor, j), nextBytes, ?_, ?_, ?_⟩
    · simp only [frontier_expand.restore_path_loop.body, more, ↓reduceIte, lift, bind_ok,
        foundRun, appendRun, divide, inc]
    · rw [pathStep, foundModel]
      rfl
    · refine ⟨by change j.val = index + 1; omega, quotient, ?_, ?_⟩
      · change toExecBytes out.val = nextBytes
        dsimp only [nextBytes]
        rw [appendValues, toExecBytes_append, bytesEq, toExecDig_toList]
      · change out.val.length = base + 32 * (index + 1)
        have digestSize : digest.val.length = 32 := digest.property
        rw [appendValues, List.length_append, digestSize, sizeEq]
        omega

end SlotVerify.FrontierRestore

#print axioms SlotVerify.FrontierRestore.path_body_advance
