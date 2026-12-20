import FrontierInitialAdvance

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierInitial

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open FrontierTables FrontierLoop
open ZK60.Exec (HIn Dig MTag)
open D102.TranscriptBridge (toExecBytes)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (readInitialLevelR)

theorem foldlM_map {A B M : Type} (f : A → B) (step : M → B → Except String M)
    (xs : List A) (model : M) :
    (xs.map f).foldlM step model = xs.foldlM (fun state value => step state (f value)) model := by
  induction xs generalizing model with
  | nil => rfl
  | cons value xs ih =>
    simp only [List.map_cons, List.foldlM_cons]
    cases first : step model (f value) <;> simp only [Bind.bind, Except.bind, ih]

theorem initial_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tag : MTag)
    (count depth : Nat) (rows payloadLength : Usize) (selected : Slice Usize) (wire : Slice U8)
    (lengthEq : payloadLength.val = 8 * rows.val + 32) :
    ∃ result, frontier_initial.initial step hash (tag.leaf.map ofExecDig) rows payloadLength
        selected wire = ok result ∧
      ResultsMatch (InitialOutput selected.val.length) result
        (readInitialLevelR lrV2 H tag ⟨count, rows.val, depth⟩
          (selected.val.map UScalar.val) (toExecBytes wire.val)) := by
  let body := fun state : NativeState => frontier_initial.initial_loop.body step hash
    (tag.leaf.map ofExecDig) rows payloadLength selected state.1 state.2.1 state.2.2.1 state.2.2.2
  let modelStep := fun model (position : Usize) =>
    initialStep H tag ⟨count, rows.val, depth⟩ model position.val
  let state : NativeState :=
    (wire, alloc.vec.Vec.new NativeRecord, alloc.vec.Vec.new NativeNode, 0#usize)
  let model : ModelState := (∅, ∅, toExecBytes wire.val)
  have initial : InitialInv 0 state model := by
    exact ⟨rfl, rfl, empty_records_match, empty_nodes_match, rfl, rfl⟩
  have atEnd (state : NativeState) (model : ModelState)
      (valid : InitialInv selected.val.length state model) :=
    initial_body_end step hash (tag.leaf.map ofExecDig) rows payloadLength selected state model valid
  have advance (index : Nat) (state : NativeState) (model : ModelState)
      (within : index < selected.val.length) (valid : InitialInv index state model) :=
    initial_body_advance step hash H agrees tag count depth rows payloadLength selected
      lengthEq index state model within valid
  obtain ⟨result, ran, related⟩ := indexed_try_loop selected.val modelStep body InitialInv
    (InitialOutput selected.val.length) atEnd advance selected.val.length 0 state model (by simp) initial
  refine ⟨result, ?_, ?_⟩
  · simpa only [frontier_initial.initial, frontier_initial.initial_loop, body, state] using ran
  · simp only [List.drop_zero] at related
    change ResultsMatch (InitialOutput selected.val.length) result
      ((selected.val.map UScalar.val).foldlM (initialStep H tag ⟨count, rows.val, depth⟩) model)
    rw [foldlM_map]
    exact related

end SlotVerify.FrontierInitial

#print axioms SlotVerify.FrontierInitial.foldlM_map
#print axioms SlotVerify.FrontierInitial.initial_refines
