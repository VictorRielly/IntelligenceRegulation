import FrontierInitialOne
import FrontierTablePut
import FrontierTryLoop

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierInitial

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open FrontierTables
open ZK60.Exec (HIn Dig MTag)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open D102.TranscriptBridge (toExecBytes)
open private Records Nodes nativeTake from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

abbrev NativeState := Slice U8 × alloc.vec.Vec NativeRecord × alloc.vec.Vec NativeNode × Usize
abbrev NativeOutput := alloc.vec.Vec NativeRecord × alloc.vec.Vec NativeNode × Slice U8
abbrev ModelState := Records × Nodes × List UInt8

def InitialInv (index : Nat) (state : NativeState) (model : ModelState) : Prop :=
  state.2.2.2.val = index ∧ toExecBytes state.1.val = model.2.2 ∧
    RecordsMatch (state.2.1.val.map recordView) model.1 ∧
    NodesMatch (state.2.2.1.val.map nodeView) model.2.1 ∧
    state.2.1.val.length = index ∧ state.2.2.1.val.length = index

def InitialOutput (count : Nat) (native : NativeOutput) (model : ModelState) : Prop :=
  RecordsMatch (native.1.val.map recordView) model.1 ∧
    NodesMatch (native.2.1.val.map nodeView) model.2.1 ∧
    toExecBytes native.2.2.val = model.2.2 ∧
    native.1.val.length = count ∧ native.2.1.val.length = count

theorem initialStep_read (H : HIn → Dig) (tag : MTag) (D : Columns)
    (state : ModelState) (position : Nat) :
    initialStep H tag D state position =
      (initialRead H tag D state.2.2 >>= fun p =>
        .ok (state.1.insert position p.1, state.2.1.insert (0, position) p.2.1, p.2.2)) := by
  unfold initialStep initialRead
  cases taken : nativeTake (8 * D.rows + 32) state.2.2 with
  | error e => rfl
  | ok pair =>
    rcases pair with ⟨payload, rest⟩
    simp only [Bind.bind, Except.bind]
    cases hashed : ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver.payloadLeafR
      ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.lrV2 H tag D payload <;> rfl

theorem initial_body_end {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (key : Option NativeDigest) (rows payloadLength : Usize) (selected : Slice Usize)
    (state : NativeState) (model : ModelState) (valid : InitialInv selected.val.length state model) :
    ∃ output, frontier_initial.initial_loop.body step hash key rows payloadLength selected
        state.1 state.2.1 state.2.2.1 state.2.2.2 = ok (done (.Ok output)) ∧
      InitialOutput selected.val.length output model := by
  have indexEq := valid.1
  have stop : ¬ state.2.2.2 < selected.len := by
    change ¬ state.2.2.2.val < selected.val.length
    omega
  refine ⟨(state.2.1, state.2.2.1, state.1), ?_, valid.2.2.1, valid.2.2.2.1,
    valid.2.1, valid.2.2.2.2.1, valid.2.2.2.2.2⟩
  simp only [frontier_initial.initial_loop.body, stop, ↓reduceIte]

end SlotVerify.FrontierInitial

#print axioms SlotVerify.FrontierInitial.initialStep_read
#print axioms SlotVerify.FrontierInitial.initial_body_end
