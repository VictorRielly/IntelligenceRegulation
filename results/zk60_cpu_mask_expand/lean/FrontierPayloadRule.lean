import FrontierPayloadNative

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPayload

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig MTag)
open D102.TranscriptBridge (toExecBytes toExecDig_ofExecDig)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (payloadLeafR)

theorem leaf_refines_rule {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tag : MTag)
    (count depth : Nat) (rows : Usize) (payload : Slice U8) :
    ∃ out, frontier_payload.leaf step hash (tag.leaf.map ofExecDig) rows payload = ok out ∧
      FrontierRead.observe toExecDig out =
        payloadLeafR lrV2 H tag ⟨count, rows.val, depth⟩ (toExecBytes payload.val) := by
  obtain ⟨out, ran, same⟩ := leaf_refines step hash H agrees (tag.leaf.map ofExecDig) rows payload
  have keys : (tag.leaf.map ofExecDig).map toExecDig = tag.leaf := by
    cases tag.leaf <;> simp [toExecDig_ofExecDig]
  rw [keys] at same
  exact ⟨out, ran, same.trans (payloadModel_eq H tag ⟨count, rows.val, depth⟩ (toExecBytes payload.val))⟩

end SlotVerify.FrontierPayload

#print axioms SlotVerify.FrontierPayload.leaf_refines_rule
