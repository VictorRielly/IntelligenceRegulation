import MaskFieldPrefix

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskColumns

open Aeneas Aeneas.Std Result slot_ir_eval
open CpuMerkleAuthenticate (RustDigest)
open SlotIrEval (toWord)
open ZK60.Exec (HIn Dig MTag Tr MErr rootFp)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (maskVerifyR lrV2)

def fieldError : mask_field.Refusal → MErr
  | .Prefix e => MaskPrefix.refusal e
  | .Column e => errorOf e

def fieldObserved (r : core.result.Result Unit mask_field.Refusal × Transcript) : Except MErr Tr :=
  match r.1 with
  | .Ok _ => .ok (modelTr r.2)
  | .Err e => .error (fieldError e)

theorem mask_verify_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript) (tag : MTag)
    (leafKey nodeKey : Option RustDigest)
    (leaf : tag.leaf = leafKey.map toExecDig) (node : tag.node = nodeKey.map toExecDig)
    (root : RustDigest) (specs : Slice (Usize × Usize)) (fs : Slice accumulator.Functional)
    (q prox : Slice field.Fp2) (columns : Slice NativeColumn)
    (specCount : specs.val.length = 23)
    (shape : ∀ f ∈ fs.val, MaskWeights.FunctionalShape (MaskWeights.modelSpecs specs) f)
    (room : t.counter.val + 113 ≤ U64.max) :
    ∃ result, mask_field.verify step t hash leafKey nodeKey root specs fs q prox columns = ok result ∧
      fieldObserved result = maskVerifyR lrV2 H tag (rootFp 9) (rootFp 12) (toExecDig root)
        23 (fs.val.map MaskWeights.modelFunctional)
        ⟨q.val.map toWord, prox.val.map toWord, columns.val.map columnOf⟩ (modelTr t) := by
  have count : columns.len.val = (columns.val.map columnOf).length := by simp
  obtain ⟨⟨prefixResult, ending⟩, prefixRun, model⟩ := MaskPrefix.installed_mask_continuation
    step hash H agrees t tag (rootFp 9) (rootFp 12) (toExecDig root) specs fs q prox columns.len
    (columns.val.map columnOf) specCount shape count room
  cases prefixResult with
  | Err e =>
    refine ⟨(.Err (.Prefix e), ending), ?_, ?_⟩
    · simp only [mask_field.verify, prefixRun, bind_ok, uncurry_apply_pair]
    · simpa only [fieldObserved, fieldError, MaskPrefix.observed, MaskPrefix.eraseTrace] using model.symm
  | Ok p =>
    have weightCount := accepted_native_prefix_weights step hash H agrees t specs fs q prox columns
      specCount shape room p ending prefixRun
    have enough : 23 ≤ p.weights.deref.val.length := by
      rw [MaskDirect.deref_values, weightCount]
    obtain ⟨out, checkRun, checkView⟩ := check_refines step hash H agrees tag leafKey nodeKey leaf node
      root p.weights.deref enough q prox p.proximity_draws.deref columns p.indices.deref
    simp only [MaskDirect.weightRows, MaskDirect.deref_values] at checkView
    simp only [MaskPrefix.observed, MaskPrefix.eraseTrace] at model
    change _ = (match ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.mColsCheckR lrV2 H tag
      (rootFp 9) (rootFp 12) (toExecDig root) 23 (MaskWeights.modelRows p.weights.val)
      (q.val.map toWord) (prox.val.map toWord) (p.proximity_draws.val.map toWord)
      (columns.val.map columnOf) (p.indices.val.map UScalar.val) with
      | some e => Except.error (α := Tr) e
      | none => Except.ok (ε := MErr) (modelTr ending)) at model
    simp only [MaskWeights.modelRows] at model
    rw [← checkView] at model
    cases out with
    | none =>
      refine ⟨(.Ok (), ending), ?_, ?_⟩
      · simp only [mask_field.verify, prefixRun, bind_ok, uncurry_apply_pair, checkRun]
      · exact model.symm
    | some e =>
      refine ⟨(.Err (.Column e), ending), ?_, ?_⟩
      · simp only [mask_field.verify, prefixRun, bind_ok, uncurry_apply_pair, checkRun]
      · exact model.symm

end SlotVerify.MaskColumns

#print axioms SlotVerify.MaskColumns.mask_verify_refines
