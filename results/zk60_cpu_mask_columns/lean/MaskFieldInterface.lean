import MaskFieldNative

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskColumns

open Aeneas Aeneas.Std Result slot_ir_eval
open CpuMerkleAuthenticate (RustDigest)
open SlotIrEval (toWord)
open ZK60.Exec
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (maskFieldR w16r2MCheckR lrV2)

def blockFunctional (f : accumulator.Functional) : Block.MaskFunctional :=
  ⟨(MaskWeights.modelFunctional f).terms, (MaskWeights.modelFunctional f).value⟩

def blockColumn (c : NativeColumn) : Block.Column :=
  ⟨c.1.val, c.2.1.val.map D102.FieldBridge.toExecFp, toExecDig c.2.2.1,
    c.2.2.2.val.map toExecDig⟩

def blockOpening (q prox : Slice field.Fp2) (columns : Slice NativeColumn) : Block.MaskOpening :=
  ⟨q.val.map toWord, prox.val.map toWord, columns.val.map blockColumn⟩

theorem block_functionals_view (fs : Slice accumulator.Functional) :
    (fs.val.map blockFunctional).map toMF = fs.val.map MaskWeights.modelFunctional := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro f _
  rfl

theorem block_opening_view (q prox : Slice field.Fp2) (columns : Slice NativeColumn) :
    toMO (blockOpening q prox columns) =
      ⟨q.val.map toWord, prox.val.map toWord, columns.val.map columnOf⟩ := by
  simp only [toMO, blockOpening, List.map_map]
  rfl

/-- Whole native mask verifier at the installed leaf rule and mask count.
    Native error variants are rendered by the existing model message function. -/
theorem installed_mask_field_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript) (tag : MTag)
    (leafKey nodeKey : Option RustDigest)
    (leaf : tag.leaf = leafKey.map toExecDig) (node : tag.node = nodeKey.map toExecDig)
    (root : RustDigest) (specs : Slice (Usize × Usize)) (fs : Slice accumulator.Functional)
    (q prox : Slice field.Fp2) (columns : Slice NativeColumn)
    (specCount : specs.val.length = 23)
    (shape : ∀ f ∈ fs.val, MaskWeights.FunctionalShape (MaskWeights.modelSpecs specs) f)
    (room : t.counter.val + 113 ≤ U64.max) :
    ∃ result, mask_field.verify step t hash leafKey nodeKey root specs fs q prox columns = ok result ∧
      mapErr (mErrMsg (blockOpening q prox columns)) (fieldObserved result) =
        maskFieldR lrV2 tag 23 H (toExecDig root) (fs.val.map blockFunctional)
          (blockOpening q prox columns) (modelTr t) := by
  obtain ⟨result, ran, view⟩ := mask_verify_refines step hash H agrees t tag leafKey nodeKey
    leaf node root specs fs q prox columns specCount shape room
  refine ⟨result, ran, ?_⟩
  rw [maskFieldR, block_functionals_view, block_opening_view, w16r2MCheckR, view]

end SlotVerify.MaskColumns

#print axioms SlotVerify.MaskColumns.block_functionals_view
#print axioms SlotVerify.MaskColumns.block_opening_view
#print axioms SlotVerify.MaskColumns.installed_mask_field_refines
