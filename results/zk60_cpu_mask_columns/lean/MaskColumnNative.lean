import MaskColumnPrepared

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskColumns

open Aeneas Aeneas.Std Result slot_ir_eval
open CpuMerkleAuthenticate (RustDigest)
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open SlotIrEval (toWord)
open ZK60.Exec (HIn Dig MTag rootFp)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (mColsCheckR lrV2)

theorem check_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : SlotVerify.HashAgrees step hash H) (tag : MTag)
    (leafKey nodeKey : Option RustDigest)
    (leaf : tag.leaf = leafKey.map toExecDig) (node : tag.node = nodeKey.map toExecDig)
    (root : RustDigest) (weights : Slice (alloc.vec.Vec field.Fp2))
    (enough : 23 ≤ weights.val.length) (q prox scalars : Slice field.Fp2)
    (columns : Slice NativeColumn) (indices : Slice Usize) :
    ∃ out, mask_columns.check step hash leafKey nodeKey root weights q prox scalars columns indices = ok out ∧
      out.map errorOf = mColsCheckR lrV2 H tag (rootFp 9) (rootFp 12) (toExecDig root)
        23 (MaskDirect.weightRows weights) (q.val.map toWord) (prox.val.map toWord)
        (scalars.val.map toWord) (columns.val.map columnOf) (indices.val.map UScalar.val) := by
  obtain ⟨powers, powersRun, powersView, _⟩ :=
    MaskDirect.pow_list_refines (ofExecFp (rootFp 9)) 512#usize
  have prepared : powers.deref.val.map toExecFp = ZK60.Exec.powList (rootFp 9) 512 := by
    simpa only [MaskDirect.deref_values, toExecFp_ofExecFp, show (512#usize).val = 512 from rfl] using powersView
  obtain ⟨out, ran, view⟩ := check_prepared_refines step hash H agrees tag leafKey nodeKey leaf node
    powers.deref (rootFp 9) prepared (ofExecFp (rootFp 12)) root weights enough q prox scalars columns indices
  refine ⟨out, ?_, ?_⟩
  · rw [mask_columns.check, root512_refines, bind_ok, powersRun, bind_ok,
      root4096_refines, bind_ok]
    exact ran
  · simpa only [toExecFp_ofExecFp] using view

end SlotVerify.MaskColumns

#print axioms SlotVerify.MaskColumns.check_refines
