import TowerBaseVerifyParts
import TowerBaseOption

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std slot_ir_eval
open SlotIrEval (toWord)
open CpuMerkleAuthenticate (RustDigest)
open ZK60.Exec (HIn Dig Tr Fp2 MTag)
open ZK60.B6b.TowerExec (Role Shp Batch BaseP dot)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 verifyBaseR)

theorem finish_model_eq_raw (H : HIn → Dig) (tags : Role → MTag) (shape : base_check.Shape)
    (root : RustDigest) (batch : base_check.Batch) (proof : base_check.Proof) (lambda : field.Fp2)
    (indices : alloc.vec.Vec Usize) (ending : Transcript) :
    finishModel H tags shape root batch proof lambda indices ending =
      finishModelRaw H tags (shapeOf shape) (toExecDig root) (batchOf batch) (proofOf proof)
        (toWord lambda) (indices.val.map UScalar.val) (modelTr ending) := by
  have derefLength : indices.deref.length = indices.length := by
    simp only [Slice.length, MaskDirect.deref_values]
  have flattened := finish_flatten (indices.length = proof.columns.length)
    (terminalEquality batch proof lambda)
    (((indices.val.map UScalar.val).zip (proof.columns.val.map openedOf)).mapM
      (fun (wanted, column) => columnModel H tags (shapeOf shape) (toExecDig root) (proofOf proof)
        (toWord lambda) wanted column)) (modelTr ending)
  simp only [finishModel, finishModelRaw, columnsModel, proofOf, batchOf, terminalEquality,
    MaskDirect.deref_values, derefLength, List.length_map, alloc.vec.Vec.length] at flattened ⊢
  convert flattened using 1; congr 1

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.finish_model_eq_raw
