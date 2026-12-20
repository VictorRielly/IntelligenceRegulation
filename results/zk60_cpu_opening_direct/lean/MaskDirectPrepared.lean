import MaskDirectEncoding

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskDirect

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.FieldBridge (toExecFp)
open SlotIrEval (toWord)

/-- Prepare the 512 powers once. The same retained vector supports every later
point evaluation; no root-table or evaluation-result premise is supplied. -/
theorem prepare_and_encode_refines (omega512 : field.Fp)
    (weights : Slice (alloc.vec.Vec field.Fp2)) (q prox : Slice field.Fp2) :
    ∃ powers, mask_direct.pow_list omega512 512#usize = ok powers ∧
      powers.val.length = 512 ∧
      ∀ x : field.Fp, ∃ w qv pv,
        mask_eval.m_enc powers.deref weights q prox x = ok (w, qv, pv) ∧
        (w.val.map toWord, toWord qv, toWord pv) =
          ZK60.Exec.mEnc (toExecFp omega512) (weightRows weights)
            (q.val.map toWord) (prox.val.map toWord) (toExecFp x) := by
  obtain ⟨powers, run, view, size⟩ := pow_list_refines omega512 512#usize
  refine ⟨powers, run, size, ?_⟩
  intro x
  exact m_enc_refines powers.deref weights q prox x (toExecFp omega512)
    (by simpa only [deref_values, show (512#usize).val = 512 from rfl] using view)

end SlotVerify.MaskDirect

#print axioms SlotVerify.MaskDirect.prepare_and_encode_refines
