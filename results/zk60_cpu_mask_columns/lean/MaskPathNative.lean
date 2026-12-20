import MaskPathAdapter

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskColumns

open Aeneas Aeneas.Std Result slot_ir_eval
open CpuMerkleAuthenticate (RustDigest)
open D102.TranscriptBridge (toExecBytes)
open D102.FieldBridge (toExecFp)
open ZK60.Exec (HIn Dig MTag saltedColLeaf verifyPath)
open private digest_ne from CpuMerkleAuthenticateBridge

theorem path_rejected_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : SlotVerify.HashAgrees step hash H) (tag : MTag)
    (leafKey nodeKey : Option RustDigest)
    (leaf : tag.leaf = leafKey.map toExecDig) (node : tag.node = nodeKey.map toExecDig)
    (root : RustDigest) (position : Usize) (words : Slice field.Fp)
    (salt : RustDigest) (path : Slice RustDigest) (fits : 32 + 8 * words.length ≤ Usize.max) :
    mask_path.rejected step hash leafKey nodeKey root position words salt path =
      ok (!(verifyPath H tag (toExecDig root) position.val
        (saltedColLeaf H tag (toExecDig salt) (words.val.map toExecFp)) (path.val.map toExecDig))) := by
  obtain ⟨payload, payloadRun, payloadView⟩ := CpuMerkleAuthenticate.leaf_payload_refines salt words fits
  obtain ⟨leafDigest, leafRun, leafView⟩ := agrees leafKey payload.deref
  obtain ⟨digest, pathRun, pathView⟩ := CpuMerkleAuthenticate.fold_path_refines
    (hash_agrees_adapter step hash H agrees) tag nodeKey node path position leafDigest
  have leafModel : toExecDig leafDigest =
      saltedColLeaf H tag (toExecDig salt) (words.val.map toExecFp) := by
    rw [leafView]
    simp only [saltedColLeaf, leaf, MaskDirect.deref_values, payloadView]
    rfl
  rw [mask_path.rejected, leaf_payload_same, payloadRun, bind_ok]
  change Std.bind (step.digest hash leafKey payload.deref) (fun leafDigest =>
    Std.bind (mask_path.fold_path step hash nodeKey position leafDigest path) (fun digest =>
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 digest root)) = _
  rw [leafRun, bind_ok,
    fold_path_same, pathRun, bind_ok, digest_ne, pathView, leafModel]
  simp [verifyPath]

end SlotVerify.MaskColumns

#print axioms SlotVerify.MaskColumns.path_rejected_refines
