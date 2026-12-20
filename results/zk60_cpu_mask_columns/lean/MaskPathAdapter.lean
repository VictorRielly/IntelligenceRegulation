import MaskDirectPrepared
import CpuMerkleAuthenticateBridge

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskColumns

open Aeneas Aeneas.Std Result slot_ir_eval
open CpuMerkleAuthenticate (RustDigest)

def asMerkleHash {Backend : Type} (step : StepHash Backend) :
    cpu_merkle_authenticate.MerkleHash Backend := ⟨step.digest⟩

theorem hash_agrees_adapter {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : ZK60.Exec.HIn → ZK60.Exec.Dig) (agrees : SlotVerify.HashAgrees step hash H) :
    CpuMerkleAuthenticate.HashAgrees (asMerkleHash step) hash H := agrees

theorem leaf_payload_same (salt : RustDigest) (words : Slice field.Fp) :
    mask_path.leaf_payload salt words = cpu_merkle_authenticate.leaf_payload salt words := by
  simp only [mask_path.leaf_payload, cpu_merkle_authenticate.leaf_payload,
    mask_path.leaf_payload_loop, cpu_merkle_authenticate.leaf_payload_loop,
    mask_path.leaf_payload_loop.body, cpu_merkle_authenticate.leaf_payload_loop.body]

theorem hash_parent_same {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (key : Option RustDigest) (left right : RustDigest) :
    mask_path.hash_parent step hash key left right =
      cpu_merkle_authenticate.hash_parent (asMerkleHash step) hash key left right := by
  rfl

theorem fold_path_same {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (key : Option RustDigest) (position : Usize) (current : RustDigest) (path : Slice RustDigest) :
    mask_path.fold_path step hash key position current path =
      cpu_merkle_authenticate.fold_path (asMerkleHash step) hash key position current path := by
  simp only [mask_path.fold_path, cpu_merkle_authenticate.fold_path,
    mask_path.fold_path_loop, cpu_merkle_authenticate.fold_path_loop,
    mask_path.fold_path_loop.body, cpu_merkle_authenticate.fold_path_loop.body, hash_parent_same]

end SlotVerify.MaskColumns

#print axioms SlotVerify.MaskColumns.hash_agrees_adapter
#print axioms SlotVerify.MaskColumns.leaf_payload_same
#print axioms SlotVerify.MaskColumns.hash_parent_same
#print axioms SlotVerify.MaskColumns.fold_path_same
