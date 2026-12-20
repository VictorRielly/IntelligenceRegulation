import SlotIrEval.Funs
import TowerAuthentication

set_option autoImplicit false
set_option Elab.async false

namespace TowerColumn

open Aeneas Aeneas.Std Result
open CpuMerkleAuthenticate (RustDigest)

private theorem extracted_canonical_eq (words : Slice U64) :
    slot_ir_eval.cpu_merkle_authenticate.all_canonical words =
      cpu_merkle_authenticate.all_canonical words := by
  have modulus : slot_ir_eval.cpu_merkle_authenticate.MODULUS = cpu_merkle_authenticate.MODULUS := by
    unfold slot_ir_eval.cpu_merkle_authenticate.MODULUS cpu_merkle_authenticate.MODULUS
    rfl
  simp only [slot_ir_eval.cpu_merkle_authenticate.all_canonical, cpu_merkle_authenticate.all_canonical,
    slot_ir_eval.cpu_merkle_authenticate.all_canonical_loop, cpu_merkle_authenticate.all_canonical_loop,
    slot_ir_eval.cpu_merkle_authenticate.all_canonical_loop.body,
    cpu_merkle_authenticate.all_canonical_loop.body, modulus]

theorem extracted_authenticate_eq {Backend : Type} (impl : cpu_merkle_authenticate.MerkleHash Backend)
    (backend : Backend) (domain lanes depth : Usize) (leaf node : Option RustDigest) (root : RustDigest)
    (pos : Usize) (words : Slice U64) (salt : RustDigest) (path : Slice RustDigest) :
    slot_ir_eval.cpu_merkle_authenticate.proposed_authenticate impl backend domain lanes depth
      leaf node root pos words salt path =
    cpu_merkle_authenticate.proposed_authenticate impl backend domain lanes depth
      leaf node root pos words salt path := by
  simp only [slot_ir_eval.cpu_merkle_authenticate.proposed_authenticate,
    cpu_merkle_authenticate.proposed_authenticate, extracted_canonical_eq]
  rfl

#print axioms extracted_authenticate_eq

end TowerColumn
