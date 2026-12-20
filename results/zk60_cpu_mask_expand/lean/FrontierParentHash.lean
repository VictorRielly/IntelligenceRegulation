import FrontierTablePut
import SlotVerifyBytes
import CpuMerkleAuthenticate.Bytes

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierParentsRead

open Aeneas Aeneas.Std Result slot_ir_eval
open FrontierTables (NativeDigest)
open ZK60.Exec (HIn Dig MTag hashPair)
open D102.TranscriptBridge (toExecDig_ofExecDig)

theorem parent_hash_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tag : MTag)
    (left right : NativeDigest) :
    ∃ parent, mask_path.hash_parent step hash (tag.node.map ofExecDig) left right = ok parent ∧
      toExecDig parent = hashPair H tag (toExecDig left) (toExecDig right) := by
  let merkle : cpu_merkle_authenticate.MerkleHash Backend := ⟨step.digest⟩
  have same : CpuMerkleAuthenticate.HashAgrees merkle hash H := agrees
  obtain ⟨parent, ran, value⟩ := CpuMerkleAuthenticate.hash_parent_refines same
    (tag.node.map ofExecDig) left right
  have key : (tag.node.map ofExecDig).map toExecDig = tag.node := by
    cases tag.node <;> simp [toExecDig_ofExecDig]
  refine ⟨parent, ran, ?_⟩
  simpa only [hashPair, key] using value

end SlotVerify.FrontierParentsRead

#print axioms SlotVerify.FrontierParentsRead.parent_hash_refines
