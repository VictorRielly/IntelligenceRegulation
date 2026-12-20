import TowerBaseFinish

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std slot_ir_eval
open SlotIrEval (toWord)
open CpuMerkleAuthenticate (RustDigest)
open ZK60.Exec (HIn Dig Tr Fp2 MTag)
open ZK60.B6b.TowerExec (Role Shp Batch BaseP dot)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 verifyBaseR)

def finishModelRaw (H : HIn → Dig) (tags : Role → MTag) (shape : Shp) (root : Dig)
    (batch : Batch) (proof : BaseP) (lambda : Fp2) (positions : List Nat) (ending : Tr) : Option Tr := do
  guard (positions.length = proof.cols.length)
  guard (proof.maskTarget.add (batch.target.mul lambda) = dot batch.weights proof.msg)
  let _ ← (positions.zip proof.cols).mapM
    (fun (wanted, column) => columnModel H tags shape root proof lambda wanted column)
  pure ending

theorem verify_base_split (H : HIn → Dig) (tags : Role → MTag) (shape : Shp) (root : Dig)
    (batch : Batch) (proof : BaseP) : verifyBaseR lrV2 H tags shape root batch proof = (do
      let (t, lambda) ← startModel H shape batch root proof.maskRoot proof.maskTarget
      let (positions, ending) ← positionsModel H shape t proof.msg proof.pads
      finishModelRaw H tags shape root batch proof lambda positions ending) := by
  rw [verifyBaseR_split]
  simp only [finishModelRaw]

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.verify_base_split
