import TowerLaterChain

set_option autoImplicit false
set_option Elab.async false

namespace TowerLater

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Tr)
open CpuMerkleAuthenticate (RustDigest)

/-- The extracted native dispatch runs W3 with the root carried by the W2 proof. -/
theorem native_dispatch_refines {Backend Merkle : Type} (step : StepHash Backend) (hash : Backend)
    (impl : cpu_merkle_authenticate.MerkleHash Merkle) (merkle : Merkle)
    (wireW2 wireW3 : later_rung.Transition) (root : RustDigest) (w2 : first_bat.OutgoingBatch)
    (second third : later_rung.DecodedLater)
    (base : first_bat.OutgoingBatch → RustDigest → Result (Option Tr)) :
    (do
      let continuation ← later_rung.replay_to_base step impl hash merkle wireW2 wireW3 root w2 second third
      match continuation with
      | .Err _ => ok none
      | .Ok accepted => base accepted third.next_root) =
      runLaterChain step hash impl merkle wireW2 wireW3 root w2 second third base := by
  unfold later_rung.replay_to_base runLaterChain
  simp only [Std.bind_assoc]
  congr 1
  funext middle
  cases middle with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok batch =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rfl

#print axioms native_dispatch_refines

end TowerLater
