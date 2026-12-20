import TowerFoldScalar
import ClaimWeightStep

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace TowerFold

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn)
open SlotVerify (HashAgrees)
open SlotIrEval (toWord)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)

def installedFirstGeometry : first_fold.FirstGeometry :=
  ⟨⟨36#usize, 1048576#usize, 275#usize, 275#usize, 21#usize⟩,
   ⟨40#usize, 1048576#usize, 275#usize, 275#usize, 21#usize⟩,
   ⟨33#usize, 32768#usize, 138#usize, 138#usize, 18#usize⟩,
   7#usize, 15#usize, 275#usize, 275#usize⟩

def installedScalarBatch (b : batch_claims.ClaimBatch) : first_fold.SourceBatch :=
  ⟨36#usize, 40#usize, b.width, b.rounds, b.target, b.allow_zero⟩

theorem installed_geometry_view (key : Dig) :
    modelGeometry installedFirstGeometry = blockFirstGeometry key 21 := by
  rfl

theorem installed_batch_fits (batch : batch_claims.ClaimBatch)
    (accepted : ClaimBind.batchShape batch = (128#usize, 1048576#usize, 7#usize, true)) :
    ScalarGeometryFits installedFirstGeometry (installedScalarBatch batch) := by
  have exactWidth : batch.width = 1048576#usize := congrArg (fun shape => shape.2.1) accepted
  have exactRounds : batch.rounds = 7#usize := congrArg (fun shape => shape.2.2.1) accepted
  refine ⟨rfl, rfl, exactWidth.symm, exactRounds.symm, ?_, ?_, rfl, rfl, ?_⟩
  · change (7#usize).val = 7
    scalar_tac
  · change (15#usize).val = 15
    scalar_tac
  · change (7#usize).val + 1 ≤ U64.max
    scalar_tac

/-- The installed first fold uses a fresh counter and needs no counter premise on its caller. -/
theorem native_installed_scalar {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H)
    (key parent aRoot hRoot : Array U8 32#usize) (batch : batch_claims.ClaimBatch)
    (accepted : ClaimBind.batchShape batch = (128#usize, 1048576#usize, 7#usize, true))
    (maskSum : field.Fp2) (rounds : Slice (field.Fp2 × field.Fp2)) :
    (do
      let r ← first_fold.replay_first_scalar step hash key installedFirstGeometry (installedScalarBatch batch)
        parent aRoot hRoot maskSum rounds
      ok (scalarView r)) =
    ok (firstScalar H (blockFirstGeometry (toExecDig key) 21) (toExecDig key)
      (toExecDig parent) (toExecDig aRoot) (toExecDig hRoot) true (toWord batch.target)
      ⟨toWord maskSum, rounds.val.map modelRound⟩) := by
  have allow : batch.allow_zero = true := congrArg (fun shape => shape.2.2.2) accepted
  simpa only [installedScalarBatch, allow, installed_geometry_view (toExecDig key)] using
    replay_scalar_refines step hash H agrees key parent aRoot hRoot installedFirstGeometry
      (installedScalarBatch batch) maskSum rounds (installed_batch_fits batch accepted)

#print axioms native_installed_scalar

end TowerFold
