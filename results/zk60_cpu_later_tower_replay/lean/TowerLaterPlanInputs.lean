import TowerLaterPlanModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 145000

namespace TowerLater

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr MTag Fp2)
open ZK60.B6b.TowerExec (Role Trans Shp Batch laterT0 padded)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterColsR)
open SlotVerify (HashAgrees)
open SlotIrEval (toWord)
open CpuMerkleAuthenticate (RustDigest)
open private TowerLater.generatorsView from TowerLaterReadColumns

theorem installed_start_later_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tags : Role → MTag)
    (wire : later_rung.Transition) (T : Trans) (nttLog : Nat)
    (shape : LaterShapeAgrees tags T nttLog wire)
    (root : RustDigest) (batch : first_bat.OutgoingBatch) (proof : later_rung.DecodedLater)
    (room : batch.tr.counter.val < U64.max) :
    ∃ result ending, later_rung.start_later step hash batch.tr wire.source wire.next root
        batch.target proof.mask_sum batch.allow_zero = ok (result, ending) ∧
      ending.counter.val ≤ batch.tr.counter.val + 1 ∧
      laterStartView result ending = laterEpsilon H T (toExecDig root) (readBatch batch) (readLaterProof proof) := by
  obtain ⟨result, ending, ran, count, rendered⟩ :=
    start_later_refines step hash H agrees batch.tr wire.source wire.next T.src.role T.nxt.role
      root batch.target proof.mask_sum batch.allow_zero room
  refine ⟨result, ending, ran, count, ?_⟩
  by_cases canonical : ZK60.B6b.TowerExec.canon (toWord proof.mask_sum) = true <;>
    simpa [laterEpsilon, laterT0, readBatch, readLaterProof, shape.source, shape.next, guard, canonical]
      using rendered

theorem installed_pad_coefficients_refines (tags : Role → MTag) (wire : later_rung.Transition)
    (T : Trans) (nttLog : Nat) (shape : LaterShapeAgrees tags T nttLog wire)
    (batch : first_bat.OutgoingBatch) :
    ∃ result, later_rung.pad_coefficients batch.weights wire.source wire.row_vars = ok result ∧
      paddedView result = laterPreparedWeights T.src (readBatch batch) := by
  have vars : (TowerFold.modelShape T.src.role wire.source).rowVars = wire.row_vars.val := by
    rw [shape.source, shape.rowVars]
  obtain ⟨result, ran, view⟩ := pad_coefficients_refines batch.weights wire.source T.src.role wire.row_vars
    shape.sourceRows shape.rowBits shape.paddingRoom vars
  obtain ⟨rows, width, _, _, _, _, _⟩ := later_shape_fields tags T nttLog wire shape
  refine ⟨result, ran, ?_⟩
  by_cases length : batch.weights.length = T.src.rows * T.src.width <;>
    simpa [laterPreparedWeights, readBatch, shape.source, rows, width, List.length_map,
      alloc.vec.Vec.length, guard, length] using view

theorem checked_later_columns_refines {Merkle : Type} (impl : cpu_merkle_authenticate.MerkleHash Merkle)
    (backend : Merkle) (H : HIn → Dig) (agrees : CpuMerkleAuthenticate.HashAgrees impl backend H)
    (tags : Role → MTag) (T : Trans) (wire : later_rung.Transition) (nttLog : Nat)
    (shape : LaterShapeAgrees tags T nttLog wire)
    (root : RustDigest) (point : Slice field.Fp2) (bits : point.length ≤ Usize.numBits)
    (positions : Slice Usize) (opened : Slice later_rung.Opened) :
    (do
      let result ← later_rung.read_columns impl backend wire root point positions opened
      ok (TowerLater.generatorsView result)) =
    ok (do
      guard ((positions.val.map UScalar.val).length = (opened.val.map openedView).length)
      laterColsR lrV2 H tags T (toExecDig root) (point.val.map toWord)
        (positions.val.map UScalar.val) (opened.val.map openedView)) := by
  by_cases length : positions.length = opened.length
  · rw [read_columns_refines impl backend H agrees tags T wire shape.auth shape.authRows shape.sourceRole
      root point bits shape.readRoom positions opened length]
    simp [guard, Slice.length, List.length_map, length]
  · have invalid : positions.len ≠ opened.len := fun h => length (congrArg UScalar.val h)
    have mismatch : positions.val.length ≠ opened.val.length := length
    simp [later_rung.read_columns, TowerLater.generatorsView, invalid, guard, List.length_map, mismatch,
      bind_ok, bind_tc_ok]

#print axioms installed_start_later_refines
#print axioms installed_pad_coefficients_refines
#print axioms checked_later_columns_refines

end TowerLater
