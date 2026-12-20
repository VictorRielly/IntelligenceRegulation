import TowerLaterShape

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 130000
set_option maxRecDepth 128

namespace TowerLater

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (MTag)
open ZK60.B6b.TowerExec (Role Trans Shp LaterP Batch)

def laterGeometry (T : Trans) (b : Batch) (p : LaterP) : Prop :=
  p.fold.rounds.length = T.src.rowVars ∧ b.width = T.src.width ∧ b.rows = T.src.rows

instance (T : Trans) (b : Batch) (p : LaterP) : Decidable (laterGeometry T b p) := by
  unfold laterGeometry
  infer_instance

private theorem code_cap_value (code : U32) : (UScalar.cast .Usize code).val = code.val := by
  have representable : UScalarTy.U32.numBits ≤ UScalarTy.Usize.numBits := by
    change 32 ≤ System.Platform.numBits
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide +kernel
  exact UScalar.cast_val_mod_pow_greater_numBits_eq .Usize code representable

theorem later_geometry_refines (tags : Role → MTag) (T : Trans) (nttLog : Nat)
    (wire : later_rung.Transition) (shape : LaterShapeAgrees tags T nttLog wire)
    (batch : first_bat.OutgoingBatch) (proof : later_rung.DecodedLater) :
    later_rung.later_geometry_ok wire batch proof = ok (decide (laterGeometry T (readBatch batch) (readLaterProof proof))) := by
  obtain ⟨rows, width, _, _, code, _, _⟩ := later_shape_fields tags T nttLog wire shape
  have folded : wire.row_vars < UScalar.cast .Usize core.num.Usize.BITS := by
    change wire.row_vars.val < (UScalar.cast .Usize core.num.Usize.BITS).val
    rw [TowerTerm.usize_bits_cast_value]
    exact shape.rowBits
  have supported : wire.source.code_log ≤ UScalar.cast .Usize wire.max_log := by
    change wire.source.code_log.val ≤ (UScalar.cast .Usize wire.max_log).val
    rw [code_cap_value, shape.maxLog]
    exact shape.supported
  have limit : wire.max_log ≤ 32#u32 := by
    change wire.max_log.val ≤ (32#u32).val
    have value : (32#u32).val = 32 := by scalar_tac
    rw [shape.maxLog, value]
    exact shape.table
  have domainFits : wire.source.code_log < UScalar.cast .Usize core.num.Usize.BITS := by
    change wire.source.code_log.val < (UScalar.cast .Usize core.num.Usize.BITS).val
    rw [TowerTerm.usize_bits_cast_value, Usize.numBits, UScalarTy.Usize_numBits_eq]
    exact shape.supported.trans_lt shape.platform
  have count : (proof.rounds.len = wire.row_vars) ↔ (readLaterProof proof).fold.rounds.length = T.src.rowVars := by
    simp only [readLaterProof, List.length_map, ← shape.rowVars]
    constructor
    · intro h
      exact congrArg UScalar.val h
    · intro h
      exact UScalar.eq_of_val_eq h
  have rowEq : (batch.rows = wire.source.rows) ↔ (readBatch batch).rows = T.src.rows := by
    rw [← rows]
    exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  have widthEq : (batch.width = wire.source.width) ↔ (readBatch batch).width = T.src.width := by
    rw [← width]
    exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  have foldedNat : wire.row_vars.val < System.Platform.numBits := by
    simpa only [Usize.numBits, UScalarTy.Usize_numBits_eq] using shape.rowBits
  have logNat : wire.source.code_log.val ≤ wire.max_log.val := by
    rw [shape.maxLog]
    exact shape.supported
  have domainNat : wire.source.code_log.val < System.Platform.numBits :=
    shape.supported.trans_lt shape.platform
  by_cases countOk : (readLaterProof proof).fold.rounds.length = T.src.rowVars <;>
    by_cases rowsOk : (readBatch batch).rows = T.src.rows <;>
    by_cases widthOk : (readBatch batch).width = T.src.width <;>
    simp [later_rung.later_geometry_ok, lift, bind_ok, limit, laterGeometry, count, rowEq, widthEq,
      countOk, rowsOk, widthOk, foldedNat, logNat, domainNat]

#print axioms later_geometry_refines

end TowerLater
