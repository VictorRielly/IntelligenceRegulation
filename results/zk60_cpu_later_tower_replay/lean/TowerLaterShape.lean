import TowerLaterSchedule

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000

namespace TowerLater

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (MTag)
open ZK60.B6b.TowerExec (Trans Role Shp)
open SlotIrEval (spec_success)

structure LaterShapeAgrees (tags : Role → MTag) (T : Trans) (nttLog : Nat) (wire : later_rung.Transition) : Prop where
  source : TowerFold.modelShape T.src.role wire.source = T.src
  next : TowerFold.modelShape T.nxt.role wire.next = T.nxt
  rowVars : wire.row_vars.val = T.src.rowVars
  auth : TowerColumn.ShapeAgrees tags T.src wire.auth
  authRows : wire.source.rows = wire.auth.rows
  sourceRole : T.src.role = .w2 ∨ T.src.role = .w3
  maxLog : wire.max_log.val = nttLog
  supported : wire.source.code_log.val ≤ nttLog
  table : nttLog ≤ 32
  platform : nttLog < System.Platform.numBits
  rowBits : wire.row_vars.val < Usize.numBits
  sourceRows : wire.source.rows.val ≤ 2 ^ wire.row_vars.val
  paddingRoom : 2 ^ wire.row_vars.val * wire.source.width.val ≤ Usize.max
  readRoom : 32 + 8 * ((wire.auth.rows.val + 1) * 2) ≤ Usize.max
  layout : T.src.width + T.src.pads + T.src.maskWords + T.src.pads ≤ T.nxt.rows * T.nxt.width
  outgoingRoom : T.nxt.rows * T.nxt.width ≤ Usize.max
  messageFits : T.src.width ≤ T.src.domain

theorem later_shape_fields (tags : Role → MTag) (T : Trans) (nttLog : Nat)
    (wire : later_rung.Transition) (shape : LaterShapeAgrees tags T nttLog wire) :
    wire.source.rows.val = T.src.rows ∧ wire.source.width.val = T.src.width ∧
      wire.source.pads.val = T.src.pads ∧ wire.source.checks.val = T.src.checks ∧
      wire.source.code_log.val = T.src.codeLog ∧ wire.next.rows.val = T.nxt.rows ∧
      wire.next.width.val = T.nxt.width := by
  exact ⟨congrArg Shp.rows shape.source, congrArg Shp.width shape.source, congrArg Shp.pads shape.source,
    congrArg Shp.checks shape.source, congrArg Shp.codeLog shape.source, congrArg Shp.rows shape.next,
    congrArg Shp.width shape.next⟩

def directGeometry (wire : later_rung.Transition) (maskWords : Usize) : first_bat.BatchGeometry :=
  ⟨wire.auth.domain, UScalar.cast .U32 wire.source.code_log, wire.max_log, wire.source.width, wire.source.pads,
    maskWords, wire.next.rows, wire.next.width⟩

theorem later_mask_geometry (tags : Role → MTag) (T : Trans) (nttLog : Nat)
    (wire : later_rung.Transition) (shape : LaterShapeAgrees tags T nttLog wire) :
    ∃ twice count, (2#usize : Usize) * wire.row_vars = ok twice ∧ (1#usize : Usize) + twice = ok count ∧
      TowerBatch.BatGeometryAgrees (directGeometry wire count) T.src T.nxt T.src.maskWords nttLog := by
  obtain ⟨_, width, pads, _, code, nxtRows, nxtWidth⟩ := later_shape_fields tags T nttLog wire shape
  have maskSize : T.src.maskWords = 1 + 2 * wire.row_vars.val := by
    rw [Shp.maskWords, shape.rowVars]
  have fits : 1 + 2 * wire.row_vars.val ≤ Usize.max := by
    have layout := shape.layout
    have room := shape.outgoingRoom
    omega
  obtain ⟨twice, times, timesValue⟩ := spec_success
    (Usize.mul_spec (x := 2#usize) (y := wire.row_vars) (by change 2 * wire.row_vars.val ≤ Usize.max; omega))
  change twice.val = 2 * wire.row_vars.val at timesValue
  obtain ⟨count, plus, plusValue⟩ := spec_success
    (Usize.add_spec (x := 1#usize) (y := twice) (by change 1 + twice.val ≤ Usize.max; omega))
  change count.val = 1 + twice.val at plusValue
  have cast : (UScalar.cast .U32 wire.source.code_log).val = wire.source.code_log.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    have supported : wire.source.code_log.val ≤ 32 := shape.supported.trans shape.table
    change wire.source.code_log.val < 2 ^ 32
    omega
  refine ⟨twice, count, times, plus,
    ⟨shape.auth.domain, cast.trans code, shape.maxLog, width, pads, ?_, nxtRows, nxtWidth,
      ?_, ?_, ?_, ?_, shape.layout, shape.outgoingRoom⟩⟩
  · change count.val = T.src.maskWords
    omega
  · change (UScalar.cast .U32 wire.source.code_log).val ≤ wire.max_log.val
    rw [cast, shape.maxLog]
    exact shape.supported
  · simpa only [directGeometry, shape.maxLog] using shape.table
  · simpa only [directGeometry, shape.maxLog] using shape.platform
  · change wire.source.width.val ≤ wire.auth.domain.val
    rw [width, shape.auth.domain]
    exact shape.messageFits

#print axioms later_shape_fields
#print axioms later_mask_geometry

end TowerLater
