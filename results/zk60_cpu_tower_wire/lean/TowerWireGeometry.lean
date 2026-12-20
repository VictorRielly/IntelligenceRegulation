import TowerWireExtentScan
import TowerWireViews

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.BlockFirstWire (payloadExtent)

/-- Public parser geometry and machine-capacity facts. -/
structure ColumnBounds (shape : tower_read.Columns) : Prop where
  countPositive : 0 < shape.count.val
  rowsPositive : 0 < shape.rows.val
  depth : shape.depth.val ≤ 30
  capacity : shape.count.val * (8 + (shape.rows.val * 8 + 32) + 32 * shape.depth.val) ≤ Usize.max

theorem geometry_fields (shape : tower_read.Columns) (model : Shp)
    (pin : colsOf shape = model.cols) :
    shape.count.val = model.checks ∧ shape.rows.val = model.lanes ∧ shape.depth.val = model.codeLog := by
  have counts := congrArg Cols.count pin
  have rows := congrArg Cols.rows pin
  have depth := congrArg Cols.depth pin
  exact ⟨by simpa only [colsOf, Shp.cols] using counts,
    by simpa only [colsOf, Shp.cols] using rows,
    by simpa only [colsOf, Shp.cols] using depth⟩

theorem geometry_header_room (shape : tower_read.Columns) (bounds : ColumnBounds shape) :
    shape.count.val * 8 ≤ Usize.max := by
  have room := bounds.capacity
  have monotone := Nat.mul_le_mul_left shape.count.val
    (show 8 ≤ 8 + (shape.rows.val * 8 + 32) + 32 * shape.depth.val by omega)
  omega

theorem extent_shape_refines (shape : tower_read.Columns) (model : Shp)
    (pin : colsOf shape = model.cols) (bounds : ColumnBounds shape) (positions : Slice Usize)
    (count : positions.val.length = shape.count.val)
    (valid : ∀ value ∈ positions.val, value.val < 2 ^ shape.depth.val) :
    ∃ result, tower_first.extent shape positions = ok (.Ok result) ∧
      result.val = payloadExtent model (positions.val.map UScalar.val) := by
  obtain ⟨result, ran, same⟩ := extent_refines shape positions bounds.countPositive bounds.rowsPositive
    bounds.depth bounds.capacity count valid
  obtain ⟨_, rows, depth⟩ := geometry_fields shape model pin
  refine ⟨result, ran, ?_⟩
  rw [rows, depth, extentModel_eq] at same
  exact same

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.geometry_fields
#print axioms SlotVerify.TowerWire.geometry_header_room
#print axioms SlotVerify.TowerWire.extent_shape_refines
