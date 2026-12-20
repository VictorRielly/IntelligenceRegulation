import TowerWireExtentLoop
import FrontierGeometryNative
import TowerWireViews

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (spec_success next_index slice_read)
open FrontierPositions (sorted_unique_refines modelSelected)

theorem extent_scan_refines (depth : Usize) (positions : Slice Usize) (payload domain : Usize)
    (rows : Nat) (payloadValue : payload.val = 8 * rows + 32)
    (valid : ∀ value ∈ positions.val, value.val < domain.val)
    (room : positions.val.length * payload.val + 32 * depth.val * positions.val.length ≤ Usize.max)
    (remaining : Nat) (index : Usize) (distance : index.val + remaining = positions.val.length) :
    ∃ result, tower_first.extent_loop0 depth positions payload domain index = ok (.Ok result) ∧
      result.val = extentModel rows depth.val (positions.val.map UScalar.val) := by
  let body := tower_first.extent_loop0.body depth positions payload domain
  induction remaining generalizing index with
  | zero =>
    have stop : ¬ index < positions.len := by change ¬ index.val < positions.val.length; omega
    obtain ⟨selected, selectedRun, selectedView, selectedBound⟩ := sorted_unique_refines positions
    have productBound : selected.val.length * payload.val ≤ Usize.max := by
      have bound := Nat.mul_le_mul_right payload.val selectedBound
      omega
    obtain ⟨size, multiplied, sizeValue⟩ := spec_success
      (Usize.mul_spec (x := selected.len) (y := payload) productBound)
    change size.val = selected.val.length * payload.val at sizeValue
    have levelRoom : size.val + 32 * depth.val * selected.val.length ≤ Usize.max := by
      rw [sizeValue]
      have first := Nat.mul_le_mul_right payload.val selectedBound
      have second := Nat.mul_le_mul_left (32 * depth.val) selectedBound
      omega
    obtain ⟨result, levelsRun, value⟩ := extent_levels_refines depth depth.val selected size 0#usize
      (by simp) levelRoom
    refine ⟨result, ?_, ?_⟩
    · change loop body index = _
      have step : body index = ok (done (.Ok result)) := by
        simp only [body, tower_first.extent_loop0.body, stop, ↓reduceIte, selectedRun,
          multiplied, levelsRun, bind_ok]
      rw [loop, step, bind_ok]
    · have lengthEq := congrArg List.length selectedView
      simp only [List.length_map] at lengthEq
      rw [value, sizeValue, selectedView, payloadValue, extentModel, ← lengthEq]
      omega
  | succ remaining ih =>
    have inside : index.val < positions.val.length := by omega
    have more : index < positions.len := inside
    have allowed : ¬ positions.val[index.val]'inside >= domain := by
      change ¬ domain.val ≤ (positions.val[index.val]'inside).val
      exact Nat.not_le.mpr (valid _ (List.getElem_mem inside))
    obtain ⟨next, incremented, moved⟩ := next_index index positions.val.length inside positions.length_ineq
    obtain ⟨result, ran, value⟩ := ih next (by omega)
    refine ⟨result, ?_, value⟩
    change loop body index = _
    have step : body index = ok (cont next) := by
      simp only [body, tower_first.extent_loop0.body, more, ↓reduceIte,
        slice_read positions index inside, allowed, incremented, bind_ok]
    rw [loop, step, bind_ok]
    exact ran

theorem usize_domain (depth : Usize) (supported : depth.val ≤ 30) :
    ∃ domain, (1#usize <<< depth) = ok domain ∧ domain.val = 2 ^ depth.val := by
  have width : 30 < UScalarTy.Usize.numBits := by
    change 30 < System.Platform.numBits
    rcases System.Platform.numBits_eq with bits | bits <;> omega
  obtain ⟨domain, ran, value, _⟩ := spec_success
    (Usize.ShiftLeft_spec 1#usize depth (by
      change depth.val < System.Platform.numBits
      rcases System.Platform.numBits_eq with bits | bits <;> omega))
  have below : 2 ^ depth.val < 2 ^ UScalarTy.Usize.numBits :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨domain, ran, ?_⟩
  simpa only [Usize.size, Usize.numBits, show (1#usize).val = 1 from rfl,
    Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt below] using value

theorem extent_refines (shape : tower_read.Columns) (positions : Slice Usize)
    (countPositive : 0 < shape.count.val) (rowsPositive : 0 < shape.rows.val)
    (supported : shape.depth.val ≤ 30)
    (room : shape.count.val * (8 + (shape.rows.val * 8 + 32) + 32 * shape.depth.val) ≤ Usize.max)
    (count : positions.val.length = shape.count.val)
    (valid : ∀ value ∈ positions.val, value.val < 2 ^ shape.depth.val) :
    ∃ result, tower_first.extent shape positions = ok (.Ok result) ∧
      result.val = extentModel shape.rows.val shape.depth.val (positions.val.map UScalar.val) := by
  obtain ⟨geometry, geometryRun, geometryView⟩ :=
    FrontierGeometry.geometry_refines shape.count shape.rows shape.depth
  have payloadBound : shape.rows.val * 8 + 32 ≤ Usize.max := by
    have bound := Nat.mul_le_mul_right (8 + (shape.rows.val * 8 + 32) + 32 * shape.depth.val)
      (show 1 ≤ shape.count.val by omega)
    simp only [one_mul] at bound
    omega
  have geometryModel : FrontierGeometry.extent Usize.max shape.count.val shape.rows.val shape.depth.val =
      .ok (shape.rows.val * 8 + 32,
        shape.count.val * (8 + (shape.rows.val * 8 + 32) + 32 * shape.depth.val)) := by
    simp only [FrontierGeometry.extent, show shape.count.val ≠ 0 by omega,
      show shape.rows.val ≠ 0 by omega, show ¬ 30 < shape.depth.val by omega,
      show ¬ Usize.max < shape.rows.val * 8 + 32 by omega,
      show ¬ Usize.max < shape.count.val * (8 + (shape.rows.val * 8 + 32) + 32 * shape.depth.val) by omega,
      false_or, ↓reduceIte]
  rw [geometryModel] at geometryView
  cases geometry with
  | Err reason => cases geometryView
  | Ok pair =>
    rcases pair with ⟨payload, total⟩
    have payloadValue : payload.val = 8 * shape.rows.val + 32 := by
      have values := Except.ok.inj geometryView
      have first := congrArg Prod.fst values
      simpa only [Nat.mul_comm] using first
    obtain ⟨domain, domainRun, domainValue⟩ := usize_domain shape.depth supported
    have parsedRoom : positions.val.length * payload.val + 32 * shape.depth.val * positions.val.length ≤ Usize.max := by
      rw [count, payloadValue]
      nlinarith [room]
    have parsedValid : ∀ value ∈ positions.val, value.val < domain.val := by
      simpa only [domainValue] using valid
    obtain ⟨result, scanRun, same⟩ := extent_scan_refines shape.depth positions payload domain
      shape.rows.val payloadValue parsedValid parsedRoom positions.val.length 0#usize (by simp)
    have countEq : positions.len = shape.count := UScalar.eq_of_val_eq count
    refine ⟨result, ?_, same⟩
    simp only [tower_first.extent, geometryRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      uncurry_apply_pair, countEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, domainRun, scanRun]

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.extent_scan_refines
#print axioms SlotVerify.TowerWire.usize_domain
#print axioms SlotVerify.TowerWire.extent_refines
