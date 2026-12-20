import FrontierReadModel
import FrontierGeometryModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierGeometry

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (spec_success)
open FrontierRead (observe message)

theorem geometry_steps (count rows depth : Usize) :
    ∃ out, frontier_read.geometry count rows depth = ok out ∧
      observe (fun p => (p.1.val, p.2.val)) out =
        steps Usize.max count.val rows.val depth.val := by
  by_cases countZero : count = 0#usize
  · refine ⟨.Err .Geometry, ?_, ?_⟩
    · simp only [frontier_read.geometry, countZero, ↓reduceIte]
    · simp [observe, message, steps, countZero]
  by_cases rowsZero : rows = 0#usize
  · refine ⟨.Err .Geometry, ?_, ?_⟩
    · simp only [frontier_read.geometry, countZero, rowsZero, ↓reduceIte]
    · simp [observe, message, steps, rowsZero]
  by_cases depthLarge : depth > 30#usize
  · refine ⟨.Err .Geometry, ?_, ?_⟩
    · simp only [frontier_read.geometry, countZero, rowsZero, depthLarge, ↓reduceIte]
    · have large : 30 < depth.val := depthLarge
      simp [observe, message, steps, large]
  have countNonzero : count.val ≠ 0 := by
    intro h
    exact countZero (UScalar.eq_of_val_eq (by simpa using h))
  have rowsNonzero : rows.val ≠ 0 := by
    intro h
    exact rowsZero (UScalar.eq_of_val_eq (by simpa using h))
  have depthFits : depth.val ≤ 30 := by change ¬ depth.val > 30 at depthLarge; omega
  have supported : ¬ (count.val = 0 ∨ rows.val = 0 ∨ 30 < depth.val) := by omega
  have wordsSpec := Usize.checked_mul_bv_spec rows 8#usize
  cases wordsRun : Usize.checked_mul rows 8#usize with
  | none =>
    rw [wordsRun] at wordsSpec
    have tooLarge : Usize.max < rows.val * 8 := wordsSpec
    refine ⟨.Err .ColumnTooLarge, ?_, ?_⟩
    · simp only [frontier_read.geometry, countZero, rowsZero, depthLarge, ↓reduceIte,
        wordsRun, lift, bind_ok]
    · simp only [observe, message, steps, supported, tooLarge, ↓reduceIte]
  | some words =>
    rw [wordsRun] at wordsSpec
    have wordsValue : words.val = rows.val * 8 := wordsSpec.2.1
    have wordsFit : ¬ Usize.max < rows.val * 8 := by have := wordsSpec.1; change rows.val * 8 ≤ Usize.max at this; omega
    have payloadSpec := Usize.checked_add_bv_spec words 32#usize
    cases payloadRun : Usize.checked_add words 32#usize with
    | none =>
      rw [payloadRun] at payloadSpec
      have tooLarge : Usize.max < rows.val * 8 + 32 := by
        change Usize.max < words.val + 32 at payloadSpec
        omega
      refine ⟨.Err .ColumnTooLarge, ?_, ?_⟩
      · simp only [frontier_read.geometry, countZero, rowsZero, depthLarge, ↓reduceIte,
          wordsRun, payloadRun, lift, bind_ok]
      · simp only [observe, message, steps, supported, wordsFit, tooLarge, ↓reduceIte]
    | some payload =>
      rw [payloadRun] at payloadSpec
      have payloadValue : payload.val = rows.val * 8 + 32 := by
        have h := payloadSpec.2.1
        change payload.val = words.val + 32 at h
        omega
      have payloadFit : ¬ Usize.max < rows.val * 8 + 32 := by
        have h := payloadSpec.1
        change words.val + 32 ≤ Usize.max at h
        omega
      have smallFits : 1024 ≤ Usize.max := by scalar_tac
      obtain ⟨path, pathRun, pathValue⟩ := spec_success
        (Usize.mul_spec (x := 32#usize) (y := depth) (by change 32 * depth.val ≤ Usize.max; omega))
      change path.val = 32 * depth.val at pathValue
      obtain ⟨overhead, overheadRun, overheadValue⟩ := spec_success
        (Usize.add_spec (x := 8#usize) (y := path) (by change 8 + path.val ≤ Usize.max; omega))
      change overhead.val = 8 + path.val at overheadValue
      have overheadExact : overhead.val = 8 + 32 * depth.val := by omega
      have recordSpec := Usize.checked_add_bv_spec payload overhead
      cases recordRun : Usize.checked_add payload overhead with
      | none =>
        rw [recordRun] at recordSpec
        have tooLarge : Usize.max < rows.val * 8 + 32 + (8 + 32 * depth.val) := by
          rw [payloadValue, overheadExact] at recordSpec
          exact recordSpec
        refine ⟨.Err .OpeningTooLarge, ?_, ?_⟩
        · simp only [frontier_read.geometry, countZero, rowsZero, depthLarge, ↓reduceIte,
            wordsRun, payloadRun, pathRun, overheadRun, recordRun, lift, bind_ok]
        · simp only [observe, message, steps, supported, wordsFit, payloadFit, tooLarge, ↓reduceIte]
      | some record =>
        rw [recordRun] at recordSpec
        have recordValue : record.val = rows.val * 8 + 32 + (8 + 32 * depth.val) := by
          rw [payloadValue, overheadExact] at recordSpec
          exact recordSpec.2.1
        have recordFit : ¬ Usize.max < rows.val * 8 + 32 + (8 + 32 * depth.val) := by
          rw [payloadValue, overheadExact] at recordSpec
          exact Nat.not_lt.mpr recordSpec.1
        have totalSpec := Usize.checked_mul_bv_spec count record
        cases totalRun : Usize.checked_mul count record with
        | none =>
          rw [totalRun] at totalSpec
          have tooLarge : Usize.max < count.val * (rows.val * 8 + 32 + (8 + 32 * depth.val)) := by
            simpa only [recordValue] using totalSpec
          refine ⟨.Err .OpeningTooLarge, ?_, ?_⟩
          · simp only [frontier_read.geometry, countZero, rowsZero, depthLarge, ↓reduceIte,
              wordsRun, payloadRun, pathRun, overheadRun, recordRun, totalRun, lift, bind_ok]
          · simp only [observe, message, steps, supported, wordsFit, payloadFit, recordFit,
              tooLarge, ↓reduceIte]
        | some total =>
          rw [totalRun] at totalSpec
          have totalValue : total.val = count.val * (rows.val * 8 + 32 + (8 + 32 * depth.val)) := by
            simpa only [recordValue] using totalSpec.2.1
          have totalFit : ¬ Usize.max < count.val * (rows.val * 8 + 32 + (8 + 32 * depth.val)) := by
            simpa only [recordValue] using Nat.not_lt.mpr totalSpec.1
          refine ⟨.Ok (payload, total), ?_, ?_⟩
          · simp only [frontier_read.geometry, countZero, rowsZero, depthLarge, ↓reduceIte,
              wordsRun, payloadRun, pathRun, overheadRun, recordRun, totalRun, lift, bind_ok]
          · simp only [observe, steps, supported, wordsFit, payloadFit, recordFit, totalFit,
              ↓reduceIte, payloadValue, totalValue]

theorem geometry_refines (count rows depth : Usize) :
    ∃ out, frontier_read.geometry count rows depth = ok out ∧
      observe (fun p => (p.1.val, p.2.val)) out =
        extent Usize.max count.val rows.val depth.val := by
  simpa only [steps_eq_extent] using geometry_steps count rows depth

end SlotVerify.FrontierGeometry

#print axioms SlotVerify.FrontierGeometry.geometry_steps
#print axioms SlotVerify.FrontierGeometry.geometry_refines
