import TowerBaseGeneratorTail

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open ZK60.B6b.TowerExec
open private nat_isPowerOfTwo_eq_isPow2 from TranscriptBridge

def generatorGeometry (message pads : Slice field.Fp2) (codeLog : U32) (index : Usize) : Bool :=
  ZK60.Exec.isPow2 message.length && !pads.val.isEmpty &&
    decide (message.length + pads.length + 2 ≤ 2^codeLog.val) && decide (index.val < 2^codeLog.val)

private theorem power_check (n : Usize) :
    core.num.Usize.is_power_of_two n = ok (ZK60.Exec.isPow2 n.val) := by
  simp only [core.num.Usize.is_power_of_two, UScalar.is_power_of_two,
    nat_isPowerOfTwo_eq_isPow2]

private theorem empty_check (pads : Slice field.Fp2) :
    core.slice.Slice.is_empty pads = ok pads.val.isEmpty := by
  have same : decide (pads.length = 0) = pads.val.isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.isEmpty_iff_length_eq_zero]
  exact congrArg Result.ok same

theorem generator_geometry_refines (message pads : Slice field.Fp2) (codeLog : U32) (index : Usize)
    (bits : System.Platform.numBits = 64) (supported : codeLog.val ≤ 32) :
    base_arith.generator_at message pads codeLog index =
      if generatorGeometry message pads codeLog index then generatorTail message pads codeLog index
      else ok (.Err .Geometry) := by
  obtain ⟨domain, domainRun, domainValue⟩ := domain_refines codeLog bits (by omega)
  have capacity : 2^codeLog.val ≤ Usize.max := by
    have bound : 2^codeLog.val ≤ 2^32 := Nat.pow_le_pow_right (by decide) supported
    have maxEq : Usize.max = 2^64 - 1 := by
      simp only [Usize.max, Usize.numBits, UScalarTy.numBits, bits]
    rw [maxEq]
    omega
  have notLarge : ¬ codeLog > field.TWO_ADICITY := by
    rw [field.TWO_ADICITY]
    change ¬ codeLog.val > 32
    omega
  have sumSpec := Usize.checked_add_bv_spec message.len pads.len
  cases sumRun : Usize.checked_add message.len pads.len with
  | none =>
    rw [sumRun] at sumSpec
    have tooBig : ¬ message.length + pads.length + 2 ≤ 2^codeLog.val := by
      change Usize.max < message.length + pads.length at sumSpec
      omega
    simp only [base_arith.generator_at, domainRun, sumRun, lift, bind_ok,
      generatorGeometry, tooBig, decide_false, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  | some padded =>
    rw [sumRun] at sumSpec
    have paddedValue : padded.val = message.length + pads.length := sumSpec.2.1
    have sizeSpec := Usize.checked_add_bv_spec padded 2#usize
    cases sizeRun : Usize.checked_add padded 2#usize with
    | none =>
      rw [sizeRun] at sizeSpec
      have tooBig : ¬ message.length + pads.length + 2 ≤ 2^codeLog.val := by
        change Usize.max < padded.val + 2 at sizeSpec
        omega
      simp only [base_arith.generator_at, domainRun, sumRun, sizeRun, lift, bind_ok,
        generatorGeometry, tooBig, decide_false, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
    | some size =>
      rw [sizeRun] at sizeSpec
      have sizeValue : size.val = message.length + pads.length + 2 := by
        have v := sizeSpec.2.1
        change size.val = padded.val + 2 at v
        omega
      have sizeGuard : size > domain ↔ ¬ message.length + pads.length + 2 ≤ 2^codeLog.val := by
        change domain.val < size.val ↔ _
        rw [domainValue, sizeValue]
        omega
      have indexGuard : index >= domain ↔ ¬ index.val < 2^codeLog.val := by
        change domain.val ≤ index.val ↔ _
        rw [domainValue]
        omega
      simp only [base_arith.generator_at, domainRun, sumRun, sizeRun, power_check,
        empty_check, lift, bind_ok, sizeGuard, indexGuard, notLarge, ↓reduceIte]
      have length : message.len.val = message.length := rfl
      simp only [length]
      by_cases power : ZK60.Exec.isPow2 message.length = true <;>
        by_cases empty : pads.val.isEmpty = true <;>
        by_cases fits : message.length + pads.length + 2 ≤ 2^codeLog.val <;>
        by_cases inside : index.val < 2^codeLog.val <;>
          simp [generatorGeometry, power, empty, fits, inside, generatorTail, lift, bind_ok]

theorem generator_refines (message pads : Slice field.Fp2) (codeLog : U32) (index : Usize)
    (bits : System.Platform.numBits = 64) (supported : codeLog.val ≤ 32) : ∃ out,
      base_arith.generator_at message pads codeLog index = ok out ∧
      observeGenerator out = generatorAt (message.val.map toWord) (pads.val.map toWord)
        codeLog.val index.val := by
  have model : generatorAt (message.val.map toWord) (pads.val.map toWord) codeLog.val index.val =
      if generatorGeometry message pads codeLog index then
        if ((message.val.map toWord) ++ (pads.val.map toWord)).all canon then
          some (response (message.val.map toWord) (pads.val.map toWord) codeLog.val index.val)
        else none
      else none := by
    simp only [generatorAt, response, generatorGeometry, List.length_map, List.isEmpty_map,
      supported, decide_true, Bool.and_true, Slice.length]
  rw [generator_geometry_refines message pads codeLog index bits supported, model]
  cases valid : generatorGeometry message pads codeLog index with
  | false => exact ⟨.Err .Geometry, rfl, rfl⟩
  | true =>
    simpa only [↓reduceIte] using generator_tail_refines message pads codeLog index supported

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.generator_geometry_refines
#print axioms SlotVerify.TowerBase.generator_refines
