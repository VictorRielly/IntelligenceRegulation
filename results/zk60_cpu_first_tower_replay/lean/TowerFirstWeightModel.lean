import TowerTermExact
import TowerTargetAssembly

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 750000

namespace TowerTerm

open Aeneas.Std slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (WTerm addTerms eqW vadd addPrefix maskTargetAdd)
open private keyFits from TowerTermRun

private theorem mask_target_length (point : List Fp2) (scalar : Fp2) :
    (maskTargetAdd point scalar).length = 1 + 2 * point.length := by
  have pairs (xs : List Fp2) :
      (xs.flatMap fun x => [scalar.mul x, scalar.mul (x.mul x)]).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons head tail ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  simp only [maskTargetAdd, List.length_cons, pairs, Nat.add_comm]

/-- The native weight updates implement the data and mask expressions in firstBatchW. -/
theorem first_target_weights_model {K : Type} [Field K] [Algebra GF K] (u : K)
    (sq : u ^ 2 = algebraMap GF K 7) (weights : List Fp2) (width pads : Nat)
    (point : List Fp2) (scalar epsilon : Fp2) (terms : List batch_claims.WeightedClaimTerm)
    (weighted : List WTerm)
    (amounts : terms.map (preparedModel point (scalar.mul epsilon)) = weighted.map weightedWord)
    (room : width + pads + (1 + 2 * point.length) ≤ weights.length)
    (layout : ∀ t ∈ weighted, keyFits width (weightedWord t).1)
    (points : ∀ t ∈ weighted, keyCanon (weightedWord t).1)
    (safe : ∀ t ∈ weighted, (weightedWord t).2.Canon)
    (initial : ∀ w ∈ weights, w.Canon) :
    let afterTerms := addTerms (weights.take width) weighted ++ weights.drop width
    targetWeightsModel weights width pads point terms scalar epsilon =
      afterTerms.take (width + pads) ++ addPrefix (afterTerms.drop (width + pads)) (maskTargetAdd point scalar) := by
  have widthFits : width ≤ weights.length := by omega
  have takeSize : (weights.take width).length = width := List.length_take_of_le widthFits
  have prefixCanon : ∀ x ∈ weights.take width, x.Canon := fun x member => initial x (List.mem_of_mem_take member)
  have data := merged_applies_addTerms u sq (weights.take width) weighted
    (by rw [takeSize]; exact layout) points safe prefixCanon
  let msg := addTerms (weights.take width) weighted
  let after := msg ++ weights.drop width
  have msgSize : msg.length = width := by simpa [msg, addTerms] using takeSize
  have afterSize : after.length = weights.length := by
    simp only [after, List.length_append, msgSize, List.length_drop]
    omega
  have updateMsg : weights.setSlice! 0 msg = after := by
    simp only [List.setSlice!, List.take_zero, Nat.sub_zero, msgSize, Nat.min_eq_left widthFits,
      Nat.zero_add, List.take_of_length_le (by omega : msg.length ≤ width), List.nil_append, after]
  let delta := maskTargetAdd point scalar
  let m := width + pads
  have deltaSize : delta.length = 1 + 2 * point.length := mask_target_length point scalar
  have tailSize : delta.length ≤ (after.drop m).length := by
    simp only [List.length_drop, afterSize, deltaSize, m]
    omega
  have sliceView : after.slice m (m + (1 + 2 * point.length)) = (after.drop m).take delta.length := by
    have count : m + (1 + 2 * point.length) - m = delta.length := by rw [deltaSize]; omega
    simp only [List.slice, count]
  have updatedSize : (vadd ((after.drop m).take delta.length) delta).length = delta.length := by
    simp only [vadd, List.length_zipWith, List.length_take, Nat.min_eq_left tailSize, Nat.min_self]
  change targetWeightsModel weights width pads point terms scalar epsilon =
    after.take m ++ addPrefix (after.drop m) delta
  unfold targetWeightsModel
  rw [amounts, data]
  change (weights.setSlice! 0 msg).setSlice! m
    (vadd ((weights.setSlice! 0 msg).slice m (m + (1 + 2 * point.length))) delta) = _
  rw [updateMsg, sliceView]
  have full : delta.length ≤ after.length - m := by simpa only [List.length_drop] using tailSize
  simp only [List.setSlice!, updatedSize, Nat.min_eq_left full, List.take_of_length_le
    (by rw [updatedSize]), addPrefix, List.drop_drop, Nat.add_comm, List.append_assoc]

#print axioms first_target_weights_model

end TowerTerm
