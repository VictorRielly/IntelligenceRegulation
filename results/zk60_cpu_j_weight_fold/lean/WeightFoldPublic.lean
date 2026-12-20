import WeightFoldSlot6

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result slot_weight_fold
open ZK60.Exec (Fp2)
open ZK60.Exec.Block (Hist)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1)
open ZK60.Exec.Block.Join.R13H.Pub
open ZK60.RunShape.Shield (ShieldLayer shieldShape)
open ZK60.ProtocolClassify (shdP_bitLay shdP_w16Pub)

/-- The native slot-6 fold returns the installed model's public table zero. -/
theorem native_slot6_public (layer : ShieldLayer) (publicBlock : ZK60.Block.BlockPublic (shieldShape layer))
    (valid : publicBlock.Valid) (hist : Hist) (draws : Slice field.Fp2) (drawCount : draws.val.length = 10)
    (matrix : Slice I8) (multipliers : Slice U64)
    (placement : WeightsPlaced (matrix.val.map IScalar.val) (multipliers.val.map UScalar.val)
      (wpMatK layer publicBlock) (wpCoefK layer publicBlock)) :
    ∃ result, weight_fold.slot6_table matrix multipliers draws = ok (.Ok result) ∧
      result.val.map toWord =
        pubsU1 publicBlock (shdP_bitLay layer) (shdP_w16Pub layer publicBlock)
          (shieldShape layer).nG 6 hist (draws.val.map toWord) 0 := by
  have hmat : (wpMatK layer publicBlock).length = 1024 * 4096 := wp_padMat_length 10 12 _
  have hcoef : (wpCoefK layer publicBlock).length = 1024 := wp_padVec_length 10 _
  have sign : ∀ weight ∈ wpMatK layer publicBlock, -127 ≤ weight ∧ weight ≤ 127 :=
    wp_padMat_range 10 12 _ (wp_wkE_range layer publicBlock valid)
  have small : ∀ coefficient ∈ wpCoefK layer publicBlock, coefficient ≤ 2 ^ 14 :=
    wp_padVec_range 10 _ (fun _ => valid.mK _)
  have area : matrix.val.length = 1024 * 4096 := by
    rw [← placement.weights, List.length_map] at hmat
    exact hmat
  have coeffCount : multipliers.val.length = 1024 := by
    rw [← placement.coefficients, List.length_map] at hcoef
    exact hcoef
  have weightsValid : ∀ value ∈ matrix.val, -127 ≤ value.val := by
    intro value seen
    have member : value.val ∈ wpMatK layer publicBlock := placement.weights ▸ List.mem_map.mpr ⟨value, seen, rfl⟩
    exact (sign _ member).1
  have coefficientsValid : ∀ value ∈ multipliers.val, value.val ≤ 2 ^ 14 := by
    intro value seen
    have member : value.val ∈ wpCoefK layer publicBlock :=
      placement.coefficients ▸ List.mem_map.mpr ⟨value, seen, rfl⟩
    exact small _ member
  obtain ⟨result, ran, modeled⟩ :=
    native_slot6_rows matrix multipliers draws area coeffCount drawCount weightsValid coefficientsValid
  exact ⟨result, ran, modeled.trans (slot6_model_fold_public layer publicBlock valid hist (draws.val.map toWord)
    (by simpa only [List.length_map] using drawCount) _ _ placement)⟩

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.native_slot6_public
