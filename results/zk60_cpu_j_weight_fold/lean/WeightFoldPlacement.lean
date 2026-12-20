import WeightFoldModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold

open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Block.Join.W16 (drSeg drSeg_length)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1)
open ZK60.Exec.Block.Join.R13H.Pub
open ZK60.RunShape.Shield (ShieldLayer shieldShape)
open ZK60.ProtocolClassify (shdP_bitLay shdP_w16Pub)

/-- The loader's row-major weights and checked multipliers agree with the model's placement. -/
structure WeightsPlaced (matrix : List Int) (multipliers : List Nat)
    (modelMatrix : List Int) (modelMultipliers : List Nat) : Prop where
  weights : matrix = modelMatrix
  coefficients : multipliers = modelMultipliers

private theorem slot6_draws (draws : List Fp2) (length : draws.length = 10) :
    drSeg draws 0 10 = draws := by
  apply List.ext_getElem
  · rw [drSeg_length, length]
  · intro i left right
    change i < (List.ofFn (fun a : Fin 10 => draws.getD (0 + a.val) Fp2.zero)).length at left
    change (List.ofFn (fun a : Fin 10 => draws.getD (0 + a.val) Fp2.zero))[i]'left = draws[i]
    rw [List.getElem_ofFn]
    simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem right, Option.getD_some]

theorem slot6_model_fold_public (layer : ShieldLayer) (publicBlock : ZK60.Block.BlockPublic (shieldShape layer))
    (valid : publicBlock.Valid) (hist : Hist) (draws : List Fp2) (length : draws.length = 10)
    (matrix : List Int) (multipliers : List Nat)
    (placement : WeightsPlaced matrix multipliers (wpMatK layer publicBlock) (wpCoefK layer publicBlock)) :
    wfFoldRows true matrix 1024 4096 (wtWeighted (eqTableMsb draws) multipliers) =
      pubsU1 publicBlock (shdP_bitLay layer) (shdP_w16Pub layer publicBlock) (shieldShape layer).nG 6 hist draws 0 := by
  rw [placement.weights, placement.coefficients]
  have hmat : (wpMatK layer publicBlock).length = 2 ^ 10 * 2 ^ 12 := wp_padMat_length 10 12 _
  have weights : ∀ weight ∈ wpMatK layer publicBlock, -127 ≤ weight ∧ weight ≤ 127 :=
    wp_padMat_range 10 12 _ (wp_wkE_range layer publicBlock valid)
  have hcoef : (wpCoefK layer publicBlock).length = 2 ^ 10 := wp_padVec_length 10 _
  have coefficients : ∀ coefficient ∈ wpCoefK layer publicBlock, coefficient ≤ 2 ^ 14 :=
    wp_padVec_range 10 _ (fun _ => valid.mK _)
  have exact := wp_shdU1_fold6 layer publicBlock hist draws true valid (shieldShape layer).nG
  unfold wtFoldWithMode at exact
  rw [slot6_draws draws length,
    wt_refuse_rows 10 12 _ _ draws hmat hcoef coefficients length, wt_hasMin_false _ weights,
    wf_if_neg Bool.false_ne_true, wf_if_neg Bool.false_ne_true] at exact
  exact Except.ok.inj exact

end SlotVerify.WeightFold

#print axioms SlotVerify.WeightFold.slot6_model_fold_public
