import WeightFoldPlacement

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold

open ZK60.Exec

theorem published_row_fold (rowLog colLog : Nat) (matrix : List Int) (multipliers : List Nat)
    (point table : List Fp2) (area : matrix.length = 2 ^ rowLog * 2 ^ colLog)
    (weightBounds : ∀ value ∈ matrix, -127 ≤ value ∧ value ≤ 127)
    (mulCount : multipliers.length = 2 ^ rowLog) (mulBounds : ∀ value ∈ multipliers, value ≤ 2 ^ 14)
    (pointCount : point.length = rowLog)
    (exactTable : wtFoldWithMode .rows true matrix (2 ^ rowLog) (2 ^ colLog) multipliers (eqTableMsb point) =
      .ok table) :
    wfFoldRows true matrix (2 ^ rowLog) (2 ^ colLog) (wtWeighted (eqTableMsb point) multipliers) = table := by
  unfold wtFoldWithMode at exactTable
  rw [wt_refuse_rows rowLog colLog matrix multipliers point area mulCount mulBounds pointCount,
    wt_hasMin_false matrix weightBounds, wf_if_neg Bool.false_ne_true, wf_if_neg Bool.false_ne_true] at exactTable
  exact Except.ok.inj exactTable

end SlotVerify.WeightFold

#print axioms SlotVerify.WeightFold.published_row_fold
