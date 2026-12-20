import MaskPrefixInterface
import MaskColumnNative

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskColumns

open ZK60.Exec

theorem combined_weight_count (S : Nat) (fs : List MaskFunctional) (theta : Fp2) :
    (combinedWeights S fs theta).1.length = S := by
  have termsCount (scale : Fp2) (ts : List (Nat × List Fp2)) (rows : List (List Fp2)) :
      (ts.foldl (fun ws t => addRow scale t.2 ws t.1) rows).length = rows.length := by
    induction ts generalizing rows with
    | nil => rfl
    | cons t ts ih => rw [List.foldl_cons, ih, MaskWeights.addRow_length]
  have stepCount (st : List (List Fp2) × Fp2 × Fp2) (f : MaskFunctional) :
      (cwStep theta st f).1.length = st.1.length := by
    exact termsCount st.2.2 f.terms st.1
  have allCount (st : List (List Fp2) × Fp2 × Fp2) :
      (fs.foldl (cwStep theta) st).1.length = st.1.length := by
    induction fs generalizing st with
    | nil => rfl
    | cons f fs ih => rw [List.foldl_cons, ih, stepCount]
  unfold combinedWeights
  rw [allCount, List.length_replicate]

theorem accepted_prefix_weight_count (H : HIn → Dig) (fs : List MaskFunctional)
    (op : MaskOpening) (t : Tr) (p : MaskPrefix.CheckedPrefix)
    (accepted : MaskPrefix.modelPrefix H 23 fs op t = .ok p) :
    p.weights.length = 23 := by
  unfold MaskPrefix.modelPrefix at accepted
  dsimp only at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · split at accepted
      · cases accepted
      · split at accepted
        · cases accepted
        · split at accepted
          · cases accepted
          · cases accepted
            exact combined_weight_count 23 fs ((t.challengeFp2 H).1)

end SlotVerify.MaskColumns

#print axioms SlotVerify.MaskColumns.combined_weight_count
#print axioms SlotVerify.MaskColumns.accepted_prefix_weight_count
