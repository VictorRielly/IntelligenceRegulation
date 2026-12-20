import WeightedGroupModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000
set_option maxRecDepth 512

namespace ClaimBind

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (toWord fromWord toWord_fromWord)

abbrev SourceClaims := Slice batch_claims.SourceClaim
abbrev ClaimWeights := Slice field.Fp2
abbrev NativeBatch := batch_claims.ClaimBatch
abbrev ClaimRun := core.result.Result Unit batch_claims.ClaimRefusal

def remainingPublications (base : Usize) (claims : SourceClaims) (weights : ClaimWeights) (i : Usize) :
    List OrderedPublication :=
  publications base.val ((claims.val.drop i.val).map evaluateClaim) ((weights.val.drop i.val).map toWord)

def remainingTerms (claims : SourceClaims) (i : Usize) : Nat :=
  ((claims.val.drop i.val).map (fun c => c.terms.length)).sum

structure ClaimWeightInputs (layout : batch_claims.ClaimLayout) (base : Usize)
    (claims : SourceClaims) (weights : ClaimWeights) : Prop where
  length : claims.length = weights.length
  placed : ∀ c ∈ claims.val, c.layout = layout ∧ ∀ t ∈ c.terms.val, termFits base t

inductive ClaimWeightStep (layout : batch_claims.ClaimLayout) (base : Usize)
    (claims : SourceClaims) (weights : ClaimWeights) (batch : NativeBatch) (i : Usize) : Prop
  | refused (reason : batch_claims.ClaimRefusal)
      (ran : batch_claims.weighted_claims_loop0.body layout base claims weights batch i = ok (done (.Err reason, batch)))
      (model : groupValue batch (remainingPublications base claims weights i) = none)
  | continued (j : Usize) (updated : NativeBatch)
      (ordinal : j.val = i.val + 1)
      (ran : batch_claims.weighted_claims_loop0.body layout base claims weights batch i = ok (cont (updated, j)))
      (shapePreserved : batchShape updated = batchShape batch)
      (space : updated.terms.length + remainingTerms claims j = batch.terms.length + remainingTerms claims i)
      (model : groupValue updated (remainingPublications base claims weights j) =
        groupValue batch (remainingPublications base claims weights i))

@[irreducible] private def updateWeighted (batch : NativeBatch) (c : batch_claims.SourceClaim)
    (weight : field.Fp2) (terms : alloc.vec.Vec batch_claims.WeightedClaimTerm) : NativeBatch :=
  { batch with
    target := fromWord ((toWord batch.target).add ((toWord weight).mul (toWord c.value)))
    terms := terms }

private theorem update_shape (batch : NativeBatch) (c : batch_claims.SourceClaim)
    (weight : field.Fp2) (terms : alloc.vec.Vec batch_claims.WeightedClaimTerm) :
    batchShape (updateWeighted batch c weight terms) = batchShape batch := by
  simp only [batchShape, updateWeighted]

private theorem update_policy (batch : NativeBatch) (c : batch_claims.SourceClaim)
    (weight : field.Fp2) (terms : alloc.vec.Vec batch_claims.WeightedClaimTerm) :
    (updateWeighted batch c weight terms).allow_zero = batch.allow_zero := by rw [updateWeighted]

private theorem update_terms (batch : NativeBatch) (c : batch_claims.SourceClaim)
    (weight : field.Fp2) (terms : alloc.vec.Vec batch_claims.WeightedClaimTerm) :
    (updateWeighted batch c weight terms).terms = terms := by rw [updateWeighted]

private theorem update_target (batch : NativeBatch) (c : batch_claims.SourceClaim)
    (weight : field.Fp2) (terms : alloc.vec.Vec batch_claims.WeightedClaimTerm) (base : Usize) :
    toWord (updateWeighted batch c weight terms).target =
      addWeightedValue (toWord batch.target) ((base.val, evaluateClaim c), toWord weight) := by
  simp only [updateWeighted, addWeightedValue, evaluateClaim, toWord_fromWord]

theorem scan_weight_step (layout : batch_claims.ClaimLayout) (base : Usize)
    (claims : SourceClaims) (weights : ClaimWeights) (batch : NativeBatch) (i : Usize)
    (input : ClaimWeightInputs layout base claims weights) (live : i.val < claims.length)
    (capacity : batch.terms.length + remainingTerms claims i ≤ Usize.max) :
    ClaimWeightStep layout base claims weights batch i := by
  have wFits : i.val < weights.length := by rw [← input.length]; exact live
  have active : i < claims.len := live
  obtain ⟨c, cRan, cAt⟩ := SlotVerify.spec_success (Slice.index_usize_spec claims i live)
  obtain ⟨w, wRan, wAt⟩ := SlotVerify.spec_success (Slice.index_usize_spec weights i wFits)
  have cTail := List.drop_eq_getElem_cons live
  have wTail := List.drop_eq_getElem_cons wFits
  rw [← cAt] at cTail
  rw [← wAt] at wTail
  have cMem : c ∈ claims.val := by rw [cAt]; exact List.getElem_mem _
  obtain ⟨placed, termPositions⟩ := input.placed c cMem
  obtain ⟨j, inc, jVal⟩ := SlotIrEval.next_index i claims.length live claims.length_ineq
  let first : OrderedPublication := ((base.val, evaluateClaim c), toWord w)
  have stream : remainingPublications base claims weights i = first :: remainingPublications base claims weights j := by
    simp only [remainingPublications, publications, cTail, wTail, List.map_cons, List.zip_cons_cons, jVal, first]
  have counts : remainingTerms claims i = c.terms.length + remainingTerms claims j := by
    simp only [remainingTerms, cTail, List.map_cons, List.sum_cons, jVal]
  by_cases valid : publicationValid batch.allow_zero first = true
  · have room : batch.terms.length + c.terms.length ≤ Usize.max := by
      rw [counts, ← Nat.add_assoc] at capacity
      exact Nat.le_trans (Nat.le_add_right _ _) capacity
    obtain ⟨newTerms, termsRan0, termsRan1, newLength, weighted⟩ :=
      native_weighted_terms batch.terms base c.terms w termPositions room
    let updated := updateWeighted batch c w newTerms
    have ran : batch_claims.weighted_claims_loop0.body layout base claims weights batch i =
        ok (cont (updated, j)) := by
      change _ = ok (cont (updateWeighted batch c w newTerms, j))
      rw [updateWeighted]
      exact read_claim_weight layout base claims weights batch i c w active cRan wRan placed valid newTerms j termsRan0 termsRan1 inc
    have keepShape : batchShape updated = batchShape batch := update_shape batch c w newTerms
    have limit : updated.terms.length + remainingTerms claims j = batch.terms.length + remainingTerms claims i := by
      change (updateWeighted batch c w newTerms).terms.length + _ = _
      rw [update_terms, counts, ← Nat.add_assoc, newLength]
    have append : updated.terms.val.map nativeTermValue =
        batch.terms.val.map nativeTermValue ++ publicationTerms first := by
      change (updateWeighted batch c w newTerms).terms.val.map _ = _
      rw [update_terms]
      exact weighted
    have policy : updated.allow_zero = batch.allow_zero := update_policy batch c w newTerms
    have scalar : toWord updated.target = addWeightedValue (toWord batch.target) first :=
      update_target batch c w newTerms base
    have preserved : groupValue updated (remainingPublications base claims weights j) =
        groupValue batch (remainingPublications base claims weights i) :=
      (group_after_claim batch updated first _ policy valid scalar append).trans
        (congrArg (groupValue batch) stream).symm
    exact ClaimWeightStep.continued j updated jVal ran keepShape limit preserved
  · have invalid := Bool.of_not_eq_true valid
    obtain ⟨reason, refuses⟩ := read_claim_refusal layout base claims weights batch i c w active cRan wRan placed invalid
    have rejected : groupValue batch (remainingPublications base claims weights i) = none := by
      rw [stream]
      simp only [groupValue, List.all_cons, invalid, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ClaimWeightStep.refused reason refuses rejected

end ClaimBind

#print axioms ClaimBind.scan_weight_step
