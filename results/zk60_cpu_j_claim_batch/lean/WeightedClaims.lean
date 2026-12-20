import ClaimWeightScan

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option maxRecDepth 3072

namespace ClaimBind

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (toWord)

private theorem loop_returns {State Value : Type} (body : State → Result (ControlFlow State Value))
    (initial : State) (value : Value) (step : body initial = ok (done value)) :
    loop body initial = ok value := by
  rw [loop, step, bind_ok]

private theorem loop_steps {State Value : Type} (body : State → Result (ControlFlow State Value))
    (initial after : State) (step : body initial = ok (cont after)) :
    loop body initial = loop body after := by
  rw [loop, step, bind_ok]

private theorem scan_claims (layout : batch_claims.ClaimLayout) (base : Usize)
    (claims : SourceClaims) (weights : ClaimWeights) (input : ClaimWeightInputs layout base claims weights) :
    ∀ (left : Nat) (batch : NativeBatch) (i : Usize), i.val + left = claims.length →
      batch.terms.length + remainingTerms claims i ≤ Usize.max →
      ∃ r ending,
        batch_claims.weighted_claims_loop0 batch layout base claims weights i = ok (r, ending) ∧
        batchShape ending = batchShape batch ∧
        (r = .Ok () → ending.terms.length = batch.terms.length + remainingTerms claims i) ∧
        observedBatch r ending = groupValue batch (remainingPublications base claims weights i) := by
  intro left
  induction left with
  | zero =>
    intro batch i total _
    have ending : i.val = claims.val.length := total
    have inactive : ¬i < claims.len := by change ¬i.val < claims.val.length; omega
    have ran : batch_claims.weighted_claims_loop0.body layout base claims weights batch i =
        ok (done (.Ok (), batch)) := by simp [batch_claims.weighted_claims_loop0.body, inactive]
    refine ⟨.Ok (), batch, ?_, rfl, ?_, ?_⟩
    · apply loop_returns
      exact ran
    · simp [remainingTerms, ending]
    · simp [remainingPublications, publications, ending, groupValue, observedBatch]
  | succ left ih =>
    intro batch i total fits
    have live : i.val < claims.length := by omega
    cases scan_weight_step layout base claims weights batch i input live fits with
    | refused reason nativeEqual modelEqual =>
      refine ⟨.Err reason, batch, ?_, rfl, by simp, ?_⟩
      · apply loop_returns
        exact nativeEqual
      · rw [modelEqual]
        rfl
    | continued j updated ordinal nativeEqual shapePreserved space model =>
      have nextTotal : j.val + left = claims.length := by omega
      have nextFits : updated.terms.length + remainingTerms claims j ≤ Usize.max := by rw [space]; exact fits
      obtain ⟨r, ending, ran, keepMeta, length, view⟩ := ih updated j nextTotal nextFits
      refine ⟨r, ending, ?_, keepMeta.trans shapePreserved, ?_, view.trans model⟩
      · have step : batch_claims.weighted_claims_loop0 batch layout base claims weights i =
            batch_claims.weighted_claims_loop0 updated layout base claims weights j := by
          apply loop_steps
          exact nativeEqual
        exact step.trans ran
      · intro ok
        exact (length ok).trans space

theorem native_weighted_claims (layout : batch_claims.ClaimLayout) (base : Usize)
    (claims : SourceClaims) (weights : ClaimWeights) (initial : NativeBatch)
    (length : claims.length = weights.length)
    (fits : ∀ c ∈ claims.val, c.layout = layout ∧ ∀ t ∈ c.terms.val, termFits base t)
    (capacity : initial.terms.length + (claims.val.map (fun c => c.terms.length)).sum ≤ Usize.max) :
    ∃ r ending, batch_claims.weighted_claims initial layout base claims weights = ok (r, ending) ∧
      batchShape ending = batchShape initial ∧
      (r = .Ok () → ending.terms.length =
        initial.terms.length + (claims.val.map (fun c => c.terms.length)).sum) ∧
      observedBatch r ending = groupValue initial
        (publications base.val (claims.val.map evaluateClaim) (weights.val.map toWord)) := by
  have room : initial.terms.length + remainingTerms claims 0#usize ≤ Usize.max := by
    simpa [remainingTerms] using capacity
  have proof := scan_claims layout base claims weights ⟨length, fits⟩ claims.length initial 0#usize (by simp) room
  simpa [remainingTerms, remainingPublications] using proof

end ClaimBind

#print axioms ClaimBind.native_weighted_claims
