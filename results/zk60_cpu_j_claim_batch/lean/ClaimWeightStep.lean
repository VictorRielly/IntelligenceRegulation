import WeightedTerms
import SlotVerifyField

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 4096

namespace ClaimBind

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2 P64)
open ZK60.B6b.TowerExec (canon)
open SlotIrEval (toWord fromWord toWord_fromWord)
open alloc.vec (Vec)

def evaluateClaim (c : batch_claims.SourceClaim) : EvaluatedClaim :=
  (c.terms.val.map sourceTerm, toWord c.value)

def batchShape (b : batch_claims.ClaimBatch) : Usize × Usize × Usize × Bool :=
  (b.extent, b.width, b.rounds, b.allow_zero)

def publicationTerms (c : OrderedPublication) : List WeightedTerm :=
  (weightedTerms c).map weightedTermValue

def groupValue (initial : batch_claims.ClaimBatch) (published : List OrderedPublication) :
    Option (Fp2 × List WeightedTerm) :=
  if published.all (publicationValid initial.allow_zero) then
    some (published.foldl addWeightedValue (toWord initial.target),
      initial.terms.val.map nativeTermValue ++ published.flatMap publicationTerms)
  else none

def observedBatch (result : core.result.Result Unit batch_claims.ClaimRefusal)
    (final : batch_claims.ClaimBatch) : Option (Fp2 × List WeightedTerm) :=
  match result with
  | .Ok _ => some (toWord final.target, final.terms.val.map nativeTermValue)
  | .Err _ => none

theorem native_canon (value : field.Fp2) : batch_claims.canonical value = ok (canon (toWord value)) := by
  rcases value with ⟨low, high⟩
  change (if low.val < field.P.val then ok (decide (high.val < field.P.val)) else ok false) = _
  have modulus : field.P.val = P64.toNat := by rw [field.P, P64]; rfl
  rw [modulus]
  change (if low.val < P64.toNat then ok (decide (high.val < P64.toNat)) else ok false) =
    ok (decide (low.val < P64.toNat) && decide (high.val < P64.toNat))
  by_cases small : low.val < P64.toNat <;> simp [small]

#print axioms native_canon

theorem read_claim_weight
    (layout : batch_claims.ClaimLayout) (base : Usize) (claims : Slice batch_claims.SourceClaim)
    (weights : Slice field.Fp2) (batch : batch_claims.ClaimBatch) (i : Usize)
    (claim : batch_claims.SourceClaim) (weight : field.Fp2)
    (active : i < claims.len) (claimRan : Slice.index_usize claims i = ok claim)
    (weightRan : Slice.index_usize weights i = ok weight) (shape : claim.layout = layout)
    (valid : publicationValid batch.allow_zero ((base.val, evaluateClaim claim), toWord weight) = true)
    (out : Vec batch_claims.WeightedClaimTerm) (next : Usize)
    (ran0 : batch_claims.weighted_claims_loop0_loop0 batch.terms base claim.terms weight 0#usize = ok out)
    (ran1 : batch_claims.weighted_claims_loop0_loop1 batch.terms base claim.terms weight 0#usize = ok out)
    (inc : i + 1#usize = ok next) :
    batch_claims.weighted_claims_loop0.body layout base claims weights batch i =
      ok (cont ({ batch with
        target := fromWord ((toWord batch.target).add ((toWord weight).mul (toWord claim.value)))
        terms := out }, next)) := by
  have checks : (canon (toWord claim.value) = true ∧ canon (toWord weight) = true) ∧
      (batch.allow_zero = true ∨ (toWord weight).isZero = false) := by
    simpa [publicationValid, evaluateClaim] using valid
  have canonPair := checks.1
  have checkZero := checks.2
  rcases checkZero with allowed | nonzero
  · simp [batch_claims.weighted_claims_loop0.body, active, claimRan, weightRan, shape,
      native_same_layout, native_canon, canonPair.1, canonPair.2, allowed, ran0, inc]
  · cases allow : batch.allow_zero <;>
      simp [batch_claims.weighted_claims_loop0.body, active, claimRan, weightRan, shape, native_same_layout,
        native_canon, canonPair.1, canonPair.2, allow, SlotVerify.is_zero_run, nonzero, ran0, ran1, inc]

theorem read_claim_refusal
    (layout : batch_claims.ClaimLayout) (base : Usize) (claims : Slice batch_claims.SourceClaim)
    (weights : Slice field.Fp2) (batch : batch_claims.ClaimBatch) (i : Usize)
    (claim : batch_claims.SourceClaim) (weight : field.Fp2)
    (active : i < claims.len) (claimRan : Slice.index_usize claims i = ok claim)
    (weightRan : Slice.index_usize weights i = ok weight) (shape : claim.layout = layout)
    (invalid : publicationValid batch.allow_zero ((base.val, evaluateClaim claim), toWord weight) = false) :
    ∃ reason, batch_claims.weighted_claims_loop0.body layout base claims weights batch i =
      ok (done (.Err reason, batch)) := by
  cases c : canon (toWord claim.value) with
  | false =>
    exact ⟨.NonCanonical, by simp [batch_claims.weighted_claims_loop0.body, active, claimRan, weightRan,
      shape, native_same_layout, native_canon, c]⟩
  | true =>
    cases w : canon (toWord weight) with
    | false =>
      exact ⟨.NonCanonical, by simp [batch_claims.weighted_claims_loop0.body, active, claimRan, weightRan,
        shape, native_same_layout, native_canon, w]⟩
    | true =>
      have controls : batch.allow_zero = false ∧ (toWord weight).isZero = true := by
        simpa [publicationValid, evaluateClaim, c, w] using invalid
      exact ⟨.DegenerateChallenge, by simp [batch_claims.weighted_claims_loop0.body, active, claimRan, weightRan, shape,
        native_same_layout, native_canon, c, w, controls.1, controls.2, SlotVerify.is_zero_run]⟩

end ClaimBind

#print axioms ClaimBind.read_claim_weight
#print axioms ClaimBind.read_claim_refusal
