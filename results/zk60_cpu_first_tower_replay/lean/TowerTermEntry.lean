import TowerTermRun

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000

namespace TowerTerm

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open alloc.vec (Vec)

/-- The merged evaluator validates and prepares all terms before changing the weights. -/
theorem add_identical_terms_refines (weights point : Slice field.Fp2)
    (terms : Slice batch_claims.WeightedClaimTerm) (scale : field.Fp2)
    (bits : point.length ≤ Usize.numBits) (valid : ∀ t ∈ terms.val, inputFits weights.length t) :
    ∃ out, merged_terms.add_identical_terms weights terms point scale = ok (.Ok (), out) ∧
      out.length = weights.length ∧ out.val.map toWord =
        (mergeWords (terms.val.map (preparedModel (point.val.map toWord) (toWord scale)))).foldl
          modelApply (weights.val.map toWord) := by
  obtain ⟨prepared, ranPrepare, model, admitted⟩ :=
    prepare_terms_refines terms weights.len point scale bits valid
  have width : weights.len.val = weights.length := rfl
  have fits : ∀ term ∈ prepared.deref.val, preparedFits weights.length term := by
    simpa only [Vec.deref, Slice.from_val, width] using admitted
  obtain ⟨output, ranApply, size, values⟩ := apply_terms_refines weights prepared.deref fits
  have pointFits : point.val.length ≤ System.Platform.numBits := by
    simpa only [Slice.length, Usize.numBits, UScalarTy.Usize_numBits_eq] using bits
  refine ⟨output, ?_, size, ?_⟩
  · simp [merged_terms.add_identical_terms, pointFits, lift, ranPrepare, ranApply,
      core.result.Result.Insts.CoreOpsTry.branch]
  · simpa only [Vec.deref, Slice.from_val, model] using values

#print axioms add_identical_terms_refines

end TowerTerm
