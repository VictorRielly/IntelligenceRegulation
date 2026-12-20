import SourceTermList
import SourceMaskCoefficient

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec.Block (fp2U)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open SlotIrEval (toWord fromWord toWord_fromWord)
open private termOf from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
open private word_u from SourceMaskCoefficient

/-- The two constant terms appended by the extracted native site builder. -/
def appendMaskTerms (layout : batch_claims.ClaimLayout) (site : source_prepare.Site)
    (terms : alloc.vec.Vec batch_claims.ClaimTerm) : Result (alloc.vec.Vec batch_claims.ClaimTerm) := do
  let delta ← 2#usize * site.ordinal
  let realOffset ← layout.message_words + delta
  let first ← source_prepare.term layout realOffset 0#u32 site.mask_coefficient none
  let oneMore ← alloc.vec.Vec.push terms first
  let imagOffset ← realOffset + 1#usize
  let imagCoefficient ← field.Fp2.mul site.mask_coefficient field.Fp2.U
  let second ← source_prepare.term layout imagOffset 0#u32 imagCoefficient none
  alloc.vec.Vec.push oneMore second

/-- Both compact slots have point-free terms at the consecutive model offsets. -/
theorem native_append_mask_terms (g : SourceLayout) (layout : batch_claims.ClaimLayout)
    (geometry : LayoutView g layout) (site : source_prepare.Site)
    (terms : alloc.vec.Vec batch_claims.ClaimTerm)
    (physicalFits : layout.message_words.val + 2 * site.ordinal.val + 1 ≤ Usize.max)
    (vectorFits : terms.val.length + 2 ≤ Usize.max) :
    ∃ out, appendMaskTerms layout site terms = ok out ∧
      out.val.map ClaimBind.sourceTerm =
        terms.val.map ClaimBind.sourceTerm ++
          [termOf g (g.messageWords + 2 * site.ordinal.val) 0 (toWord site.mask_coefficient) none,
           termOf g (g.messageWords + 2 * site.ordinal.val + 1) 0 ((toWord site.mask_coefficient).mul fp2U) none] := by
  have multiplyFits : (2#usize).val * site.ordinal.val ≤ Usize.max := by
    change 2 * site.ordinal.val ≤ Usize.max
    omega
  obtain ⟨delta, deltaRun, deltaValue⟩ :=
    SlotIrEval.spec_success (Usize.mul_spec (x := 2#usize) (y := site.ordinal) multiplyFits)
  change delta.val = 2 * site.ordinal.val at deltaValue
  obtain ⟨realOffset, realOffsetRun, realValue⟩ := SlotIrEval.spec_success
    (Usize.add_spec (x := layout.message_words) (y := delta) (by omega))
  obtain ⟨imagOffset, imagOffsetRun, imagValue⟩ := SlotIrEval.spec_success
    (Usize.add_spec (x := realOffset) (y := 1#usize) (by change realOffset.val + 1 ≤ _; omega))
  change imagOffset.val = realOffset.val + 1 at imagValue
  obtain ⟨first, firstRun, firstValue⟩ := native_term g layout realOffset 0#u32 site.mask_coefficient none
    geometry.widthLog geometry.widthFits
  let imagCoefficient := fromWord ((toWord site.mask_coefficient).mul (toWord field.Fp2.U))
  have imagCoefficientRun : field.Fp2.mul site.mask_coefficient field.Fp2.U = ok imagCoefficient :=
    SlotIrEval.mul_run _ _
  obtain ⟨second, secondRun, secondValue⟩ := native_term g layout imagOffset 0#u32 imagCoefficient none
    geometry.widthLog geometry.widthFits
  obtain ⟨oneMore, pushFirst, oneMoreValue⟩ := SlotIrEval.spec_success
    (alloc.vec.Vec.push_spec terms first (by omega))
  obtain ⟨out, pushSecond, outValue⟩ := SlotIrEval.spec_success
    (alloc.vec.Vec.push_spec oneMore second (by rw [oneMoreValue, List.length_append]; simp; omega))
  refine ⟨out, ?_, ?_⟩
  · simp only [appendMaskTerms, deltaRun, realOffsetRun, imagOffsetRun, firstRun,
      imagCoefficientRun, secondRun, pushFirst, pushSecond, bind_ok]
  · simp only [outValue, oneMoreValue, List.map_append, List.append_assoc, List.singleton_append, List.map_cons, List.map_nil,
      firstValue, secondValue, realValue, deltaValue, imagValue, geometry.message, imagCoefficient,
      toWord_fromWord, word_u]
    rfl

end ClaimSource

#print axioms ClaimSource.native_append_mask_terms
