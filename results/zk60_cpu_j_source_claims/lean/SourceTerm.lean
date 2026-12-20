import WeightedTerms
import ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open private termOf from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
open SlotIrEval (toWord)

/-- The physical word becomes a row and remainder at the installed width. -/
theorem native_term (g : SourceLayout) (layout : batch_claims.ClaimLayout) (physical : Usize)
    (log : U32) (coefficient : field.Fp2) (point : Option (alloc.vec.Vec field.Fp2))
    (widthLog : layout.width_log.val = g.packedLog) (fit : layout.width_log.val < Usize.numBits) :
    ∃ native, source_prepare.term layout physical log coefficient point = ok native ∧
      ClaimBind.sourceTerm native = termOf g physical.val log.val (toWord coefficient)
        (point.map fun coordinates => coordinates.val.map toWord) := by
  obtain ⟨width, widthRun, widthVal⟩ := ClaimBind.weighted_span layout.width_log fit
  have w : width.val = g.width := by simpa only [widthLog, SourceLayout.width] using widthVal
  have widthPositive : 0 < width.val := widthVal.symm ▸ Nat.two_pow_pos _
  obtain ⟨row, divide, rowVal⟩ :=
    SlotVerify.spec_success (Usize.div_spec physical (y := width) (by omega))
  obtain ⟨column, modulo, columnVal⟩ :=
    SlotVerify.spec_success (Usize.rem_spec physical (y := width) (by omega))
  refine ⟨⟨row, column, log, coefficient, point⟩, ?_, ?_⟩
  · simp [source_prepare.term, widthRun, divide, modulo, bind_ok]
  · simp only [ClaimBind.sourceTerm, termOf, rowVal, columnVal, w]

end ClaimSource

#print axioms ClaimSource.native_term
