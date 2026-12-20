import SlotIrEval.Loop
import SlotVerifyBytes
import ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)

def modelSiteOrdinal (g : SourceLayout) (offset : Nat) : Option Nat :=
  if g.messageWords ≤ offset then
    let row := (offset - g.messageWords) / g.legacyWidth
    if row % 2 = 0 ∧ row / 2 < g.count then some (row / 2) else none
  else none

def observeOrdinal (result : core.result.Result Usize source_prepare.SourceRefusal) : Option Nat :=
  match result with
  | .Ok ordinal => some ordinal.val
  | .Err _ => none

/-- The site's ordinal comes from its real mask offset in the verifier's legacy layout. -/
theorem native_site_ordinal (g : SourceLayout) (layout : batch_claims.ClaimLayout) (legacyWidth offset : Usize)
    (message : layout.message_words.val = g.messageWords) (count : layout.eval_sites.val = g.count)
    (width : legacyWidth.val = g.legacyWidth) :
    ∃ result, source_prepare.site_ordinal layout legacyWidth offset = ok result ∧
      observeOrdinal result = modelSiteOrdinal g offset.val := by
  have spec := Usize.checked_sub_bv_spec offset layout.message_words
  cases subtraction : Usize.checked_sub offset layout.message_words with
  | none =>
    rw [subtraction] at spec
    have tooEarly : ¬ g.messageWords ≤ offset.val := by rw [← message]; exact Nat.not_le.mpr spec
    refine ⟨.Err .SiteSchedule, ?_, ?_⟩
    · simp [source_prepare.site_ordinal, lift, subtraction, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp [observeOrdinal, modelSiteOrdinal, tooEarly]
  | some relative =>
    rw [subtraction] at spec
    obtain ⟨above, relativeValue, _⟩ := spec
    have start : g.messageWords ≤ offset.val := message ▸ above
    have widthPositive : legacyWidth.val ≠ 0 := by
      rw [width]
      exact Nat.ne_of_gt (Nat.two_pow_pos _)
    obtain ⟨row, rowRun, rowValue⟩ := SlotIrEval.spec_success (Usize.div_spec relative (y := legacyWidth) widthPositive)
    obtain ⟨ordinal, ordinalRun, ordinalValue⟩ := SlotIrEval.spec_success (Usize.div_spec row (y := 2#usize) (by decide))
    obtain ⟨parity, parityRun, parityValue⟩ := SlotIrEval.spec_success (Usize.rem_spec row (y := 2#usize) (by decide))
    have rowModel : row.val = (offset.val - g.messageWords) / g.legacyWidth := by simpa only [relativeValue, message, width] using rowValue
    have ordinalModel : ordinal.val = row.val / 2 := ordinalValue
    have parityModel : parity.val = row.val % 2 := parityValue
    by_cases even : parity.val = 0
    · have evenNative : parity = 0#usize := UScalar.eq_of_val_eq even
      by_cases valid : ordinal.val < layout.eval_sites.val
      · refine ⟨.Ok ordinal, ?_, ?_⟩
        · simp [source_prepare.site_ordinal, lift, subtraction, core.option.Option.ok_or_some,
            core.result.Result.Insts.CoreOpsTry.branch, rowRun, ordinalRun, parityRun, evenNative,
            Nat.not_le.mpr valid]
        · have modelEven : row.val % 2 = 0 := parityModel.symm.trans even
          have modelValid : row.val / 2 < g.count := by rwa [ordinalModel, count] at valid
          simp [observeOrdinal, modelSiteOrdinal, start, ← rowModel, ordinalModel, modelEven, modelValid]
      · refine ⟨.Err .SiteSchedule, ?_, ?_⟩
        · simp [source_prepare.site_ordinal, lift, subtraction, core.option.Option.ok_or_some,
            core.result.Result.Insts.CoreOpsTry.branch, rowRun, ordinalRun, parityRun, evenNative,
            Nat.le_of_not_gt valid]
        · have modelInvalid : ¬ row.val / 2 < g.count := by rwa [ordinalModel, count] at valid
          simp [observeOrdinal, modelSiteOrdinal, start, ← rowModel, modelInvalid]
    · refine ⟨.Err .SiteSchedule, ?_, ?_⟩
      · simp [source_prepare.site_ordinal, lift, subtraction, core.option.Option.ok_or_some,
          core.result.Result.Insts.CoreOpsTry.branch, rowRun, ordinalRun, parityRun, even]
      · have odd : row.val % 2 ≠ 0 := fun h => even (parityModel.trans h)
        simp [observeOrdinal, modelSiteOrdinal, start, ← rowModel, odd]

end ClaimSource

#print axioms ClaimSource.native_site_ordinal
