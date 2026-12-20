import SitePlanView
import SourceSiteParts
import SourceMaskParts
import SourceMaskCoefficient
import SourceDataShape

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.Exec.Block (fp2U)
open ZK60.B6b.TowerExec (canon)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open SlotVerify.Accumulate (modelClaim modelPart)
open SlotIrEval (toWord)

def observeSite (result : core.result.Result source_prepare.Site source_prepare.SourceRefusal) :
    Option (Nat × Nat × Fp2) :=
  match result with
  | .Ok site => some (site.ordinal.val, site.data_count.val, toWord site.mask_coefficient)
  | .Err _ => none

private theorem model_data_shape_view (claim : accumulator.Claim) (main : accumulator.Part) (n : Nat) :
    ((claim.parts.val.take n).all (modelDataShape main)) =
      (((modelClaim claim).parts.take n).all
        (fun part => decide (part.logSize = (modelPart main).logSize ∧ part.point = (modelPart main).point))) := by
  simp only [modelClaim, ← List.map_take, List.all_map]
  rfl

private theorem option_guard_decide (p : Prop) [Decidable p] :
    (guard p : Option Unit) = guard (decide p = true) := by
  by_cases holds : p <;> simp [guard, holds]

/-- The source's native metadata checks exactly match the model's accepted site plan. -/
theorem native_check_site (g : SourceLayout) (layout : batch_claims.ClaimLayout) (legacyLog : Usize)
    (claim : accumulator.Claim)
    (message : layout.message_words.val = g.messageWords) (count : layout.eval_sites.val = g.count)
    (sameLog : legacyLog.val = g.legacyLog) (logFits : legacyLog.val < Usize.numBits) :
    ∃ result, source_prepare.check_site layout legacyLog claim = ok result ∧
      observeSite result = (sitePlan g (modelClaim claim)).map describeSite := by
  cases canonical : canon (toWord claim.value)
  · refine ⟨.Err .NonCanonical, ?_, ?_⟩
    · simp [source_prepare.check_site, native_source_canon, canonical]
    · simp [observeSite, sitePlan, modelClaim, canonical, guard, Option.bind_eq_bind]
  · by_cases short : claim.parts.val.length ≤ 2
    · have rawShort : alloc.vec.Vec.len claim.parts ≤ 2#usize := short
      have modelShort : (modelClaim claim).parts.length ≤ 2 := by simpa [modelClaim] using short
      refine ⟨.Err .SiteSchedule, ?_, ?_⟩
      · simp [source_prepare.check_site, native_source_canon, canonical, rawShort]
      · rw [short_site_plan _ _ modelShort]
        rfl
    · have rawLong : ¬ alloc.vec.Vec.len claim.parts ≤ 2#usize := short
      have enough : 2 < claim.parts.val.length := Nat.lt_of_not_ge short
      obtain ⟨parts⟩ := checked_site_parts claim enough
      obtain ⟨width, widthRun, widthValue⟩ := usize_span legacyLog logFits
      have gWidth : width.val = g.legacyWidth := by rw [widthValue, sameLog]; rfl
      have nonzeroWidth : width.val ≠ 0 := by rw [widthValue]; exact Nat.ne_of_gt (Nat.two_pow_pos _)
      obtain ⟨ordinalResult, ordinalRun, ordinalView⟩ := native_site_ordinal g layout width
        parts.realMask.offset message count gWidth
      have pure := describe_site_from_parts g (modelClaim claim) (modelPart parts.main)
        (modelPart parts.realMask) (modelPart parts.imagMask) parts.modelHead parts.modelTail
      have canonModel : canon (modelClaim claim).value = true := canonical
      have pureOffset : (modelPart parts.realMask).offset = parts.realMask.offset.val := rfl
      rw [canonModel, pureOffset, ← ordinalView] at pure
      have countModel : parts.dataCount.val = (modelClaim claim).parts.length - 2 := by
        simpa [modelClaim] using parts.countValue
      cases ordinalResult with
      | Err reason =>
        refine ⟨.Err reason, ?_, ?_⟩
        · simp only [source_prepare.check_site, native_source_canon, canonical, rawLong, parts.countRun,
            parts.mainRun, parts.realRun, parts.imagRun, parts.imagRead, widthRun, ordinalRun, bind_ok,
            ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
          exact bind_ok reason (fun v => ok (core.result.Result.Err (T := source_prepare.Site) v))
        · simp [pure, observeOrdinal, observeSite, guard, Option.bind_eq_bind]
      | Ok ordinal =>
        let maskOk := decide (legacyMaskShape g (modelPart parts.main) (modelPart parts.realMask) (modelPart parts.imagMask))
        let dataOk := ((claim.parts.val.take parts.dataCount.val).all (modelDataShape parts.main))
        let coefOk := canon (toWord parts.realMask.coefficient) &&
          decide (toWord parts.realMask.coefficient ≠ Fp2.zero ∧
            toWord parts.imagMask.coefficient = (toWord parts.realMask.coefficient).mul fp2U)
        have maskRun : source_prepare.mask_parts_match parts.main parts.realMask parts.imagMask legacyLog width = ok maskOk := by
          have shape : maskPartsOk parts.main parts.realMask parts.imagMask g.legacyLog g.legacyWidth ↔
              legacyMaskShape g (modelPart parts.main) (modelPart parts.realMask) (modelPart parts.imagMask) := by
            simp only [maskPartsOk, legacyMaskShape, modelPart, List.length_map]
            rfl
          rw [native_mask_parts _ _ _ _ _ logFits nonzeroWidth, sameLog, gWidth]
          exact congrArg Result.ok (decide_eq_decide.mpr shape)
        have dataRun : source_prepare.same_data_shape claim parts.dataCount = ok dataOk :=
          native_same_data_shape claim parts.dataCount parts.main parts.rawHead (parts.countValue ▸ Nat.sub_le _ _)
        have coefRun : source_prepare.mask_coefficients_match parts.realMask.coefficient parts.imagMask.coefficient =
            ok coefOk := native_mask_coefficients _ _
        have dataView : dataOk = ((modelClaim claim).parts.take ((modelClaim claim).parts.length - 2)).all
            (fun part => decide (part.logSize = (modelPart parts.main).logSize ∧ part.point = (modelPart parts.main).point)) := by
          simpa only [dataOk, countModel] using model_data_shape_view claim parts.main ((modelClaim claim).parts.length - 2)
        have coefView : coefOk = (canon (modelPart parts.realMask).coef &&
            decide ((modelPart parts.realMask).coef ≠ Fp2.zero ∧
              (modelPart parts.imagMask).coef = (modelPart parts.realMask).coef.mul fp2U)) := rfl
        let result : core.result.Result source_prepare.Site source_prepare.SourceRefusal :=
          if maskOk && dataOk && coefOk then .Ok ⟨ordinal, parts.dataCount, parts.realMask.coefficient⟩
          else .Err .SiteSchedule
        refine ⟨result, ?_, ?_⟩
        · simp only [source_prepare.check_site, native_source_canon, canonical, rawLong, parts.countRun,
            parts.mainRun, parts.realRun, parts.imagRun, parts.imagRead, widthRun, ordinalRun,
            core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ↓reduceIte, maskRun, dataRun, coefRun]
          cases maskPass : maskOk <;> cases dataPass : dataOk <;> cases coefPass : coefOk <;>
            simp [result, maskPass, dataPass, coefPass]
        · rw [pure, ← dataView, ← coefView,
            option_guard_decide (legacyMaskShape g (modelPart parts.main) (modelPart parts.realMask) (modelPart parts.imagMask))]
          change _ = (do guard true; let n ← some ordinal.val; guard maskOk; guard dataOk; guard coefOk
                         some (n, (modelClaim claim).parts.length - 2, toWord parts.realMask.coefficient))
          cases maskPass : maskOk <;> cases dataPass : dataOk <;> cases coefPass : coefOk <;>
            simp [result, maskPass, dataPass, coefPass, observeSite, countModel, guard, Option.bind_eq_bind]

end ClaimSource

#print axioms ClaimSource.native_check_site
