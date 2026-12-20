import SitePlanFacts
import SourceSiteCheck
import SourceMaskTerms

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (TermJ)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open SlotVerify.Accumulate (modelClaim modelPart)
open SlotIrEval (toWord)
open private oneSite dataPart termOf from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

def observeBuiltSite (result : core.result.Result batch_claims.SourceClaim source_prepare.SourceRefusal) :
    Option (Nat × List TermJ × Fp2) :=
  match result with
  | .Ok claim =>
    match claim.kind with
    | .Site ordinal => some (ordinal.val, ClaimBind.evaluateClaim claim)
    | .Sum | .UnmaskedEval => none
  | .Err _ => none

theorem build_seen_site (layout : batch_claims.ClaimLayout) (claim : accumulator.Claim)
    (site : source_prepare.Site) (used : Slice Bool)
    (read : Slice.index_usize used site.ordinal = ok true) :
    source_prepare.build_site layout claim site used = ok (.Err .SiteSchedule, used) := by
  simp [source_prepare.build_site, read]

/-- Build a fresh evaluated site, retaining the complete data and mask term order. -/
theorem native_build_fresh_site (g : SourceLayout) (layout : batch_claims.ClaimLayout)
    (geometry : LayoutView g layout) (claim : accumulator.Claim) (site : source_prepare.Site)
    (plan : SitePlan) (used : Slice Bool)
    (accepted : sitePlan g (modelClaim claim) = some plan)
    (described : observeSite (.Ok site) = some (describeSite plan))
    (read : Slice.index_usize used site.ordinal = ok false)
    (inside : site.ordinal.val < used.val.length)
    (physicalFits : layout.message_words.val + 2 * site.ordinal.val + 1 ≤ Usize.max)
    (space : site.data_count.val * g.messageWords + 2 ≤ Usize.max) :
    ∃ result,
      source_prepare.build_site layout claim site used = ok (result, used.set site.ordinal true) ∧
      observeBuiltSite result = oneSite g (modelClaim claim) ∧
      (∀ out, result = .Ok out → out.layout = layout ∧ out.kind = .Site site.ordinal) := by
  obtain ⟨main, facts⟩ := site_plan_facts g (modelClaim claim) plan accepted
  have siteInfo : site.ordinal.val = plan.ordinal ∧ site.data_count.val = plan.data.length ∧
      toWord site.mask_coefficient = plan.realMask.coef := by simpa [observeSite, describeSite] using described
  let dataSlice := alloc.vec.Vec.deref claim.parts
  have dataValue : dataSlice.val = claim.parts.val := by simp [dataSlice, alloc.vec.Vec.deref]
  have nValue : site.data_count.val = claim.parts.val.length - 2 := by
    rw [siteInfo.2.1, facts.dataPrefix]
    simp [modelClaim, List.length_take]
  have readable : site.data_count.val ≤ dataSlice.val.length := by rw [nValue, dataValue]; exact Nat.sub_le _ _
  have countNonzero : site.data_count.val ≠ 0 := by
    intro zero
    have empty : plan.data = [] := List.length_eq_zero_iff.mp (siteInfo.2.1.symm.trans zero)
    have head := facts.headPart
    simp [empty] at head
  have dataView : (dataSlice.val.take site.data_count.val).map modelPart = plan.data := by
    rw [facts.dataPrefix, dataValue, nValue]
    simp [modelClaim, List.map_take]
  obtain ⟨dataResult, dataRun, dataObserved⟩ := native_collect_terms_result g layout geometry dataSlice site.data_count true
    readable (by omega)
  rw [ite_eq_right countNonzero] at dataObserved
  change source_prepare.collect_terms layout (alloc.vec.Vec.deref claim.parts) site.data_count true =
    ok dataResult at dataRun
  obtain ⟨⟨previous, replace⟩, updateRun, _, updater⟩ :=
    SlotVerify.spec_success (Slice.index_mut_usize_spec used site.ordinal inside)
  have marked : replace true = used.set site.ordinal true := by rw [updater]
  have rawMap : (dataSlice.val.take site.data_count.val).mapM (fun part => dataPart g (modelPart part) true) =
      plan.data.mapM (fun part => dataPart g part true) := by
    rw [← dataView, List.mapM_map]
    rfl
  have pureSite : oneSite g (modelClaim claim) =
      (collectModel g true (dataSlice.val.take site.data_count.val)).map
        (fun terms => (plan.ordinal, terms ++
          [termOf g (g.messageWords + 2 * plan.ordinal) 0 plan.realMask.coef none,
           termOf g (g.messageWords + 2 * plan.ordinal + 1) 0 plan.imagMask.coef none], (modelClaim claim).value)) := by
    rw [one_site_eq_plan, accepted, Option.bind_some]
    simp only [finishSite, collectModel, rawMap]
    cases (plan.data.mapM fun part => dataPart g part true) <;> rfl
  cases dataResult with
  | Err reason =>
    refine ⟨.Err reason, ?_, ?_, by simp⟩
    · simp [source_prepare.build_site, read, updateRun, dataRun, marked,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp [pureSite, ← dataObserved, observeBuiltSite, observeDataPart]
  | Ok dataTerms =>
    have termCount : dataTerms.val.length ≤ site.data_count.val * g.messageWords := by
      change some (dataTerms.val.map ClaimBind.sourceTerm) = _ at dataObserved
      have sizeBound := collect_model_length g true (dataSlice.val.take site.data_count.val) _ dataObserved.symm
      simpa only [List.length_map, List.length_take, Nat.min_eq_left readable] using sizeBound
    obtain ⟨terms, maskRun, maskView⟩ := native_append_mask_terms g layout geometry site dataTerms physicalFits (by omega)
    let out : batch_claims.SourceClaim := ⟨layout, .Site site.ordinal, claim.value, terms⟩
    refine ⟨.Ok out, ?_, ?_, ?_⟩
    · have reported : (do
          let combined ← appendMaskTerms layout site dataTerms
          ok (core.result.Result.Ok (E := source_prepare.SourceRefusal) ({out with terms := combined}), used.set site.ordinal true)) =
          ok (core.result.Result.Ok (E := source_prepare.SourceRefusal) out, used.set site.ordinal true) := by rw [maskRun, bind_ok]
      simp only [source_prepare.build_site, read, bind_ok, Bool.false_eq_true, ↓reduceIte,
        updateRun, dataRun, core.result.Result.Insts.CoreOpsTry.branch]
      change (do
        let delta ← 2#usize * site.ordinal
        let realOffset ← layout.message_words + delta
        let first ← source_prepare.term layout realOffset 0#u32 site.mask_coefficient none
        let oneMore ← alloc.vec.Vec.push dataTerms first
        let imagOffset ← realOffset + 1#usize
        let imagCoef ← field.Fp2.mul site.mask_coefficient field.Fp2.U
        let second ← source_prepare.term layout imagOffset 0#u32 imagCoef none
        let combined ← alloc.vec.Vec.push oneMore second
        ok (core.result.Result.Ok (E := source_prepare.SourceRefusal) ({out with terms := combined}), replace true)) = _
      simp only [appendMaskTerms, Aeneas.Std.bind_assoc, out, ← marked] at reported ⊢
      convert reported using 1
    · rw [pureSite, ← dataObserved]
      simp [observeBuiltSite, ClaimBind.evaluateClaim, out, observeDataPart, maskView,
        siteInfo, facts.imagCoefficient, modelClaim]
    · intro checked same
      cases same
      exact ⟨rfl, rfl⟩

end ClaimSource

#print axioms ClaimSource.build_seen_site
#print axioms ClaimSource.native_build_fresh_site
