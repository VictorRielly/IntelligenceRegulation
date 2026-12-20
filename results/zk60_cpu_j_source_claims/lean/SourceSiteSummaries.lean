import SourceSiteCheck
import SourceTermList
import Mathlib.Data.List.Forall2

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace ClaimSource

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open SlotVerify.Accumulate (modelClaim)
open SlotIrEval (toWord)

def nativeSiteDescription (site : source_prepare.Site) : Nat × Nat × Fp2 :=
  (site.ordinal.val, site.data_count.val, toWord site.mask_coefficient)

def observeSummaries (result : core.result.Result (alloc.vec.Vec source_prepare.Site) source_prepare.SourceRefusal) :
    Option (List (Nat × Nat × Fp2)) :=
  match result with
  | .Ok summaries => some (summaries.val.map nativeSiteDescription)
  | .Err _ => none

def describeClaim (g : SourceLayout) (claim : accumulator.Claim) : Option (Nat × Nat × Fp2) :=
  (sitePlan g (modelClaim claim)).map describeSite

structure SiteLayoutView (g : SourceLayout) (layout : batch_claims.ClaimLayout) (legacyLog : Usize)
    : Prop extends LayoutView g layout where
  count : layout.eval_sites.val = g.count
  sameLog : legacyLog.val = g.legacyLog
  logFits : legacyLog.val < Usize.numBits

private theorem native_summaries_loop (g : SourceLayout) (layout : batch_claims.ClaimLayout)
    (legacyLog : Usize) (geometry : SiteLayoutView g layout legacyLog) (claims : Slice accumulator.Claim) :
    ∀ remaining (i : Usize) (summaries : alloc.vec.Vec source_prepare.Site),
      i.val + remaining = claims.val.length → summaries.val.length = i.val →
      ∃ result, source_prepare.site_summaries_loop layout.width_log layout.message_words
        layout.eval_sites layout.rows layout.capacity_words legacyLog claims summaries i = ok result ∧
        observeSummaries result =
          ((claims.val.drop i.val).mapM (describeClaim g)).map (summaries.val.map nativeSiteDescription ++ ·) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i summaries reached _
    have index : i.val = claims.val.length := by omega
    have inactive : ¬ i < claims.len := by change ¬i.val < claims.val.length; omega
    refine ⟨.Ok summaries, ?_, ?_⟩
    · unfold source_prepare.site_summaries_loop
      rw [loop]
      simp [source_prepare.site_summaries_loop.body, inactive]
    · simp [observeSummaries, index]
  | succ remaining ih =>
    intro i summaries total summaryCount
    have live : i.val < claims.val.length := by omega
    have active : i < claims.len := live
    obtain ⟨claim, read, picked⟩ := SlotVerify.spec_success (Slice.index_usize_spec claims i live)
    obtain ⟨site, check, observed⟩ := native_check_site g layout legacyLog claim
      geometry.message geometry.count geometry.sameLog geometry.logFits
    have view : observeSite site = describeClaim g claim := observed
    have tail := List.drop_eq_getElem_cons live
    rw [← picked] at tail
    have sameLayout : batch_claims.ClaimLayout.mk layout.width_log layout.message_words
        layout.eval_sites layout.rows layout.capacity_words = layout := by cases layout; rfl
    cases site with
    | Err reason =>
      refine ⟨.Err reason, ?_, ?_⟩
      · unfold source_prepare.site_summaries_loop
        rw [loop]
        simp [source_prepare.site_summaries_loop.body, active, read, check, sameLayout,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · simp [observeSummaries, tail, List.mapM_cons, ← view, observeSite, Option.bind_eq_bind]
    | Ok site =>
      obtain ⟨next, increment, ordinal⟩ :=
        SlotIrEval.next_index i claims.val.length live claims.property
      have pushRoom : summaries.val.length < Usize.max := by have bound := claims.property; omega
      obtain ⟨grown, pushRun, pushed⟩ :=
        SlotIrEval.spec_success (alloc.vec.Vec.push_spec summaries site pushRoom)
      have grownSize : grown.val.length = next.val := by
        simp [pushed, ordinal, summaryCount]
      obtain ⟨result, rest, restView⟩ := ih next grown (by omega) grownSize
      refine ⟨result, ?_, ?_⟩
      · have advances : source_prepare.site_summaries_loop.body layout.width_log layout.message_words
            layout.eval_sites layout.rows layout.capacity_words legacyLog claims summaries i = ok (cont (grown, next)) := by
          simp [source_prepare.site_summaries_loop.body, active, read, check, sameLayout,
            core.result.Result.Insts.CoreOpsTry.branch, increment, pushRun]
        unfold source_prepare.site_summaries_loop
        rw [loop]
        dsimp only
        rw [advances, bind_ok]
        exact rest
      · simp only [ordinal, pushed, List.map_append, List.map_singleton] at restView
        rw [restView, tail, List.mapM_cons, ← view]
        cases (claims.val.drop (i.val + 1)).mapM (describeClaim g) <;>
          simp [observeSite, nativeSiteDescription, List.append_assoc]

/-- Metadata is carried in the verifier's claim order and every count or site refusal is observed. -/
theorem native_summaries (g : SourceLayout) (layout : batch_claims.ClaimLayout) (legacyLog : Usize)
    (geometry : SiteLayoutView g layout legacyLog) (claims : Slice accumulator.Claim) :
    ∃ result, source_prepare.site_summaries layout legacyLog claims = ok result ∧
      observeSummaries result = if claims.val.length = g.count then claims.val.mapM (describeClaim g) else none := by
  by_cases count : claims.val.length = g.count
  · have sameCount : claims.len = layout.eval_sites := UScalar.eq_of_val_eq (count.trans geometry.count.symm)
    let empty := alloc.vec.Vec.with_capacity source_prepare.Site layout.eval_sites
    obtain ⟨result, run, view⟩ := native_summaries_loop g layout legacyLog geometry claims
      claims.val.length 0#usize empty (by simp) rfl
    refine ⟨result, ?_, ?_⟩
    · simpa [source_prepare.site_summaries, sameCount, empty] using run
    · simpa [count, empty, alloc.vec.Vec.with_capacity] using view
  · have different : claims.len ≠ layout.eval_sites := fun eq =>
      count ((congrArg UScalar.val eq).trans geometry.count)
    exact ⟨.Err .SiteSchedule, by simp [source_prepare.site_summaries, different], by simp [observeSummaries, count]⟩

/-- A successful native metadata pass pairs each site with its original claim. -/
theorem align_summaries (g : SourceLayout) (claims : List accumulator.Claim)
    (summaries : List source_prepare.Site)
    (accepted : claims.mapM (describeClaim g) = some (summaries.map nativeSiteDescription)) :
    List.Forall₂ (fun claim site => describeClaim g claim = some (nativeSiteDescription site)) claims summaries := by
  induction claims generalizing summaries with
  | nil =>
    cases summaries
    · exact .nil
    · simp at accepted
  | cons claim rest ih =>
    cases description : describeClaim g claim with
    | none => simp [List.mapM_cons, description, Option.bind_eq_bind] at accepted
    | some view =>
      cases remaining : rest.mapM (describeClaim g) with
      | none => simp [List.mapM_cons, description, remaining, Option.bind_eq_bind] at accepted
      | some views =>
        cases summaries with
        | nil => simp [List.mapM_cons, description, remaining, Option.bind_eq_bind] at accepted
        | cons site next =>
          have pieces : view = nativeSiteDescription site ∧ views = next.map nativeSiteDescription := by
            simpa [List.mapM_cons, description, remaining, Option.bind_eq_bind] using accepted
          exact .cons (description.trans (congrArg some pieces.1)) (ih next (remaining.trans (congrArg some pieces.2)))

end ClaimSource

#print axioms ClaimSource.native_summaries

#print axioms ClaimSource.align_summaries
