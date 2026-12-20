import SourceSiteBuild
import SourceSiteFlags

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace ClaimSource

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (TermJ)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open SlotVerify.Accumulate (modelClaim)
open private oneSite from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

abbrev SiteClaim := Nat × List TermJ × Fp2

def MatchingSite (layout : batch_claims.ClaimLayout) (raw : batch_claims.SourceClaim) (model : SiteClaim) : Prop :=
  raw.layout = layout ∧ ∃ ordinal, raw.kind = .Site ordinal ∧
    (ordinal.val, ClaimBind.evaluateClaim raw) = model

def SitesResult (layout : batch_claims.ClaimLayout)
    (result : core.result.Result (alloc.vec.Vec batch_claims.SourceClaim) source_prepare.SourceRefusal)
    (model : Option (List SiteClaim)) : Prop :=
  match result, model with
  | .Err _, none => True
  | .Ok native, some claims => List.Forall₂ (MatchingSite layout) native.val claims
  | _, _ => False

structure SiteSpace (g : SourceLayout) (layout : batch_claims.ClaimLayout) (claims : List accumulator.Claim) : Prop where
  physical : layout.message_words.val + 2 * g.count ≤ Usize.max
  buffer : ∀ claim ∈ claims, claim.parts.val.length * g.messageWords + 2 ≤ Usize.max

/-- The native pass emits the model's ordered claims and refuses exactly when that ordered pass refuses. -/
theorem native_collect_sites_loop (g : SourceLayout) (layout : batch_claims.ClaimLayout)
    (geometry : LayoutView g layout) (claims : Slice accumulator.Claim)
    (summaries : alloc.vec.Vec source_prepare.Site)
    (aligned : List.Forall₂ (fun claim site => describeClaim g claim = some (nativeSiteDescription site))
      claims.val summaries.val)
    (space : SiteSpace g layout claims.val) :
    ∀ remaining (i : Usize) (used : alloc.vec.Vec Bool) (out : alloc.vec.Vec batch_claims.SourceClaim)
      (seen : List Nat) (built : List SiteClaim), i.val + remaining = claims.val.length →
      out.val.length = i.val →
      UsedSites (alloc.vec.Vec.deref_mut used).1 g.count seen →
      List.Forall₂ (MatchingSite layout) out.val built →
      ∃ result, source_prepare.collect_sites_loop layout.width_log layout.message_words layout.eval_sites
        layout.rows layout.capacity_words claims summaries used out i = ok result ∧
        SitesResult layout result ((collectFreshSites g seen (claims.val.drop i.val)).map (built ++ ·)) := by
  have sameLayout : batch_claims.ClaimLayout.mk layout.width_log layout.message_words layout.eval_sites
      layout.rows layout.capacity_words = layout := by cases layout; rfl
  intro remaining
  induction remaining with
  | zero =>
    intro i used out seen built reached _ usedOK outOK
    have index : i.val = claims.val.length := by omega
    have inactive : ¬ i < claims.len := by change ¬ i.val < claims.val.length; omega
    refine ⟨.Ok out, ?_, ?_⟩
    · unfold source_prepare.collect_sites_loop
      rw [loop]
      simp [source_prepare.collect_sites_loop.body, inactive]
    · simpa [index, collectFreshSites, SitesResult] using outOK
  | succ remaining ih =>
    intro i used out seen built total outLength usedOK outOK
    have live : i.val < claims.val.length := by omega
    have active : i < claims.len := live
    have hasSummary : i.val < summaries.val.length := by rwa [← aligned.length_eq]
    obtain ⟨claim, read, picked⟩ := SlotVerify.spec_success (Slice.index_usize_spec claims i live)
    obtain ⟨site, readSite, selected⟩ := SlotVerify.spec_success (alloc.vec.Vec.index_usize_spec summaries i hasSummary)
    change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice source_prepare.Site) summaries i =
      ok site at readSite
    have paired : describeClaim g claim = some (nativeSiteDescription site) :=
      (congrArg (describeClaim g) picked).trans
        ((aligned.get live hasSummary).trans (congrArg (fun found => some (nativeSiteDescription found)) selected.symm))
    obtain ⟨plan, planned, described⟩ := Option.map_eq_some_iff.mp paired
    have siteView : observeSite (.Ok site) = some (describeSite plan) := congrArg some described.symm
    have ordValue : site.ordinal.val = plan.ordinal := congrArg Prod.fst described.symm
    obtain ⟨_, facts⟩ := site_plan_facts g (modelClaim claim) plan planned
    have range : site.ordinal.val < g.count := by rw [ordValue]; exact facts.ordinalInRange
    let flags := (alloc.vec.Vec.deref_mut used).1
    have flagRead := used_sites_read flags g.count seen usedOK site.ordinal range
    have indexFits : site.ordinal.val < flags.val.length := by rw [usedOK.length]; exact range
    have tail := List.drop_eq_getElem_cons live
    rw [← picked] at tail
    by_cases visited : site.ordinal.val ∈ seen
    · have run := build_seen_site layout claim site flags (by simpa [visited] using flagRead)
      simp only [flags, alloc.vec.Vec.deref_mut] at run
      refine ⟨.Err .SiteSchedule, ?_, ?_⟩
      · have stops : source_prepare.collect_sites_loop.body layout.width_log layout.message_words
            layout.eval_sites layout.rows layout.capacity_words claims summaries used out i = ok (done (.Err .SiteSchedule)) := by
          simp [source_prepare.collect_sites_loop.body, active, read, readSite, sameLayout,
            alloc.vec.Vec.deref_mut, lift, run, flags, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
        unfold source_prepare.collect_sites_loop
        rw [loop]
        dsimp only
        rw [stops, bind_ok]
      · rw [tail]
        cases product : oneSite g (modelClaim claim) with
        | none => simp [collectFreshSites, product, Option.bind_eq_bind, SitesResult]
        | some value =>
          have seenValue : value.1 ∈ seen := by rw [finished_ordinal g claim plan planned value product, ← ordValue]; exact visited
          simp [collectFreshSites, product, seenValue, guard, Option.bind_eq_bind, SitesResult]
    · have member : claim ∈ claims.val := by rw [picked]; exact List.getElem_mem _
      have countLe : site.data_count.val ≤ claim.parts.val.length := by
        have exactCount : site.data_count.val = plan.data.length := congrArg (fun score => score.2.1) described.symm
        rw [exactCount, facts.dataPrefix]
        simp [modelClaim]
      have wordRoom := space.physical
      have termRoom := Nat.mul_le_mul_right g.messageWords countLe
      have allRoom := space.buffer claim member
      obtain ⟨siteResult, ran, visitView, layoutAndKind⟩ := native_build_fresh_site g layout geometry claim site plan flags
        planned siteView (by simpa [visited] using flagRead) indexFits (by omega) (by omega)
      simp only [flags, alloc.vec.Vec.deref_mut] at ran
      cases siteResult with
      | Err reason =>
        refine ⟨.Err reason, ?_, ?_⟩
        · have stops : source_prepare.collect_sites_loop.body layout.width_log layout.message_words
              layout.eval_sites layout.rows layout.capacity_words claims summaries used out i = ok (done (.Err reason)) := by
            simp [source_prepare.collect_sites_loop.body, active, read, readSite, sameLayout,
              alloc.vec.Vec.deref_mut, lift, ran, flags, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
          unfold source_prepare.collect_sites_loop
          rw [loop]
          dsimp only
          rw [stops, bind_ok]
        · rw [tail]
          simp [collectFreshSites, ← visitView, observeBuiltSite, Option.bind_eq_bind, SitesResult]
      | Ok prepared =>
        have preparedModel : oneSite g (modelClaim claim) =
            some (site.ordinal.val, ClaimBind.evaluateClaim prepared) := by
          simpa [observeBuiltSite, (layoutAndKind prepared rfl).2] using visitView.symm
        let flagsNext := (alloc.vec.Vec.deref_mut used).2 (flags.set site.ordinal true)
        have clearOrUsed : UsedSites (alloc.vec.Vec.deref_mut flagsNext).1 g.count (site.ordinal.val :: seen) :=
          used_sites_mark flags g.count seen usedOK site.ordinal range
        have pushRoom : out.val.length < Usize.max := by have bound := claims.property; omega
        obtain ⟨grown, pushRun, grownValue⟩ := SlotVerify.spec_success (alloc.vec.Vec.push_spec out prepared pushRoom)
        obtain ⟨next, increment, nextValue⟩ := SlotIrEval.next_index i claims.val.length live claims.property
        have grownSize : grown.val.length = next.val := by simp [grownValue, outLength, nextValue]
        have newView : MatchingSite layout prepared (site.ordinal.val, ClaimBind.evaluateClaim prepared) :=
          ⟨(layoutAndKind prepared rfl).1, site.ordinal, (layoutAndKind prepared rfl).2, rfl⟩
        have grownOK : List.Forall₂ (MatchingSite layout) grown.val
            (built ++ [(site.ordinal.val, ClaimBind.evaluateClaim prepared)]) := by
          rw [grownValue]
          exact List.rel_append outOK (.cons newView .nil)
        obtain ⟨result, rest, restView⟩ := ih next flagsNext grown (site.ordinal.val :: seen)
          (built ++ [(site.ordinal.val, ClaimBind.evaluateClaim prepared)]) (by omega) grownSize clearOrUsed grownOK
        refine ⟨result, ?_, ?_⟩
        · have advances : source_prepare.collect_sites_loop.body layout.width_log layout.message_words
              layout.eval_sites layout.rows layout.capacity_words claims summaries used out i =
                ok (cont (flagsNext, grown, next)) := by
            simp [source_prepare.collect_sites_loop.body, active, read, readSite, sameLayout,
              alloc.vec.Vec.deref_mut, lift, ran, flags, core.result.Result.Insts.CoreOpsTry.branch,
              pushRun, increment, flagsNext]
          unfold source_prepare.collect_sites_loop
          rw [loop]
          dsimp only
          rw [advances, bind_ok]
          exact rest
        · rw [tail]
          simp only [collectFreshSites, preparedModel, Option.bind_eq_bind, Option.bind_some,
            guard, visited, not_false_eq_true, ↓reduceIte]
          rw [nextValue] at restView
          cases kept : collectFreshSites g (site.ordinal.val :: seen) (claims.val.drop (i.val + 1)) <;>
            simpa [kept, List.append_assoc] using restView

private theorem no_sites_without_summaries (g : SourceLayout) (raw : List accumulator.Claim) (seen : List Nat)
    (refused : raw.mapM (describeClaim g) = none) : collectFreshSites g seen raw = none := by
  induction raw generalizing seen with
  | nil => simp at refused
  | cons claim rest ih =>
    cases head : sitePlan g (modelClaim claim) with
    | none => simp [collectFreshSites, one_site_eq_plan, head, Option.bind_eq_bind]
    | some plan =>
      have invalidRest : rest.mapM (describeClaim g) = none := by
        cases tail : rest.mapM (describeClaim g) with
        | none => rfl
        | some sites => simp [List.mapM_cons, describeClaim, head, tail, Option.bind_eq_bind] at refused
      cases site : oneSite g (modelClaim claim) with
      | none => simp [collectFreshSites, site, Option.bind_eq_bind]
      | some built => simp [collectFreshSites, site, ih (built.1 :: seen) invalidRest, guard, Option.bind_eq_bind]

def modelOrderedSites (g : SourceLayout) (claims : List accumulator.Claim) : Option (List SiteClaim) :=
  if claims.length = g.count then collectFreshSites g [] claims else none

/-- Both passes together preserve every ordered site and the model's complete refusal behavior. -/
theorem native_collect_sites (g : SourceLayout) (layout : batch_claims.ClaimLayout) (legacyLog : Usize)
    (geometry : SiteLayoutView g layout legacyLog) (claims : Slice accumulator.Claim)
    (space : SiteSpace g layout claims.val) :
    ∃ result, source_prepare.collect_sites layout legacyLog claims = ok result ∧
      SitesResult layout result (modelOrderedSites g claims.val) := by
  obtain ⟨summaryResult, ran, view⟩ := native_summaries g layout legacyLog geometry claims
  cases summaryResult with
  | Err reason =>
    have refused : modelOrderedSites g claims.val = none := by
      by_cases count : claims.val.length = g.count
      · simp only [observeSummaries, count, ↓reduceIte] at view
        simp [modelOrderedSites, count, no_sites_without_summaries g claims.val [] view.symm]
      · simp [modelOrderedSites, count]
    refine ⟨.Err reason, ?_, by simp [refused, SitesResult]⟩
    simp [source_prepare.collect_sites, ran, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok summaries =>
    have count : claims.val.length = g.count := by
      by_contra invalid
      simp [observeSummaries, invalid] at view
    have aligned := align_summaries g claims.val summaries.val
      (by simpa [count, observeSummaries] using view.symm)
    obtain ⟨flags, flagRun, initialized⟩ := used_sites_empty layout.eval_sites
    have flagInv : UsedSites (alloc.vec.Vec.deref_mut flags).1 g.count [] := geometry.count ▸ initialized
    let empty := alloc.vec.Vec.with_capacity batch_claims.SourceClaim claims.len
    have small : empty.val.length = (0#usize).val := rfl
    have base : List.Forall₂ (MatchingSite layout) empty.val [] := .nil
    obtain ⟨result, run, exactView⟩ := native_collect_sites_loop g layout geometry.toLayoutView claims summaries
      aligned space claims.val.length 0#usize flags empty [] [] (by simp) small flagInv base
    refine ⟨result, ?_, ?_⟩
    · simpa [source_prepare.collect_sites, ran, core.result.Result.Insts.CoreOpsTry.branch, flagRun, empty] using run
    · simpa [modelOrderedSites, count] using exactView

end ClaimSource

#print axioms ClaimSource.native_collect_sites_loop

#print axioms ClaimSource.native_collect_sites
