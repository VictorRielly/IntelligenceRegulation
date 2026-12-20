import SourcePrepareModel
import SourceCarrierTerms

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace ClaimSource

open Aeneas Aeneas.Std slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (TermJ guard_some_iff)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout shieldA shieldH)
open ZK60.Lib.SegmentRun.JHonest.BlkTowerTrueJ (mapM_mem_rev mapM_map_eq)
open ZK60.Lib.SegmentRun.JHonest.BlkDotJ (oneSite_facts site_terms_ok)
open SlotVerify.Accumulate (modelClaim)
open private oneSite from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

structure ModelSitesFacts (g : SourceLayout) (sites : List SiteClaim) : Prop where
  count : sites.length = g.count
  distinct : (sites.map Prod.fst).Nodup
  ordinal : ∀ site ∈ sites, site.1 < g.count
  shape : ∀ site ∈ sites, ∀ term ∈ site.2.1, SourceTermShape g term

theorem model_sites_facts (g : SourceLayout) (raw : List accumulator.Claim) (sites : List SiteClaim)
    (accepted : modelOrderedSites g raw = some sites) : ModelSitesFacts g sites := by
  have rawCount : raw.length = g.count := by
    by_contra different
    simp [modelOrderedSites, different] at accepted
  simp only [modelOrderedSites, rawCount, ↓reduceIte, collect_fresh_sites_eq, Option.bind_eq_bind,
    Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at accepted
  obtain ⟨mapped, run, _, ⟨distinct, _⟩, rfl⟩ := accepted
  have lengths : mapped.length = raw.length := by
    have constantView := mapM_map_eq (oneSite g ∘ modelClaim) (fun _ => ()) (fun _ => ())
      (fun _ _ _ => rfl) _ _ run
    simpa only [List.length_map] using congrArg List.length constantView
  refine ⟨lengths.trans rawCount, distinct, ?_, ?_⟩
  · intro site member
    obtain ⟨claim, _, built⟩ := mapM_mem_rev (oneSite g ∘ modelClaim) _ _ run site member
    obtain ⟨_, _, _, _, _, _, _, _, _, _, bounded, _⟩ := oneSite_facts g built
    exact bounded
  · intro site member term present
    obtain ⟨claim, _, built⟩ := mapM_mem_rev (oneSite g ∘ modelClaim) _ _ run site member
    obtain ⟨row, column, point⟩ := site_terms_ok g built term present
    exact ⟨row, column, fun coords exactPoint => (point coords exactPoint).1⟩

theorem matching_site_values (layout : batch_claims.ClaimLayout)
    {native : List batch_claims.SourceClaim} {model : List SiteClaim}
    (matched : List.Forall₂ (MatchingSite layout) native model) :
    native.map ClaimBind.evaluateClaim = model.map Prod.snd := by
  induction matched with
  | nil => rfl
  | cons first more ih =>
    obtain ⟨_, ord, _, eq⟩ := first
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨congrArg Prod.snd eq, ih⟩

theorem matching_audit_tail (g : SourceLayout) (layout : batch_claims.ClaimLayout)
    (count : layout.eval_sites.val = g.count) (hasBalance : Bool)
    (trailing : List batch_claims.SourceClaim)
    (endAudit : ∀ seen, ClaimBind.auditSuffix layout hasBalance g.count seen trailing = .Ok ())
    {native : List batch_claims.SourceClaim} {model : List SiteClaim}
    (matched : List.Forall₂ (MatchingSite layout) native model) :
    ∀ start seen, start + model.length = g.count →
      (model.map Prod.fst).Nodup →
      (∀ site ∈ model, site.1 < g.count ∧ site.1 ∉ seen) →
      ClaimBind.auditSuffix layout hasBalance start seen (native ++ trailing) = .Ok () := by
  induction matched with
  | nil =>
    intro start seen total _ _
    simpa [show start = g.count by simpa using total] using endAudit seen
  | @cons prepared expected native model head more ih =>
    intro start seen total distinct allowed
    obtain ⟨layoutEq, ordinal, kind, built⟩ := head
    have sameOrdinal : ordinal.val = expected.1 := congrArg Prod.fst built
    have siteOK := allowed expected List.mem_cons_self
    have distinctTail : expected.1 ∉ model.map Prod.fst ∧ (model.map Prod.fst).Nodup :=
      List.nodup_cons.mp distinct
    have restAllowed : ∀ site ∈ model, site.1 < g.count ∧ site.1 ∉ ordinal.val :: seen := by
      intro site present
      obtain ⟨inside, fresh⟩ := allowed site (List.mem_cons_of_mem _ present)
      refine ⟨inside, ?_⟩
      intro found
      rcases List.mem_cons.mp found with eq | found
      · apply distinctTail.1
        rw [← eq.trans sameOrdinal]
        exact List.mem_map.mpr ⟨site, present, rfl⟩
      · exact fresh found
    have span : start < layout.eval_sites.val := by rw [count]; simp only [List.length_cons] at total; omega
    have layoutMatches : ClaimBind.layoutMatches prepared.layout layout = true := (ClaimBind.layout_matches_eq _ _).mpr layoutEq
    simp only [List.cons_append, ClaimBind.auditSuffix, layoutMatches, Bool.not_true, Bool.false_eq_true, ↓reduceIte, kind]
    rw [ite_eq_left ⟨span, by simpa only [sameOrdinal, count] using siteOK.1, by simpa only [sameOrdinal] using siteOK.2⟩]
    refine ih (start + 1) (ordinal.val :: seen) ?_ distinctTail.2 restAllowed
    simp only [List.length_cons] at total
    omega

theorem model_prepared_site_inputs (a h : List accumulator.Claim) (balance : accumulator.Claim)
    (groups : PreparedGroups) (accepted : modelPrepareGroups a h balance = some groups) :
    ModelSitesFacts shieldA groups.1 ∧ ModelSitesFacts shieldH groups.2.1 := by
  unfold modelPrepareGroups at accepted
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at accepted
  obtain ⟨_, _, aSites, aRun, hSites, hRun, _, _, rfl⟩ := accepted
  exact ⟨model_sites_facts shieldA a aSites aRun, model_sites_facts shieldH h hSites hRun⟩

/-- The prepared source retained by the BAT step, including both installed audits. -/
theorem native_prepared_source (a h : List accumulator.Claim) (balance : accumulator.Claim)
    (model : PreparedGroups) (native : NativeGroups)
    (accepted : modelPrepareGroups a h balance = some model)
    (built : GroupsResult (.Ok native) (some model)) :
    ClaimBind.preparedSource (alloc.vec.Vec.deref native.1) (alloc.vec.Vec.deref native.2) =
      projectPreparedGroups model := by
  obtain ⟨aFacts, hFacts⟩ := model_prepared_site_inputs a h balance model accepted
  obtain ⟨aMatched, sitesH, balanceClaim, valuesH, hMatched, balanceMatched⟩ := built
  obtain ⟨balanceLayout, balanceKind, balanceValue⟩ := balanceMatched
  have aCount : native.1.val.length = ClaimBind.shieldALayout.eval_sites.val :=
    aMatched.length_eq.trans (aFacts.count.trans aSiteLayoutView.count.symm)
  have hCount : sitesH.length = ClaimBind.shieldHLayout.eval_sites.val :=
    hMatched.length_eq.trans (hFacts.count.trans hSiteLayoutView.count.symm)
  have aAudit := matching_audit_tail shieldA ClaimBind.shieldALayout aSiteLayoutView.count false []
    (fun _ => rfl) aMatched 0 [] (by simpa using aFacts.count) aFacts.distinct
    (fun site siteMem => ⟨aFacts.ordinal site siteMem, by simp⟩)
  simp only [List.append_nil] at aAudit
  have zero : SlotIrEval.toWord balanceClaim.value = Fp2.zero := congrArg Prod.snd balanceValue
  have finalH : ∀ seen, ClaimBind.auditSuffix ClaimBind.shieldHLayout true shieldH.count seen [balanceClaim] = .Ok () := by
    intro seen
    have correctLayout : ClaimBind.layoutMatches balanceClaim.layout ClaimBind.shieldHLayout = true :=
      (ClaimBind.layout_matches_eq _ _).mpr balanceLayout
    simp [ClaimBind.auditSuffix, correctLayout, balanceKind, zero, hSiteLayoutView.count]
  have hAudit := matching_audit_tail shieldH ClaimBind.shieldHLayout hSiteLayoutView.count true [balanceClaim]
    finalH hMatched 0 [] (by simpa using hFacts.count) hFacts.distinct
    (fun site siteMem => ⟨hFacts.ordinal site siteMem, by simp⟩)
  unfold ClaimBind.preparedSource projectPreparedGroups
  simp only [alloc.vec.Vec.deref, Slice.from_val]
  rw [valuesH, matching_site_values _ aMatched, List.map_append, List.map_singleton,
    matching_site_values _ hMatched, balanceValue]
  simp [ClaimBind.auditSpecification, aCount, hCount, aAudit, hAudit, ClaimBind.auditPass]

end ClaimSource

#print axioms ClaimSource.model_sites_facts
#print axioms ClaimSource.native_prepared_source
