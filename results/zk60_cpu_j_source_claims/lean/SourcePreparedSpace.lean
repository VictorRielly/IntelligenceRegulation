import SourcePrepareModel
import DyadicBits

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace ClaimSource

open Aeneas Aeneas.Std slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.Exec.Block (ZPart)
open ZK60.B6b.TowerExec (TermJ guard_some_iff)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout shieldA shieldH)
open ZK60.Lib.SegmentRun.JTowerSound.DySplit (dataPart_ok)
open ZK60.Lib.SegmentRun.JHonest.BlkDotJ (oneSite_facts)
open SlotVerify.Accumulate (modelClaim)
open private oneSite dataPart from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

def siteTermBound (g : SourceLayout) (claim : accumulator.Claim) : Nat :=
  claim.parts.val.length * g.messageWords + 2

def preparedTermBudget (a h : List accumulator.Claim) (balance : accumulator.Claim) : Nat :=
  (a.map (siteTermBound shieldA)).sum + (h.map (siteTermBound shieldH)).sum +
    balance.parts.val.length * shieldH.messageWords

private theorem member_le_sum (values : List Nat) {n : Nat} (present : n ∈ values) : n ≤ values.sum := by
  induction values with
  | nil => simp at present
  | cons head tail ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp present with first | rest
    · omega
    · have bounded := ih rest
      omega

/-- The aggregate bound also supplies each native site's local buffer bound. -/
theorem source_room_of_budget (a h : List accumulator.Claim) (balance : accumulator.Claim)
    (fits : preparedTermBudget a h balance ≤ Usize.max) : SourceBufferRoom a h balance := by
  refine ⟨?_, ?_, ?_⟩
  · intro claim present
    have within := member_le_sum (a.map (siteTermBound shieldA)) (List.mem_map.mpr ⟨claim, present, rfl⟩)
    exact le_trans within (Nat.le_trans (by unfold preparedTermBudget; omega) fits)
  · intro claim present
    have within := member_le_sum (h.map (siteTermBound shieldH)) (List.mem_map.mpr ⟨claim, present, rfl⟩)
    exact le_trans within (Nat.le_trans (by unfold preparedTermBudget; omega) fits)
  · exact Nat.le_trans (by unfold preparedTermBudget; omega) fits

private theorem data_terms_length (g : SourceLayout) (evaluation : Bool) (parts : List ZPart)
    {chunks : List (List TermJ)} (ran : parts.mapM (fun part => dataPart g part evaluation) = some chunks) :
    chunks.flatten.length ≤ parts.length * g.messageWords := by
  induction parts generalizing chunks with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at ran
    subst chunks
    simp
  | cons head tail ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at ran
    obtain ⟨first, firstRan, rest, restRan, rfl⟩ := ran
    obtain ⟨inside, _, _, _, same⟩ := dataPart_ok firstRan
    have firstBound : first.length ≤ g.messageWords := by
      rw [same]
      exact (split_length_le _ _ _ _ _ _ _).trans (by omega)
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add firstBound (ih restRan)) (by rw [Nat.add_comm])

private theorem one_site_term_bound (g : SourceLayout) (claim : accumulator.Claim) (site : SiteClaim)
    (ran : oneSite g (modelClaim claim) = some site) : site.2.1.length ≤ siteTermBound g claim := by
  obtain ⟨data, _, _, chunks, _, raw, checked, terms, _⟩ := oneSite_facts g ran
  have prefixBound : data.length ≤ claim.parts.val.length := by
    have length := congrArg List.length raw
    simp [modelClaim] at length
    omega
  have dataBound := data_terms_length g true data checked
  apply Nat.le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_right g.messageWords prefixBound) 2)
  simp only [terms, List.length_append, List.length_cons, List.length_nil]
  omega

theorem model_sites_term_budget (g : SourceLayout) (raw : List accumulator.Claim) (sites : List SiteClaim)
    (accepted : modelOrderedSites g raw = some sites) :
    (sites.map (fun site => site.2.1.length)).sum ≤ (raw.map (siteTermBound g)).sum := by
  have count : raw.length = g.count := by
    by_contra invalid
    simp [modelOrderedSites, invalid] at accepted
  simp only [modelOrderedSites, count, ↓reduceIte, collect_fresh_sites_eq, Option.bind_eq_bind,
    Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at accepted
  obtain ⟨built, ran, _, unique, eq⟩ := accepted
  subst built
  clear count unique
  induction raw generalizing sites with
  | nil =>
    simp at ran
    subst sites
    simp
  | cons claim rest ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at ran
    obtain ⟨site, verified, others, remaining, rfl⟩ := ran
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (one_site_term_bound g claim site verified) (ih others remaining)

theorem matching_term_count (layout : batch_claims.ClaimLayout)
    {native : List batch_claims.SourceClaim} {model : List SiteClaim}
    (matched : List.Forall₂ (MatchingSite layout) native model) :
    (native.map (fun claim => claim.terms.val.length)).sum =
      (model.map (fun site => site.2.1.length)).sum := by
  induction matched with
  | nil => rfl
  | cons first remaining ih =>
    obtain ⟨_, _, _, eq⟩ := first
    have termCount := congrArg (fun site : SiteClaim => site.2.1.length) eq
    simp [ClaimBind.evaluateClaim] at termCount
    simp only [List.map_cons, List.sum_cons, termCount, ih]

/-- The total prepared buffer is bounded by the raw source size, before batching. -/
theorem native_source_buffer_bound (a h : List accumulator.Claim) (balance : accumulator.Claim)
    (model : PreparedGroups) (native : NativeGroups)
    (accepted : modelPrepareGroups a h balance = some model)
    (prepared : GroupsResult (.Ok native) (some model)) :
    (native.1.val.map (fun claim => claim.terms.val.length)).sum +
      (native.2.val.map (fun claim => claim.terms.val.length)).sum ≤ preparedTermBudget a h balance := by
  obtain ⟨aMatch, hNative, balanceNative, hOrder, hMatch, _, _, balanceView⟩ := prepared
  unfold modelPrepareGroups at accepted
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at accepted
  obtain ⟨_, _, aModel, aRun, hModel, hRun, bTerms, balanceRun, rfl⟩ := accepted
  have aBound := model_sites_term_budget shieldA a aModel aRun
  have hBound := model_sites_term_budget shieldH h hModel hRun
  unfold modelBalanceTerms at balanceRun
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at balanceRun
  obtain ⟨_, _, chunks, chunksRun, rfl⟩ := balanceRun
  have balanceBound := data_terms_length shieldH false (modelClaim balance).parts chunksRun
  have bound : balanceNative.terms.val.length ≤ balance.parts.val.length * shieldH.messageWords := by
    have length := congrArg (fun (p : List TermJ × Fp2) => p.1.length) balanceView
    simp [ClaimBind.evaluateClaim] at length
    simpa [modelClaim, length] using balanceBound
  rw [hOrder, matching_term_count _ aMatch, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton, matching_term_count _ hMatch]
  change (aModel.map (fun site => site.2.1.length)).sum +
      ((hModel.map (fun site => site.2.1.length)).sum + balanceNative.terms.val.length) ≤ _
  unfold preparedTermBudget
  omega

end ClaimSource

#print axioms ClaimSource.source_room_of_budget
#print axioms ClaimSource.native_source_buffer_bound
