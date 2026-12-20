import SourcePreparedAudit
import SourcePreparedSpace

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2 Dig HIn)
open ZK60.B6b.TowerExec (TermJ guard_some_iff)
open ZK60.J.Blk (splitLast)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout shieldA shieldH)
open ZK60.Lib.SegmentRun.JHonest.BlkDotJ (dataTerms_ok mapM_flatten_mem)
open SlotVerify.Accumulate (modelClaim)
open private installedSitePhysicalRoom from SourcePrepareGroups

private theorem related_member {A B : Type} {relation : A → B → Prop} {left : List A} {right : List B}
    (related : List.Forall₂ relation left right) (item : A) (present : item ∈ left) :
    ∃ other ∈ right, relation item other := by
  induction related with
  | nil => simp at present
  | @cons leftHead rightHead restLeft restRight head tail ih =>
    rcases List.mem_cons.mp present with first | later
    · subst item
      exact ⟨rightHead, List.mem_cons_self, head⟩
    · obtain ⟨other, member, pair⟩ := ih later
      exact ⟨other, List.mem_cons_of_mem _ member, pair⟩

private theorem shape_of_matched_terms (g : SourceLayout) (layout : batch_claims.ClaimLayout)
    {native : List batch_claims.SourceClaim} {model : List SiteClaim}
    (matched : List.Forall₂ (MatchingSite layout) native model) (facts : ModelSitesFacts g model) :
    ∀ claim ∈ native, ∀ term ∈ claim.terms.val, SourceTermShape g (ClaimBind.sourceTerm term) := by
  intro claim member term inside
  obtain ⟨modelSite, present, _, _, _, siteEq⟩ := related_member matched claim member
  have termEq : claim.terms.val.map ClaimBind.sourceTerm = modelSite.2.1 := congrArg (fun x : SiteClaim => x.2.1) siteEq
  exact facts.shape modelSite present (ClaimBind.sourceTerm term)
    (termEq ▸ List.mem_map.mpr ⟨term, inside, rfl⟩)

private theorem model_balance_shape (balance : accumulator.Claim) (terms : List TermJ)
    (prepared : modelBalanceTerms shieldH balance = some terms) :
    ∀ term ∈ terms, SourceTermShape shieldH term := by
  unfold modelBalanceTerms at prepared
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at prepared
  obtain ⟨_, _, chunks, built, rfl⟩ := prepared
  intro term inside
  obtain ⟨part, _, selected, ran, present⟩ := mapM_flatten_mem _ (modelClaim balance).parts chunks built term inside
  obtain ⟨row, column, point⟩ := dataTerms_ok ran term present
  exact ⟨row, column, fun coords equal => (point coords equal).1⟩

/-- Every carrier premise of the installed BAT follows from source preparation and its raw list bound. -/
theorem native_prepared_bat_inputs (a h : List accumulator.Claim) (balance : accumulator.Claim)
    (model : PreparedGroups) (native : NativeGroups)
    (accepted : modelPrepareGroups a h balance = some model)
    (prepared : GroupsResult (.Ok native) (some model))
    (fits : preparedTermBudget a h balance ≤ Usize.max) :
    ClaimBind.InstalledClaimInputs (alloc.vec.Vec.deref native.1) (alloc.vec.Vec.deref native.2) := by
  obtain ⟨aFacts, hFacts⟩ := model_prepared_site_inputs a h balance model accepted
  have balanceRun : modelBalanceTerms shieldH balance = some model.2.2 := by
    unfold modelPrepareGroups at accepted
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at accepted
    obtain ⟨_, _, _, _, _, _, terms, ran, rfl⟩ := accepted
    exact ran
  have buffer := (native_source_buffer_bound a h balance model native accepted prepared).trans fits
  obtain ⟨aMatch, hSites, last, hOrder, hMatch, _, _, lastView⟩ := prepared
  have aShape := shape_of_matched_terms shieldA _ aMatch aFacts
  have hShape := shape_of_matched_terms shieldH _ hMatch hFacts
  have balanceShape := model_balance_shape balance model.2.2 balanceRun
  have lastShape : ∀ term ∈ last.terms.val, SourceTermShape shieldH (ClaimBind.sourceTerm term) := by
    intro term present
    have termList : last.terms.val.map ClaimBind.sourceTerm = model.2.2 := congrArg Prod.fst lastView
    exact balanceShape (ClaimBind.sourceTerm term) (termList ▸ List.mem_map.mpr ⟨term, present, rfl⟩)
  have aRoom : (0#usize).val + shieldA.rows ≤ Usize.max := installedSitePhysicalRoom 36 0 (by decide)
  have hRoom : ClaimBind.shieldALayout.rows.val + shieldH.rows ≤ Usize.max :=
    installedSitePhysicalRoom 76 0 (by decide)
  have aTerm : ∀ claim ∈ native.1.val, ∀ term ∈ claim.terms.val,
      ClaimBind.termFits 0#usize term ∧ ∀ point, term.point = some point → point.length = term.log.val :=
    fun claim present term inside => prepared_term_fits shieldA 0#usize term aRoom installedSourceWordRoom
      (aShape claim present term inside)
  have hTerm : ∀ claim ∈ native.2.val, ∀ term ∈ claim.terms.val,
      ClaimBind.termFits ClaimBind.shieldALayout.rows term ∧
        ∀ point, term.point = some point → point.length = term.log.val := by
    intro claim present term inside
    rw [hOrder, List.mem_append, List.mem_singleton] at present
    apply prepared_term_fits shieldH ClaimBind.shieldALayout.rows term hRoom installedSourceWordRoom
    rcases present with earlier | trailing
    · exact hShape claim earlier term inside
    · subst claim
      exact lastShape term inside
  have aCount : native.1.val.length = 111 := aMatch.length_eq.trans aFacts.count
  have hCount : native.2.val.length = 45 := by
    rw [hOrder, List.length_append, List.length_singleton, hMatch.length_eq, hFacts.count]
    rfl
  have aWords : (alloc.vec.Vec.deref native.1).val = native.1.val := by simp [alloc.vec.Vec.deref]
  have hWords : (alloc.vec.Vec.deref native.2).val = native.2.val := by simp [alloc.vec.Vec.deref]
  refine ⟨by simpa [Slice.length, aWords] using aCount, by simpa [Slice.length, hWords] using hCount, ?_, ?_, ?_, ?_⟩
  · simpa [aWords] using (fun claim member term present => (aTerm claim member term present).1)
  · simpa [hWords] using (fun claim member term present => (hTerm claim member term present).1)
  · intro claim member term present point hasPoint
    rw [aWords, hWords, List.mem_append] at member
    rcases member with a | h
    · exact (aTerm claim a term present).2 point hasPoint
    · exact (hTerm claim h term present).2 point hasPoint
  · simpa [aWords, hWords, alloc.vec.Vec.length] using buffer

/-- A successful native preparation supplies the exact verifier input, including its audited BAT source. -/
theorem installed_prepared_source
    (a h : Slice accumulator.Claim) (native : NativeGroups)
    (ran : source_prepare.prepare_installed a h = ok (.Ok native))
    (budget : ∀ leading balance, splitLast h.val = some (leading, balance) →
      preparedTermBudget a.val leading balance ≤ Usize.max) :
    installedTowerSource a.val h.val =
      some (ClaimBind.preparedSource (alloc.vec.Vec.deref native.1) (alloc.vec.Vec.deref native.2)) ∧
    ClaimBind.InstalledClaimInputs (alloc.vec.Vec.deref native.1) (alloc.vec.Vec.deref native.2) := by
  obtain ⟨result, sameRun, checked⟩ := native_prepare_installed a h
    (fun leading balance split => source_room_of_budget a.val leading balance (budget leading balance split))
  rw [ran, Result.ok.injEq] at sameRun
  subst result
  cases split : splitLast h.val with
  | none => simp [modelPrepareInstalled, split, GroupsResult, Option.bind_eq_bind] at checked
  | some leadingAndBalance =>
    obtain ⟨leading, balance⟩ := leadingAndBalance
    have checked' : GroupsResult (.Ok native) (modelPrepareGroups a.val leading balance) := by
      simpa [modelPrepareInstalled, split, Option.bind_eq_bind] using checked
    cases modelRun : modelPrepareGroups a.val leading balance with
    | none => simp [GroupsResult, modelRun] at checked'
    | some model =>
      rw [modelRun] at checked'
      have source := native_prepared_source a.val leading balance model native modelRun checked'
      refine ⟨?_, native_prepared_bat_inputs a.val leading balance model native modelRun checked'
        (budget leading balance split)⟩
      rw [source, ← installed_source_project, modelPrepareInstalled, split]
      simp [modelRun, Option.bind_eq_bind]


def observeInstalledSource (result : PreparedResult) :
    Option ZK60.B6b.TowerExec.BlockSrc :=
  match result with
  | .Err _ => none
  | .Ok native =>
    some (ClaimBind.preparedSource (alloc.vec.Vec.deref native.1) (alloc.vec.Vec.deref native.2))

/-- Complete source preparation before the installed tower opens any columns. -/
theorem native_installed_source_refines (a h : Slice accumulator.Claim)
    (budget : ∀ leading balance, splitLast h.val = some (leading, balance) →
      preparedTermBudget a.val leading balance ≤ Usize.max) :
    (do let result ← source_prepare.prepare_installed a h
        ok (observeInstalledSource result)) = ok (installedTowerSource a.val h.val) := by
  obtain ⟨result, ran, checked⟩ := native_prepare_installed a h
    (fun leading balance split => source_room_of_budget a.val leading balance (budget leading balance split))
  rw [ran, bind_ok]
  cases result with
  | Err reason =>
    rw [← installed_source_project]
    cases model : modelPrepareInstalled a.val h.val <;>
      simp [model, GroupsResult, observeInstalledSource] at checked ⊢
  | Ok native =>
    rw [observeInstalledSource, (installed_prepared_source a h native ran budget).1]

end ClaimSource

#print axioms ClaimSource.native_prepared_bat_inputs
#print axioms ClaimSource.installed_prepared_source

#print axioms ClaimSource.native_installed_source_refines
