import SourcePrepareGroups
import SourceExtern

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.J.Blk (splitLast balanceOk)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout siteClaims mapBlockClaims mapShieldClaims shieldA shieldH)
open SlotVerify.Accumulate (modelClaim)
open private dataPart from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

def projectPreparedGroups (groups : PreparedGroups) : BlockSrc :=
  ⟨groups.1.map Prod.snd, groups.2.1.map Prod.snd ++ [(groups.2.2, Fp2.zero)], true⟩

theorem ordered_sites_project (g : SourceLayout) (raw : List accumulator.Claim) :
    (modelOrderedSites g raw).map (List.map Prod.snd) = siteClaims g (raw.map modelClaim) := by
  rw [site_claims_eq_fresh]
  by_cases count : raw.length = g.count
  · cases sites : collectFreshSites g [] raw <;>
      simp [modelOrderedSites, count, sites, guard, Option.bind_eq_bind]
  · simp [modelOrderedSites, count, guard, Option.bind_eq_bind]

/-- The ordered A/H preparation gives the precise guard and source inputs of the installed tower. -/
theorem project_groups (a h : List accumulator.Claim) (balance : accumulator.Claim) :
    (modelPrepareGroups a h balance).map projectPreparedGroups = (do
      guard (balanceOk (modelClaim balance))
      mapShieldClaims (a.map modelClaim) (h.map modelClaim) (modelClaim balance)) := by
  cases balanceGuard : balanceOk (modelClaim balance) with
  | false => simp [modelPrepareGroups, balanceGuard, guard, Option.bind_eq_bind]
  | true =>
    have accepted : decide ((modelClaim balance).value = Fp2.zero) = true ∧
        ((modelClaim balance).parts.all fun part => part.point.isEmpty) = true := by
      simpa only [balanceOk, Bool.and_eq_true] using balanceGuard
    have zero : (modelClaim balance).value = Fp2.zero := of_decide_eq_true accepted.1
    rw [mapShieldClaims, mapBlockClaims, ← ordered_sites_project, ← ordered_sites_project]
    unfold modelPrepareGroups
    by_cases empty : (modelClaim balance).parts = []
    · cases modelOrderedSites shieldA a <;> cases modelOrderedSites shieldH h <;>
        simp [balanceGuard, modelBalanceTerms, empty, zero, guard, Option.bind_eq_bind]
    · cases modelOrderedSites shieldA a <;> cases modelOrderedSites shieldH h <;>
        cases terms : (modelClaim balance).parts.mapM (fun part => dataPart shieldH part false) <;>
          simp [terms, balanceGuard, modelBalanceTerms, empty, zero, guard,
            Option.bind_eq_bind, projectPreparedGroups]

def modelPrepareInstalled (a h : List accumulator.Claim) : Option PreparedGroups := do
  let (leading, balance) ← splitLast h
  modelPrepareGroups a leading balance

/-- Exact source input read by `towerStepR` before the tower verifier starts. -/
def installedTowerSource (a h : List accumulator.Claim) : Option BlockSrc := do
  let (leading, balance) ← splitLast (h.map modelClaim)
  guard (balanceOk balance)
  mapShieldClaims (a.map modelClaim) leading balance

theorem installed_source_project (a h : List accumulator.Claim) :
    (modelPrepareInstalled a h).map projectPreparedGroups = installedTowerSource a h := by
  cases last : h.getLast? with
  | none =>
    simp [modelPrepareInstalled, installedTowerSource, splitLast, last, Option.bind_eq_bind]
  | some balance =>
    simpa [modelPrepareInstalled, installedTowerSource, splitLast, last, Option.bind_eq_bind] using
      project_groups a h.dropLast balance

/-- The installed source adapter splits off the same last H claim as the tower entry. -/
theorem native_prepare_installed (a h : Slice accumulator.Claim)
    (room : ∀ leading balance, splitLast h.val = some (leading, balance) →
      SourceBufferRoom a.val leading balance) :
    ∃ result, source_prepare.prepare_installed a h = ok result ∧
      GroupsResult result (modelPrepareInstalled a.val h.val) := by
  cases last : h.val.getLast? with
  | none =>
    refine ⟨.Err .SiteSchedule, ?_, ?_⟩
    · simp [source_prepare.prepare_installed, core.slice.Slice.split_last, last]
    · simp [modelPrepareInstalled, splitLast, last, GroupsResult, Option.bind_eq_bind]
  | some balance =>
    let before := Slice.from h.val.dropLast (by
      rw [List.length_dropLast]
      exact Nat.le_trans (Nat.sub_le _ _) h.property)
    have rawSplit : splitLast h.val = some (before.val, balance) := by simp [splitLast, last, before]
    obtain ⟨result, ran, view⟩ := native_prepare_groups a before balance (room _ _ rawSplit)
    refine ⟨result, ?_, ?_⟩
    · simpa [source_prepare.prepare_installed, core.slice.Slice.split_last, last, before,
        ClaimBind.shieldALayout, ClaimBind.shieldHLayout] using ran
    · simpa [modelPrepareInstalled, rawSplit, Option.bind_eq_bind] using view

end ClaimSource

#print axioms ClaimSource.ordered_sites_project
#print axioms ClaimSource.project_groups
#print axioms ClaimSource.installed_source_project
#print axioms ClaimSource.native_prepare_installed
