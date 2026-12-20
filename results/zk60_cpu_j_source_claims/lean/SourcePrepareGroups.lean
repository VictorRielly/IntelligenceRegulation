import SourceCollectSites
import SourceBalance
import ClaimGeometry
import ZK60Formal.Lib.SegmentRun.JHonest.BlkTowerTrueJ

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (TermJ BlockSrc)
open ZK60.J.Blk (balanceOk)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout shieldA shieldH)
open SlotVerify.Accumulate (modelClaim)
open SlotIrEval (toWord)
open private wordZero from ClaimAuditExec
open private dataPart oneSite from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

abbrev PreparedGroups := List SiteClaim × List SiteClaim × List TermJ
abbrev NativeGroups := alloc.vec.Vec batch_claims.SourceClaim × alloc.vec.Vec batch_claims.SourceClaim
abbrev PreparedResult := core.result.Result NativeGroups source_prepare.SourceRefusal

def modelBalanceTerms (g : SourceLayout) (balance : accumulator.Claim) : Option (List TermJ) := do
  guard ((modelClaim balance).parts ≠ [])
  let terms ← (modelClaim balance).parts.mapM (fun part => dataPart g part false)
  some terms.flatten

def modelPrepareGroups (a h : List accumulator.Claim) (balance : accumulator.Claim) : Option PreparedGroups := do
  guard (balanceOk (modelClaim balance))
  let a ← modelOrderedSites shieldA a
  let h ← modelOrderedSites shieldH h
  let terms ← modelBalanceTerms shieldH balance
  some (a, h, terms)

def MatchingBalance (claim : batch_claims.SourceClaim) (terms : List TermJ) : Prop :=
  claim.layout = ClaimBind.shieldHLayout ∧ claim.kind = .Sum ∧
    ClaimBind.evaluateClaim claim = (terms, Fp2.zero)

def GroupsResult (result : PreparedResult) (model : Option PreparedGroups) : Prop :=
  match result, model with
  | .Err _, none => True
  | .Ok (a, h), some (aModel, hModel, balance) =>
    List.Forall₂ (MatchingSite ClaimBind.shieldALayout) a.val aModel ∧
    ∃ evaluationClaims balanceClaim, h.val = evaluationClaims ++ [balanceClaim] ∧
      List.Forall₂ (MatchingSite ClaimBind.shieldHLayout) evaluationClaims hModel ∧
      MatchingBalance balanceClaim balance
  | _, _ => False

structure SourceBufferRoom (a h : List accumulator.Claim) (balance : accumulator.Claim) : Prop where
  aSpace : ∀ claim ∈ a, claim.parts.val.length * shieldA.messageWords + 2 ≤ Usize.max
  hSpace : ∀ claim ∈ h, claim.parts.val.length * shieldH.messageWords + 2 ≤ Usize.max
  balanceSpace : balance.parts.val.length * shieldH.messageWords ≤ Usize.max

theorem installedSourceWordRoom : 20 < Usize.numBits := by
  rw [Usize.numBits, UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide +kernel

theorem aSiteLayoutView : SiteLayoutView shieldA ClaimBind.shieldALayout 14#usize :=
  ⟨⟨by decide +kernel, by decide +kernel, installedSourceWordRoom⟩, by decide +kernel,
    by decide +kernel, Nat.lt_trans (by decide : 14 < 20) installedSourceWordRoom⟩

theorem hSiteLayoutView : SiteLayoutView shieldH ClaimBind.shieldHLayout 14#usize :=
  ⟨⟨by decide +kernel, by decide +kernel, installedSourceWordRoom⟩, by decide +kernel,
    by decide +kernel, Nat.lt_trans (by decide : 14 < 20) installedSourceWordRoom⟩

private theorem installedSitePhysicalRoom (message count : Nat) (bounded : message + 2 * count ≤ 2 ^ 32 - 1) :
    message + 2 * count ≤ Usize.max := by
  rw [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with bits | bits <;> rw [bits]
  · exact bounded
  · exact Nat.le_trans bounded (by decide +kernel)

/-- The installed A and H source passes produce both site lists and append the sole H balance. -/
theorem native_prepare_groups (a h : Slice accumulator.Claim) (balance : accumulator.Claim)
    (room : SourceBufferRoom a.val h.val balance) :
    ∃ result, source_prepare.make_sources a h balance ClaimBind.shieldALayout ClaimBind.shieldHLayout 14#usize =
      ok result ∧ GroupsResult result (modelPrepareGroups a.val h.val balance) := by
  have notZero : core.cmp.PartialEq.ne.trait_default field.Fp2.Insts.CoreCmpPartialEqFp2 balance.value field.Fp2.ZERO =
      ok (!(decide (toWord balance.value = Fp2.zero))) := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, SlotVerify.eq_run, bind_tc_ok]
  by_cases value : toWord balance.value = Fp2.zero
  · let pointsOK := ((modelClaim balance).parts.all (fun part => part.point.isEmpty))
    have pointsRun : source_prepare.point_free (alloc.vec.Vec.deref balance.parts) = ok pointsOK :=
      by simpa [pointsOK, modelClaim, alloc.vec.Vec.deref] using native_point_free (alloc.vec.Vec.deref balance.parts)
    have balanceGuard : balanceOk (modelClaim balance) = pointsOK := by simp [balanceOk, value, modelClaim, pointsOK]
    cases pointGuard : pointsOK with
    | false =>
      refine ⟨.Err .SiteSchedule, ?_, ?_⟩
      · simp [source_prepare.make_sources, notZero, value, pointsRun, pointGuard]
      · simp [modelPrepareGroups, balanceGuard, pointGuard, GroupsResult, guard, Option.bind_eq_bind]
    | true =>
      have widths : ClaimBind.shieldALayout.width_log = ClaimBind.shieldHLayout.width_log := rfl
      obtain ⟨aResult, aRun, aView⟩ :=
        native_collect_sites shieldA ClaimBind.shieldALayout 14#usize aSiteLayoutView a
          ⟨installedSitePhysicalRoom _ _ (by decide +kernel), room.aSpace⟩
      cases aResult with
      | Err reason =>
        have refused : modelOrderedSites shieldA a.val = none := by
          cases view : modelOrderedSites shieldA a.val <;> simp [SitesResult, view] at aView ⊢
        refine ⟨.Err reason, ?_, ?_⟩
        · simp [source_prepare.make_sources, notZero, value, pointsRun, pointGuard, widths, lift, ClaimBind.installed_rows_checked, aRun,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
        · simp [modelPrepareGroups, balanceGuard, pointGuard, refused, GroupsResult, guard, Option.bind_eq_bind]
      | Ok aSites =>
        obtain ⟨hResult, hRun, hView⟩ :=
          native_collect_sites shieldH ClaimBind.shieldHLayout 14#usize hSiteLayoutView h
            ⟨installedSitePhysicalRoom _ _ (by decide +kernel), room.hSpace⟩
        cases hResult with
        | Err reason =>
          have refused : modelOrderedSites shieldH h.val = none := by
            cases view : modelOrderedSites shieldH h.val <;> simp [SitesResult, view] at hView ⊢
          refine ⟨.Err reason, ?_, ?_⟩
          · simp [source_prepare.make_sources, notZero, value, pointsRun, pointGuard, widths, lift, ClaimBind.installed_rows_checked, aRun, hRun,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
          · cases modelOrderedSites shieldA a.val <;>
              simp [modelPrepareGroups, balanceGuard, pointGuard, refused, GroupsResult, guard, Option.bind_eq_bind]
        | Ok hSites =>
          obtain ⟨balanceResult, balanceRun, balanceView⟩ :=
            native_balance_terms shieldH ClaimBind.shieldHLayout hSiteLayoutView.toLayoutView balance room.balanceSpace
          change observeDataPart balanceResult = modelBalanceTerms shieldH balance at balanceView
          cases balanceResult with
          | Err reason =>
            have refused : modelBalanceTerms shieldH balance = none := balanceView.symm
            refine ⟨.Err reason, ?_, ?_⟩
            · simp [source_prepare.make_sources, notZero, value, pointsRun, pointGuard, widths, lift, ClaimBind.installed_rows_checked, aRun, hRun,
                balanceRun, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
            · cases modelOrderedSites shieldA a.val <;> cases modelOrderedSites shieldH h.val <;>
                simp [modelPrepareGroups, balanceGuard, pointGuard, refused, GroupsResult, guard, Option.bind_eq_bind]
          | Ok terms =>
            obtain ⟨aModel, aModelRun, aMatches⟩ :
                ∃ aModel, modelOrderedSites shieldA a.val = some aModel ∧
                  List.Forall₂ (MatchingSite ClaimBind.shieldALayout) aSites.val aModel := by
              cases exactA : modelOrderedSites shieldA a.val with
              | none => simp [SitesResult, exactA] at aView
              | some aModel => exact ⟨aModel, rfl, by simpa [SitesResult, exactA] using aView⟩
            obtain ⟨hModel, hModelRun, hMatches⟩ :
                ∃ hModel, modelOrderedSites shieldH h.val = some hModel ∧
                  List.Forall₂ (MatchingSite ClaimBind.shieldHLayout) hSites.val hModel := by
              cases exactH : modelOrderedSites shieldH h.val with
              | none => simp [SitesResult, exactH] at hView
              | some hModel => exact ⟨hModel, rfl, by simpa [SitesResult, exactH] using hView⟩
            have hCount : hSites.val.length = 44 := by
              have hasCount : h.val.length = shieldH.count := by
                by_contra different
                simp [modelOrderedSites, different] at hModelRun
              have sameLength : hModel.length = h.val.length := by
                have finished := hModelRun
                simp only [modelOrderedSites, hasCount, ↓reduceIte, collect_fresh_sites_eq, Option.bind_eq_bind,
                  Option.bind_eq_some_iff, ZK60.B6b.TowerExec.guard_some_iff, Option.some.injEq] at finished
                obtain ⟨sites, read, _, _, eq⟩ := finished
                subst sites
                have mapped := ZK60.Lib.SegmentRun.JHonest.BlkTowerTrueJ.mapM_map_eq
                  (oneSite shieldH ∘ modelClaim) (fun _ => ()) (fun _ => ()) (fun _ _ _ => rfl) _ _ read
                simpa only [List.length_map] using congrArg List.length mapped
              rw [hMatches.length_eq, sameLength, hasCount]
              rfl
            let balanceClaim : batch_claims.SourceClaim := ⟨ClaimBind.shieldHLayout, .Sum, field.Fp2.ZERO, terms⟩
            obtain ⟨hWithBalance, append, valueView⟩ := SlotVerify.spec_success
              (alloc.vec.Vec.push_spec hSites balanceClaim (by rw [hCount]; exact Nat.lt_of_lt_of_le (by decide : 44 < 45) (installedSitePhysicalRoom 45 0 (by decide))))
            refine ⟨.Ok (aSites, hWithBalance), ?_, ?_⟩
            · simp [source_prepare.make_sources, notZero, value, pointsRun, pointGuard, widths, lift, ClaimBind.installed_rows_checked, aRun, hRun,
                balanceRun, append, balanceClaim, core.result.Result.Insts.CoreOpsTry.branch]
            · have exactBalance : modelBalanceTerms shieldH balance = some (terms.val.map ClaimBind.sourceTerm) :=
                balanceView.symm
              simp [modelPrepareGroups, balanceGuard, pointGuard, aModelRun, hModelRun, exactBalance,
                GroupsResult, guard, Option.bind_eq_bind]
              exact ⟨aMatches, hSites.val, balanceClaim, valueView, hMatches, by simp [MatchingBalance, ClaimBind.evaluateClaim, balanceClaim]⟩
  · refine ⟨.Err .SiteSchedule, ?_, ?_⟩
    · simp [source_prepare.make_sources, notZero, value]
    · simp [modelPrepareGroups, balanceOk, modelClaim, value, GroupsResult, guard, Option.bind_eq_bind]

end ClaimSource

#print axioms ClaimSource.native_prepare_groups
