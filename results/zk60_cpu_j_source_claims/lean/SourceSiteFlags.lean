import SourceSiteSummaries
import SourceSiteOrder

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (TermJ)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open SlotVerify.Accumulate (modelClaim)
open private oneSite dataPart from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

structure UsedSites (flags : Slice Bool) (count : Nat) (seen : List Nat) : Prop where
  length : flags.val.length = count
  marks : ∀ i, i < count → flags.val[i]? = some (decide (i ∈ seen))

theorem used_sites_read (flags : Slice Bool) (count : Nat) (seen : List Nat)
    (good : UsedSites flags count seen) (ordinal : Usize) (range : ordinal.val < count) :
    Slice.index_usize flags ordinal = ok (decide (ordinal.val ∈ seen)) := by
  have inside : ordinal.val < flags.val.length := by rw [good.length]; exact range
  obtain ⟨flag, ran, view⟩ := SlotVerify.spec_success (Slice.index_usize_spec flags ordinal inside)
  have observed := good.marks ordinal.val range
  rw [List.getElem?_eq_getElem inside, ← view, Option.some.injEq] at observed
  rw [ran, observed]

theorem used_sites_mark (flags : Slice Bool) (count : Nat) (seen : List Nat)
    (good : UsedSites flags count seen) (ordinal : Usize) (range : ordinal.val < count) :
    UsedSites (flags.set ordinal true) count (ordinal.val :: seen) := by
  have inside : ordinal.val < flags.val.length := by rw [good.length]; exact range
  refine ⟨by rw [Slice.set_val_eq, List.length_set, good.length], ?_⟩
  intro i below
  by_cases selected : i = ordinal.val
  · subst i
    rw [Slice.set_val_eq, List.getElem?_set_self inside]
    simp
  · rw [Slice.set_val_eq, List.getElem?_set_ne (Ne.symm selected), good.marks i below]
    simp [selected]

theorem used_sites_empty (size : Usize) :
    ∃ flags, alloc.vec.from_elem_global core.clone.CloneBool false size = ok flags ∧
      UsedSites (alloc.vec.Vec.deref_mut flags).1 size.val [] := by
  obtain ⟨flags, run, view⟩ := SlotVerify.spec_success
    (alloc.vec.from_elem_global_spec core.clone.CloneBool false size rfl)
  refine ⟨flags, run, ?_⟩
  have elems : (alloc.vec.Vec.deref_mut flags).1.val = List.replicate size.val false := by
    change flags.val = _
    exact view.1
  refine ⟨by simp [elems], ?_⟩
  intro i inside
  simp [elems, inside]

/-- The ordinal surviving the source build is the ordinal already checked in the site plan. -/
theorem finished_ordinal (g : SourceLayout) (claim : accumulator.Claim) (plan : SitePlan)
    (planned : sitePlan g (modelClaim claim) = some plan)
    (built : Nat × List TermJ × Fp2) (finished : oneSite g (modelClaim claim) = some built) :
    built.1 = plan.ordinal := by
  rw [one_site_eq_plan, planned, Option.bind_some] at finished
  simp only [finishSite, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at finished
  obtain ⟨_, _, eq⟩ := finished
  exact (congrArg Prod.fst eq).symm

end ClaimSource

#print axioms ClaimSource.used_sites_read
#print axioms ClaimSource.used_sites_mark
#print axioms ClaimSource.used_sites_empty
#print axioms ClaimSource.finished_ordinal
