import SitePlanView

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace ClaimSource

open ZK60.Exec (Fp2)
open ZK60.Exec.Block (ZClaim ZPart fp2U)
open ZK60.B6b.TowerExec (canon guard_some_iff)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)

structure PlanFacts (g : SourceLayout) (claim : ZClaim) (plan : SitePlan) (main : ZPart) : Prop where
  canonical : canon claim.value = true
  dataPrefix : plan.data = claim.parts.take (claim.parts.length - 2)
  parts : claim.parts = plan.data ++ [plan.realMask, plan.imagMask]
  headPart : plan.data.head? = some main
  realAtDataEnd : g.messageWords ≤ plan.realMask.offset
  hasEvenRow : ((plan.realMask.offset - g.messageWords) / g.legacyWidth) % 2 = 0
  ordinal : plan.ordinal = ((plan.realMask.offset - g.messageWords) / g.legacyWidth) / 2
  ordinalInRange : plan.ordinal < g.count
  maskShape : legacyMaskShape g main plan.realMask plan.imagMask
  realCanonical : canon plan.realMask.coef = true
  realNonzero : plan.realMask.coef ≠ Fp2.zero
  imagCoefficient : plan.imagMask.coef = plan.realMask.coef.mul fp2U
  sameDataShape : (plan.data.all (fun p => decide (p.logSize = main.logSize ∧ p.point = main.point))) = true

/-- Exposes the verifier-owned shape, ordinal and masks of an accepted site plan. -/
theorem site_plan_facts (g : SourceLayout) (claim : ZClaim) (plan : SitePlan)
    (accepted : sitePlan g claim = some plan) : ∃ main, PlanFacts g claim plan main := by
  unfold sitePlan at accepted
  rcases selected : (claim.parts.take (claim.parts.length - 2)).head? with _ | main
  · simp [selected] at accepted
  rcases masks : claim.parts.drop (claim.parts.length - 2) with _ | ⟨re, _ | ⟨im, _ | ⟨extra, rest⟩⟩⟩
  · simp [selected, masks] at accepted
  · simp [selected, masks] at accepted
  rotate_left
  · simp [selected, masks] at accepted
  simp only [selected, masks, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    guard_some_iff, Option.some.injEq] at accepted
  obtain ⟨_, canonical, _, origin, _,
    ⟨even, below, subcolumn, imagOffset, reLog, imLog, pointLen, realPoint, imagPoint, span, nonzero, imagCoef⟩,
    _, paired, rfl⟩ := accepted
  rw [Bool.and_eq_true] at paired
  refine ⟨main, ⟨canonical, rfl, ?_, selected, origin, even, rfl, below, ?_,
    paired.1, nonzero, imagCoef, paired.2⟩⟩
  · rw [← masks, List.take_append_drop]
  · exact ⟨subcolumn, imagOffset, reLog, imLog, pointLen, realPoint, imagPoint, span⟩

end ClaimSource

#print axioms ClaimSource.site_plan_facts
