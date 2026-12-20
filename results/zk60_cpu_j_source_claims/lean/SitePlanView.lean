import SitePlan
import SiteListCut
import SourceSiteOrdinal

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace ClaimSource

open ZK60.Exec (Fp2)
open ZK60.Exec.Block (ZClaim ZPart fp2U)
open ZK60.B6b.TowerExec (canon guard_some_iff)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)

def legacyMaskShape (g : SourceLayout) (main re im : ZPart) : Prop :=
  let tailLog := min main.logSize g.legacyLog
  let column := if main.logSize < g.legacyLog then main.offset % g.legacyWidth else 0
  re.offset % g.legacyWidth = column ∧ im.offset = re.offset + g.legacyWidth ∧
    re.logSize = tailLog ∧ im.logSize = tailLog ∧ main.point.length = main.logSize ∧
    re.point = main.point.drop (main.logSize - tailLog) ∧ im.point = re.point ∧
    column + 2 ^ tailLog ≤ g.legacyWidth

instance (g : SourceLayout) (main re im : ZPart) : Decidable (legacyMaskShape g main re im) := by
  unfold legacyMaskShape
  infer_instance

def describeSite (plan : SitePlan) : Nat × Nat × Fp2 :=
  (plan.ordinal, plan.data.length, plan.realMask.coef)

/-- With the first data part and the two masks selected, the model uses the native check order. -/
theorem describe_site_from_parts (g : SourceLayout) (claim : ZClaim) (main re im : ZPart)
    (head : (claim.parts.take (claim.parts.length - 2)).head? = some main)
    (tail : claim.parts.drop (claim.parts.length - 2) = [re, im]) :
    (sitePlan g claim).map describeSite = (do
      guard (canon claim.value)
      let ordinal ← modelSiteOrdinal g re.offset
      guard (legacyMaskShape g main re im)
      guard ((claim.parts.take (claim.parts.length - 2)).all
        (fun part => decide (part.logSize = main.logSize ∧ part.point = main.point)))
      guard (canon re.coef && decide (re.coef ≠ Fp2.zero ∧ im.coef = re.coef.mul fp2U))
      some (ordinal, claim.parts.length - 2, re.coef)) := by
  have prefixLength : (claim.parts.take (claim.parts.length - 2)).length =
      claim.parts.length - 2 := by rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
  unfold sitePlan modelSiteOrdinal
  cases canon claim.value
  · simp [guard, Option.bind_eq_bind]
  · by_cases origin : g.messageWords ≤ re.offset
    · by_cases row : ((re.offset - g.messageWords) / g.legacyWidth) % 2 = 0 ∧
          ((re.offset - g.messageWords) / g.legacyWidth) / 2 < g.count
      · obtain ⟨even, inRange⟩ := row
        have guardTrue : (guard True : Option Unit) = some () := by simp [guard]
        simp only [head, tail, origin, even, inRange, true_and, ↓reduceIte, Option.bind_eq_bind,
          guardTrue, Option.bind_some, Option.map_bind, Function.comp_def, Option.map_some,
          describeSite, prefixLength]
        apply Option.ext
        intro observed
        simp only [legacyMaskShape, Option.bind_eq_some_iff, guard_some_iff, exists_const,
          Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq]
        constructor
        · rintro ⟨⟨column, offset, realLog, imagLog, arity, realPoint, imagPoint, span, nonzero, coef⟩,
            ⟨canonical, data⟩, eq⟩
          exact ⟨(), (guard_some_iff _ ()).mpr
            ⟨column, offset, realLog, imagLog, arity, realPoint, imagPoint, span⟩,
            data, ⟨canonical, nonzero, coef⟩, eq⟩
        · rintro ⟨u, guarded, data, ⟨canonical, nonzero, coef⟩, eq⟩
          obtain ⟨column, offset, realLog, imagLog, arity, realPoint, imagPoint, span⟩ :=
            (guard_some_iff _ u).mp guarded
          exact ⟨⟨column, offset, realLog, imagLog, arity, realPoint, imagPoint, span, nonzero, coef⟩,
            ⟨canonical, data⟩, eq⟩
      · simp [head, tail, origin, row, guard, Option.bind_eq_bind]
        intro even ordinal
        exact False.elim (row ⟨even, ordinal⟩)
    · simp [head, tail, origin, guard, Option.bind_eq_bind]

/-- Any claim with fewer than three parts has no data prefix and is refused. -/
theorem short_site_plan (g : SourceLayout) (claim : ZClaim) (short : claim.parts.length ≤ 2) :
    sitePlan g claim = none := by
  have noData : claim.parts.length - 2 = 0 := Nat.sub_eq_zero_of_le short
  cases canonical : canon claim.value <;> simp [sitePlan, noData, canonical, guard, Option.bind_eq_bind]

end ClaimSource

#print axioms ClaimSource.describe_site_from_parts
#print axioms ClaimSource.short_site_plan
