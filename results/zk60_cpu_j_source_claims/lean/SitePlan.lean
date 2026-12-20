import ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace ClaimSource

open ZK60.Exec (Fp2)
open ZK60.Exec.Block (ZClaim ZPart fp2U)
open ZK60.B6b.TowerExec (TermJ canon)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open private oneSite dataPart termOf from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

structure SitePlan where
  ordinal : Nat
  data : List ZPart
  realMask : ZPart
  imagMask : ZPart

/-- The layout and legacy-mask checks at the front of `oneSite`. -/
def sitePlan (layout : SourceLayout) (claim : ZClaim) : Option SitePlan := do
  guard (canon claim.value)
  let n := claim.parts.length - 2
  let data := claim.parts.take n
  let main ← data.head?
  let [re, im] := claim.parts.drop n | none
  let log := main.logSize
  let tailLog := min log layout.legacyLog
  let column := if log < layout.legacyLog then main.offset % layout.legacyWidth else 0
  guard (layout.messageWords ≤ re.offset)
  let maskRow := (re.offset - layout.messageWords) / layout.legacyWidth
  let ordinal := maskRow / 2
  guard (maskRow % 2 = 0 ∧ ordinal < layout.count ∧ re.offset % layout.legacyWidth = column ∧
    im.offset = re.offset + layout.legacyWidth ∧ re.logSize = tailLog ∧ im.logSize = tailLog ∧
    main.point.length = log ∧ re.point = main.point.drop (log - tailLog) ∧ im.point = re.point ∧
    column + 2 ^ tailLog ≤ layout.legacyWidth ∧ re.coef ≠ Fp2.zero ∧ im.coef = re.coef.mul fp2U)
  guard (canon re.coef && data.all (fun p => decide (p.logSize = log ∧ p.point = main.point)))
  some ⟨ordinal, data, re, im⟩

/-- The two mask lanes are appended after the unchanged order of dyadic data terms. -/
def finishSite (g : SourceLayout) (value : Fp2) (plan : SitePlan) : Option (Nat × List TermJ × Fp2) := do
  let parts ← plan.data.mapM fun p => dataPart g p true
  let re := g.messageWords + 2 * plan.ordinal
  some (plan.ordinal, parts.flatten ++ [termOf g re 0 plan.realMask.coef none,
    termOf g (re + 1) 0 plan.imagMask.coef none], value)

theorem one_site_eq_plan (g : SourceLayout) (claim : ZClaim) :
    oneSite g claim = (sitePlan g claim).bind (finishSite g claim.value) := by
  unfold oneSite sitePlan finishSite
  rcases chosen : (claim.parts.take (claim.parts.length - 2)).head? with _ | main
  · simp [chosen, Option.bind_eq_bind]
  · rcases tail : claim.parts.drop (claim.parts.length - 2) with _ | ⟨re, _ | ⟨im, _ | ⟨extra, rest⟩⟩⟩ <;>
      simp [chosen, tail, Option.bind_assoc, Option.bind_eq_bind]

end ClaimSource

#print axioms ClaimSource.one_site_eq_plan
