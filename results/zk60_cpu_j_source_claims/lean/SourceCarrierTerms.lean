import ClaimBatchInputs
import ZK60Formal.Lib.SegmentRun.JHonest.BlkTowerTrueJ

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace ClaimSource

open Aeneas Aeneas.Std slot_ir_eval
open ZK60.B6b.TowerExec (TermJ)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open SlotIrEval (toWord)

def SourceTermShape (g : SourceLayout) (term : TermJ) : Prop :=
  term.row < g.rows ∧ term.column + 2 ^ term.log ≤ g.width ∧
    ∀ point, term.point = some point → point.length = term.log

/-- Representation and optional-point length follow from the verified model term. -/
theorem prepared_term_fits (g : SourceLayout) (base : Usize) (term : batch_claims.ClaimTerm)
    (rowRoom : base.val + g.rows ≤ Usize.max) (logRoom : g.packedLog < Usize.numBits)
    (shape : SourceTermShape g (ClaimBind.sourceTerm term)) :
    ClaimBind.termFits base term ∧
      ∀ points, term.point = some points → points.length = term.log.val := by
  obtain ⟨row, span, arity⟩ := shape
  change term.row.val < g.rows at row
  change term.column.val + 2 ^ term.log.val ≤ 2 ^ g.packedLog at span
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · have logBound : term.log.val ≤ g.packedLog := by
      by_contra! above
      have powers := Nat.pow_lt_pow_right (a := 2) (by decide) above
      omega
    exact Nat.lt_of_le_of_lt logBound logRoom
  · intro points hasPoint
    have h : (ClaimBind.sourceTerm term).point = some (points.val.map toWord) := by
      simp [ClaimBind.sourceTerm, hasPoint]
    simpa only [List.length_map, ClaimBind.sourceTerm] using arity _ h

end ClaimSource

#print axioms ClaimSource.prepared_term_fits
