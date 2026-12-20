import TowerFirstAtSource

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option maxRecDepth 128

namespace TowerFold

open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (BlockSrc TermJ WTerm claimBatch claimTerms)
open private TowerTerm.keyFits from TowerTermRun

/-- The source term stays inside its message row and its optional evaluation point has the recorded arity. -/
def SourceTermsFit (src : BlockSrc) : Prop :=
  ∀ claim ∈ src.a ++ src.h, ∀ term ∈ claim.1,
    term.column + 2 ^ term.log ≤ 1048576 ∧
      ∀ point, term.point = some point → point.length = term.log ∧ ∀ x ∈ point, x.Canon

private theorem fits_weighted_term (term : TermJ) (base : Nat) (draw : Fp2)
    (span : term.column + 2 ^ term.log ≤ 1048576)
    (pointFit : ∀ point, term.point = some point → point.length = term.log ∧ ∀ x ∈ point, x.Canon) :
    let weighted : WTerm := (base + term.row, term.column, term.log, term.point, draw.mul term.coef)
    TowerTerm.keyFits 1048576 (TowerTerm.weightedWord weighted).1 ∧
      TowerTerm.keyCanon (TowerTerm.weightedWord weighted).1 := by
  change (term.column + 2 ^ term.log ≤ 1048576 ∧
    (match term.point with | none => True | some p => 2 ^ term.log = 2 ^ p.length)) ∧
    (match term.point with | none => True | some p => ∀ x ∈ p, x.Canon)
  cases chosen : term.point with
  | none => exact ⟨⟨span, trivial⟩, trivial⟩
  | some point =>
    obtain ⟨pointLen, canonical⟩ := pointFit point chosen
    exact ⟨⟨span, congrArg (2 ^ ·) pointLen.symm⟩, canonical⟩

theorem source_batch_term_facts (src : BlockSrc) (weights : List Fp2) (ready : SourceTermsFit src)
    (target : Fp2) (weighted : List WTerm) (accepted : sourceBatch src weights = some (target, weighted)) :
    ∀ t ∈ weighted, TowerTerm.keyFits 1048576 (TowerTerm.weightedWord t).1 ∧
      TowerTerm.keyCanon (TowerTerm.weightedWord t).1 := by
  simp only [sourceBatch, Option.bind_eq_bind] at accepted
  obtain ⟨_, _, sourceChecked⟩ := Option.bind_eq_some_iff.mp accepted
  let groups := [(0, src.a), (36, src.h)]
  let claims := groups.flatMap fun g => g.2.map fun c => (g.1, c)
  let pairs := claims.zip weights
  let terms := pairs.flatMap fun p => claimTerms p.1.1 p.2 p.1.2.1
  change (claimBatch 7 1048576 true groups weights) = some (target, weighted) at sourceChecked
  simp only [claimBatch, Option.bind_eq_bind] at sourceChecked
  obtain ⟨_, _, widthChecked⟩ := Option.bind_eq_some_iff.mp sourceChecked
  obtain ⟨_, _, pairsChecked⟩ := Option.bind_eq_some_iff.mp widthChecked
  obtain ⟨_, _, valuesChecked⟩ := Option.bind_eq_some_iff.mp pairsChecked
  obtain ⟨_, _, selected⟩ := Option.bind_eq_some_iff.mp valuesChecked
  have termList : terms = weighted :=
    congrArg Prod.snd (Option.some.inj selected)
  intro item included
  rw [← termList] at included
  obtain ⟨pair, hPair, weightedTerm⟩ := List.mem_flatMap.mp included
  obtain ⟨term, hTerm, rfl⟩ := List.mem_map.mp weightedTerm
  have hClaim : pair.1 ∈ claims := (List.of_mem_zip hPair).1
  obtain ⟨group, hGroup, present⟩ := List.mem_flatMap.mp hClaim
  obtain ⟨claim, hClaim, position⟩ := List.mem_map.mp present
  have sameClaim : claim = pair.1.2 := congrArg Prod.snd position
  have contained : group.2 = src.a ∨ group.2 = src.h := by
    simpa [groups] using (List.mem_map_of_mem (f := Prod.snd) hGroup)
  have fromSource : claim ∈ src.a ++ src.h := by
    rcases contained with h | h
    · exact List.mem_append_left _ (h ▸ hClaim)
    · exact List.mem_append_right _ (h ▸ hClaim)
  obtain ⟨width, pointFit⟩ := ready claim fromSource term (by simpa only [sameClaim] using hTerm)
  exact fits_weighted_term term pair.1.1 pair.2 width pointFit

#print axioms source_batch_term_facts

end TowerFold
