import ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

namespace ClaimBind

open ZK60.Exec
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.BlockSources (shieldA shieldH)

abbrev EvaluatedClaim := List TermJ × Fp2
abbrev OrderedPublication := (Nat × EvaluatedClaim) × Fp2

def publications (base : Nat) (claims : List EvaluatedClaim) (draws : List Fp2) : List OrderedPublication :=
  (claims.map fun claim => (base, claim)).zip draws

def publicationValid (allowZero : Bool) (p : OrderedPublication) : Bool :=
  canon p.1.2.2 && canon p.2 && (allowZero || !p.2.isZero)

def weightedTerms (p : OrderedPublication) : List WTerm :=
  claimTerms p.1.1 p.2 p.1.2.1

def addWeightedValue (target : Fp2) (p : OrderedPublication) : Fp2 :=
  target.add (p.2.mul p.1.2.2)

theorem claim_batch_publications (k width aRows : Nat) (allowZero : Bool)
    (a h : List EvaluatedClaim) (aDraws hDraws : List Fp2)
    (aLength : a.length = aDraws.length) (hLength : h.length = hDraws.length) :
    claimBatch k width allowZero [(0, a), (aRows, h)] (aDraws ++ hDraws) = (do
      guard (1 + 2 * k ≤ width)
      let ordered := publications 0 a aDraws ++ publications aRows h hDraws
      guard (ordered.all (publicationValid allowZero))
      let terms := ordered.flatMap weightedTerms
      guard (terms.all WTerm.ok)
      some (ordered.foldl addWeightedValue Fp2.zero, terms)) := by
  have zipA : (a.map fun claim => ((0 : Nat), claim)).length = aDraws.length := by simpa using aLength
  unfold claimBatch
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_map,
    aLength, hLength, List.zip_append zipA, publications]
  rfl

theorem two_groups_fold (a h : List OrderedPublication) (target : Fp2) :
    (a ++ h).foldl addWeightedValue target = h.foldl addWeightedValue (a.foldl addWeightedValue target) :=
  List.foldl_append

theorem installed_dimensions :
    shieldA.rows = 36 ∧ shieldH.rows = 40 ∧
      shieldA.rows + shieldH.rows = 76 ∧ (shieldA.rows + shieldH.rows).nextPowerOfTwo = 128 ∧
      Nat.log2 (128 : Nat) = 7 ∧ shieldA.width = 1048576 := by
  have extent : Nat.nextPowerOfTwo 76 = 128 := by
    refine Nat.nextPowerOfTwo_eq_iff.mpr ⟨by decide, ⟨7, by decide⟩, ?_⟩
    intro k beyond power
    obtain ⟨exponent, rfl⟩ := power
    have atLeast : 7 ≤ exponent := by
      by_contra h
      have smaller : 2 ^ exponent ≤ (2 : Nat) ^ 6 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) atLeast
  exact ⟨by decide, by decide, by decide, extent, by decide, by decide⟩

end ClaimBind

#print axioms ClaimBind.claim_batch_publications
#print axioms ClaimBind.installed_dimensions
