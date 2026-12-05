/-
Executable final census projection at the installed single-plane
geometry. The verified one-part split lets the sender compute the same
SiteJ list without evaluating the generic noncomputable chunk search.
-/
import ZK60Formal.JRunWide
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.WideExec

open ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (SiteJ)

def censusIsIndexed (c : Census) : Bool :=
  c.zipIdx.all fun q => decide (SiteClaimOk q.2 q.1.1 q.1.2)

theorem censusIsIndexed_iff (c : Census) : censusIsIndexed c = true ↔ CensusInv c := by
  simp only [censusIsIndexed, List.all_eq_true, decide_eq_true_eq, CensusInv]
  constructor
  · intro h j hj
    apply h (c[j], j)
    exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)
  · intro h q hq
    obtain ⟨x, j⟩ := q
    have he := List.mem_zipIdx_iff_getElem?.mp hq
    have hj : j < c.length := by
      by_contra! hn
      rw [List.getElem?_eq_none_iff.mpr hn] at he
      cases he
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at he
    cases he
    exact h j hj

/-- The data term, then the real and imaginary mask words. Even in the
single-plane case the term's `Some` point is kept distinct from the
mask terms' `none`. Multiplying by one matches `splitJ_one` exactly. -/
def projectSite (x : ℕ × TermClaim) : SiteJ :=
  { layoutOk := true, kind := some x.1, value := fromW2 x.2.value,
    terms := [termJ (wideOffset x.1 x.2) x.2.logSize ((fromW2 x.2.coef).mul Fp2.one) (some (x.2.point.map fromW2)),
      termJ (maskPair x.1).1 0 (fromW2 x.2.mask) none,
      termJ (maskPair x.1).2 0 ((fromW2 x.2.mask).mul fp2U) none] }

def projectWide (c : Census) : Option (List SiteJ) :=
  if c.length = sites ∧ censusIsIndexed c = true then some (c.map projectSite) else none

/-- On an accepted census, the executable projection is the verifier's
original generic projection, not a separately asserted translation. -/
theorem projectWide_verifier (c : Census) (hLen : c.length = sites) (hInv : CensusInv c) :
    projectWide c = jEvalClaims c := by
  have hw : WideOk c := wideOk_of_inv c hLen hInv
  have hi : censusIsIndexed c = true := (censusIsIndexed_iff c).mpr hInv
  simp only [projectWide, hLen, hi, and_self, ↓reduceIte, jEvalClaims, hw, Option.some.injEq, evalClaimsJ]
  apply List.map_congr_left
  intro x hx
  obtain ⟨hal, hlog⟩ := inv_aligned c hInv x hx
  simp [projectSite, siteOfRec, splitJ_one _ _ _ _ hal hlog]

/-- Any successful projection therefore supplies the verifier's claims. -/
theorem projectWide_accept (c : Census) (w : List SiteJ) (h : projectWide c = some w) : jEvalClaims c = some w := by
  unfold projectWide at h
  split at h
  · rename_i hOk
    rw [← projectWide_verifier c hOk.1 ((censusIsIndexed_iff c).mp hOk.2)]
    simpa only [projectWide, ite_eq_left hOk] using h
  · cases h

private def censusFixture : Census :=
  (List.range sites).map fun i => (i, ⟨0, 0, (1, 0), [], (2, 0), (3, 0)⟩)

private def fixtureRead (flip : Bool) : Option (ℕ × Option ℕ × List (ℕ × ℕ × Bool)) := do
  let c := if flip then censusFixture.reverse else censusFixture
  let w ← projectWide c
  let x ← w[53]?
  some (w.length, x.kind, x.terms.map fun m => (m.row, m.column, m.point.isSome))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem wideProjection_fixture : fixtureRead false = some (54, some 53, [(26, 0, true), (27, 106, false), (27, 107, false)]) ∧
    fixtureRead true = none := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises x := x = false
  honestAccepts x := fixtureRead x = some (54, some 53, [(26, 0, true), (27, 106, false), (27, 107, false)])

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨false, rfl, wideProjection_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.WideExec
