/-
Item 5 of the J8 lane record, joint part (FINDING 11 ruling (a)), site piece: **a census whose records are true of the
filled joint source gives true, well-formed joint tower claims**. Leaf-independent: the joint commitment enters only
through `src.source.data = filled.map fromBase` (`jointCommit_data`).

* `jointCommit_data`: the installed joint commitment holds the filled words, lifted;
* `dataTerm_sum`, `maskTerm_sum`: a projected site's data term (a span with a point) and mask terms (one word, no
  point) collect, on any cell reading, `coef·Σ_j eq(pt, j)·y(P + j)` and `coef·y(P)`;
* **`site_sum`**: the three projected terms of a record that is true of `y` (`JointRecTrueJ.RecTrueJ`) collect its
  value;
* `fillD_toK`, **`site_dotJ`**: in the field words, `initialWeights` of a projected site's unit-draw terms on J's
  source shape succeeds and its dot product with the lifted filled source is the site's value;
* **`census_towerTrue`**: a full census (`54` records, `CensusInv`) whose records are all true of the filled source
  gives `TowerClaimsTrue` on J's source for its projected sites;
* **`census_sitesWF`**: a full census gives `SitesWellFormed (jointCfgJ P)` of its projected sites (no truth needed).

Premises: the census's length and `CensusInv` (both carried by the run invariant) and the record truth (carried by the
`StateReady` twin of the restated chain, FINDING 11). No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a point-free one-word term at word `n` reads `y(n)` (the indicator of `n`
gives `1`); failure control: the indicator of `n + 1` gives `0`, not `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.JointRecTrueJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkDotJ
import ZK60Formal.Lib.SegmentRun.JHonest.HonestTowerInputK
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.JointSiteTrueJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.ProtocolClassify (shdP_U shdP_hU)
open ZK60.B6b.TowerExec (termAmt WTerm TermJ SiteJ Role canon canon_iff claimTerms dot)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.JointRecTrueJ (RecTrueJ evJ fillX getD_mapK)
open ZK60.Lib.SegmentRun.JHonest.TowerDense (termSum)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK
open ZK60.Lib.SegmentRun.JHonest.WideExec (projectSite projectWide)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (eqP)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (rawTerms)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open Finset

/-! ## 1. The joint commitment -/

/-- **The installed joint commitment holds the filled words**, lifted to `Fp2`. -/
theorem jointCommit_data (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (coin : TowerBackend.JointSample) (filled : List Fp) (src : ProverTower.Committed)
    (h : TowerBackend.jointCommit H tags key nttLog coin filled = some src) :
    src.source.data = filled.map Fp2.fromBase := by
  unfold TowerBackend.jointCommit ProverTower.commitJointSource ProverTower.commitSource at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨o, -, rfl⟩ := h
  rfl

/-! ## 2. The projected terms -/

section K

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- A data term at physical word `P` (span `2^log` inside its row, a point of `log` canonical coordinates) collects
`coef·Σ_j eq(pt, j)·y(P + j)`. -/
theorem dataTerm_sum (y : ℕ → K) (P log : ℕ) (c : Fp2) (pt : List Fp2) (hlen : pt.length = log)
    (hpc : ∀ x ∈ pt, x.Canon) :
    termSum U width y (P / width, P % width, log, some pt, c) =
      c.toK U * ∑ j ∈ range (2 ^ log), eqP (fun i => (pt.getD i Fp2.zero).toK U) log j * y (P + j) := by
  unfold termSum
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [ZK60.Lib.SegmentRun.JTowerSound.FirstW.termAmt_toK U hU (P % width + j) _
    (by simp [ZK60.B6b.TowerExec.WTerm.ok, hlen]) (fun q hq => by cases hq; exact hpc),
    if_pos (show P % width ≤ P % width + j ∧ P % width + j < P % width + 2 ^ log from ⟨Nat.le_add_right _ _, by omega⟩)]
  dsimp only
  rw [Nat.add_sub_cancel_left, ← Nat.add_assoc, Nat.div_add_mod']
  ring

/-- A point-free one-word term at physical word `P` collects `coef·y(P)`. -/
theorem maskTerm_sum (y : ℕ → K) (P : ℕ) (c : Fp2) :
    termSum U width y (P / width, P % width, 0, none, c) = c.toK U * y P := by
  unfold termSum termAmt
  dsimp only
  rw [pow_zero, sum_range_one, Nat.add_zero, if_pos (by omega), Nat.div_add_mod']

theorem wideOffset_mod (x : ℕ × TermClaim) (hlt : x.2.offset < width) :
    wideOffset x.1 x.2 % width = x.2.offset := by
  unfold wideOffset
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

include hU in
/-- **The projected terms of a true record collect its value**: on a cell reading `y` of which the record is true,
the data term and the two mask terms of `projectSite x` sum to the record's value. -/
theorem site_sum (y : ℕ → K) (x : ℕ × TermClaim) (hpl : x.2.point.length = x.2.logSize)
    (hpc : ∀ a ∈ x.2.point.map fromW2, a.Canon) (hT : RecTrueJ U y x) :
    ((rawTerms 0 (projectSite x).terms).map (termSum U width y)).sum = (fromW2 x.2.value).toK U := by
  have hd := dataTerm_sum U hU y (wideOffset x.1 x.2) x.2.logSize ((fromW2 x.2.coef).mul Fp2.one)
    (x.2.point.map fromW2) (by rw [List.length_map, hpl]) hpc
  have hm1 := maskTerm_sum U y (maskPair x.1).1 (fromW2 x.2.mask)
  have hm2 := maskTerm_sum U y (maskPair x.1).2 ((fromW2 x.2.mask).mul fp2U)
  unfold RecTrueJ at hT
  rw [hT]
  simp only [projectSite, rawTerms, termJ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.zero_add]
  rw [hd, hm1, hm2, Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_one,
    ZK60.Lib.SegmentRun.JHonest.PlaneTermJ.fp2U_toK_PT U]
  unfold evJ
  have hfun : (fun j => (((x.2.point.map fromW2).map (Fp2.toK U)).getD j 0)) =
      fun j => ((x.2.point.map fromW2).getD j Fp2.zero).toK U := funext fun j => getD_mapK U _ j
  rw [hfun]
  ring

end K

/-! ## 3. In the field words, on J's source shape -/

theorem jSrc_dims : OutWire.shield3bOutJointGeo.src.rows = logicalRows ∧ OutWire.shield3bOutJointGeo.src.width = width :=
  ⟨rfl, rfl⟩

/-- The lifted filled source's words, in `K`, are `fillX`. -/
theorem fillD_toK {K : Type} [Field K] [Algebra GF K] (U : K) (prep : PreparedPairSource)
    (fill : Fin pairFillerCount → Fp) (n : ℕ) :
    (((prep.filled fill).map Fp2.fromBase).getD n Fp2.zero).toK U = fillX (K := K) prep fill n := by
  unfold fillX
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (prep.filled fill)[n]? with
  | none => simp [ZK60.B6b.TowerExec.toK_zero, Fp.zero, Fp.toGF]
  | some v => simp [Fp2.toK_fromBase]

/-- **The packed dot product of a true projected site is its value**: on J's source shape, with the projected terms
inside the shape, `initialWeights` of the site's unit-draw terms succeeds and its dot product with the lifted filled
source is the site's (canonical) value. -/
theorem site_dotJ (prep : PreparedPairSource) (fill : Fin pairFillerCount → Fp) (x : ℕ × TermClaim)
    (hpl : x.2.point.length = x.2.logSize) (hpc : ∀ a ∈ x.2.point.map fromW2, a.Canon)
    (hT : RecTrueJ shdP_U (fillX prep fill) x)
    (hb : ∀ m ∈ (projectSite x).terms,
      m.row < OutWire.shield3bOutJointGeo.src.rows ∧ m.column + 2 ^ m.log ≤ OutWire.shield3bOutJointGeo.src.width)
    (hvC : (projectSite x).value.Canon) :
    ∃ w, ProverTower.initialWeights OutWire.shield3bOutJointGeo.src (claimTerms 0 Fp2.one (projectSite x).terms) =
        some w ∧ dot w ((prep.filled fill).map Fp2.fromBase) = (projectSite x).value := by
  set s := OutWire.shield3bOutJointGeo.src
  set D := (prep.filled fill).map Fp2.fromBase
  set ts := (projectSite x).terms
  have hb' : ∀ t ∈ claimTerms 0 Fp2.one ts, t.1 < s.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ s.width := by
    intro t ht
    unfold claimTerms at ht
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    obtain ⟨h1, h2⟩ := hb m hm
    exact ⟨by dsimp only; omega, h2⟩
  obtain ⟨w, hw⟩ := BlkDotJ.initialWeights_some s _ hb'
  have hts : ∀ t ∈ claimTerms 0 Fp2.one ts, t.2.2.2.2.Canon := by
    intro t ht
    unfold claimTerms at ht
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp ht
    exact Fp2.canon_mul _ _
  obtain ⟨hwl, -, hdk⟩ := TowerDense.dotK_initialWeights shdP_U s _ w hw hts
    (fun n => (D.getD n Fp2.zero).toK shdP_U)
  have hyX : (fun n => (D.getD n Fp2.zero).toK shdP_U) = fillX prep fill :=
    funext fun n => fillD_toK shdP_U prep fill n
  have hsum := site_sum shdP_U shdP_hU (fun n => (D.getD n Fp2.zero).toK shdP_U) x hpl hpc (by rw [hyX]; exact hT)
  refine ⟨w, hw, ?_⟩
  have hDl : D.length = s.rows * s.width := by
    have hf := prep.filled_length fill
    rw [List.length_map, hf, jSrc_dims.1, jSrc_dims.2, ZK60.J.planes_eq, ZK60.J.logicalRows_eq]
    ring
  obtain ⟨hdot, hdc⟩ := ZK60.B6b.TowerExec.toK_dot shdP_U shdP_hU w D (by rw [hwl, hDl])
  apply Fp2.toK_injective shdP_U shdP_hU hdc hvC
  have hmap : (claimTerms 0 Fp2.one ts).map (termSum shdP_U s.width (fun n => (D.getD n Fp2.zero).toK shdP_U)) =
      (rawTerms 0 ts).map (termSum shdP_U width (fun n => (D.getD n Fp2.zero).toK shdP_U)) := by
    rw [BlkDotJ.claimTerms_one, List.map_map, jSrc_dims.2]
    exact List.map_congr_left fun t _ => BlkDotJ.termSum_scaleOne shdP_U shdP_hU width _ t
  rw [hdot, show (projectSite x).value = fromW2 x.2.value from rfl, ← hsum, ← hmap, ← hdk]
  rfl

/-! ## 4. The whole census -/

theorem projectWide_some (c : Census) (hlen : c.length = sites) (hinv : CensusInv c) :
    projectWide c = some (c.map projectSite) := by
  have hidx : WideExec.censusIsIndexed c = true := (WideExec.censusIsIndexed_iff c).mpr hinv
  simp [projectWide, hlen, hidx]

/-- The facts of the `j`-th projected site of a full census. -/
theorem site_facts (c : Census) (hlen : c.length = sites) (hinv : CensusInv c) (j : ℕ) (hj : j < c.length) :
    (projectSite c[j]).layoutOk = true ∧ (projectSite c[j]).kind = some j ∧
      canon (projectSite c[j]).value = true ∧
      (∀ m ∈ (projectSite c[j]).terms, m.row < OutWire.shield3bOutJointGeo.src.rows ∧
        m.column + 2 ^ m.log ≤ OutWire.shield3bOutJointGeo.src.width ∧
        (∀ pt, m.point = some pt → pt.length = m.log ∧ ∀ x ∈ pt, x.Canon)) ∧
      (c[j]).2.point.length = (c[j]).2.logSize ∧ (∀ a ∈ (c[j]).2.point.map fromW2, a.Canon) ∧
      (c[j]).2.offset < width := by
  obtain ⟨-, hall⟩ := ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov.projectWide_terms_ok c (c.map projectSite)
    (projectWide_some c hlen hinv)
  have hmem : (projectSite c[j], j) ∈ (c.map projectSite).zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    rw [List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  obtain ⟨hlay, hkind, hval, -, hterms⟩ := hall _ hmem
  obtain ⟨⟨h2w, -, -, hcol, hptlen, -, -, -, -, -⟩, -⟩ := hinv j hj
  have hpos : 0 < 2 ^ (c[j]).2.logSize := Nat.two_pow_pos _
  have hdat : ∀ a ∈ (c[j]).2.point.map fromW2, a.Canon := by
    have hm := hterms _ (List.mem_cons_self (l := (projectSite c[j]).terms.tail))
    have hp := (hm.2.2.1 ((c[j]).2.point.map fromW2) rfl).2
    exact hp
  refine ⟨hlay, hkind, hval, fun m hm => ⟨(hterms m hm).1, (hterms m hm).2.1, (hterms m hm).2.2.1⟩, hptlen, hdat,
    by omega⟩

/-- **A full census whose records are true of the filled source gives true joint tower claims** on J's source. -/
theorem census_towerTrue (c : Census) (hlen : c.length = sites) (hinv : CensusInv c) (prep : PreparedPairSource)
    (fill : Fin pairFillerCount → Fp) (hT : ∀ x ∈ c, RecTrueJ shdP_U (fillX prep fill) x) :
    TowerClaimsTrue OutWire.shield3bOutJointGeo.src ((prep.filled fill).map Fp2.fromBase) 0
      ((c.map projectSite).map fun s => (s.terms, s.value)) := by
  intro cl hcl
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hcl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hst
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨-, -, hval, hterms, hpl, hpc, -⟩ := site_facts c hlen hinv j hj
  exact site_dotJ prep fill c[j] hpl hpc (hT _ hx) (fun m hm => ⟨(hterms m hm).1, (hterms m hm).2.1⟩)
    ((canon_iff _).mp hval)

/-- **A full census gives well-formed joint sites** (count, layout, ordinal kinds, well-formed claims). -/
theorem census_sitesWF (P : NativeWiring.ShieldInstance) (c : Census) (hlen : c.length = sites)
    (hinv : CensusInv c) : SitesWellFormed (jointCfgJ P) (c.map projectSite) := by
  have hne : c.map projectSite ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_map, hlen] at this
    exact absurd this (by decide)
  refine ⟨hne, by rw [List.length_map, hlen]; rfl, fun o ho => ?_, ?_⟩
  · rw [List.length_map] at ho
    obtain ⟨hlay, hkind, -⟩ := site_facts c hlen hinv o ho
    rw [List.getElem_map]
    exact ⟨hlay, hkind⟩
  · intro cl hcl
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hcl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hst
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨-, -, hval, hterms, -⟩ := site_facts c hlen hinv j hj
    refine ⟨hval, fun m hm => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hterms m hm
    exact ⟨by rw [Nat.zero_add]; exact h1, h2, fun pt hpt => ⟨(h3 pt hpt).1, fun a ha => (canon_iff a).mpr ((h3 pt hpt).2 a ha)⟩⟩

/-! ## Non-vacuity -/

/-- Witness: over `GF`, the point-free one-word term at word `n` reads the indicator of `n` as `1`; failure control:
it reads the indicator of `n + 1` as `0`, not `1`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 5
  honestAccepts n :=
    termSum (K := GF) 0 width (fun i => if i = n then 1 else 0) (n / width, n % width, 0, none, Fp2.one) = 1 ∧
      termSum (K := GF) 0 width (fun i => if i = n + 1 then 1 else 0) (n / width, n % width, 0, none, Fp2.one) ≠ 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(5 : ℕ), rfl, ?_, ?_⟩
  · rw [maskTerm_sum, Fp2.toK_one]
    simp
  · rw [maskTerm_sum, Fp2.toK_one]
    simp

end ZK60.Lib.SegmentRun.JHonest.JointSiteTrueJ
