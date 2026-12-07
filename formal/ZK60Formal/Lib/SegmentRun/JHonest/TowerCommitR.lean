/-
Tower completeness at any Merkle leaf rule, part 4: the honest tower commitment and its openings.

The only place the leaf enters an honest tower commitment is the column leaf of `commitRowsWith`. The privacy lane's
`LeafRuleProver.commitRowsWithR lr` has that leaf generic (`LeafRuleExec.colLeafR lr`); this file proves for it what
`ProverCommit` and `TowerColumn` prove at the v1 leaf:

* `commitRowsWithR_v1`, **`commitRowsWithR_v2`**, **`authenticateR_v2`**: at `lrV1` the twin is the v1 commitment; at
  `lrV2` it is the D109 single-query salted commitment `ProverCommitSalted.commitRowsWithS` and its column check is
  `authenticateSalted` (definitional);
* `commitRowsWith_totalR`: every row set passing the public layout checks commits, at any leaf rule;
* `committed_column_verifiesR`: every opening of a committed tree authenticates under the same rule;
* `commitRowsWith_rowsR`, **`honest_openingR`**: an honest opening exists at every position of the domain,
  authenticates, and carries the encoded physical lanes;
* `honest_opening_salted`: the v2 instance over `commitRowsWithS` and `authenticateSalted`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerColumn
import ZK60Formal.Lib.SegmentRun.JHonest.ProverCommitSalted
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleProver

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.TowerCommitR

open ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.ProverCommitSalted (commitRowsWithS authenticateSalted)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV1 lrV2 colLeafR authenticateR verifyColumnR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (commitRowsWithR commitRowsR)
open private vget wantMask treeLevels physical_ok last_level siblingAt path_of_tree read_canon encoded_canon
  from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 1. The two instances -/

/-- At `lrV1` the twin is the v1 commitment. -/
theorem commitRowsWithR_v1 (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ) (src : SourceRows)
    (salts : ℕ → Dig) : commitRowsWithR lrV1 H tags s uWords src salts = commitRowsWith H tags s uWords src salts :=
  rfl

/-- **At `lrV2` the twin is the D109 single-query salted commitment.** -/
theorem commitRowsWithR_v2 (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ) (src : SourceRows)
    (salts : ℕ → Dig) : commitRowsWithR lrV2 H tags s uWords src salts = commitRowsWithS H tags s uWords src salts :=
  rfl

/-- **At `lrV2` the column check is the D109 `authenticateSalted`.** -/
theorem authenticateR_v2 (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) :
    authenticateR lrV2 H tags s root pos c = authenticateSalted H tags s root pos c := rfl

/-! ## 2. Totality and authentication at any leaf rule -/

/-- Every row set that passes the producer's public layout checks has a commitment, at any leaf rule. -/
theorem commitRowsWith_totalR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp)
    (uWords : ℕ) (src : SourceRows) (salts : ℕ → Dig)
    (ok : sourceRowsOkWith s uWords src = true)
    (huw : s.role ∈ [Role.h, .joint, .w2, .w3] → uWords ≤ s.width) :
    ∃ o, commitRowsWithR lr H tags s uWords src salts = some o ∧ o.shape = s ∧ o.salts = salts := by
  have hmask : wantMask s = true → uWords ≤ s.width := by
    intro h
    apply huw
    cases hs : s.role <;> simp_all [wantMask]
  have hspec := ok
  simp only [sourceRowsOkWith, Bool.and_eq_true, decide_eq_true_eq] at hspec
  obtain ⟨⟨⟨⟨_, _, _, _, _, _, _, hd, hp, hu⟩, _⟩, _⟩, _⟩ := hspec
  have phys := physical_ok s uWords src hd hp (fun h => by simpa [h] using hu) hmask
  have mg : (!wantMask s || decide (uWords ≤ s.width)) = true := by
    cases hm : wantMask s <;> simp_all
  let physRows := physicalRows s uWords src
  let enc := physRows.map (fun r => encodeCoeffRow s r.1 r.2)
  let tag := tags s.role
  let nodes := ((List.range s.domain).map fun i =>
    colLeafR lr H tag (enc.map (fun row => vget row i)) (salts i)).toArray
  let node := fun a b => H ((merkleEnc tag).nodeQ a b)
  obtain ⟨top, ht, hs⟩ := last_level node (salts 0) s.codeLog nodes (by simp [nodes, Shp.domain])
  have hi : 0 < top.size := by omega
  have hroot : ((treeLevels node (salts 0) s.codeLog nodes).getLast?.bind fun xs => xs[0]?) = some top[0] := by
    rw [ht]; exact Array.getElem?_eq_getElem hi
  refine ⟨⟨s, top[0], enc, salts, treeLevels node (salts 0) s.codeLog nodes⟩, ?_, rfl, rfl⟩
  unfold commitRowsWithR
  simp only [ok, mg, phys.1, phys.2, true_and, guard_true, pure_bind]
  change (do
    let root ← (treeLevels node (salts 0) s.codeLog nodes).getLast?.bind fun xs => xs[0]?
    pure (OracleData.mk s root enc salts (treeLevels node (salts 0) s.codeLog nodes))) = _
  rw [hroot]; rfl

/-- Every position lookup on a committed tree produces the salted column and a path that authenticates under the
same leaf rule. -/
theorem committed_column_verifiesR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ)
    (src : SourceRows) (salts : ℕ → Dig) (o : OracleData) (pos : ℕ)
    (hc : commitRowsWithR lr H tags s uWords src salts = some o) (hpos : pos < s.domain) :
    ∃ col, opening o pos = some col ∧ col.salt = salts pos ∧
      authenticateR lr H tags s o.root pos col = true := by
  let phys := physicalRows s uWords src
  let enc := phys.map fun r => encodeCoeffRow s r.1 r.2
  let vals := fun j => enc.map fun row => vget row j
  let tag := tags s.role
  let leaf := fun j => colLeafR lr H tag (vals j) (salts j)
  let nodes := ((List.range s.domain).map leaf).toArray
  let levels := treeLevels (hashPair H tag) (salts 0) s.codeLog nodes
  have hn : nodes.size = 2 ^ s.codeLog := by simp [nodes, Shp.domain]
  obtain ⟨root, path, hr, hp, hlen, hroot⟩ := path_of_tree H tag (salts 0) pos s.codeLog 0 nodes hn
    (by simpa [nodes] using hpos)
  have hleaf : nodes[pos]?.getD (salts 0) = leaf pos := by simp [nodes, hpos]
  simp only [pow_zero, Nat.div_one, hleaf] at hroot
  unfold commitRowsWithR at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨_, _, _, hphys, x, hr', ho⟩ := hc
  have hpc : phys.length = s.lanes := by
    by_contra h
    change ¬ (physicalRows s uWords src).length = s.lanes at h
    simp [guard, h] at hphys
  have hx : x = root := Option.some.inj ((Option.bind_eq_some_iff.mpr hr').symm.trans hr)
  subst x
  obtain rfl := Option.some.inj ho
  let c : Col := ⟨vals pos, salts pos, path⟩
  refine ⟨c, ?_, rfl, ?_⟩
  · change (do
      guard (pos < s.domain)
      let a ← ((levels.take s.codeLog).zipIdx).mapM (siblingAt pos)
      some (Col.mk (vals pos) (salts pos) a)) = some c
    simp [levels, hpos, hp, c]
  · have hvc : (vals pos).length = s.lanes := by simp [vals, enc, hpc]
    have hcanon : (vals pos).all (fun w => decide (w.v.toNat < P64.toNat)) = true := by
      apply List.all_eq_true.mpr
      intro w hw
      obtain ⟨arr, ha, rfl⟩ := List.mem_map.mp hw
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
      exact decide_eq_true (read_canon _ (encoded_canon _ _ _) _)
    change authenticateR lr H tags s root pos c = true
    simp only [authenticateR, c, hpos, hvc, hlen, hcanon, decide_true, Bool.and_self, Bool.true_and]
    simp only [verifyColumnR, verifyPath, hlen, hvc, decide_true, Bool.and_self, Bool.true_and, decide_eq_true_eq]
    exact hroot

/-- **The v2 instance of `committed_column_verifiesR`** is the privacy lane's statement over `commitRowsWithS` and
`authenticateSalted` (`ProverCommitSalted.committed_column_verifies_salted`). -/
theorem committed_column_verifies_v2 (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ)
    (src : SourceRows) (salts : ℕ → Dig) (o : OracleData) (pos : ℕ)
    (hc : commitRowsWithS H tags s uWords src salts = some o) (hpos : pos < s.domain) :
    ∃ col, ProverCommitSalted.openingS o pos = some col ∧ col.salt = salts pos ∧
      authenticateSalted H tags s o.root pos col = true :=
  committed_column_verifiesR lrV2 H tags s uWords src salts o pos hc hpos

/-! ## 3. What an honest opening carries -/

/-- An honest commitment's rows are the encoded physical lanes, at the requested shape, at any leaf rule. -/
theorem commitRowsWith_rowsR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ)
    (src : SourceRows) (salts : ℕ → Dig) (o : OracleData) (h : commitRowsWithR lr H tags s uWords src salts = some o) :
    o.rows = (physicalRows s uWords src).map (fun r => encodeCoeffRow s r.1 r.2) ∧ o.shape = s := by
  unfold commitRowsWithR at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, x, _, ho⟩ := h
  obtain rfl := Option.some.inj ho
  exact ⟨rfl, rfl⟩

/-- **An honest opening at any leaf rule**: it exists at every position of the domain, authenticates against the root
under the same rule, and its words are the encoded physical lanes at the position. -/
theorem honest_openingR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ)
    (src : SourceRows) (salts : ℕ → Dig) (o : OracleData) (pos : ℕ)
    (hc : commitRowsWithR lr H tags s uWords src salts = some o) (hpos : pos < s.domain) :
    ∃ col, opening o pos = some col ∧ authenticateR lr H tags s o.root pos col = true ∧
      col.words = (physicalRows s uWords src).map (fun r => (encodeCoeffRow s r.1 r.2)[pos]?.getD Fp.zero) := by
  obtain ⟨col, ho, -, ha⟩ := committed_column_verifiesR lr H tags s uWords src salts o pos hc hpos
  refine ⟨col, ho, ha, ?_⟩
  rw [TowerColumn.opening_words o pos col ho, (commitRowsWith_rowsR lr H tags s uWords src salts o hc).1, List.map_map]
  rfl

/-- **The v2 instance**: an honest opening of the D109 single-query salted commitment authenticates under
`authenticateSalted`. -/
theorem honest_opening_salted (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ)
    (src : SourceRows) (salts : ℕ → Dig) (o : OracleData) (pos : ℕ)
    (hc : commitRowsWithS H tags s uWords src salts = some o) (hpos : pos < s.domain) :
    ∃ col, opening o pos = some col ∧ authenticateSalted H tags s o.root pos col = true ∧
      col.words = (physicalRows s uWords src).map (fun r => (encodeCoeffRow s r.1 r.2)[pos]?.getD Fp.zero) :=
  honest_openingR lrV2 H tags s uWords src salts o pos hc hpos

/-! ## 4. Non-vacuity: a concrete v2 commitment and its opening -/

private def fxDig (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def fxH (q : HIn) : Dig :=
  let k : UInt8 := match q.key with | some d => d.toList.headD 0 | none => 0
  fxDig (k * 5 + q.msg.headD 0 * 7 + q.msg[32]?.getD 0 * 31 + UInt8.ofNat q.msg.length * 11)
private def fxToy : Shp := ⟨.a, 1, 2, 1, 1, 3⟩
private def fxWords : SourceRows := ⟨[Fp2.fromBase (Fp.new 3), Fp2.fromBase (Fp.new 5)], [Fp2.fromBase (Fp.new 7)], []⟩
private def fxTags : Role → MTag := fun _ => ⟨some (fxDig 1), some (fxDig 2), some (fxDig 3)⟩

/-- A concrete v2 commitment exists (its layout passes) and its opening at position 3 authenticates. -/
theorem fx_v2_opening :
    ∃ o col, commitRowsWithR lrV2 fxH fxTags fxToy fxToy.maskWords fxWords (fun i => fxDig (UInt8.ofNat (i + 1))) =
      some o ∧ opening o 3 = some col ∧ authenticateR lrV2 fxH fxTags fxToy o.root 3 col = true := by
  obtain ⟨o, ho, -, -⟩ := commitRowsWith_totalR lrV2 fxH fxTags fxToy fxToy.maskWords fxWords
    (fun i => fxDig (UInt8.ofNat (i + 1))) (by decide +kernel) (by decide)
  obtain ⟨col, hcol, ha, -⟩ := honest_openingR lrV2 fxH fxTags fxToy fxToy.maskWords fxWords _ o 3 ho (by decide)
  exact ⟨o, col, ho, hcol, ha⟩

/-- Non-vacuity: a concrete v2 commitment and its authenticated opening at position `3`; failure control: the same
commitment refuses an opening at its domain size (past the bound). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises pos := pos = 3
  honestAccepts pos :=
    ∃ o col, commitRowsWithR lrV2 fxH fxTags fxToy fxToy.maskWords fxWords (fun i => fxDig (UInt8.ofNat (i + 1))) =
      some o ∧ opening o pos = some col ∧ authenticateR lrV2 fxH fxTags fxToy o.root pos col = true ∧
      opening o o.shape.domain = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  obtain ⟨o, col, ho, hcol, ha⟩ := fx_v2_opening
  refine ⟨(3 : ℕ), rfl, o, col, ho, hcol, ha, ?_⟩
  simp [opening]

end ZK60.Lib.SegmentRun.JHonest.TowerCommitR
