/-
Honest B6b source/switch commitments under the single-query salted-column leaf rule (profile J v2).

Mirror of `ProverCommit.lean` (`commitRowsWith`, `commitRows`, `opening`, totality, and opening verification) with the
two-step leaf `saltLeaf H tag (colDigest H tag col) (salts i)` replaced by the single query
`saltedColLeaf H tag (salts i) col = H ⟨tag.leaf, (salts i).toList ++ colBytes col⟩`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
import ZK60Formal.ExecMerkleSalted

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.ProverCommitSalted

open ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open private vget wantMask treeLevels physical_ok last_level siblingAt path_of_tree read_canon encoded_canon from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-- Single-query twin of `B6bTowerExec.authenticate`: checks domain position, lane count, path depth, canonical words,
and `verifyColumnSalted` under the role's tag. -/
def authenticateSalted (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) : Bool :=
  decide (pos < s.domain) && decide (c.words.length = s.lanes) && decide (c.path.length = s.codeLog)
    && c.words.all (fun w => decide (w.v.toNat < P64.toNat))
    && verifyColumnSalted H (tags s.role) s.codeLog s.lanes root pos c.words c.salt c.path

/-- Commit each encoded column in one salted leaf query `H ⟨tag.leaf, (salts i).toList ++ colBytes col⟩` and store the
Merkle levels for all later openings. Twin of `ProverCommit.commitRowsWith`. -/
def commitRowsWithS (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ) (source : SourceRows)
    (salts : ℕ → Dig) : Option OracleData := do
  guard (sourceRowsOkWith s uWords source = true ∧ (!wantMask s || decide (uWords ≤ s.width)) = true)
  let phys := physicalRows s uWords source
  guard (phys.length = s.lanes ∧ phys.all (fun r => decide (r.1.length = s.width ∧ r.2.length = s.pads)) = true)
  let enc := phys.map fun r => encodeCoeffRow s r.1 r.2
  let tag := tags s.role
  let nodes := ((List.range s.domain).map fun i =>
    saltedColLeaf H tag (salts i) (enc.map fun row => vget row i)).toArray
  let node := fun a b => H ((saltedMerkleEnc tag).nodeQ a b)
  let tree := treeLevels node (salts 0) s.codeLog nodes
  let root ← tree.getLast?.bind fun xs => xs[0]?
  some ⟨s, root, enc, salts, tree⟩

/-- Ordinary source commitment under the single-query salted-column leaf rule. Twin of `ProverCommit.commitRows`. -/
def commitRowsS (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (source : SourceRows) (salts : ℕ → Dig) :
    Option OracleData := commitRowsWithS H tags s s.maskWords source salts

/-- Position opening on a stored commitment tree (`OracleData` layout is unchanged). Twin of `ProverCommit.opening`. -/
def openingS (data : OracleData) (position : ℕ) : Option Col :=
  ProverCommit.opening data position

/-- Every row set that passes the producer's public layout checks has a single-query salted commitment. -/
theorem commitRowsWithS_total (H : HIn → Dig) (tags : Role → MTag) (s : Shp)
    (uWords : ℕ) (src : SourceRows) (salts : ℕ → Dig)
    (ok : sourceRowsOkWith s uWords src = true)
    (huw : s.role ∈ [Role.h, .joint, .w2, .w3] → uWords ≤ s.width) :
    ∃ o, commitRowsWithS H tags s uWords src salts = some o ∧ o.shape = s ∧ o.salts = salts := by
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
    saltedColLeaf H tag (salts i) (enc.map (fun row => vget row i))).toArray
  let node := fun a b => H ((saltedMerkleEnc tag).nodeQ a b)
  obtain ⟨top, ht, hs⟩ := last_level node (salts 0) s.codeLog nodes (by simp [nodes, Shp.domain])
  have hi : 0 < top.size := by omega
  have hroot : ((treeLevels node (salts 0) s.codeLog nodes).getLast?.bind fun xs => xs[0]?) = some top[0] := by
    rw [ht]; exact Array.getElem?_eq_getElem hi
  refine ⟨⟨s, top[0], enc, salts, treeLevels node (salts 0) s.codeLog nodes⟩, ?_, rfl, rfl⟩
  unfold commitRowsWithS
  simp only [ok, mg, phys.1, phys.2, true_and, guard_true, pure_bind]
  change (do
    let root ← (treeLevels node (salts 0) s.codeLog nodes).getLast?.bind fun xs => xs[0]?
    pure (OracleData.mk s root enc salts (treeLevels node (salts 0) s.codeLog nodes))) = _
  rw [hroot]; rfl

/-- A successful W2, W3, or BASE packing followed by single-query commitment yields the target shape. -/
theorem commitS_after_switch (H : HIn → Dig) (tags : Role → MTag) (old next : Shp)
    (st : ProverFold.RoundState) (u : List Fp2) (coins : SwitchCoins) (src : SourceRows)
    (h : switchPack old next st u coins = some src)
    (huw : next.role ∈ [Role.h, .joint, .w2, .w3] → next.maskWords ≤ next.width) :
    ∃ o, commitRowsS H tags next src coins.salts = some o ∧ o.shape = next ∧ o.salts = coins.salts := by
  unfold switchPack at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, hg, he⟩ := h
  obtain rfl := Option.some.inj he
  apply commitRowsWithS_total _ _ _ _ _ _ _ huw
  simp [guard, sourceRowsOk] at hg
  simpa only [List.append_assoc] using hg

/-- Every position lookup on a single-query committed tree produces the original salted column and a path accepted by
`authenticateSalted`. Twin of `ProverCommit.committed_column_verifies`. -/
theorem committed_column_verifies_salted (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ)
    (src : SourceRows) (salts : ℕ → Dig) (o : OracleData) (pos : ℕ)
    (hc : commitRowsWithS H tags s uWords src salts = some o) (hpos : pos < s.domain) :
    ∃ col, openingS o pos = some col ∧ col.salt = salts pos ∧
      authenticateSalted H tags s o.root pos col = true := by
  let phys := physicalRows s uWords src
  let enc := phys.map fun r => encodeCoeffRow s r.1 r.2
  let vals := fun j => enc.map fun row => vget row j
  let tag := tags s.role
  let leaf := fun j => saltedColLeaf H tag (salts j) (vals j)
  let nodes := ((List.range s.domain).map leaf).toArray
  let levels := treeLevels (hashPair H tag) (salts 0) s.codeLog nodes
  have hn : nodes.size = 2 ^ s.codeLog := by simp [nodes, Shp.domain]
  obtain ⟨root, path, hr, hp, hlen, hroot⟩ := path_of_tree H tag (salts 0) pos s.codeLog 0 nodes hn
    (by simpa [nodes] using hpos)
  have hleaf : nodes[pos]?.getD (salts 0) = leaf pos := by simp [nodes, hpos]
  simp only [pow_zero, Nat.div_one, hleaf] at hroot
  unfold commitRowsWithS at hc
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
    change authenticateSalted H tags s root pos c = true
    simp only [authenticateSalted, c, hpos, hvc, hlen, hcanon, decide_true, Bool.and_self, Bool.true_and]
    simp only [verifyColumnSalted, verifyPath, hlen, hvc, decide_true, Bool.and_self, Bool.true_and, decide_eq_true_eq]
    exact hroot

/-! ## Non-vacuity and negative controls -/

private def fxDig (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def fxH (q : HIn) : Dig :=
  let k : UInt8 := match q.key with | some d => d.toList.headD 0 | none => 0
  fxDig (k * 5 + q.msg.headD 0 * 7 + q.msg[32]?.getD 0 * 31 + UInt8.ofNat q.msg.length * 11)
private def fxToy : Shp := ⟨.a, 1, 2, 1, 1, 3⟩
private def fxBase (i : UInt64) : Fp2 := Fp2.fromBase (Fp.new i)
private def fxWords : SourceRows := ⟨[fxBase 3, fxBase 5], [fxBase 7], []⟩
private def fxTags : Role → MTag := fun _ => ⟨some (fxDig 1), some (fxDig 2), some (fxDig 3)⟩

private def fxRun (alt : Bool) : Option Bool := do
  let rows := if alt then { fxWords with pads := [] } else fxWords
  let a ← commitRowsS fxH fxTags fxToy rows (fun i => fxDig (UInt8.ofNat (i + 1)))
  let o ← openingS a 3
  let y ← generatorAt fxWords.data fxWords.pads fxToy.codeLog 3
  some (decide (o.words = [y.c0]) && authenticateSalted fxH fxTags fxToy a.root 3 o)

private def fxTamperSalt : Option Bool := do
  let a ← commitRowsS fxH fxTags fxToy fxWords (fun i => fxDig (UInt8.ofNat (i + 1)))
  let o ← openingS a 3
  some (authenticateSalted fxH fxTags fxToy a.root 3 { o with salt := fxDig 99 })

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem saltedOracle_fixture :
    fxRun false = some true ∧ fxRun true = none ∧ fxTamperSalt = some false := by
  decide +kernel

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises alter := alter = false
  honestAccepts alter := fxRun alter = some true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨false, rfl, saltedOracle_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.ProverCommitSalted
