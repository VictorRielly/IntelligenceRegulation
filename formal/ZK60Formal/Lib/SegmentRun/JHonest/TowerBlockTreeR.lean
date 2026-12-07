/-
Tower completeness at any Merkle leaf rule, part 13: `TowerBlockTree` with the leaf generic.

An honest commitment `commitRowsWithR lr` is a `TowerPackR.ConsistentTreeR lr` whose top is its root and
whose columns are the honest openings (`honest_treeR`), so the leaf-generic writer `packR lr` succeeds on them
(`honest_packR`, via `TowerPackR2.pack_totalR`).

Each statement and proof here is its `TowerBlockTree` original's, with the leaf spine replaced by the privacy lane's
leaf-generic twins (`LeafRuleExec`, `LeafRuleProver`: `authenticateR lr`, `commitRowsWithR lr`, `replayR lr`, ...) and
the earlier tower lemmas by their twins (suffix `R`); declarations that do not mention the leaf are reused from
`TowerBlockTree` unchanged.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBlockTree
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstBlockR
import ZK60Formal.Lib.SegmentRun.JHonest.TowerPackR2

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerBlockTreeR

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JHonest.TowerBlockTree hiding nonVacuitySpec nonVacuity

open ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.TowerSpecR
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.TowerCommitR
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open ZK60.Lib.SegmentRun.JHonest.TowerPackR (ConsistentTreeR expectedCompactR packCandidate_totalR)
open ZK60.Lib.SegmentRun.JHonest.TowerPackR2 (pack_totalR)
open private treeLevels vget read_canon encoded_canon canonicalArray from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open private packCandidate from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

/-! ## 1. The stored levels -/

section Levels

variable (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (fb : Dig)

end Levels

/-! ## 2. The honest oracle as a consistent tree -/

/-- **An honest commitment is a consistent tree** whose top is its root and whose column at every position of the
domain is the honest opening there. -/
theorem honest_treeR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ) (src : SourceRows)
    (salts : ℕ → Dig) (o : OracleData) (hc : commitRowsWithR lr H tags s uWords src salts = some o) :
    ∃ T : ConsistentTreeR lr H (tags s.role) ⟨s.checks, s.lanes, s.codeLog⟩,
      T.treeOf s.codeLog 0 = o.root ∧
      ∀ q < s.domain, (T.colOf q).j = q ∧
        opening o q = some ⟨(T.colOf q).col, (T.colOf q).salt, (T.colOf q).path⟩ := by
  set tag := tags s.role with htag
  set phys := physicalRows s uWords src with hphys
  set enc := phys.map fun r => encodeCoeffRow s r.1 r.2 with henc
  set vals : ℕ → List Fp := fun j => enc.map fun row => vget row j with hvals
  set nodes : Array Dig := ((List.range s.domain).map fun i =>
    colLeafR lr H tag (vals i) (salts i)).toArray with hnodes
  set fb := salts 0 with hfb
  have hns : nodes.size = 2 ^ s.codeLog := by simp [nodes, Shp.domain]
  unfold commitRowsWithR at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨_, _, _, hphysG, root, hr, ho⟩ := hc
  have hpc : phys.length = s.lanes := by
    by_contra h
    change ¬ (physicalRows s uWords src).length = s.lanes at h
    simp [guard, h] at hphysG
  obtain rfl := Option.some.inj ho
  have hroot : ((upA H tag fb)^[s.codeLog] nodes)[0]? = some root := by
    obtain ⟨top, htop, h0⟩ := hr
    have htop' : (treeLevels (hashPair H tag) fb s.codeLog nodes).getLast? = some top := htop
    rw [levels_last] at htop'
    rw [Option.some.inj htop']
    exact h0
  let T : ConsistentTreeR lr H tag ⟨s.checks, s.lanes, s.codeLog⟩ :=
    { colOf := fun i => ⟨i, vals i, salts i,
        (List.range s.codeLog).map fun l => treeAt H tag fb nodes l ((i / 2 ^ l) ^^^ 1)⟩
      treeOf := treeAt H tag fb nodes
      col_j := fun _ _ => rfl
      col_canon := fun i _ x hx => by
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hx
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
        exact read_canon _ (encoded_canon _ _ _) _
      col_rows := fun i _ => by
        show (enc.map fun row => vget row i).length = s.lanes
        rw [List.length_map, henc, List.length_map, hpc]
      col_path := fun _ _ => rfl
      leaf_eq := fun i hi => by
        show (nodes[i]?).getD fb = _
        have hi' : i < s.domain := hi
        simp [nodes, hi', colLeafR]
      parent_eq := fun l hl p hp => by
        have hl' : l < s.codeLog := hl
        have hp' : p < 2 ^ (s.codeLog - (l + 1)) := hp
        show (((upA H tag fb)^[l + 1] nodes)[p]?).getD fb = _
        have hsz := iter_size H tag fb s.codeLog nodes hns l (by omega)
        rw [Function.iterate_succ_apply', upA_get H tag fb _ p (by
          rw [hsz]
          have h2 : 2 ^ (s.codeLog - l) = 2 ^ (s.codeLog - (l + 1)) * 2 := by
            rw [← pow_succ]
            congr 1
            omega
          rw [h2, Nat.mul_div_cancel _ (by norm_num)]
          exact hp')]
        rfl }
  refine ⟨T, ?_, fun q hq => ⟨rfl, ?_⟩⟩
  · show (((upA H tag fb)^[s.codeLog] nodes)[0]?).getD fb = root
    rw [hroot]
    rfl
  · have hlev : ∀ j < s.codeLog, ∃ a,
        ((treeLevels (hashPair H tag) fb s.codeLog nodes).take s.codeLog)[j]? = some a ∧
        (fun (x : Array Dig × ℕ) => match x with
          | (level, i) => level[if (q / 2 ^ i) % 2 = 0 then q / 2 ^ i + 1 else q / 2 ^ i - 1]?)
          (a, 0 + j) = some (treeAt H tag fb nodes (0 + j) ((q / 2 ^ (0 + j)) ^^^ 1)) := by
      intro j hj
      refine ⟨(upA H tag fb)^[j] nodes, ?_, ?_⟩
      · rw [List.getElem?_take, if_pos hj, levels_get H tag fb s.codeLog nodes j (by omega)]
      · rw [Nat.zero_add]
        have hsz := iter_size H tag fb s.codeLog nodes hns j (by omega)
        have hqj : q / 2 ^ j < 2 ^ (s.codeLog - j) := by
          have hq' : q < 2 ^ s.codeLog := hq
          have hpow : 2 ^ s.codeLog = 2 ^ (s.codeLog - j) * 2 ^ j := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow] at hq'
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hq')
        have hsib := sib_lt (q / 2 ^ j) (s.codeLog - j) (by omega) hqj
        rw [HonestTreeBridge.xor_one_eq] at hsib
        rw [← hsz] at hsib
        dsimp only
        rw [Array.getElem?_eq_getElem hsib]
        unfold treeAt
        rw [HonestTreeBridge.xor_one_eq, Array.getElem?_eq_getElem hsib]
        rfl
    have hlen : ((treeLevels (hashPair H tag) fb s.codeLog nodes).take s.codeLog).length = s.codeLog := by
      rw [List.length_take, levels_length]
      omega
    have hmap := mapM_zipIdx_some
      (fun (x : Array Dig × ℕ) => match x with
        | (level, i) => level[if (q / 2 ^ i) % 2 = 0 then q / 2 ^ i + 1 else q / 2 ^ i - 1]?)
      (fun l => treeAt H tag fb nodes l ((q / 2 ^ l) ^^^ 1))
      ((treeLevels (hashPair H tag) fb s.codeLog nodes).take s.codeLog) 0 (by rw [hlen]; exact hlev)
    rw [hlen, ← List.range_eq_range'] at hmap
    have hq' : q < s.domain := hq
    show (do
      guard (q < s.domain)
      let path ← (((treeLevels (hashPair H tag) fb s.codeLog nodes).take s.codeLog).zipIdx).mapM
        (fun (x : Array Dig × ℕ) => match x with
          | (level, i) => level[if (q / 2 ^ i) % 2 = 0 then q / 2 ^ i + 1 else q / 2 ^ i - 1]?)
      some (Col.mk (vals q) (salts q) path)) = _
    rw [hmap]
    simp only [guard, hq', if_true]
    rfl

/-- **The v2 instance**: the D109 single-query salted commitment `ProverCommitSalted.commitRowsWithS` is a consistent
tree at the v2 leaf (`lrV2`: leaf `H(tag.leaf; salt ‖ column bytes)`), its top the root, its columns the openings. -/
theorem honest_tree_salted (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ) (src : SourceRows)
    (salts : ℕ → Dig) (o : OracleData)
    (hc : ProverCommitSalted.commitRowsWithS H tags s uWords src salts = some o) :
    ∃ T : ConsistentTreeR lrV2 H (tags s.role) ⟨s.checks, s.lanes, s.codeLog⟩,
      T.treeOf s.codeLog 0 = o.root ∧
      ∀ q < s.domain, (T.colOf q).j = q ∧
        opening o q = some ⟨(T.colOf q).col, (T.colOf q).salt, (T.colOf q).path⟩ :=
  honest_treeR lrV2 H tags s uWords src salts o hc

/-! ## 3. The retained-frontier writer on honest openings -/

/-- **`packR` on the honest openings at in-range positions**: it returns the 8-byte header of the positions followed by
a tail, within the native extent, and `expandR` restores the openings. -/
theorem honest_packR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns} {lim : ℕ}
    (T : ConsistentTreeR lr H tag D) (positions : List ℕ)
    (hLim : OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim)
    (hLen : positions.length = D.count) (hB : ∀ i ∈ positions, i < 2 ^ D.depth) :
    ∃ tail, packR lr H tag D (T.treeOf D.depth 0) ((positions.map T.colOf).flatMap encColumn) =
        .ok (positions.flatMap (le64 ∘ UInt64.ofNat) ++ tail) ∧
      (positions.flatMap (le64 ∘ UInt64.ofNat) ++ tail).length ≤ lim ∧
      expandR lr H tag D (T.treeOf D.depth 0) (positions.flatMap (le64 ∘ UInt64.ofNat) ++ tail) =
        .ok ((positions.map T.colOf).flatMap encColumn) ∧
      tail = (expectedCompactR T positions).drop (8 * positions.length) := by
  obtain ⟨c, hp, hle, hex⟩ := pack_totalR T positions hLim hLen hB
  have hcE : c = expectedCompactR T positions := by
    unfold packR at hp
    rw [packCandidate_totalR T positions hLim hLen hB] at hp
    simp only [Bind.bind, Except.bind] at hp
    split at hp
    · cases hp
    · split_ifs at hp
      · exact (Except.ok.inj hp).symm
  have hhead : expectedCompactR T positions =
      positions.flatMap (le64 ∘ UInt64.ofNat) ++ (expectedCompactR T positions).drop (8 * positions.length) := by
    have hl : (positions.flatMap (le64 ∘ UInt64.ofNat)).length = 8 * positions.length := header_length positions
    unfold expectedCompactR
    rw [List.append_assoc, List.drop_left' hl]
  refine ⟨(expectedCompactR T positions).drop (8 * positions.length), ?_, ?_, ?_, rfl⟩
  · rw [← hhead, ← hcE]
    exact hp
  · rw [← hhead, ← hcE]
    exact hle
  · rw [← hhead, ← hcE]
    exact hex

/-! ## Non-vacuity: this module adds no new premise; its premises are those of `TowerBlockTree`,
whose witness is re-exported -/

def nonVacuitySpec : NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JHonest.TowerBlockTree.nonVacuitySpec

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JHonest.TowerBlockTree.nonVacuity

end ZK60.Lib.SegmentRun.JHonest.TowerBlockTreeR
