/-
Tower completeness at any Merkle leaf rule, part 14: `TowerBlockExtent` on the leaf-generic tree.

`payloadExtent_tailR`: on a `TowerPackR.ConsistentTreeR lr` and in-range positions, the block wire's `payloadExtent`
is the length of the leaf-generic retained frontier's bytes after the positions' header (`TowerBlockExtent`'s
`payloadExtent_tail`, whose proof reads only the tree's columns and nodes, with the tree type replaced).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBlockExtent
import ZK60Formal.Lib.SegmentRun.JHonest.TowerPackR

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.TowerBlockExtentR

open ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns sortedUnique_exact sibling_eq_xor)
open ZK60.Lib.SegmentRun.JHonest.TowerPackR (ConsistentTreeR expectedCompactR expectedFrontiersR payloadOfR
  payloadOf_lenR)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockExtent hiding nonVacuitySpec nonVacuity
open private sortedUnique missingSiblings sibling from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private selectedAt selectedAt_lt mem_selectedAt_iff from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal

/-- **The block wire's payload extent is the compact tail's length**: on a consistent tree and in-range positions,
`payloadExtent` of a shape with the tree's rows (`lanes`) and depth (`codeLog`) is the length of the retained
frontier's bytes after the positions' header. -/
theorem payloadExtent_tailR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns} (T : ConsistentTreeR lr H tag D)
    (positions : List ℕ) (hB : ∀ i ∈ positions, i < 2 ^ D.depth) (g : Shp) (hl : g.lanes = D.rows)
    (hc : g.codeLog = D.depth) :
    BlockFirstWire.payloadExtent g positions = ((expectedCompactR T positions).drop (8 * positions.length)).length := by
  have hhl := TowerBlockTree.header_length positions
  have hdrop : (expectedCompactR T positions).drop (8 * positions.length) =
      ((selectedAt positions 0).map (payloadOfR T)).flatten ++
        (expectedFrontiersR T positions).flatten.flatMap (fun d => d.toList) := by
    unfold expectedCompactR
    rw [List.append_assoc, List.drop_left' hhl]
  have hperm0 : positions.eraseDups.Perm (selectedAt positions 0) := by
    refine (List.perm_ext_iff_of_nodup (nodup_eraseDups _ _ le_rfl) (nodup_selectedAt positions 0)).mpr fun x => ?_
    rw [List.mem_eraseDups]
    show x ∈ positions ↔ x ∈ sortedUnique positions
    rw [(sortedUnique_exact _).2]
  rw [hdrop, List.length_append, payloadExtent_eq, flatMap_dig_length,
    flatten_length_const _ (8 * D.rows + 32) (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi' := selectedAt_lt positions D.depth hB 0 (Nat.zero_le _) i hi
      rw [Nat.sub_zero] at hi'
      exact payloadOf_lenR T i hi')]
  rw [List.length_map, hperm0.length_eq, hl, hc, peMiss_selectedAt positions D.depth 0 _ hperm0]
  have hfr : (expectedFrontiersR T positions).flatten.length =
      ∑ j ∈ Finset.range D.depth, (missingSiblings (selectedAt positions (0 + j))).length := by
    unfold expectedFrontiersR
    rw [List.length_flatten, List.map_map]
    simp only [Function.comp_def, List.length_map, Nat.zero_add]
    exact sum_list_range _ _
  rw [hfr]
  ring

/-! ## Non-vacuity: on the v2 fixture tree the extent is the tail's length -/

theorem fx_payloadExtent_tailR :
    BlockFirstWire.payloadExtent ⟨.a, 1, 2, 1, 3, 2⟩ [2, 0, 2] =
      ((expectedCompactR TowerPackR.fxTree [2, 0, 2]).drop (8 * 3)).length :=
  payloadExtent_tailR TowerPackR.fxTree [2, 0, 2] (by decide) ⟨.a, 1, 2, 1, 3, 2⟩ rfl rfl

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises ps := ∀ i ∈ ps, i < 2 ^ TowerPackR.fxCols.depth
  honestAccepts ps := BlockFirstWire.payloadExtent ⟨.a, 1, 2, 1, 3, 2⟩ ps =
    ((expectedCompactR TowerPackR.fxTree ps).drop (8 * ps.length)).length

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨[2, 0, 2], fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> decide, fx_payloadExtent_tailR⟩

end ZK60.Lib.SegmentRun.JHonest.TowerBlockExtentR
