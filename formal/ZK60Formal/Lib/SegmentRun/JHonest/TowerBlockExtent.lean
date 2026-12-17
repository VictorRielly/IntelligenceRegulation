/-
Honest completeness of the B6b tower, part 16: the block wire's payload extent is the retained frontier's tail.

`BlockFirstWire.decode` splits the two compact payloads by `payloadExtent`, which counts the distinct positions
(`eraseDups`) and, level by level, the selected nodes whose sibling is absent. `RetainedFrontier.pack` writes, after the
8-byte header of the positions, one payload per distinct position (`sortedUnique`) and the missing siblings level by
level (`selectedAt`). Both count the same sets: the node lists at each level are permutations of each other (no
duplicates, same members), so the filters have the same length.

* `nodup_eraseDups`, `peMiss`, `payloadExtent_eq`: `payloadExtent` with the sibling written `^^^ 1`;
* **`payloadExtent_tail`**: on a consistent tree and in-range positions, `payloadExtent` of a shape with the tree's
  rows and depth is the length of the compact bytes after the header (`TowerBlockTree.honest_pack`'s tail).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBlockTree

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerBlockExtent

open ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns sortedUnique_exact sibling_eq_xor)
open ZK60.Lib.SegmentRun.JHonest.PackTotal (ConsistentTree)

/-! ## 1. `eraseDups` has no duplicates -/

theorem nodup_eraseDups : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_eraseDups n _ ?_⟩
    · rw [List.mem_eraseDups, List.mem_filter] at hm
      simp at hm
    · have := List.length_filter_le (fun b => !b == a) as
      simp at h
      omega

/-- The missing-sibling count of `payloadExtent`'s loop over `n` levels from the node list `sel`. -/
def peMiss : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | n + 1, sel => (sel.filter fun i => !(sel.contains (i ^^^ 1))).length + peMiss n ((sel.map (· / 2)).eraseDups)

/-- The loop of `payloadExtent`, for any step of its form. -/
theorem foldl_miss (step : List ℕ × ℕ → ℕ → List ℕ × ℕ)
    (hs : ∀ acc x, step acc x = ((acc.1.map (· / 2)).eraseDups, acc.2 + (acc.1.filter fun i => !(acc.1.contains (i ^^^ 1))).length)) :
    ∀ (n : ℕ) (sel : List ℕ) (c : ℕ), ((List.range n).foldl step (sel, c)).2 = c + peMiss n sel
  | 0, _, c => by simp [peMiss]
  | n + 1, sel, c => by
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, hs]
    have hstep : (fun (acc : List ℕ × ℕ) (x : ℕ) => step acc (x + 1)) = step := by
      funext acc x
      rw [hs, hs]
    rw [hstep, foldl_miss step hs n]
    dsimp only
    simp only [peMiss]
    omega

section BFW

open private sibling from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

/-- **`payloadExtent`**, with the sibling written `^^^ 1`. -/
theorem payloadExtent_eq (g : Shp) (ps : List ℕ) :
    BlockFirstWire.payloadExtent g ps = ps.eraseDups.length * (8 * g.lanes + 32) + peMiss g.codeLog ps.eraseDups * 32 := by
  have hsib : ∀ i, sibling i = i ^^^ 1 := fun i => by
    unfold sibling
    exact (HonestTreeBridge.xor_one_eq i).symm
  unfold BlockFirstWire.payloadExtent
  dsimp only
  rw [foldl_miss _ ?_ g.codeLog ps.eraseDups 0, Nat.zero_add]
  intro acc x
  simp only [hsib]

end BFW

/-! ## 2. The retained frontier's tail -/

section RF

open private sortedUnique missingSiblings sibling from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private selectedAt expectedFrontiers expectedCompact payloadOf payloadOf_len selectedAt_lt mem_selectedAt_iff
  from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal

theorem nodup_sortedUnique (ps : List ℕ) : (sortedUnique ps).Nodup :=
  (sortedUnique_exact ps).1.imp (fun h => Nat.ne_of_lt h)

theorem nodup_selectedAt (ps : List ℕ) : ∀ l, (selectedAt ps l).Nodup
  | 0 => nodup_sortedUnique ps
  | l + 1 => nodup_sortedUnique _

/-- Over permuted node lists the missing-sibling filters have the same length. -/
theorem filter_perm_length (sel sel' : List ℕ) (h : sel.Perm sel') :
    (sel.filter fun i => !(sel.contains (i ^^^ 1))).length =
      (sel'.filter fun i => !(sel'.contains (i ^^^ 1))).length := by
  have hc : ∀ x, sel.contains x = sel'.contains x := fun x => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact h.mem_iff
  simp only [hc]
  exact (h.filter _).length_eq

theorem missingSiblings_length (sel : List ℕ) :
    (missingSiblings sel).length = (sel.filter fun i => !(sel.contains (i ^^^ 1))).length := by
  unfold missingSiblings
  rw [List.length_map]
  simp only [sibling_eq_xor]

/-- The level chains of `payloadExtent` and of the retained frontier count the same missing siblings. -/
theorem peMiss_selectedAt (ps : List ℕ) : ∀ (n l : ℕ) (sel : List ℕ), sel.Perm (selectedAt ps l) →
    peMiss n sel = ∑ j ∈ Finset.range n, (missingSiblings (selectedAt ps (l + j))).length
  | 0, _, _, _ => by simp [peMiss]
  | n + 1, l, sel, h => by
    rw [peMiss, Finset.sum_range_succ', Nat.add_zero, missingSiblings_length, ← filter_perm_length _ _ h]
    have hp : ((sel.map (· / 2)).eraseDups).Perm (selectedAt ps (l + 1)) := by
      refine (List.perm_ext_iff_of_nodup (nodup_eraseDups _ _ le_rfl) (nodup_selectedAt ps _)).mpr fun x => ?_
      rw [List.mem_eraseDups, List.mem_map]
      show (∃ y ∈ sel, y / 2 = x) ↔ x ∈ sortedUnique ((selectedAt ps l).map (· / 2))
      rw [(sortedUnique_exact _).2, List.mem_map]
      simp only [h.mem_iff]
    rw [peMiss_selectedAt ps n (l + 1) _ hp, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show l + 1 + j = l + (j + 1) by omega]

theorem sum_list_range (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem flatMap_dig_length (ds : List Dig) : (ds.flatMap fun d => d.toList).length = 32 * ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd : (List.Vector.toList d).length = 32 := d.2
    rw [List.flatMap_cons, List.length_append, ih, hd, List.length_cons]
    ring

theorem flatten_length_const (L : List (List UInt8)) (k : ℕ) (h : ∀ x ∈ L, x.length = k) :
    L.flatten.length = L.length * k := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatten_cons, List.length_append, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      h x List.mem_cons_self, List.length_cons]
    ring

/-- **The block wire's payload extent is the compact tail's length**: on a consistent tree and in-range positions,
`payloadExtent` of a shape with the tree's rows (`lanes`) and depth (`codeLog`) is the length of the retained
frontier's bytes after the positions' header. -/
theorem payloadExtent_tail {H : HIn → Dig} {tag : MTag} {D : Columns} (T : ConsistentTree H tag D)
    (positions : List ℕ) (hB : ∀ i ∈ positions, i < 2 ^ D.depth) (g : Shp) (hl : g.lanes = D.rows)
    (hc : g.codeLog = D.depth) :
    BlockFirstWire.payloadExtent g positions = ((expectedCompact T positions).drop (8 * positions.length)).length := by
  have hhl := TowerBlockTree.header_length positions
  have hdrop : (expectedCompact T positions).drop (8 * positions.length) =
      ((selectedAt positions 0).map (payloadOf T)).flatten ++
        (expectedFrontiers T positions).flatten.flatMap (fun d => d.toList) := by
    unfold expectedCompact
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
      exact payloadOf_len T i hi')]
  rw [List.length_map, hperm0.length_eq, hl, hc, peMiss_selectedAt positions D.depth 0 _ hperm0]
  have hfr : (expectedFrontiers T positions).flatten.length =
      ∑ j ∈ Finset.range D.depth, (missingSiblings (selectedAt positions (0 + j))).length := by
    unfold expectedFrontiers
    rw [List.length_flatten, List.map_map]
    simp only [Function.comp_def, List.length_map, Nat.zero_add]
    exact sum_list_range _ _
  rw [hfr]
  ring

end RF

/-! ## 3. Non-vacuity: `peMiss` on a small selection -/

theorem peMiss_fixture : peMiss 2 [0, 3] = 2 + 0 := by decide

/-- Non-vacuity: two levels over the selection `[0, 3]` miss two siblings; failure control: once the siblings
`1, 2` are selected too, nothing is missing, so the count `2` fails. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ × List ℕ
  premises p := p = (2, [0, 3])
  honestAccepts p := peMiss p.1 p.2 = 2 + 0 ∧ peMiss p.1 (p.2 ++ [1, 2]) ≠ 2 + 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, peMiss_fixture, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.TowerBlockExtent
