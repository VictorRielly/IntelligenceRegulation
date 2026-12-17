/-
Honest completeness of the B6b tower, part 15: an honest tower commitment is a consistent Merkle tree, and the
retained-frontier writer packs its openings.

`ProverCommit.commitRowsWith` builds the tree level by level (`treeLevels`) and `opening` reads each path from the
stored levels. Here that oracle is a `PackTotal.ConsistentTree` whose column at `q` is the honest opening at `q`
(`honest_tree`), so `RetainedFrontier.pack` succeeds on the honest openings at any in-range positions
(`PackTotal.pack_total`), and its output starts with the positions' 8-byte header (`honest_pack`).

* `upA`, `treeLevels_succ`, `levels_get`, `levels_last`, `iter_size`, `upA_get`: the stored levels as iterates;
* `mapM_zipIdx_some`: `mapM` over an indexed list whose every entry succeeds;
* **`honest_tree`**: the honest oracle as a consistent tree (its top is the root, its columns the honest openings);
* **`honest_pack`**: `pack` on the honest openings at in-range positions returns the header of the positions followed
  by a tail, within the native extent, and `expand` restores the openings.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstBlock
import ZK60Formal.Lib.SegmentRun.JHonest.HonestTreeBridge

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerBlockTree

open ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns pack expand)
open ZK60.Lib.SegmentRun.JHonest.PackTotal (ConsistentTree pack_total)
open private treeLevels vget read_canon encoded_canon canonicalArray from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open private expectedCompact packCandidate_total from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal
open private packCandidate from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

/-! ## 1. The stored levels -/

section Levels

variable (H : HIn → Dig) (tag : MTag) (fb : Dig)

/-- One level up the honest tree (`treeLevels`' step, with the node hash `hashPair`). -/
def upA (cur : Array Dig) : Array Dig :=
  ((List.range (cur.size / 2)).map fun i => hashPair H tag (cur[2 * i]?.getD fb) (cur[2 * i + 1]?.getD fb)).toArray

theorem treeLevels_succ (n : ℕ) (cur : Array Dig) :
    treeLevels (hashPair H tag) fb (n + 1) cur = cur :: treeLevels (hashPair H tag) fb n (upA H tag fb cur) := rfl

theorem levels_get : ∀ (n : ℕ) (cur : Array Dig) (l : ℕ), l ≤ n →
    (treeLevels (hashPair H tag) fb n cur)[l]? = some ((upA H tag fb)^[l] cur)
  | 0, cur, l, hl => by
    obtain rfl : l = 0 := by omega
    rfl
  | n + 1, cur, 0, _ => by
    rw [treeLevels_succ]
    rfl
  | n + 1, cur, l + 1, hl => by
    rw [treeLevels_succ, List.getElem?_cons_succ, levels_get n _ l (by omega), Function.iterate_succ_apply]

theorem levels_length : ∀ (n : ℕ) (cur : Array Dig), (treeLevels (hashPair H tag) fb n cur).length = n + 1
  | 0, _ => rfl
  | n + 1, cur => by
    rw [treeLevels_succ, List.length_cons, levels_length n]

theorem levels_last : ∀ (n : ℕ) (cur : Array Dig),
    (treeLevels (hashPair H tag) fb n cur).getLast? = some ((upA H tag fb)^[n] cur)
  | 0, _ => rfl
  | n + 1, cur => by
    rw [treeLevels_succ, List.getLast?_cons, levels_last n, Option.getD_some, Function.iterate_succ_apply]

theorem upA_size (cur : Array Dig) : (upA H tag fb cur).size = cur.size / 2 := by
  simp [upA]

theorem iter_size (n : ℕ) (cur : Array Dig) (hc : cur.size = 2 ^ n) :
    ∀ l, l ≤ n → ((upA H tag fb)^[l] cur).size = 2 ^ (n - l)
  | 0, _ => by simpa using hc
  | l + 1, hl => by
    rw [Function.iterate_succ_apply', upA_size, iter_size n cur hc l (by omega)]
    have h : n - l = (n - (l + 1)) + 1 := by omega
    rw [h, pow_succ, Nat.mul_div_cancel _ (by norm_num)]

theorem upA_get (cur : Array Dig) (p : ℕ) (hp : p < cur.size / 2) :
    (upA H tag fb cur)[p]? = some (hashPair H tag (cur[2 * p]?.getD fb) (cur[2 * p + 1]?.getD fb)) := by
  simp [upA, hp]

end Levels

/-- `mapM` over an indexed list whose every entry succeeds. -/
theorem mapM_zipIdx_some {α β : Type} (f : α × ℕ → Option β) (g : ℕ → β) :
    ∀ (L : List α) (k : ℕ), (∀ j < L.length, ∃ a, L[j]? = some a ∧ f (a, k + j) = some (g (k + j))) →
      (L.zipIdx k).mapM f = some ((List.range' k L.length).map g)
  | [], _, _ => rfl
  | a :: L, k, h => by
    obtain ⟨a', ha, hf⟩ := h 0 (by simp)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    have ih := mapM_zipIdx_some f g L (k + 1) (fun j hj => by
      obtain ⟨b, hb, hfb⟩ := h (j + 1) (by simp; omega)
      refine ⟨b, by simpa using hb, ?_⟩
      rw [show k + 1 + j = k + (j + 1) by omega]
      exact hfb)
    rw [List.zipIdx_cons, List.mapM_cons]
    simp only [Nat.add_zero] at hf
    rw [hf, ih, List.length_cons, List.range'_succ, List.map_cons]
    rfl

/-- The sibling of a node below an even bound stays below it. -/
theorem sib_lt (x m : ℕ) (hm : 0 < m) (hx : x < 2 ^ m) : x ^^^ 1 < 2 ^ m := by
  rw [HonestTreeBridge.xor_one_eq]
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  split <;> omega

/-! ## 2. The honest oracle as a consistent tree -/

/-- The honest tree's node at level `l`, index `p`. -/
def treeAt (H : HIn → Dig) (tag : MTag) (fb : Dig) (nodes : Array Dig) (l p : ℕ) : Dig :=
  ((upA H tag fb)^[l] nodes)[p]?.getD fb

/-- **An honest commitment is a consistent tree** whose top is its root and whose column at every position of the
domain is the honest opening there. -/
theorem honest_tree (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ) (src : SourceRows)
    (salts : ℕ → Dig) (o : OracleData) (hc : commitRowsWith H tags s uWords src salts = some o) :
    ∃ T : ConsistentTree H (tags s.role) ⟨s.checks, s.lanes, s.codeLog⟩,
      T.treeOf s.codeLog 0 = o.root ∧
      ∀ q < s.domain, (T.colOf q).j = q ∧
        opening o q = some ⟨(T.colOf q).col, (T.colOf q).salt, (T.colOf q).path⟩ := by
  set tag := tags s.role with htag
  set phys := physicalRows s uWords src with hphys
  set enc := phys.map fun r => encodeCoeffRow s r.1 r.2 with henc
  set vals : ℕ → List Fp := fun j => enc.map fun row => vget row j with hvals
  set nodes : Array Dig := ((List.range s.domain).map fun i =>
    saltLeaf H tag (colDigest H tag (vals i)) (salts i)).toArray with hnodes
  set fb := salts 0 with hfb
  have hns : nodes.size = 2 ^ s.codeLog := by simp [nodes, Shp.domain]
  unfold commitRowsWith at hc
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
  let T : ConsistentTree H tag ⟨s.checks, s.lanes, s.codeLog⟩ :=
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
        simp [nodes, hi']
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

/-! ## 3. The retained-frontier writer on honest openings -/

theorem header_length (ps : List ℕ) : (ps.flatMap (le64 ∘ UInt64.ofNat)).length = 8 * ps.length := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, Function.comp_apply, le64_length, List.length_cons]
    ring

/-- **`pack` on the honest openings at in-range positions**: it returns the 8-byte header of the positions followed by
a tail, within the native extent, and `expand` restores the openings. -/
theorem honest_pack {H : HIn → Dig} {tag : MTag} {D : Columns} {lim : ℕ}
    (T : ConsistentTree H tag D) (positions : List ℕ)
    (hLim : OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim)
    (hLen : positions.length = D.count) (hB : ∀ i ∈ positions, i < 2 ^ D.depth) :
    ∃ tail, pack H tag D (T.treeOf D.depth 0) ((positions.map T.colOf).flatMap encColumn) =
        .ok (positions.flatMap (le64 ∘ UInt64.ofNat) ++ tail) ∧
      (positions.flatMap (le64 ∘ UInt64.ofNat) ++ tail).length ≤ lim ∧
      expand H tag D (T.treeOf D.depth 0) (positions.flatMap (le64 ∘ UInt64.ofNat) ++ tail) =
        .ok ((positions.map T.colOf).flatMap encColumn) ∧
      tail = (expectedCompact T positions).drop (8 * positions.length) := by
  obtain ⟨c, hp, hle, hex⟩ := pack_total T positions hLim hLen hB
  have hcE : c = expectedCompact T positions := by
    unfold pack at hp
    rw [packCandidate_total T positions hLim hLen hB] at hp
    simp only [Bind.bind, Except.bind] at hp
    split at hp
    · cases hp
    · split_ifs at hp
      · exact (Except.ok.inj hp).symm
  have hhead : expectedCompact T positions =
      positions.flatMap (le64 ∘ UInt64.ofNat) ++ (expectedCompact T positions).drop (8 * positions.length) := by
    have hl : (positions.flatMap (le64 ∘ UInt64.ofNat)).length = 8 * positions.length := header_length positions
    unfold expectedCompact
    rw [List.append_assoc, List.drop_left' hl]
  refine ⟨(expectedCompact T positions).drop (8 * positions.length), ?_, ?_, ?_, rfl⟩
  · rw [← hhead, ← hcE]
    exact hp
  · rw [← hhead, ← hcE]
    exact hle
  · rw [← hhead, ← hcE]
    exact hex

/-! ## 4. Non-vacuity: a two-entry indexed `mapM`, and a sibling bound -/

theorem mapM_zipIdx_fixture :
    ([10, 20].zipIdx 0).mapM (fun (x : ℕ × ℕ) => some (x.1 + x.2)) = some ([0, 1].map fun j => 10 * (j + 1) + j) := by
  decide

/-- Non-vacuity: the sibling of `5` stays below `2 ^ 3`, and a two-entry indexed `mapM`; failure control: past the
bound (`x = 2 ^ 3`) the sibling leaves the range. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises p := p = (5, 3)
  honestAccepts p := (p.1 ^^^ 1 < 2 ^ p.2 ∧
    ([10, 20].zipIdx 0).mapM (fun (x : ℕ × ℕ) => some (x.1 + x.2)) = some ([0, 1].map fun j => 10 * (j + 1) + j)) ∧
    ¬ (2 ^ p.2) ^^^ 1 < 2 ^ p.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, ⟨sib_lt 5 3 (by norm_num) (by norm_num), mapM_zipIdx_fixture⟩, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.TowerBlockTree
