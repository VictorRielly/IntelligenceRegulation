/-
J8 Honest Producer, Batch 48 Lane B: deterministic totality of `RetainedFrontier.pack`
and `RetainedFrontier.packOut` (ZERO random refusal sites in retained-frontier encoding).

Proves that whenever `positions` is a non-empty list of `D.count` in-range column indices into
a consistent Merkle tree of depth `D.depth` with canonical rows (`ColCanon`, `col.length = D.rows`),
the native opening bytes `native := (positions.map colOf).flatMap encColumn` ALWAYS satisfy:
* `packCandidate D native = .ok compact`
* `expand H tag D (treeOf D.depth 0) compact = .ok native`
* `pack H tag D (treeOf D.depth 0) native = .ok compact`
* `packOut H tag g i (clearBytes ++ native) = .ok (clearBytes ++ leBytes 4 compact.length ++ compact)`
  (when `lim < 2 ^ 32`, covering all Shield3B IN-C, block mask, and OUT-C retained groups).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.PackTotal

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier
open private Records compareNode Nodes insertPosition sortedUnique sibling missingSiblings
  nativeTake nativeDig rdPosition node payloadLeaf readInitialLevel readParentLevel readRestored
  rdRecord nativeRoot packCandidate nativeTake_enc nativeDig_enc rdPosition_enc payloadLeaf_enc
  nativeRoot_encColumn jOutColumnsLimit_depth
  from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

/-! ## 1. Ordering instances for `compareNode` and clean `Std.TreeMap` wrappers -/

private theorem nat_cmp_eq (a b : ℕ) : compare a b = .eq ↔ a = b :=
  Std.LawfulEqCmp.compare_eq_iff_eq

private theorem compareNode_symm (a b : ℕ × ℕ) :
    compareNode a b = (compareNode b a).swap := by
  unfold compareNode
  have h1 : compare a.1 b.1 = (compare b.1 a.1).swap := Std.OrientedCmp.eq_swap
  have h2 : compare a.2 b.2 = (compare b.2 a.2).swap := Std.OrientedCmp.eq_swap
  cases hb : compare b.1 a.1 <;> simp [h1, hb, h2]

private theorem compareNode_isLE_trans {a b c : ℕ × ℕ}
    (h1 : (compareNode a b).isLE = true) (h2 : (compareNode b c).isLE = true) :
    (compareNode a c).isLE = true := by
  unfold compareNode at h1 h2 ⊢
  cases hab : compare a.1 b.1 <;> cases hbc : compare b.1 c.1
  · have hlt : compare a.1 c.1 = .lt := Std.TransCmp.lt_trans hab hbc
    simp [hlt]
  · have heq : b.1 = c.1 := (nat_cmp_eq b.1 c.1).mp hbc
    rw [← heq, hab]; rfl
  · simp [hbc] at h2
  · have heq : a.1 = b.1 := (nat_cmp_eq a.1 b.1).mp hab
    rw [heq, hbc]; rfl
  · have heq1 : a.1 = b.1 := (nat_cmp_eq a.1 b.1).mp hab
    have heq2 : b.1 = c.1 := (nat_cmp_eq b.1 c.1).mp hbc
    rw [heq1, heq2, (nat_cmp_eq c.1 c.1).mpr rfl]
    simp [hab] at h1
    simp [hbc] at h2
    exact Std.TransCmp.isLE_trans h1 h2
  · simp [hbc] at h2
  · simp [hab] at h1
  · simp [hab] at h1
  · simp [hab] at h1

private theorem compareNode_eq_iff {a b : ℕ × ℕ} :
    compareNode a b = .eq ↔ a = b := by
  unfold compareNode
  cases h1 : compare a.1 b.1
  · constructor
    · intro h; cases h
    · intro hab; subst hab; rw [(nat_cmp_eq a.1 a.1).mpr rfl] at h1; cases h1
  · have h1eq : a.1 = b.1 := (nat_cmp_eq a.1 b.1).mp h1
    rw [nat_cmp_eq]
    cases a; cases b; simp only [Prod.mk.injEq] at h1eq ⊢
    exact ⟨fun h2 => ⟨h1eq, h2⟩, fun ⟨_, h2⟩ => h2⟩
  · constructor
    · intro h; cases h
    · intro hab; subst hab; rw [(nat_cmp_eq a.1 a.1).mpr rfl] at h1; cases h1

instance : Std.OrientedCmp compareNode where
  eq_swap := compareNode_symm _ _

instance : Std.TransCmp compareNode where
  isLE_trans h1 h2 := compareNode_isLE_trans h1 h2

instance : Std.LawfulEqCmp compareNode where
  eq_of_compare h := compareNode_eq_iff.mp h

private theorem rec_get?_insert (t : Records) (k a : ℕ) (v : List UInt8) :
    (t.insert k v).get? a = if k = a then some v else t.get? a := by
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  simp only [nat_cmp_eq]

private theorem rec_get?_insertIfNew (t : Records) (k a : ℕ) (v : List UInt8) :
    (t.insertIfNew k v).get? a = if k = a ∧ t.get? k = none then some v else t.get? a := by
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insertIfNew]
  have hmem : (¬ k ∈ t) ↔ t[k]? = none := by
    rw [Std.TreeMap.mem_iff_isSome_getElem?]
    cases t[k]? <;> simp
  simp only [nat_cmp_eq, hmem]

private theorem node_get?_insert (t : Nodes) (k a : ℕ × ℕ) (v : Dig) :
    (t.insert k v).get? a = if k = a then some v else t.get? a := by
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  simp only [compareNode_eq_iff]

private theorem node_get?_insertIfNew (t : Nodes) (k a : ℕ × ℕ) (v : Dig) :
    (t.insertIfNew k v).get? a = if k = a ∧ t.get? k = none then some v else t.get? a := by
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insertIfNew]
  have hmem : (¬ k ∈ t) ↔ t[k]? = none := by
    rw [Std.TreeMap.mem_iff_isSome_getElem?]
    cases t[k]? <;> simp
  simp only [compareNode_eq_iff, hmem]

private theorem rec_get?_empty (k : ℕ) : (∅ : Records).get? k = none := rfl
private theorem node_get?_empty (k : ℕ × ℕ) : (∅ : Nodes).get? k = none := rfl

/-! ## 2. Arithmetic on `sibling`, `selectedAt`, `missingSiblings`, and `foldPath` -/

/-- The sorted unique node indices active at level `l` of the retained frontier. -/
private def selectedAt (positions : List ℕ) : ℕ → List ℕ
  | 0 => sortedUnique positions
  | l + 1 => sortedUnique ((selectedAt positions l).map (· / 2))

private theorem sibling_involutive (n : ℕ) : sibling (sibling n) = n := by
  unfold sibling
  split <;> split <;> omega

private theorem sibling_two_mul (p : ℕ) : sibling (2 * p) = 2 * p + 1 := by
  unfold sibling
  simp

private theorem sibling_two_mul_add_one (p : ℕ) : sibling (2 * p + 1) = 2 * p := by
  unfold sibling
  simp

private theorem mem_selectedAt_iff (positions : List ℕ) (l j : ℕ) :
    j ∈ selectedAt positions l ↔ ∃ i ∈ positions, i / 2 ^ l = j := by
  induction l generalizing j with
  | zero =>
    simp only [selectedAt, pow_zero, Nat.div_one, (sortedUnique_exact positions).2]
    exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨i, hi, heq⟩ => heq ▸ hi⟩
  | succ l ih =>
    simp only [selectedAt, (sortedUnique_exact _).2, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (ih q).mp hq
      exact ⟨i, hi, by rw [Nat.div_div_eq_div_mul, ← pow_succ]⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i / 2 ^ l, (ih _).mpr ⟨i, hi, rfl⟩, ?_⟩
      rw [Nat.div_div_eq_div_mul, ← pow_succ]

private theorem selectedAt_lt (positions : List ℕ) (depth : ℕ)
    (hB : ∀ i ∈ positions, i < 2 ^ depth) (l : ℕ) (hl : l ≤ depth) (j : ℕ)
    (hj : j ∈ selectedAt positions l) : j < 2 ^ (depth - l) := by
  obtain ⟨i, hi, rfl⟩ := (mem_selectedAt_iff positions l j).mp hj
  have hlt : i < 2 ^ depth := hB i hi
  have hpow : 2 ^ depth = 2 ^ (depth - l) * 2 ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  rw [hpow] at hlt
  exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)

private theorem zero_mem_selectedAt_depth (positions : List ℕ) (depth : ℕ)
    (hne : positions ≠ []) (hB : ∀ i ∈ positions, i < 2 ^ depth) :
    0 ∈ selectedAt positions depth := by
  cases positions with
  | nil => contradiction
  | cons i0 rest =>
    rw [mem_selectedAt_iff]
    refine ⟨i0, by simp, Nat.div_eq_of_lt (hB i0 (by simp))⟩

private theorem mem_missingSiblings_iff (sel : List ℕ) (s : ℕ) :
    s ∈ missingSiblings sel ↔ sibling s ∈ sel ∧ s ∉ sel := by
  unfold missingSiblings
  simp only [List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨q, ⟨hq, hns⟩, rfl⟩
    rw [sibling_involutive]
    refine ⟨hq, fun hmem => ?_⟩
    have ht : sel.contains (sibling q) = true := List.contains_iff_mem.mpr hmem
    rw [ht] at hns; cases hns
  · rintro ⟨hsq, hns⟩
    refine ⟨sibling s, ⟨hsq, ?_⟩, sibling_involutive s⟩
    rw [sibling_involutive]
    cases hc : sel.contains s with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) hns

private theorem div_two_children_covered (sel : List ℕ) (p : ℕ)
    (hp : p ∈ sortedUnique (sel.map (· / 2))) :
    (2 * p ∈ sel ∨ 2 * p ∈ missingSiblings sel) ∧
    (2 * p + 1 ∈ sel ∨ 2 * p + 1 ∈ missingSiblings sel) := by
  rw [(sortedUnique_exact _).2, List.mem_map] at hp
  obtain ⟨q, hq, hqdiv⟩ := hp
  have hcases : q = 2 * p ∨ q = 2 * p + 1 := by omega
  constructor
  · by_cases h0 : 2 * p ∈ sel
    · exact Or.inl h0
    · right
      rw [mem_missingSiblings_iff, sibling_two_mul]
      rcases hcases with rfl | rfl
      · exact absurd hq h0
      · exact ⟨hq, h0⟩
  · by_cases h1 : 2 * p + 1 ∈ sel
    · exact Or.inl h1
    · right
      rw [mem_missingSiblings_iff, sibling_two_mul_add_one]
      rcases hcases with rfl | rfl
      · exact ⟨hq, h1⟩
      · exact absurd hq h1

/-! ## 3. Merkle tree consistency specification -/

/-- A consistent depth-`D.depth` Merkle tree of canonical `D.rows`-word columns. -/
structure ConsistentTree (H : HIn → Dig) (tag : MTag) (D : Columns) where
  colOf : ℕ → Column
  treeOf : ℕ → ℕ → Dig
  col_j : ∀ i < 2 ^ D.depth, (colOf i).j = i
  col_canon : ∀ i < 2 ^ D.depth, ColCanon (colOf i)
  col_rows : ∀ i < 2 ^ D.depth, (colOf i).col.length = D.rows
  col_path : ∀ i < 2 ^ D.depth,
    (colOf i).path = (List.range D.depth).map (fun l => treeOf l ((i / 2 ^ l) ^^^ 1))
  leaf_eq : ∀ i < 2 ^ D.depth,
    treeOf 0 i = saltLeaf H tag (colDigest H tag (colOf i).col) (colOf i).salt
  parent_eq : ∀ l < D.depth, ∀ p < 2 ^ (D.depth - (l + 1)),
    treeOf (l + 1) p = hashPair H tag (treeOf l (2 * p)) (treeOf l (2 * p + 1))

private theorem col_path_sib {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (i : ℕ) (hi : i < 2 ^ D.depth) :
    (T.colOf i).path = (List.range D.depth).map (fun l => T.treeOf l (sibling (i / 2 ^ l))) := by
  rw [T.col_path i hi]
  apply List.map_congr_left
  intro l _
  rw [sibling_eq_xor]

private def payloadOf {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (i : ℕ) : List UInt8 :=
  (T.colOf i).col.flatMap Fp.toBytes ++ (T.colOf i).salt.toList

private theorem flatMap_fp_len (xs : List Fp) :
    (xs.flatMap Fp.toBytes).length = 8 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    have hx : (Fp.toBytes x).length = 8 := le64_length _
    omega

private theorem dig_len (d : Dig) : d.toList.length = 32 := d.2

private theorem payloadOf_len {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (i : ℕ) (hi : i < 2 ^ D.depth) :
    (payloadOf T i).length = 8 * D.rows + 32 := by
  unfold payloadOf
  rw [List.length_append, flatMap_fp_len, T.col_rows i hi, dig_len]

private theorem flatMap_dig_len (ds : List Dig) :
    (ds.flatMap (fun d => d.toList)).length = 32 * ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, dig_len d, ih]
    omega

private theorem encColumn_len {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (i : ℕ) (hi : i < 2 ^ D.depth) :
    (encColumn (T.colOf i)).length = 8 + (8 * D.rows + 32) + 32 * D.depth := by
  unfold encColumn
  have hpathLen : ((T.colOf i).path.flatMap (fun d => d.toList)).length = 32 * D.depth := by
    rw [flatMap_dig_len, col_path_sib T i hi, List.length_map, List.length_range]
  simp only [List.length_append, le64_length, flatMap_fp_len, T.col_rows i hi,
    dig_len, hpathLen]
  omega

private theorem foldPath_treeOf {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (i : ℕ) (hi : i < 2 ^ D.depth) :
    foldPath H tag (T.treeOf 0 i) i ((List.range D.depth).map (fun l => T.treeOf l (sibling (i / 2 ^ l)))) =
      T.treeOf D.depth 0 := by
  suffices ∀ (k : ℕ) (hk : k ≤ D.depth) (base : ℕ) (hbase : base + k ≤ D.depth),
      foldPath H tag (T.treeOf base (i / 2 ^ base)) (i / 2 ^ base)
        ((List.range k).map (fun j => T.treeOf (base + j) (sibling (i / 2 ^ (base + j))))) =
      T.treeOf (base + k) (i / 2 ^ (base + k)) by
    have h := this D.depth (le_refl _) 0 (by omega)
    simpa [Nat.div_eq_of_lt hi] using h
  intro k
  induction k with
  | zero =>
    intro _ base _
    simp [foldPath]
  | succ m ih =>
    intro hk base hbase
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [foldPath, Nat.add_zero]
    have hlt : base < D.depth := by omega
    have hdivEq : (i / 2 ^ base) / 2 = i / 2 ^ (base + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    have hpow : 2 ^ D.depth = 2 ^ (D.depth - (base + 1)) * 2 ^ (base + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hpLt : i / 2 ^ (base + 1) < 2 ^ (D.depth - (base + 1)) := by
      rw [hpow] at hi
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
    have hstep :
        (if (i / 2 ^ base) % 2 = 0 then
          hashPair H tag (T.treeOf base (i / 2 ^ base)) (T.treeOf base (sibling (i / 2 ^ base)))
        else
          hashPair H tag (T.treeOf base (sibling (i / 2 ^ base))) (T.treeOf base (i / 2 ^ base))) =
        T.treeOf (base + 1) (i / 2 ^ (base + 1)) := by
      rw [T.parent_eq base hlt (i / 2 ^ (base + 1)) hpLt, ← hdivEq]
      split
      · rename_i he
        have h0 : 2 * ((i / 2 ^ base) / 2) = i / 2 ^ base := by omega
        have h1 : i / 2 ^ base + 1 = sibling (i / 2 ^ base) := by
          unfold sibling; simp [he]
        rw [h0, h1]
      · rename_i ho
        have h0 : 2 * ((i / 2 ^ base) / 2) = sibling (i / 2 ^ base) := by
          unfold sibling; simp [ho]; omega
        have h1 : sibling (i / 2 ^ base) + 1 = i / 2 ^ base := by
          unfold sibling; simp [ho]; omega
        rw [h0, h1]
    have hand : (i / 2 ^ base &&& 1) = (i / 2 ^ base) % 2 := Nat.and_one_is_mod _
    have hshr : ((i / 2 ^ base) >>> 1) = (i / 2 ^ base) / 2 := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]
    rw [hand, hshr, hstep, hdivEq]
    have hmapEq :
        (List.range m).map ((fun j => T.treeOf (base + j) (sibling (i / 2 ^ (base + j)))) ∘ Nat.succ) =
        (List.range m).map (fun j => T.treeOf (base + 1 + j) (sibling (i / 2 ^ (base + 1 + j)))) := by
      apply List.map_congr_left
      intro j _
      have heq : base + (j + 1) = base + 1 + j := by omega
      simp [heq]
    rw [hmapEq]
    have hrec := ih (by omega) (base + 1) (by omega)
    have hadd : base + 1 + m = base + (m + 1) := by omega
    rwa [hadd] at hrec

/-! ## 4. `packCandidate` totality on consistent trees -/

private theorem node_of_get? (tree : Nodes) (level pos : ℕ) (d : Dig)
    (h : tree.get? (level, pos) = some d) : node tree level pos = .ok d := by
  unfold node
  rw [h]

private theorem rdRecord_enc {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (i : ℕ) (hi : i < 2 ^ D.depth)
    (hd : 2 ^ D.depth ≤ 2 ^ 64) (rest : List UInt8) :
    rdRecord D (encColumn (T.colOf i) ++ rest) = .ok ((i, payloadOf T i, (T.colOf i).path), rest) := by
  have hpayLen := payloadOf_len T i hi
  have hpathLen : (T.colOf i).path.length = D.depth := by
    rw [col_path_sib T i hi, List.length_map, List.length_range]
  have hpathRd : rdMany nativeDig D.depth ((T.colOf i).path.flatMap (fun d => d.toList) ++ rest) =
      .ok ((T.colOf i).path, rest) := by
    have h := rdMany_enc (r := nativeDig) (enc := fun d : Dig => d.toList) (P := fun _ => True)
      (fun d r _ => nativeDig_enc d r) (T.colOf i).path rest (fun _ _ => trivial)
    simpa [hpathLen] using h
  have heq : encColumn (T.colOf i) ++ rest =
      le64 (UInt64.ofNat i) ++ (payloadOf T i ++ ((T.colOf i).path.flatMap (fun d => d.toList) ++ rest)) := by
    unfold encColumn payloadOf
    rw [T.col_j i hi]
    simp [List.append_assoc]
  rw [heq]
  unfold rdRecord
  rw [Rd.bnd_of_ok (rdPosition_enc D i hi hd _),
    Rd.bnd_of_ok (nativeTake_enc _ _ (8 * D.rows + 32) hpayLen),
    Rd.bnd_of_ok hpathRd]
  rfl

private theorem payloadTable_get? {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (ps : List ℕ) (init : Records)
    (hinit : ∀ i p, init.get? i = some p → p = payloadOf T i) :
    let tbl := (ps.map (fun i => (i, payloadOf T i, (T.colOf i).path))).foldl
      (fun table (i, data, _) => table.insertIfNew i data) init
    (∀ i p, tbl.get? i = some p → p = payloadOf T i) ∧
    (∀ i, (∃ v, init.get? i = some v) ∨ i ∈ ps → tbl.get? i = some (payloadOf T i)) := by
  induction ps generalizing init with
  | nil =>
    refine ⟨hinit, fun i hi => ?_⟩
    simp only [List.map_nil, List.foldl_nil]
    rcases hi with ⟨v, hv⟩ | hmem
    · rw [hv, hinit i v hv]
    · simp at hmem
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hinit' : ∀ i p, (init.insertIfNew x (payloadOf T x)).get? i = some p → p = payloadOf T i := by
      intro i p hg
      rw [rec_get?_insertIfNew] at hg
      split at hg
      · rename_i hc
        rcases hc with ⟨rfl, _⟩
        exact (Option.some.inj hg).symm
      · exact hinit i p hg
    obtain ⟨h1, h2⟩ := ih (init.insertIfNew x (payloadOf T x)) hinit'
    refine ⟨h1, fun i hi => h2 i ?_⟩
    rcases hi with ⟨v, hv⟩ | hmem
    · left
      rw [rec_get?_insertIfNew]
      split
      · exact ⟨payloadOf T x, rfl⟩
      · exact ⟨v, hv⟩
    · rcases List.mem_cons.mp hmem with rfl | htail
      · left
        rw [rec_get?_insertIfNew]
        cases init.get? i with
        | none => exact ⟨payloadOf T i, by simp⟩
        | some p => exact ⟨p, by simp⟩
      · exact Or.inr htail

private theorem pathZip_insertIfNew {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (i : ℕ) :
    ∀ (ls : List (Dig × ℕ)) (init : Nodes),
      (∀ p ∈ ls, p.2 < D.depth ∧ p.1 = T.treeOf p.2 (sibling (i / 2 ^ p.2))) →
      (∀ l q d, init.get? (l, q) = some d → d = T.treeOf l q) →
      let out := ls.foldl (fun t (d, level) => t.insertIfNew (level, sibling (i / 2 ^ level)) d) init
      (∀ l q d, out.get? (l, q) = some d → d = T.treeOf l q) ∧
      (∀ l q, (∃ v, init.get? (l, q) = some v) → out.get? (l, q) = some (T.treeOf l q)) ∧
      (∀ p ∈ ls, out.get? (p.2, sibling (i / 2 ^ p.2)) = some (T.treeOf p.2 (sibling (i / 2 ^ p.2)))) := by
  intro ls
  induction ls with
  | nil =>
    intro init _ hinit
    refine ⟨hinit, fun l q ⟨v, hv⟩ => by simp only [List.foldl_nil]; rw [hv, hinit l q v hv],
      fun _ hp => by simp at hp⟩
  | cons p ps ih =>
    intro init hls hinit
    have hp := hls p (by simp)
    have hps : ∀ q ∈ ps, q.2 < D.depth ∧ q.1 = T.treeOf q.2 (sibling (i / 2 ^ q.2)) :=
      fun q hq => hls q (by simp [hq])
    set k0 : ℕ × ℕ := (p.2, sibling (i / 2 ^ p.2))
    have hinit' : ∀ l q d, (init.insertIfNew k0 p.1).get? (l, q) = some d → d = T.treeOf l q := by
      intro l q d hg
      rw [node_get?_insertIfNew] at hg
      split at hg
      · rename_i hc
        rcases Prod.mk.inj hc.1 with ⟨rfl, rfl⟩
        rw [← Option.some.inj hg, hp.2]
      · exact hinit l q d hg
    have hmono : ∀ l q, (∃ v, init.get? (l, q) = some v) →
        ∃ v, (init.insertIfNew k0 p.1).get? (l, q) = some v := by
      intro l q ⟨v, hv⟩
      rw [node_get?_insertIfNew]
      split
      · exact ⟨p.1, rfl⟩
      · exact ⟨v, hv⟩
    have hself : ∃ v, (init.insertIfNew k0 p.1).get? k0 = some v := by
      rw [node_get?_insertIfNew]
      cases init.get? k0 with
      | none => exact ⟨p.1, by simp⟩
      | some d => exact ⟨d, by simp⟩
    obtain ⟨h1, h2, h3⟩ := ih (init.insertIfNew k0 p.1) hps hinit'
    simp only [List.foldl_cons]
    refine ⟨h1, fun l q hs => h2 l q (hmono l q hs), fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | htail
    · exact h2 q.2 (sibling (i / 2 ^ q.2)) hself
    · exact h3 q htail

private theorem siblingsTable_get? {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (ps : List ℕ) (hB : ∀ i ∈ ps, i < 2 ^ D.depth) (init : Nodes)
    (hinit : ∀ l q d, init.get? (l, q) = some d → d = T.treeOf l q) :
    let sibs := (ps.map (fun i => (i, payloadOf T i, (T.colOf i).path))).foldl
      (fun tree (i, _, path) =>
        path.zipIdx.foldl (fun t (d, level) => t.insertIfNew (level, sibling (i / 2 ^ level)) d) tree) init
    (∀ l q d, sibs.get? (l, q) = some d → d = T.treeOf l q) ∧
    (∀ l q, (∃ v, init.get? (l, q) = some v) → sibs.get? (l, q) = some (T.treeOf l q)) ∧
    (∀ i ∈ ps, ∀ l < D.depth, sibs.get? (l, sibling (i / 2 ^ l)) = some (T.treeOf l (sibling (i / 2 ^ l)))) := by
  induction ps generalizing init with
  | nil =>
    refine ⟨hinit, fun l q ⟨v, hv⟩ => by simp only [List.map_nil, List.foldl_nil]; rw [hv, hinit l q v hv],
      fun _ hi => by simp at hi⟩
  | cons x xs ih =>
    have hx : x < 2 ^ D.depth := hB x (by simp)
    have hxs : ∀ i ∈ xs, i < 2 ^ D.depth := fun i hi => hB i (by simp [hi])
    have hzip : ∀ p ∈ (T.colOf x).path.zipIdx,
        p.2 < D.depth ∧ p.1 = T.treeOf p.2 (sibling (x / 2 ^ p.2)) := by
      intro p hp
      rw [col_path_sib T x hx] at hp
      rw [List.mem_iff_getElem] at hp
      obtain ⟨idx, hidx, rfl⟩ := hp
      simp only [List.length_zipIdx, List.length_map, List.length_range] at hidx
      simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_range, zero_add]
      exact ⟨hidx, trivial⟩
    obtain ⟨ha1, ha2, ha3⟩ := pathZip_insertIfNew T x (T.colOf x).path.zipIdx init hzip hinit
    set init' := (T.colOf x).path.zipIdx.foldl
      (fun t (d, level) => t.insertIfNew (level, sibling (x / 2 ^ level)) d) init
    obtain ⟨hb1, hb2, hb3⟩ := ih hxs init' ha1
    simp only [List.map_cons, List.foldl_cons]
    refine ⟨hb1, fun l q hs => hb2 l q ⟨T.treeOf l q, ha2 l q hs⟩, fun i hi l hl => ?_⟩
    rcases List.mem_cons.mp hi with rfl | htail
    · have hmemZip : (T.treeOf l (sibling (i / 2 ^ l)), l) ∈ (T.colOf i).path.zipIdx := by
        rw [col_path_sib T i hx, List.mem_iff_getElem]
        refine ⟨l, by simp [hl], ?_⟩
        simp
      have hgot := ha3 _ hmemZip
      exact hb2 l (sibling (i / 2 ^ l)) ⟨T.treeOf l (sibling (i / 2 ^ l)), hgot⟩
    · exact hb3 i htail l hl

/-- Frontier digests emitted at each level `0 .. D.depth - 1`. -/
private def expectedFrontiers {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (positions : List ℕ) : List (List Dig) :=
  (List.range D.depth).map (fun l => (missingSiblings (selectedAt positions l)).map (T.treeOf l))

/-- Exact compact bytes produced by `packCandidate` for `positions` in tree `T`. -/
private def expectedCompact {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (positions : List ℕ) : List UInt8 :=
  positions.flatMap (le64 ∘ UInt64.ofNat) ++
  ((selectedAt positions 0).map (payloadOf T)).flatten ++
  (expectedFrontiers T positions).flatten.flatMap (fun d => d.toList)

private theorem list_mapM_ok {α β : Type} (f : α → Except String β) (g : α → β) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = .ok (g x)) → xs.mapM f = .ok (xs.map g) := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    simp only [List.mapM_cons, List.map_cons, h x (by simp), Bind.bind, Except.bind]
    rw [ih (fun y hy => h y (by simp [hy]))]
    rfl

private theorem packCandidate_foldl_frontiers {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (positions : List ℕ) (sibs : Nodes)
    (hsibs : ∀ i ∈ positions, ∀ l < D.depth,
      sibs.get? (l, sibling (i / 2 ^ l)) = some (T.treeOf l (sibling (i / 2 ^ l)))) :
    ∀ (k : ℕ) (_hk : k ≤ D.depth),
      (List.range k).foldlM (fun (a : List ℕ × List (List Dig)) level => do
        let frontier ← (missingSiblings a.1).mapM (node sibs level)
        pure (sortedUnique (a.1.map (fun i => i / 2)), frontier :: a.2))
        (selectedAt positions 0, []) =
      .ok (selectedAt positions k,
        ((List.range k).map (fun l => (missingSiblings (selectedAt positions l)).map (T.treeOf l))).reverse) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
    intro hk
    rw [List.range_succ, List.foldlM_append, ih (by omega)]
    simp only [Bind.bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
    have hmap : (missingSiblings (selectedAt positions m)).mapM (node sibs m) =
        .ok ((missingSiblings (selectedAt positions m)).map (T.treeOf m)) := by
      apply list_mapM_ok
      intro s hs
      have hq : sibling s ∈ selectedAt positions m := ((mem_missingSiblings_iff _ _).mp hs).1
      obtain ⟨i, hi, heq⟩ := (mem_selectedAt_iff positions m (sibling s)).mp hq
      have hsEq : s = sibling (i / 2 ^ m) := by rw [heq, sibling_involutive]
      rw [hsEq]
      unfold node
      rw [hsibs i hi m (by omega)]
    rw [hmap]
    simp only [pure, Except.pure, List.map_append, List.map_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append]
    rfl

private theorem jOutColumnsLimit_val (count rows depth lim : ℕ)
    (h : OutWire.jOutColumnsLimit count rows depth = .ok lim) :
    0 < count ∧ lim = count * (8 + (8 * rows + 32) + 32 * depth) := by
  unfold OutWire.jOutColumnsLimit at h
  dsimp only at h
  by_cases h1 : count = 0 ∨ rows = 0 ∨ 30 < depth
  · rw [ite_eq_left h1] at h; cases h
  · rw [ite_eq_right h1] at h
    by_cases h2 : 2 ^ 64 ≤ rows * 8 + 32
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h
      by_cases h3 : 2 ^ 64 ≤ count * (8 + (rows * 8 + 32) + 32 * depth)
      · rw [ite_eq_left h3] at h; cases h
      · rw [ite_eq_right h3] at h
        have hEq := Except.ok.inj h
        refine ⟨by omega, ?_⟩
        rw [← hEq]
        ring

private theorem native_length_eq {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (positions : List ℕ) (hB : ∀ i ∈ positions, i < 2 ^ D.depth) :
    ((positions.map T.colOf).flatMap encColumn).length =
      positions.length * (8 + (8 * D.rows + 32) + 32 * D.depth) := by
  induction positions with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons,
      encColumn_len T x (hB x (by simp)), ih (fun i hi => hB i (by simp [hi]))]
    ring

/-- **`packCandidate` totality**: on any consistent Merkle tree `T` and valid query list `positions`,
`packCandidate` deterministically returns `.ok (expectedCompact T positions)`. -/
private theorem packCandidate_total {H : HIn → Dig} {tag : MTag} {D : Columns} {lim : ℕ}
    (T : ConsistentTree H tag D) (positions : List ℕ)
    (hLim : OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim)
    (hLen : positions.length = D.count)
    (hB : ∀ i ∈ positions, i < 2 ^ D.depth) :
    packCandidate D ((positions.map T.colOf).flatMap encColumn) =
      .ok (expectedCompact T positions) := by
  have hd64 := jOutColumnsLimit_depth D.count D.rows D.depth lim hLim
  have hLimEq := (jOutColumnsLimit_val D.count D.rows D.depth lim hLim).2
  have hNatLen : ((positions.map T.colOf).flatMap encColumn).length = lim := by
    rw [native_length_eq T positions hB, hLen, hLimEq]
  have hRd : rdMany (rdRecord D) D.count ((positions.map T.colOf).flatMap encColumn) =
      .ok (positions.map (fun i => (i, payloadOf T i, (T.colOf i).path)), []) := by
    have hGen : ∀ (ps : List ℕ) (rest : List UInt8), (∀ i ∈ ps, i < 2 ^ D.depth) →
        rdMany (rdRecord D) ps.length ((ps.map T.colOf).flatMap encColumn ++ rest) =
          .ok (ps.map (fun i => (i, payloadOf T i, (T.colOf i).path)), rest) := by
      intro ps
      induction ps with
      | nil => intro rest _; simp [rdMany, Rd.ret]
      | cons x xs ih =>
        intro rest hps
        simp only [List.length_cons, List.map_cons, List.flatMap_cons, List.append_assoc, rdMany]
        rw [Rd.bnd_of_ok (rdRecord_enc T x (hps x (by simp)) hd64 _),
          Rd.bnd_of_ok (ih rest (fun i hi => hps i (by simp [hi])))]
        rfl
    have h0 := hGen positions [] hB
    simpa [hLen] using h0
  have hPay := (payloadTable_get? T positions ∅ (fun i p h => by rw [rec_get?_empty] at h; cases h)).2
  have hSib := (siblingsTable_get? T positions hB ∅ (fun l q d h => by rw [node_get?_empty] at h; cases h)).2.2
  set items := positions.map (fun i => (i, payloadOf T i, (T.colOf i).path))
  set payloads : Records := items.foldl (fun table (i, data, _) => table.insertIfNew i data) ∅
  set siblings : Nodes := items.foldl (fun tree (i, _, path) =>
    path.zipIdx.foldl (fun t (d, level) => t.insertIfNew (level, sibling (i / 2 ^ level)) d) tree) ∅
  have hPosEq : items.map Prod.fst = positions := by
    simp only [items, List.map_map]
    exact List.map_id' positions
  have hColsMap : (selectedAt positions 0).mapM (fun i =>
      match payloads.get? i with
      | some data => Except.ok data
      | none => Except.error "missing native column") =
      .ok ((selectedAt positions 0).map (payloadOf T)) := by
    apply list_mapM_ok
    intro i hi
    have hmem : i ∈ positions := ((sortedUnique_exact positions).2 i).mp hi
    rw [hPay i (Or.inr hmem)]
  have hFront := packCandidate_foldl_frontiers T positions siblings hSib D.depth (le_refl _)
  unfold packCandidate
  simp only [hLim, hNatLen, ne_eq, not_true_eq_false, ↓reduceIte, hRd, List.isEmpty_nil,
    Bool.not_true, Bind.bind, Except.bind, pure, Except.pure]
  change (do
    let columns ← (sortedUnique (items.map Prod.fst)).mapM (fun i =>
      match payloads.get? i with
      | some data => Except.ok data
      | none => Except.error "missing native column")
    let (_, frontiers) ← (List.range D.depth).foldlM (fun (a : List ℕ × List (List Dig)) level => do
      let frontier ← (missingSiblings a.1).mapM (node siblings level)
      pure (sortedUnique (a.1.map (fun i => i / 2)), frontier :: a.2)) (sortedUnique (items.map Prod.fst), [])
    pure ((items.map Prod.fst).flatMap (le64 ∘ UInt64.ofNat) ++ columns.flatten ++
      frontiers.reverse.flatten.flatMap (fun (d : Dig) => d.toList))) =
    .ok (expectedCompact T positions)
  rw [hPosEq]
  change (do
    let columns ← (selectedAt positions 0).mapM (fun i =>
      match payloads.get? i with
      | some data => Except.ok data
      | none => Except.error "missing native column")
    let (_, frontiers) ← (List.range D.depth).foldlM (fun (a : List ℕ × List (List Dig)) level => do
      let frontier ← (missingSiblings a.1).mapM (node siblings level)
      pure (sortedUnique (a.1.map (fun i => i / 2)), frontier :: a.2)) (selectedAt positions 0, [])
    pure (positions.flatMap (le64 ∘ UInt64.ofNat) ++ columns.flatten ++
      frontiers.reverse.flatten.flatMap (fun (d : Dig) => d.toList))) =
    .ok (expectedCompact T positions)
  rw [hColsMap]
  simp only [Bind.bind, Except.bind]
  simp only [Bind.bind, Except.bind] at hFront
  rw [hFront]
  simp only [pure, Except.pure, List.reverse_reverse]
  rfl

/-! ## 5. `expand` roundtrip on `expectedCompact`, `pack_total`, and `packOut_total` -/

private theorem readInitialLevel_ok {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (sel : List ℕ) (hB : ∀ i ∈ sel, i < 2 ^ D.depth)
    (rest : List UInt8) :
    ∃ records tree,
      readInitialLevel H tag D sel ((sel.map (payloadOf T)).flatten ++ rest) =
        .ok (records, tree, rest) ∧
      (∀ i ∈ sel, records.get? i = some (payloadOf T i)) ∧
      (∀ i ∈ sel, tree.get? (0, i) = some (T.treeOf 0 i)) ∧
      (∀ l q d, tree.get? (l, q) = some d → d = T.treeOf l q) := by
  suffices ∀ (xs : List ℕ) (hxs : ∀ i ∈ xs, i < 2 ^ D.depth) (recs : Records) (tr : Nodes),
      (∀ i p, recs.get? i = some p → p = payloadOf T i) →
      (∀ l q d, tr.get? (l, q) = some d → d = T.treeOf l q) →
      ∃ recs' tr',
        xs.foldlM (fun (a : Records × Nodes × List UInt8) i => do
          let (payload, rem) ← nativeTake (8 * D.rows + 32) a.2.2
          let h ← payloadLeaf H tag D payload
          pure (a.1.insert i payload, a.2.1.insert (0, i) h, rem))
          (recs, tr, (xs.map (payloadOf T)).flatten ++ rest) =
        .ok (recs', tr', rest) ∧
        (∀ i, (∃ v, recs.get? i = some v) ∨ i ∈ xs → recs'.get? i = some (payloadOf T i)) ∧
        (∀ l q, (∃ v, tr.get? (l, q) = some v) → tr'.get? (l, q) = some (T.treeOf l q)) ∧
        (∀ i ∈ xs, tr'.get? (0, i) = some (T.treeOf 0 i)) ∧
        (∀ l q d, tr'.get? (l, q) = some d → d = T.treeOf l q) by
    obtain ⟨recs, tr, hEq, hR, _, hT0, hTAg⟩ :=
      this sel hB ∅ ∅ (fun _ _ h => by rw [rec_get?_empty] at h; cases h)
        (fun _ _ _ h => by rw [node_get?_empty] at h; cases h)
    exact ⟨recs, tr, hEq, fun i hi => hR i (Or.inr hi), hT0, hTAg⟩
  intro xs
  induction xs with
  | nil =>
    intro _ recs tr hr ht
    refine ⟨recs, tr, rfl, fun i hi => ?_, fun l q ⟨v, hv⟩ => by rw [hv, ht l q v hv],
      fun _ h => by simp at h, ht⟩
    rcases hi with ⟨v, hv⟩ | hm
    · rw [hv, hr i v hv]
    · simp at hm
  | cons x xs ih =>
    intro hxs recs tr hr ht
    have hx : x < 2 ^ D.depth := hxs x (by simp)
    have htail : ∀ i ∈ xs, i < 2 ^ D.depth := fun i hi => hxs i (by simp [hi])
    have htake : nativeTake (8 * D.rows + 32)
        (payloadOf T x ++ ((xs.map (payloadOf T)).flatten ++ rest)) =
        .ok (payloadOf T x, (xs.map (payloadOf T)).flatten ++ rest) :=
      nativeTake_enc _ _ (8 * D.rows + 32) (payloadOf_len T x hx)
    have hleaf : payloadLeaf H tag D (payloadOf T x) = .ok (T.treeOf 0 x) := by
      unfold payloadOf
      rw [payloadLeaf_enc H tag D (T.colOf x) (T.col_canon x hx) (T.col_rows x hx), ← T.leaf_eq x hx]
    have hr' : ∀ i p, (recs.insert x (payloadOf T x)).get? i = some p → p = payloadOf T i := by
      intro i p hg
      rw [rec_get?_insert] at hg
      split at hg
      · subst_vars; exact (Option.some.inj hg).symm
      · exact hr i p hg
    have ht' : ∀ l q d, (tr.insert (0, x) (T.treeOf 0 x)).get? (l, q) = some d → d = T.treeOf l q := by
      intro l q d hg
      rw [node_get?_insert] at hg
      split at hg
      · rename_i hc
        rcases Prod.mk.inj hc with ⟨rfl, rfl⟩
        exact (Option.some.inj hg).symm
      · exact ht l q d hg
    obtain ⟨recs', tr', hRec, hR, hTmono, hTxs, hTag⟩ :=
      ih htail (recs.insert x (payloadOf T x)) (tr.insert (0, x) (T.treeOf 0 x)) hr' ht'
    refine ⟨recs', tr', ?_, ?_, ?_, ?_, hTag⟩
    · simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.foldlM_cons,
        htake, hleaf, Bind.bind, Except.bind, pure, Except.pure]
      exact hRec
    · intro i hi
      apply hR i
      rcases hi with ⟨v, hv⟩ | hm
      · left; rw [rec_get?_insert]; split
        · exact ⟨payloadOf T x, rfl⟩
        · exact ⟨v, hv⟩
      · rcases List.mem_cons.mp hm with rfl | hmem
        · left; rw [rec_get?_insert]; exact ⟨payloadOf T i, by simp⟩
        · exact Or.inr hmem
    · intro l q ⟨v, hv⟩
      apply hTmono l q
      rw [node_get?_insert]; split
      · exact ⟨T.treeOf 0 x, rfl⟩
      · exact ⟨v, hv⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hmem
      · apply hTmono 0 i
        rw [node_get?_insert]; exact ⟨T.treeOf 0 i, by simp⟩
      · exact hTxs i hmem

private theorem readMissingSiblings_ok {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (level : ℕ) (ms : List ℕ) (tr : Nodes) (rest : List UInt8)
    (ht : ∀ l q d, tr.get? (l, q) = some d → d = T.treeOf l q) :
    ∃ full,
      ms.foldlM (fun (acc : Nodes × List UInt8) i => do
        let (d, raw) ← nativeDig acc.2
        pure (acc.1.insert (level, i) d, raw))
        (tr, (ms.map (T.treeOf level)).flatMap (fun d => d.toList) ++ rest) =
      .ok (full, rest) ∧
      (∀ l q, (∃ v, tr.get? (l, q) = some v) → full.get? (l, q) = some (T.treeOf l q)) ∧
      (∀ s ∈ ms, full.get? (level, s) = some (T.treeOf level s)) ∧
      (∀ l q d, full.get? (l, q) = some d → d = T.treeOf l q) := by
  induction ms generalizing tr with
  | nil =>
    refine ⟨tr, rfl, fun l q ⟨v, hv⟩ => by rw [hv, ht l q v hv], fun _ h => by simp at h, ht⟩
  | cons s ss ih =>
    have hdig : nativeDig ((T.treeOf level s).toList ++
        ((ss.map (T.treeOf level)).flatMap (fun d => d.toList) ++ rest)) =
        .ok (T.treeOf level s, (ss.map (T.treeOf level)).flatMap (fun d => d.toList) ++ rest) :=
      nativeDig_enc _ _
    have ht' : ∀ l q d, (tr.insert (level, s) (T.treeOf level s)).get? (l, q) = some d → d = T.treeOf l q := by
      intro l q d hg
      rw [node_get?_insert] at hg
      split at hg
      · rename_i hc
        rcases Prod.mk.inj hc with ⟨rfl, rfl⟩
        exact (Option.some.inj hg).symm
      · exact ht l q d hg
    obtain ⟨full, hRec, hMono, hSs, hAg⟩ := ih (tr.insert (level, s) (T.treeOf level s)) ht'
    refine ⟨full, ?_, ?_, ?_, hAg⟩
    · simp only [List.map_cons, List.flatMap_cons, List.append_assoc, List.foldlM_cons,
        hdig, Bind.bind, Except.bind, pure, Except.pure]
      exact hRec
    · intro l q ⟨v, hv⟩
      apply hMono l q
      rw [node_get?_insert]; split
      · exact ⟨T.treeOf level s, rfl⟩
      · exact ⟨v, hv⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · apply hMono level x
        rw [node_get?_insert]; exact ⟨T.treeOf level x, by simp⟩
      · exact hSs x hmem

private theorem buildParents_ok {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (level : ℕ) (hl : level < D.depth) (parents : List ℕ)
    (hpB : ∀ p ∈ parents, p < 2 ^ (D.depth - (level + 1))) (full : Nodes)
    (hfull : ∀ l q d, full.get? (l, q) = some d → d = T.treeOf l q)
    (hch : ∀ p ∈ parents,
      full.get? (level, 2 * p) = some (T.treeOf level (2 * p)) ∧
      full.get? (level, 2 * p + 1) = some (T.treeOf level (2 * p + 1))) :
    ∃ next,
      parents.foldlM (fun (tree : Nodes) i => do
        let left ← node tree level (2 * i)
        let right ← node tree level (2 * i + 1)
        pure (tree.insert (level + 1, i) (hashPair H tag left right))) full = .ok next ∧
      (∀ l q, (∃ v, full.get? (l, q) = some v) → next.get? (l, q) = some (T.treeOf l q)) ∧
      (∀ p ∈ parents, next.get? (level + 1, p) = some (T.treeOf (level + 1) p)) ∧
      (∀ l q d, next.get? (l, q) = some d → d = T.treeOf l q) := by
  induction parents generalizing full with
  | nil =>
    refine ⟨full, rfl, fun l q ⟨v, hv⟩ => by rw [hv, hfull l q v hv], fun _ h => by simp at h, hfull⟩
  | cons p ps ih =>
    have hp := hpB p (by simp)
    have hpair := hch p (by simp)
    have hL : node full level (2 * p) = .ok (T.treeOf level (2 * p)) := by
      unfold node; rw [hpair.1]
    have hR : node full level (2 * p + 1) = .ok (T.treeOf level (2 * p + 1)) := by
      unfold node; rw [hpair.2]
    have hHash : hashPair H tag (T.treeOf level (2 * p)) (T.treeOf level (2 * p + 1)) =
        T.treeOf (level + 1) p := (T.parent_eq level hl p hp).symm
    have hf' : ∀ l q d, (full.insert (level + 1, p) (T.treeOf (level + 1) p)).get? (l, q) = some d →
        d = T.treeOf l q := by
      intro l q d hg
      rw [node_get?_insert] at hg
      split at hg
      · rename_i hc
        rcases Prod.mk.inj hc with ⟨rfl, rfl⟩
        exact (Option.some.inj hg).symm
      · exact hfull l q d hg
    have hch' : ∀ q ∈ ps,
        (full.insert (level + 1, p) (T.treeOf (level + 1) p)).get? (level, 2 * q) =
          some (T.treeOf level (2 * q)) ∧
        (full.insert (level + 1, p) (T.treeOf (level + 1) p)).get? (level, 2 * q + 1) =
          some (T.treeOf level (2 * q + 1)) := by
      intro q hq
      have hq0 := hch q (by simp [hq])
      constructor
      · rw [node_get?_insert]
        have hne : (level + 1, p) ≠ (level, 2 * q) := by intro h; have := Prod.mk.inj h; omega
        rw [ite_eq_right hne, hq0.1]
      · rw [node_get?_insert]
        have hne : (level + 1, p) ≠ (level, 2 * q + 1) := by intro h; have := Prod.mk.inj h; omega
        rw [ite_eq_right hne, hq0.2]
    obtain ⟨next, hRec, hMono, hPs, hAg⟩ :=
      ih (fun q hq => hpB q (by simp [hq])) (full.insert (level + 1, p) (T.treeOf (level + 1) p)) hf' hch'
    refine ⟨next, ?_, ?_, ?_, hAg⟩
    · simp only [List.foldlM_cons, hL, hR, hHash, Bind.bind, Except.bind, pure, Except.pure]
      exact hRec
    · intro l q ⟨v, hv⟩
      apply hMono l q
      rw [node_get?_insert]; split
      · exact ⟨T.treeOf (level + 1) p, rfl⟩
      · exact ⟨v, hv⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · apply hMono (level + 1) q
        rw [node_get?_insert]; exact ⟨T.treeOf (level + 1) q, by simp⟩
      · exact hPs q hmem

private theorem readParentLevels_ok {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (positions : List ℕ) (hB : ∀ i ∈ positions, i < 2 ^ D.depth)
    (tree0 : Nodes)
    (ht0 : ∀ i ∈ selectedAt positions 0, tree0.get? (0, i) = some (T.treeOf 0 i))
    (htAg : ∀ l q d, tree0.get? (l, q) = some d → d = T.treeOf l q) :
    ∀ (k : ℕ) (_hk : k ≤ D.depth) (rest : List UInt8),
      ∃ tree,
        (List.range k).foldlM (fun a level => readParentLevel H tag level a)
          (selectedAt positions 0, tree0,
            (((List.range k).map (fun l => (missingSiblings (selectedAt positions l)).map (T.treeOf l))).flatten.flatMap
              (fun d => d.toList)) ++ rest) =
        .ok (selectedAt positions k, tree, rest) ∧
        (∀ q ∈ selectedAt positions k, tree.get? (k, q) = some (T.treeOf k q)) ∧
        (∀ i ∈ positions, ∀ l < k,
          tree.get? (l, sibling (i / 2 ^ l)) = some (T.treeOf l (sibling (i / 2 ^ l)))) ∧
        (∀ l q d, tree.get? (l, q) = some d → d = T.treeOf l q) := by
  intro k
  induction k with
  | zero =>
    intro _ rest
    exact ⟨tree0, rfl, ht0, fun _ _ l hl => by omega, htAg⟩
  | succ m ih =>
    intro hk rest
    set tailBytes : List UInt8 :=
      ((missingSiblings (selectedAt positions m)).map (T.treeOf m)).flatMap (fun d => d.toList) ++ rest
    have hBytesEq :
        (((List.range (m + 1)).map (fun l => (missingSiblings (selectedAt positions l)).map (T.treeOf l))).flatten.flatMap
          (fun d => d.toList)) ++ rest =
        (((List.range m).map (fun l => (missingSiblings (selectedAt positions l)).map (T.treeOf l))).flatten.flatMap
          (fun d => d.toList)) ++ tailBytes := by
      simp [tailBytes, List.range_succ, List.map_append, List.flatten_append, List.flatMap_append,
        List.append_assoc]
    obtain ⟨trM, hM, hSelM, hSibM, hAgM⟩ := ih (by omega) tailBytes
    obtain ⟨full, hMiss, hMono1, hGotMiss, hAgFull⟩ :=
      readMissingSiblings_ok T m (missingSiblings (selectedAt positions m)) trM rest hAgM
    have hch : ∀ p ∈ selectedAt positions (m + 1),
        full.get? (m, 2 * p) = some (T.treeOf m (2 * p)) ∧
        full.get? (m, 2 * p + 1) = some (T.treeOf m (2 * p + 1)) := by
      intro p hp
      have hcov := div_two_children_covered (selectedAt positions m) p hp
      constructor
      · rcases hcov.1 with h0 | h0
        · exact hMono1 m (2 * p) ⟨T.treeOf m (2 * p), hSelM (2 * p) h0⟩
        · exact hGotMiss (2 * p) h0
      · rcases hcov.2 with h1 | h1
        · exact hMono1 m (2 * p + 1) ⟨T.treeOf m (2 * p + 1), hSelM (2 * p + 1) h1⟩
        · exact hGotMiss (2 * p + 1) h1
    have hpB : ∀ p ∈ selectedAt positions (m + 1), p < 2 ^ (D.depth - (m + 1)) :=
      fun p hp => selectedAt_lt positions D.depth hB (m + 1) hk p hp
    obtain ⟨next, hPar, hMono2, hGotPar, hAgNext⟩ :=
      buildParents_ok T m (by omega) (selectedAt positions (m + 1)) hpB full hAgFull hch
    refine ⟨next, ?_, hGotPar, ?_, hAgNext⟩
    · rw [hBytesEq, List.range_succ, List.foldlM_append, hM]
      simp only [Bind.bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
      unfold readParentLevel
      dsimp only [tailBytes]
      rw [hMiss]
      simp only [Bind.bind, Except.bind]
      have hPar' : (sortedUnique ((selectedAt positions m).map (fun i => i / 2))).foldlM
          (fun (tree : Nodes) i => do
            let left ← node tree m (2 * i)
            let right ← node tree m (2 * i + 1)
            pure (tree.insert (m + 1, i) (hashPair H tag left right))) full = .ok next := hPar
      simp only [Bind.bind, Except.bind] at hPar'
      rw [hPar']
      rfl
    · intro i hi l hl
      by_cases hlt : l < m
      · have h1 := hMono1 l (sibling (i / 2 ^ l)) ⟨T.treeOf l (sibling (i / 2 ^ l)), hSibM i hi l hlt⟩
        exact hMono2 l (sibling (i / 2 ^ l)) ⟨T.treeOf l (sibling (i / 2 ^ l)), h1⟩
      · have heq : l = m := by omega
        subst heq
        have hq : i / 2 ^ l ∈ selectedAt positions l :=
          (mem_selectedAt_iff positions l (i / 2 ^ l)).mpr ⟨i, hi, rfl⟩
        by_cases hmem : sibling (i / 2 ^ l) ∈ selectedAt positions l
        · have h1 := hMono1 l (sibling (i / 2 ^ l)) ⟨T.treeOf l (sibling (i / 2 ^ l)), hSelM _ hmem⟩
          exact hMono2 l (sibling (i / 2 ^ l)) ⟨T.treeOf l (sibling (i / 2 ^ l)), h1⟩
        · have hms : sibling (i / 2 ^ l) ∈ missingSiblings (selectedAt positions l) := by
            rw [mem_missingSiblings_iff, sibling_involutive]
            exact ⟨hq, hmem⟩
          have h1 := hGotMiss _ hms
          exact hMono2 l (sibling (i / 2 ^ l)) ⟨T.treeOf l (sibling (i / 2 ^ l)), h1⟩

private theorem readRestored_ok {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTree H tag D) (records : Records) (tree : Nodes) (i : ℕ)
    (hi : i < 2 ^ D.depth)
    (hrec : records.get? i = some (payloadOf T i))
    (hsib : ∀ l < D.depth, tree.get? (l, sibling (i / 2 ^ l)) = some (T.treeOf l (sibling (i / 2 ^ l)))) :
    readRestored D records tree i = .ok (encColumn (T.colOf i)) := by
  have hPathM : (List.range D.depth).mapM (fun l => node tree l (sibling (i / 2 ^ l))) =
      .ok ((T.colOf i).path) := by
    rw [col_path_sib T i hi]
    apply list_mapM_ok
    intro l hl
    exact node_of_get? tree l _ _ (hsib l (List.mem_range.mp hl))
  unfold readRestored
  rw [hrec]
  simp only [Bind.bind, Except.bind, hPathM, pure, Except.pure]
  unfold encColumn payloadOf
  rw [T.col_j i hi]
  simp [List.append_assoc]

/-- **`expand` roundtrip on `expectedCompact`**: restores the exact native bytes byte-for-byte. -/
private theorem expand_expectedCompact {H : HIn → Dig} {tag : MTag} {D : Columns} {lim : ℕ}
    (T : ConsistentTree H tag D) (positions : List ℕ)
    (hLim : OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim)
    (hLen : positions.length = D.count)
    (hB : ∀ i ∈ positions, i < 2 ^ D.depth) :
    expand H tag D (T.treeOf D.depth 0) (expectedCompact T positions) =
      .ok ((positions.map T.colOf).flatMap encColumn) := by
  have hd64 := jOutColumnsLimit_depth D.count D.rows D.depth lim hLim
  have hCountPos := (jOutColumnsLimit_val D.count D.rows D.depth lim hLim).1
  have hne : positions ≠ [] := by intro h; rw [h] at hLen; simp at hLen; omega
  set colsBytes := ((selectedAt positions 0).map (payloadOf T)).flatten
  set frontBytes := (expectedFrontiers T positions).flatten.flatMap (fun d => d.toList)
  have hRdPos : rdMany (rdPosition D) D.count (expectedCompact T positions) =
      .ok (positions, colsBytes ++ frontBytes) := by
    unfold expectedCompact
    rw [List.append_assoc]
    have h := rdMany_enc (r := rdPosition D) (enc := le64 ∘ UInt64.ofNat)
      (P := fun j => j < 2 ^ D.depth)
      (fun j r hj => rdPosition_enc D j hj hd64 r) positions (colsBytes ++ frontBytes) hB
    simpa [hLen] using h
  have hSel0B : ∀ i ∈ selectedAt positions 0, i < 2 ^ D.depth :=
    fun i hi => hB i (((sortedUnique_exact positions).2 i).mp hi)
  obtain ⟨records, tree0, hInit, hRecs, hTr0, hTrAg0⟩ :=
    readInitialLevel_ok T (selectedAt positions 0) hSel0B frontBytes
  obtain ⟨treeF, hParents, hSelD, hSibsF, _⟩ :=
    readParentLevels_ok T positions hB tree0 hTr0 hTrAg0 D.depth (le_refl _) []
  have hRoot : node treeF D.depth 0 = .ok (T.treeOf D.depth 0) := by
    unfold node
    rw [hSelD 0 (zero_mem_selectedAt_depth positions D.depth hne hB)]
  have hRestored : positions.mapM (readRestored D records treeF) =
      .ok (positions.map (fun i => encColumn (T.colOf i))) := by
    apply list_mapM_ok
    intro i hi
    exact readRestored_ok T records treeF i (hB i hi)
      (hRecs i (((sortedUnique_exact positions).2 i).mpr hi)) (hSibsF i hi)
  unfold expand
  simp only [hLim, hRdPos, Bind.bind, Except.bind]
  change (do
    let (records', tree0', rest1) ← readInitialLevel H tag D (selectedAt positions 0) (colsBytes ++ frontBytes)
    let (_, treeF', ending) ← (List.range D.depth).foldlM
      (fun a level => readParentLevel H tag level a) (selectedAt positions 0, tree0', rest1)
    let actual ← node treeF' D.depth 0
    if !ending.isEmpty || actual ≠ T.treeOf D.depth 0 then
      .error "compact proof extent or commitment root differs"
    else
      let restored ← positions.mapM (readRestored D records' treeF')
      pure restored.flatten) = .ok ((positions.map T.colOf).flatMap encColumn)
  rw [hInit]
  simp only [Bind.bind, Except.bind]
  have hParents' : (List.range D.depth).foldlM
      (fun a level => readParentLevel H tag level a) (selectedAt positions 0, tree0, frontBytes) =
      .ok (selectedAt positions D.depth, treeF, []) := by
    simpa [frontBytes, expectedFrontiers] using hParents
  rw [hParents']
  simp only [hRoot, List.isEmpty_nil, Bool.not_true, ne_eq,
    not_true_eq_false, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hRestored, pure, Except.pure]
  congr 1
  have hflat : ∀ (ps : List ℕ), (ps.map (fun i => encColumn (T.colOf i))).flatten =
      (ps.map T.colOf).flatMap encColumn := by
    intro ps
    induction ps with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]
  exact hflat positions

/-- **Deterministic totality of `RetainedFrontier.pack`**: ZERO random refusal sites.
On any consistent Merkle tree `T` and in-range query list `positions` of length `D.count`,
`pack` ALWAYS succeeds (returning `compact` with `compact.length ≤ lim` that expands back to `native`). -/
theorem pack_total {H : HIn → Dig} {tag : MTag} {D : Columns} {lim : ℕ}
    (T : ConsistentTree H tag D) (positions : List ℕ)
    (hLim : OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim)
    (hLen : positions.length = D.count)
    (hB : ∀ i ∈ positions, i < 2 ^ D.depth) :
    ∃ compact,
      pack H tag D (T.treeOf D.depth 0) ((positions.map T.colOf).flatMap encColumn) = .ok compact ∧
      compact.length ≤ lim ∧
      expand H tag D (T.treeOf D.depth 0) compact = .ok ((positions.map T.colOf).flatMap encColumn) := by
  have hp : pack H tag D (T.treeOf D.depth 0) ((positions.map T.colOf).flatMap encColumn) =
      .ok (expectedCompact T positions) := by
    unfold pack
    rw [packCandidate_total T positions hLim hLen hB]
    simp only [Bind.bind, Except.bind]
    rw [expand_expectedCompact T positions hLim hLen hB]
    simp only [↓reduceIte]
  exact ⟨expectedCompact T positions, hp,
    pack_within_native_extent H tag D (T.treeOf D.depth 0) _ _ lim hLim hp,
    expand_of_pack H tag D (T.treeOf D.depth 0) _ _ hp⟩

/-- **Deterministic totality of `RetainedFrontier.packOut`**: ZERO random refusal sites
for all three OUT-C retained opening groups (`i = 0, 1, 2`) when `lim < 2 ^ 32`. -/
theorem packOut_total {H : HIn → Dig} {tag : MTag} {g : StageGeom} {i : ℕ} {D : Columns} {lim : ℕ}
    (hd : outColumns g i = some D)
    (hLim : OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim)
    (hLim32 : lim < 2 ^ 32)
    (T : ConsistentTree H tag D) (positions : List ℕ)
    (hLen : positions.length = D.count)
    (hB : ∀ j ∈ positions, j < 2 ^ D.depth)
    (clearBytes : List UInt8) (hClr : clearBytes.length = outClearLen g i) :
    ∃ compact,
      compact.length ≤ lim ∧
      packOut H tag g i (clearBytes ++ (positions.map T.colOf).flatMap encColumn) =
        .ok (clearBytes ++ leBytes 4 compact.length ++ compact) := by
  have hd64 := jOutColumnsLimit_depth D.count D.rows D.depth lim hLim
  obtain ⟨hCountPos, hLimEq⟩ := jOutColumnsLimit_val D.count D.rows D.depth lim hLim
  have hNatLen : ((positions.map T.colOf).flatMap encColumn).length = lim := by
    rw [native_length_eq T positions hB, hLen, hLimEq]
  obtain ⟨compact, hPack, hCmpLe, _⟩ := pack_total T positions hLim hLen hB
  have hCmp32 : ¬ (2 ^ 32 ≤ compact.length) := by omega
  have hRoot : nativeRoot H tag D ((positions.map T.colOf).flatMap encColumn) = .ok (T.treeOf D.depth 0) := by
    cases positions with
    | nil => simp at hLen; omega
    | cons j0 rest =>
      have hj0 : j0 < 2 ^ D.depth := hB j0 (by simp)
      simp only [List.map_cons, List.flatMap_cons]
      have hpathLen : (T.colOf j0).path.length = D.depth := by
        rw [col_path_sib T j0 hj0, List.length_map, List.length_range]
      rw [nativeRoot_encColumn H tag D (T.colOf j0) (T.col_canon j0 hj0)
        (by rw [T.col_j j0 hj0]; exact hj0) hd64 (T.col_rows j0 hj0) hpathLen _,
        ← T.leaf_eq j0 hj0, T.col_j j0 hj0, col_path_sib T j0 hj0, foldPath_treeOf T j0 hj0]
  have hTake : nativeTake (outClearLen g i) (clearBytes ++ (positions.map T.colOf).flatMap encColumn) =
      .ok (clearBytes, (positions.map T.colOf).flatMap encColumn) :=
    nativeTake_enc clearBytes _ (outClearLen g i) hClr
  refine ⟨compact, hCmpLe, ?_⟩
  unfold packOut
  simp only [hd, hLim, Bind.bind, Except.bind]
  change (do
    let (head, native) ← nativeTake (outClearLen g i) (clearBytes ++ (positions.map T.colOf).flatMap encColumn)
    if native.length ≠ lim then .error "native opening length" else
      let root ← nativeRoot H tag D native
      let c ← pack H tag D root native
      if 2 ^ 32 ≤ c.length then .error "oversized compact opening" else
        pure (head ++ leBytes 4 c.length ++ c)) =
    .ok (clearBytes ++ leBytes 4 compact.length ++ compact)
  rw [hTake]
  simp only [Bind.bind, Except.bind, hNatLen, ne_eq, not_true_eq_false, ↓reduceIte,
    hRoot, hPack, hCmp32, pure, Except.pure]

/-! ## 6. Non-vacuity and negative control -/

private def fxDig (n : UInt8) : Dig := ⟨List.replicate 32 n, by simp⟩
private def fxTag : MTag := ⟨some (fxDig 3), some (fxDig 5), some (fxDig 7)⟩
private def fxH (q : HIn) : Dig :=
  fxDig ((q.msg.headD 0) * 11 + q.msg[32]?.getD 0 * 23 + (q.key.map (fun d => d.toList.headD 0)).getD 0)

private def fxCols : Columns := ⟨3, 1, 2⟩

private def fxSalt (i : ℕ) : Dig := fxDig (UInt8.ofNat (13 + 4 * i))
private def fxWord (i : ℕ) : Fp := Fp.new (UInt64.ofNat (i + 1))

private def fxLeaf (i : ℕ) : Dig :=
  saltLeaf fxH fxTag (colDigest fxH fxTag [fxWord i]) (fxSalt i)

private def fxTreeOf : ℕ → ℕ → Dig
  | 0, i => fxLeaf i
  | l + 1, p => hashPair fxH fxTag (fxTreeOf l (2 * p)) (fxTreeOf l (2 * p + 1))

private def fxCol (i : ℕ) : Column :=
  ⟨i, [fxWord i], fxSalt i, (List.range 2).map (fun l => fxTreeOf l ((i / 2 ^ l) ^^^ 1))⟩

private def fxTree : ConsistentTree fxH fxTag fxCols where
  colOf := fxCol
  treeOf := fxTreeOf
  col_j _ _ := rfl
  col_canon i _ := by
    intro w hw
    simp only [fxCol, List.mem_singleton] at hw
    rw [hw]
    exact Fp.new_canon _
  col_rows _ _ := rfl
  col_path _ _ := rfl
  leaf_eq _ _ := rfl
  parent_eq _ _ _ _ := rfl

theorem fx_pack_total_witness :
    ∃ compact,
      pack fxH fxTag fxCols (fxTree.treeOf 2 0) (([2, 0, 2].map fxTree.colOf).flatMap encColumn) =
        .ok compact ∧ compact.length ≤ 336 := by
  obtain ⟨c, hp, hle, _⟩ := pack_total (lim := 336) fxTree [2, 0, 2] (by decide) rfl (by decide)
  exact ⟨c, hp, hle⟩

set_option maxRecDepth 8192 in
/-- Negative control: `pack` rejects a wrong commitment root. -/
theorem fx_pack_wrong_root_refuses :
    pack fxH fxTag fxCols (fxDig 0) (([2, 0, 2].map fxTree.colOf).flatMap encColumn) =
      .error "compact proof extent or commitment root differs" := by
  rfl

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises ps := ps = [2, 0, 2] ∧ ps.length = fxCols.count ∧ ∀ i ∈ ps, i < 2 ^ fxCols.depth
  honestAccepts ps :=
    (∃ compact,
      pack fxH fxTag fxCols (fxTree.treeOf 2 0) ((ps.map fxTree.colOf).flatMap encColumn) =
        .ok compact ∧ compact.length ≤ 336) ∧
    pack fxH fxTag fxCols (fxDig 0) ((ps.map fxTree.colOf).flatMap encColumn) =
      .error "compact proof extent or commitment root differs"

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨[2, 0, 2], ⟨rfl, rfl, by decide⟩, fx_pack_total_witness, fx_pack_wrong_root_refuses⟩

end ZK60.Lib.SegmentRun.JHonest.PackTotal
