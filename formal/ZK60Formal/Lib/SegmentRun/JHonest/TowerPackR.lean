/-
Tower completeness at any Merkle leaf rule, part 1: the leaf-generic consistent tree and the retained-frontier writer's
leaf-free half.

`PackTotal` proves `RetainedFrontier.pack` total on a consistent Merkle tree whose leaves are the profile J v1 leaf
(`saltLeaf H tag (colDigest H tag col) salt`). Profile J v2 (D109) changes only that leaf, and the privacy lane's
`LeafRuleProver.packR lr` is the leaf-generic writer. This file restates `PackTotal`'s tree once, generic in a
`LeafRuleExec.LeafRule` (`ConsistentTreeR lr`: leaf `i` is `lr.leaf H tag salt_i (colBytes col_i)`), with the lemmas
that read only its columns and nodes (`packCandidate_totalR`, the sibling and parent-level readers). Each lemma has its
`PackTotal` original's statement and proof with the tree type replaced; the leaf-free private helpers of `PackTotal`
and `RetainedFrontier` are used as they are.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.PackTotal
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleProver

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.TowerPackR

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV1 lrV2 toyH toyDig)
open private Records compareNode Nodes insertPosition sortedUnique sibling missingSiblings
  nativeTake nativeDig rdPosition node readParentLevel readRestored
  rdRecord packCandidate nativeTake_enc nativeDig_enc rdPosition_enc jOutColumnsLimit_depth
  from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private nat_cmp_eq compareNode_eq_iff rec_get?_insert rec_get?_insertIfNew node_get?_insert node_get?_insertIfNew
  rec_get?_empty node_get?_empty selectedAt sibling_involutive sibling_two_mul sibling_two_mul_add_one
  mem_selectedAt_iff selectedAt_lt zero_mem_selectedAt_depth mem_missingSiblings_iff div_two_children_covered
  flatMap_fp_len dig_len flatMap_dig_len node_of_get? list_mapM_ok jOutColumnsLimit_val
  from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal

/-! ## 3. Merkle tree consistency specification -/

/-- A consistent depth-`D.depth` Merkle tree of canonical `D.rows`-word columns. -/
structure ConsistentTreeR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (D : Columns) where
  colOf : ℕ → Column
  treeOf : ℕ → ℕ → Dig
  col_j : ∀ i < 2 ^ D.depth, (colOf i).j = i
  col_canon : ∀ i < 2 ^ D.depth, ColCanon (colOf i)
  col_rows : ∀ i < 2 ^ D.depth, (colOf i).col.length = D.rows
  col_path : ∀ i < 2 ^ D.depth,
    (colOf i).path = (List.range D.depth).map (fun l => treeOf l ((i / 2 ^ l) ^^^ 1))
  leaf_eq : ∀ i < 2 ^ D.depth,
    treeOf 0 i = lr.leaf H tag (colOf i).salt (colBytes (colOf i).col)
  parent_eq : ∀ l < D.depth, ∀ p < 2 ^ (D.depth - (l + 1)),
    treeOf (l + 1) p = hashPair H tag (treeOf l (2 * p)) (treeOf l (2 * p + 1))

theorem col_path_sibR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (i : ℕ) (hi : i < 2 ^ D.depth) :
    (T.colOf i).path = (List.range D.depth).map (fun l => T.treeOf l (sibling (i / 2 ^ l))) := by
  rw [T.col_path i hi]
  apply List.map_congr_left
  intro l _
  rw [sibling_eq_xor]

def payloadOfR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (i : ℕ) : List UInt8 :=
  (T.colOf i).col.flatMap Fp.toBytes ++ (T.colOf i).salt.toList

theorem payloadOf_lenR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (i : ℕ) (hi : i < 2 ^ D.depth) :
    (payloadOfR T i).length = 8 * D.rows + 32 := by
  unfold payloadOfR
  rw [List.length_append, flatMap_fp_len, T.col_rows i hi, dig_len]

theorem encColumn_lenR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (i : ℕ) (hi : i < 2 ^ D.depth) :
    (encColumn (T.colOf i)).length = 8 + (8 * D.rows + 32) + 32 * D.depth := by
  unfold encColumn
  have hpathLen : ((T.colOf i).path.flatMap (fun d => d.toList)).length = 32 * D.depth := by
    rw [flatMap_dig_len, col_path_sibR T i hi, List.length_map, List.length_range]
  simp only [List.length_append, le64_length, flatMap_fp_len, T.col_rows i hi,
    dig_len, hpathLen]
  omega

theorem foldPath_treeOfR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (i : ℕ) (hi : i < 2 ^ D.depth) :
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

theorem rdRecord_encR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (i : ℕ) (hi : i < 2 ^ D.depth)
    (hd : 2 ^ D.depth ≤ 2 ^ 64) (rest : List UInt8) :
    rdRecord D (encColumn (T.colOf i) ++ rest) = .ok ((i, payloadOfR T i, (T.colOf i).path), rest) := by
  have hpayLen := payloadOf_lenR T i hi
  have hpathLen : (T.colOf i).path.length = D.depth := by
    rw [col_path_sibR T i hi, List.length_map, List.length_range]
  have hpathRd : rdMany nativeDig D.depth ((T.colOf i).path.flatMap (fun d => d.toList) ++ rest) =
      .ok ((T.colOf i).path, rest) := by
    have h := rdMany_enc (r := nativeDig) (enc := fun d : Dig => d.toList) (P := fun _ => True)
      (fun d r _ => nativeDig_enc d r) (T.colOf i).path rest (fun _ _ => trivial)
    simpa [hpathLen] using h
  have heq : encColumn (T.colOf i) ++ rest =
      le64 (UInt64.ofNat i) ++ (payloadOfR T i ++ ((T.colOf i).path.flatMap (fun d => d.toList) ++ rest)) := by
    unfold encColumn payloadOfR
    rw [T.col_j i hi]
    simp [List.append_assoc]
  rw [heq]
  unfold rdRecord
  rw [Rd.bnd_of_ok (rdPosition_enc D i hi hd _),
    Rd.bnd_of_ok (nativeTake_enc _ _ (8 * D.rows + 32) hpayLen),
    Rd.bnd_of_ok hpathRd]
  rfl

theorem payloadTable_getQR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (ps : List ℕ) (init : Records)
    (hinit : ∀ i p, init.get? i = some p → p = payloadOfR T i) :
    let tbl := (ps.map (fun i => (i, payloadOfR T i, (T.colOf i).path))).foldl
      (fun table (i, data, _) => table.insertIfNew i data) init
    (∀ i p, tbl.get? i = some p → p = payloadOfR T i) ∧
    (∀ i, (∃ v, init.get? i = some v) ∨ i ∈ ps → tbl.get? i = some (payloadOfR T i)) := by
  induction ps generalizing init with
  | nil =>
    refine ⟨hinit, fun i hi => ?_⟩
    simp only [List.map_nil, List.foldl_nil]
    rcases hi with ⟨v, hv⟩ | hmem
    · rw [hv, hinit i v hv]
    · simp at hmem
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hinit' : ∀ i p, (init.insertIfNew x (payloadOfR T x)).get? i = some p → p = payloadOfR T i := by
      intro i p hg
      rw [rec_get?_insertIfNew] at hg
      split at hg
      · rename_i hc
        rcases hc with ⟨rfl, _⟩
        exact (Option.some.inj hg).symm
      · exact hinit i p hg
    obtain ⟨h1, h2⟩ := ih (init.insertIfNew x (payloadOfR T x)) hinit'
    refine ⟨h1, fun i hi => h2 i ?_⟩
    rcases hi with ⟨v, hv⟩ | hmem
    · left
      rw [rec_get?_insertIfNew]
      split
      · exact ⟨payloadOfR T x, rfl⟩
      · exact ⟨v, hv⟩
    · rcases List.mem_cons.mp hmem with rfl | htail
      · left
        rw [rec_get?_insertIfNew]
        cases init.get? i with
        | none => exact ⟨payloadOfR T i, by simp⟩
        | some p => exact ⟨p, by simp⟩
      · exact Or.inr htail

theorem pathZip_insertIfNewR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (i : ℕ) :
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

theorem siblingsTable_getQR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (ps : List ℕ) (hB : ∀ i ∈ ps, i < 2 ^ D.depth) (init : Nodes)
    (hinit : ∀ l q d, init.get? (l, q) = some d → d = T.treeOf l q) :
    let sibs := (ps.map (fun i => (i, payloadOfR T i, (T.colOf i).path))).foldl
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
      rw [col_path_sibR T x hx] at hp
      rw [List.mem_iff_getElem] at hp
      obtain ⟨idx, hidx, rfl⟩ := hp
      simp only [List.length_zipIdx, List.length_map, List.length_range] at hidx
      simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_range, zero_add]
      exact ⟨hidx, trivial⟩
    obtain ⟨ha1, ha2, ha3⟩ := pathZip_insertIfNewR T x (T.colOf x).path.zipIdx init hzip hinit
    set init' := (T.colOf x).path.zipIdx.foldl
      (fun t (d, level) => t.insertIfNew (level, sibling (x / 2 ^ level)) d) init
    obtain ⟨hb1, hb2, hb3⟩ := ih hxs init' ha1
    simp only [List.map_cons, List.foldl_cons]
    refine ⟨hb1, fun l q hs => hb2 l q ⟨T.treeOf l q, ha2 l q hs⟩, fun i hi l hl => ?_⟩
    rcases List.mem_cons.mp hi with rfl | htail
    · have hmemZip : (T.treeOf l (sibling (i / 2 ^ l)), l) ∈ (T.colOf i).path.zipIdx := by
        rw [col_path_sibR T i hx, List.mem_iff_getElem]
        refine ⟨l, by simp [hl], ?_⟩
        simp
      have hgot := ha3 _ hmemZip
      exact hb2 l (sibling (i / 2 ^ l)) ⟨T.treeOf l (sibling (i / 2 ^ l)), hgot⟩
    · exact hb3 i htail l hl

/-- Frontier digests emitted at each level `0 .. D.depth - 1`. -/
def expectedFrontiersR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (positions : List ℕ) : List (List Dig) :=
  (List.range D.depth).map (fun l => (missingSiblings (selectedAt positions l)).map (T.treeOf l))

/-- Exact compact bytes produced by `packCandidate` for `positions` in tree `T`. -/
def expectedCompactR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (positions : List ℕ) : List UInt8 :=
  positions.flatMap (le64 ∘ UInt64.ofNat) ++
  ((selectedAt positions 0).map (payloadOfR T)).flatten ++
  (expectedFrontiersR T positions).flatten.flatMap (fun d => d.toList)

theorem packCandidate_foldl_frontiersR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (positions : List ℕ) (sibs : Nodes)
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

theorem native_length_eqR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (positions : List ℕ) (hB : ∀ i ∈ positions, i < 2 ^ D.depth) :
    ((positions.map T.colOf).flatMap encColumn).length =
      positions.length * (8 + (8 * D.rows + 32) + 32 * D.depth) := by
  induction positions with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons,
      encColumn_lenR T x (hB x (by simp)), ih (fun i hi => hB i (by simp [hi]))]
    ring

/-- **`packCandidate` totality**: on any consistent Merkle tree `T` and valid query list `positions`,
`packCandidate` deterministically returns `.ok (expectedCompactR T positions)`. -/
theorem packCandidate_totalR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns} {lim : ℕ}
    (T : ConsistentTreeR lr H tag D) (positions : List ℕ)
    (hLim : OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim)
    (hLen : positions.length = D.count)
    (hB : ∀ i ∈ positions, i < 2 ^ D.depth) :
    packCandidate D ((positions.map T.colOf).flatMap encColumn) =
      .ok (expectedCompactR T positions) := by
  have hd64 := jOutColumnsLimit_depth D.count D.rows D.depth lim hLim
  have hLimEq := (jOutColumnsLimit_val D.count D.rows D.depth lim hLim).2
  have hNatLen : ((positions.map T.colOf).flatMap encColumn).length = lim := by
    rw [native_length_eqR T positions hB, hLen, hLimEq]
  have hRd : rdMany (rdRecord D) D.count ((positions.map T.colOf).flatMap encColumn) =
      .ok (positions.map (fun i => (i, payloadOfR T i, (T.colOf i).path)), []) := by
    have hGen : ∀ (ps : List ℕ) (rest : List UInt8), (∀ i ∈ ps, i < 2 ^ D.depth) →
        rdMany (rdRecord D) ps.length ((ps.map T.colOf).flatMap encColumn ++ rest) =
          .ok (ps.map (fun i => (i, payloadOfR T i, (T.colOf i).path)), rest) := by
      intro ps
      induction ps with
      | nil => intro rest _; simp [rdMany, Rd.ret]
      | cons x xs ih =>
        intro rest hps
        simp only [List.length_cons, List.map_cons, List.flatMap_cons, List.append_assoc, rdMany]
        rw [Rd.bnd_of_ok (rdRecord_encR T x (hps x (by simp)) hd64 _),
          Rd.bnd_of_ok (ih rest (fun i hi => hps i (by simp [hi])))]
        rfl
    have h0 := hGen positions [] hB
    simpa [hLen] using h0
  have hPay := (payloadTable_getQR T positions ∅ (fun i p h => by rw [rec_get?_empty] at h; cases h)).2
  have hSib := (siblingsTable_getQR T positions hB ∅ (fun l q d h => by rw [node_get?_empty] at h; cases h)).2.2
  set items := positions.map (fun i => (i, payloadOfR T i, (T.colOf i).path))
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
      .ok ((selectedAt positions 0).map (payloadOfR T)) := by
    apply list_mapM_ok
    intro i hi
    have hmem : i ∈ positions := ((sortedUnique_exact positions).2 i).mp hi
    rw [hPay i (Or.inr hmem)]
  have hFront := packCandidate_foldl_frontiersR T positions siblings hSib D.depth (le_refl _)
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
    .ok (expectedCompactR T positions)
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
    .ok (expectedCompactR T positions)
  rw [hColsMap]
  simp only [Bind.bind, Except.bind]
  simp only [Bind.bind, Except.bind] at hFront
  rw [hFront]
  simp only [pure, Except.pure, List.reverse_reverse]
  rfl


theorem readMissingSiblings_okR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (level : ℕ) (ms : List ℕ) (tr : Nodes) (rest : List UInt8)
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

theorem buildParents_okR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (level : ℕ) (hl : level < D.depth) (parents : List ℕ)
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

theorem readParentLevels_okR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (positions : List ℕ) (hB : ∀ i ∈ positions, i < 2 ^ D.depth)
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
      readMissingSiblings_okR T m (missingSiblings (selectedAt positions m)) trM rest hAgM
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
      buildParents_okR T m (by omega) (selectedAt positions (m + 1)) hpB full hAgFull hch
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

theorem readRestored_okR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (records : Records) (tree : Nodes) (i : ℕ)
    (hi : i < 2 ^ D.depth)
    (hrec : records.get? i = some (payloadOfR T i))
    (hsib : ∀ l < D.depth, tree.get? (l, sibling (i / 2 ^ l)) = some (T.treeOf l (sibling (i / 2 ^ l)))) :
    readRestored D records tree i = .ok (encColumn (T.colOf i)) := by
  have hPathM : (List.range D.depth).mapM (fun l => node tree l (sibling (i / 2 ^ l))) =
      .ok ((T.colOf i).path) := by
    rw [col_path_sibR T i hi]
    apply list_mapM_ok
    intro l hl
    exact node_of_get? tree l _ _ (hsib l (List.mem_range.mp hl))
  unfold readRestored
  rw [hrec]
  simp only [Bind.bind, Except.bind, hPathM, pure, Except.pure]
  unfold encColumn payloadOfR
  rw [T.col_j i hi]
  simp [List.append_assoc]

/-! ## Non-vacuity: a depth-two tree at the v2 leaf -/

/-- A constant digest. -/
def fxDig (n : UInt8) : Dig := ⟨List.replicate 32 n, by simp⟩
/-- Keyed toy tags. -/
def fxTag : MTag := ⟨some (fxDig 3), some (fxDig 5), some (fxDig 7)⟩
/-- A toy oracle reading the first byte, byte 32 and the key's first byte. -/
def fxH (q : HIn) : Dig :=
  fxDig ((q.msg.headD 0) * 11 + q.msg[32]?.getD 0 * 23 + (q.key.map (fun d => d.toList.headD 0)).getD 0)

/-- Three draws of one-word columns in a depth-two tree. -/
def fxCols : Columns := ⟨3, 1, 2⟩

def fxSalt (i : ℕ) : Dig := fxDig (UInt8.ofNat (13 + 4 * i))
def fxWord (i : ℕ) : Fp := Fp.new (UInt64.ofNat (i + 1))

/-- The tree's nodes: v2 leaves (one salted query), keyed parents. -/
def fxTreeOf : ℕ → ℕ → Dig
  | 0, i => lrV2.leaf fxH fxTag (fxSalt i) (colBytes [fxWord i])
  | l + 1, p => hashPair fxH fxTag (fxTreeOf l (2 * p)) (fxTreeOf l (2 * p + 1))

def fxCol (i : ℕ) : Column :=
  ⟨i, [fxWord i], fxSalt i, (List.range 2).map (fun l => fxTreeOf l ((i / 2 ^ l) ^^^ 1))⟩

/-- **A consistent tree at the v2 leaf.** -/
def fxTree : ConsistentTreeR lrV2 fxH fxTag fxCols where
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

/-- The v2 leaf of column 0 is not the v1 leaf of the same column and salt. -/
theorem fxTree_leaf_v2_ne_v1 :
    fxTree.treeOf 0 0 ≠ saltLeaf fxH fxTag (colDigest fxH fxTag [fxWord 0]) (fxSalt 0) := by
  decide +kernel

/-- Non-vacuity: the fixture's consistent v2 tree (its columns and its tree are the fixture's); failure control: its
v2 leaf is not the v1 leaf of the same column and salt. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ConsistentTreeR lrV2 fxH fxTag fxCols
  premises T := T.colOf = fxCol ∧ T.treeOf = fxTreeOf
  honestAccepts T := T.treeOf 0 0 ≠ saltLeaf fxH fxTag (colDigest fxH fxTag [fxWord 0]) (fxSalt 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨fxTree, ⟨rfl, rfl⟩, fxTree_leaf_v2_ne_v1⟩

end ZK60.Lib.SegmentRun.JHonest.TowerPackR
