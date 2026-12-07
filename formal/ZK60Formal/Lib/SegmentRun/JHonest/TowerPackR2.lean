/-
Tower completeness at any Merkle leaf rule, part 2: the leaf-generic retained-frontier writer is total
(`pack_totalR`).

On a `TowerPackR.ConsistentTreeR lr` (leaf `i` is `lr.leaf H tag salt_i (colBytes col_i)`) and in-range positions,
the privacy lane's leaf-generic writer `LeafRuleProver.packR lr` returns the expected compact bytes, within the
native extent, and `expandR lr` restores the native openings. This is `PackTotal.pack_total` with the leaf generic:

* `payloadLeafR_enc`: the payload reader returns the rule's leaf of the column bytes and the salt;
* `readInitialLevel_okR`, `expand_expectedCompactR`: the leaf level and the whole expansion;
* `initialNative_lenR`, `expand_within_native_extentR`, `pack_within_native_extentR`, `expandR_of_packR`: the
  writer's byte bound and round trip (`RetainedFrontier`'s, with the generic leaf);
* **`pack_totalR`**.

At `lrV1` every definition here is the v1 one (`payloadLeafR_v1`); at `lrV2` the leaf is the D109 single salted query.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerPackR

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.TowerPackR2

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier
open ZK60.Lib.SegmentRun.JHonest.TowerPackR
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV1 lrV2 toyH toyDig)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (payloadLeafR readInitialLevelR expandR packR)
open private Records Nodes sortedUnique sibling missingSiblings nativeTake nativeDig rdPosition node readParentLevel
  readRestored rdRecord packCandidate nativeTake_enc nativeDig_enc payloadLeaf colBytes_eq_flatMap
  flatMap_toBytes_len takeNative_len frontierUnique_len budgetFoldNative posNative_len rdManyNative_len
  parentNative_len jOutColumnsLimit_depth rdPosition_enc from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private nat_cmp_eq compareNode_eq_iff rec_get?_insert rec_get?_insertIfNew node_get?_insert node_get?_insertIfNew
  rec_get?_empty node_get?_empty selectedAt sibling_involutive sibling_two_mul sibling_two_mul_add_one
  mem_selectedAt_iff selectedAt_lt zero_mem_selectedAt_depth mem_missingSiblings_iff div_two_children_covered
  flatMap_fp_len dig_len flatMap_dig_len node_of_get? list_mapM_ok jOutColumnsLimit_val
  from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal

/-! ## 1. The payload reader at a generic leaf -/

/-- At `lrV1` the payload reader is `RetainedFrontier`'s. -/
theorem payloadLeafR_v1 (H : HIn → Dig) (tag : MTag) (D : Columns) (payload : List UInt8) :
    payloadLeafR lrV1 H tag D payload = payloadLeaf H tag D payload := rfl

/-- **The payload reader on an encoded column** returns the rule's leaf of the column bytes and the salt. -/
theorem payloadLeafR_enc (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (D : Columns)
    (c : Column) (hcan : ColCanon c) (hrows : c.col.length = D.rows) :
    payloadLeafR lr H tag D (c.col.flatMap Fp.toBytes ++ c.salt.toList) = .ok (lr.leaf H tag c.salt (colBytes c.col)) := by
  have hmany : rdMany rdFp D.rows (c.col.flatMap Fp.toBytes ++ c.salt.toList) =
      .ok (c.col, c.salt.toList) := by
    have h := rdMany_enc (r := rdFp) (enc := Fp.toBytes) (P := Fp.Canon)
      (fun x r hx => rdFp_enc x hx r) c.col c.salt.toList (fun x hx => hcan x hx)
    simpa [hrows] using h
  have hsalt : nativeDig c.salt.toList = .ok (c.salt, []) := by
    simpa using nativeDig_enc c.salt []
  have htake : (c.col.flatMap Fp.toBytes ++ c.salt.toList).take (8 * D.rows) = colBytes c.col := by
    rw [← hrows, ← flatMap_toBytes_len c.col, List.take_left, colBytes_eq_flatMap]
  unfold payloadLeafR
  simp only [hmany, hsalt, Bind.bind, Except.bind, List.isEmpty_nil, ↓reduceIte, htake, pure, Except.pure]

/-! ## 2. The expansion at a generic leaf -/

/-! ## 5. `expand` roundtrip on `expectedCompactR`, `pack_totalR`, and `packOut_total` -/

theorem readInitialLevel_okR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns}
    (T : ConsistentTreeR lr H tag D) (sel : List ℕ) (hB : ∀ i ∈ sel, i < 2 ^ D.depth)
    (rest : List UInt8) :
    ∃ records tree,
      readInitialLevelR lr H tag D sel ((sel.map (payloadOfR T)).flatten ++ rest) =
        .ok (records, tree, rest) ∧
      (∀ i ∈ sel, records.get? i = some (payloadOfR T i)) ∧
      (∀ i ∈ sel, tree.get? (0, i) = some (T.treeOf 0 i)) ∧
      (∀ l q d, tree.get? (l, q) = some d → d = T.treeOf l q) := by
  suffices ∀ (xs : List ℕ) (hxs : ∀ i ∈ xs, i < 2 ^ D.depth) (recs : Records) (tr : Nodes),
      (∀ i p, recs.get? i = some p → p = payloadOfR T i) →
      (∀ l q d, tr.get? (l, q) = some d → d = T.treeOf l q) →
      ∃ recs' tr',
        xs.foldlM (fun (a : Records × Nodes × List UInt8) i => do
          let (payload, rem) ← nativeTake (8 * D.rows + 32) a.2.2
          let h ← payloadLeafR lr H tag D payload
          pure (a.1.insert i payload, a.2.1.insert (0, i) h, rem))
          (recs, tr, (xs.map (payloadOfR T)).flatten ++ rest) =
        .ok (recs', tr', rest) ∧
        (∀ i, (∃ v, recs.get? i = some v) ∨ i ∈ xs → recs'.get? i = some (payloadOfR T i)) ∧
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
        (payloadOfR T x ++ ((xs.map (payloadOfR T)).flatten ++ rest)) =
        .ok (payloadOfR T x, (xs.map (payloadOfR T)).flatten ++ rest) :=
      nativeTake_enc _ _ (8 * D.rows + 32) (payloadOf_lenR T x hx)
    have hleaf : payloadLeafR lr H tag D (payloadOfR T x) = .ok (T.treeOf 0 x) := by
      unfold payloadOfR
      rw [payloadLeafR_enc lr H tag D (T.colOf x) (T.col_canon x hx) (T.col_rows x hx), ← T.leaf_eq x hx]
    have hr' : ∀ i p, (recs.insert x (payloadOfR T x)).get? i = some p → p = payloadOfR T i := by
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
      ih htail (recs.insert x (payloadOfR T x)) (tr.insert (0, x) (T.treeOf 0 x)) hr' ht'
    refine ⟨recs', tr', ?_, ?_, ?_, ?_, hTag⟩
    · simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.foldlM_cons,
        htake, hleaf, Bind.bind, Except.bind, pure, Except.pure]
      exact hRec
    · intro i hi
      apply hR i
      rcases hi with ⟨v, hv⟩ | hm
      · left; rw [rec_get?_insert]; split
        · exact ⟨payloadOfR T x, rfl⟩
        · exact ⟨v, hv⟩
      · rcases List.mem_cons.mp hm with rfl | hmem
        · left; rw [rec_get?_insert]; exact ⟨payloadOfR T i, by simp⟩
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


/-- **`expand` roundtrip on `expectedCompactR`**: restores the exact native bytes byte-for-byte. -/
theorem expand_expectedCompactR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns} {lim : ℕ}
    (T : ConsistentTreeR lr H tag D) (positions : List ℕ)
    (hLim : OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim)
    (hLen : positions.length = D.count)
    (hB : ∀ i ∈ positions, i < 2 ^ D.depth) :
    expandR lr H tag D (T.treeOf D.depth 0) (expectedCompactR T positions) =
      .ok ((positions.map T.colOf).flatMap encColumn) := by
  have hd64 := jOutColumnsLimit_depth D.count D.rows D.depth lim hLim
  have hCountPos := (jOutColumnsLimit_val D.count D.rows D.depth lim hLim).1
  have hne : positions ≠ [] := by intro h; rw [h] at hLen; simp at hLen; omega
  set colsBytes := ((selectedAt positions 0).map (payloadOfR T)).flatten
  set frontBytes := (expectedFrontiersR T positions).flatten.flatMap (fun d => d.toList)
  have hRdPos : rdMany (rdPosition D) D.count (expectedCompactR T positions) =
      .ok (positions, colsBytes ++ frontBytes) := by
    unfold expectedCompactR
    rw [List.append_assoc]
    have h := rdMany_enc (r := rdPosition D) (enc := le64 ∘ UInt64.ofNat)
      (P := fun j => j < 2 ^ D.depth)
      (fun j r hj => rdPosition_enc D j hj hd64 r) positions (colsBytes ++ frontBytes) hB
    simpa [hLen] using h
  have hSel0B : ∀ i ∈ selectedAt positions 0, i < 2 ^ D.depth :=
    fun i hi => hB i (((sortedUnique_exact positions).2 i).mp hi)
  obtain ⟨records, tree0, hInit, hRecs, hTr0, hTrAg0⟩ :=
    readInitialLevel_okR T (selectedAt positions 0) hSel0B frontBytes
  obtain ⟨treeF, hParents, hSelD, hSibsF, _⟩ :=
    readParentLevels_okR T positions hB tree0 hTr0 hTrAg0 D.depth (le_refl _) []
  have hRoot : node treeF D.depth 0 = .ok (T.treeOf D.depth 0) := by
    unfold node
    rw [hSelD 0 (zero_mem_selectedAt_depth positions D.depth hne hB)]
  have hRestored : positions.mapM (readRestored D records treeF) =
      .ok (positions.map (fun i => encColumn (T.colOf i))) := by
    apply list_mapM_ok
    intro i hi
    exact readRestored_okR T records treeF i (hB i hi)
      (hRecs i (((sortedUnique_exact positions).2 i).mpr hi)) (hSibsF i hi)
  unfold expandR
  simp only [hLim, hRdPos, Bind.bind, Except.bind]
  change (do
    let (records', tree0', rest1) ← readInitialLevelR lr H tag D (selectedAt positions 0) (colsBytes ++ frontBytes)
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
    simpa [frontBytes, expectedFrontiersR] using hParents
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


/-! ## 3. The writer's byte bound and round trip -/

theorem initialNative_lenR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (D : Columns) (sel : List ℕ)
    {bs rest : List UInt8} {rc : Records} {tree : Nodes}
    (h : readInitialLevelR lr H tag D sel bs = .ok (rc, tree, rest)) :
    bs.length ≤ rest.length + sel.length * (8 * D.rows + 32) := by
  unfold readInitialLevelR at h
  refine (budgetFoldNative _ (fun a : Records × Nodes × List UInt8 => a.2.2.length) (fun _ => True)
    (8 * D.rows + 32) ?_ sel _ _ trivial h).2
  intro a i q _ hstep
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hstep
  obtain ⟨⟨payload, tail⟩, ht, leaf, _, he⟩ := hstep
  cases he
  exact ⟨trivial, (takeNative_len _ ht).le⟩

/-- On a successful leaf-generic `expandR`, every byte is within the native record count times the record extent. -/
theorem expand_within_native_extentR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (D : Columns) (root : Dig)
    (compact ordinary : List UInt8) (lim : ℕ)
    (hl : OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim)
    (h : expandR lr H tag D root compact = .ok ordinary) : compact.length ≤ lim := by
  unfold expandR at h
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨_, _, ⟨positions, afterPos⟩, hPos, ⟨rc, tree, afterInitial⟩, hInitial,
    ⟨sel, terminal, ending⟩, hFold, actual, _, h⟩ := h
  split at h
  · cases h
  · rename_i hEnd
    have he : ending = [] := (show ending = [] ∧ actual = root by simpa [List.isEmpty_iff] using hEnd).1
    obtain ⟨hN, hBytes⟩ := rdManyNative_len (rdPosition D) 8 (fun _ _ _ h => posNative_len D h)
      D.count compact afterPos positions hPos
    have hu := (frontierUnique_len positions).trans hN.le
    have hi := initialNative_lenR lr H tag D (sortedUnique positions) hInitial
    have hi' := hi.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) afterInitial.length)
    have hp := (budgetFoldNative (fun a i => readParentLevel H tag i a) (fun a : List ℕ × Nodes × List UInt8 => a.2.2.length)
      (fun a => a.1.length ≤ D.count) (D.count * 32) (fun a i q ha hread => by
        obtain ⟨hn, hb⟩ := parentNative_len H tag i a q hread
        exact ⟨hn.trans ha, hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right 32 ha) q.2.2.length)⟩)
      (List.range D.depth) (sortedUnique positions, tree, afterInitial) (sel, terminal, ending) hu hFold).2
    simp only [List.length_range, he, List.length_nil, zero_add] at hp
    have hLim : lim = D.count * (8 + (8 * D.rows + 32) + 32 * D.depth) := by
      unfold OutWire.jOutColumnsLimit at hl
      split at hl
      · cases hl
      · dsimp only at hl
        split at hl
        · cases hl
        · split at hl
          · cases hl
          · simpa only [Nat.mul_comm D.rows 8] using (Except.ok.inj hl).symm
    calc
      compact.length = afterPos.length + D.count * 8 := hBytes
      _ ≤ (afterInitial.length + D.count * (8 * D.rows + 32)) + D.count * 8 := Nat.add_le_add_right hi' _
      _ ≤ (D.depth * (D.count * 32) + D.count * (8 * D.rows + 32)) + D.count * 8 :=
        Nat.add_le_add_right (Nat.add_le_add_right hp _) _
      _ = lim := by
        rw [hLim]
        simp only [Nat.mul_add]
        ac_rfl

/-- The leaf-generic writer's output expands back to its input. -/
theorem expandR_of_packR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (D : Columns) (root : Dig)
    (native compact : List UInt8) (h : packR lr H tag D root native = .ok compact) :
    expandR lr H tag D root compact = .ok native := by
  cases hp : packCandidate D native with
  | error e => simp [packR, hp, Bind.bind, Except.bind] at h
  | ok bytes =>
    cases hx : expandR lr H tag D root bytes with
    | error e => simp [packR, hp, hx, Bind.bind, Except.bind] at h
    | ok restored =>
      by_cases hg : restored = native
      · have he : bytes = compact := by simpa [packR, hp, hx, hg, Bind.bind, Except.bind] using h
        rw [← he, hx, hg]
      · simp [packR, hp, hx, hg, Bind.bind, Except.bind] at h

/-- The leaf-generic writer fits the verifier's cap. -/
theorem pack_within_native_extentR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (D : Columns) (root : Dig)
    (native compact : List UInt8) (lim : ℕ)
    (hl : OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim)
    (h : packR lr H tag D root native = .ok compact) : compact.length ≤ lim :=
  expand_within_native_extentR lr H tag D root compact native lim hl (expandR_of_packR lr H tag D root native compact h)

/-! ## 4. Totality -/

/-- **Deterministic totality of the leaf-generic writer `packR lr`**: ZERO random refusal sites.
On any consistent Merkle tree `T` and in-range query list `positions` of length `D.count`,
`packR lr` ALWAYS succeeds (returning `compact` with `compact.length ≤ lim` that expands back to `native`). -/
theorem pack_totalR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns} {lim : ℕ}
    (T : ConsistentTreeR lr H tag D) (positions : List ℕ)
    (hLim : OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim)
    (hLen : positions.length = D.count)
    (hB : ∀ i ∈ positions, i < 2 ^ D.depth) :
    ∃ compact,
      packR lr H tag D (T.treeOf D.depth 0) ((positions.map T.colOf).flatMap encColumn) = .ok compact ∧
      compact.length ≤ lim ∧
      expandR lr H tag D (T.treeOf D.depth 0) compact = .ok ((positions.map T.colOf).flatMap encColumn) := by
  have hp : packR lr H tag D (T.treeOf D.depth 0) ((positions.map T.colOf).flatMap encColumn) =
      .ok (expectedCompactR T positions) := by
    unfold packR
    rw [packCandidate_totalR T positions hLim hLen hB]
    simp only [Bind.bind, Except.bind]
    rw [expand_expectedCompactR T positions hLim hLen hB]
    simp only [↓reduceIte]
  exact ⟨expectedCompactR T positions, hp,
    pack_within_native_extentR lr H tag D (T.treeOf D.depth 0) _ _ lim hLim hp,
    expandR_of_packR lr H tag D (T.treeOf D.depth 0) _ _ hp⟩

/-! ## 5. Non-vacuity and negative control at the v2 leaf -/

theorem fx_packR_total_witness :
    ∃ compact,
      packR lrV2 fxH fxTag fxCols (fxTree.treeOf 2 0) (([2, 0, 2].map fxTree.colOf).flatMap encColumn) =
        .ok compact ∧ compact.length ≤ 336 := by
  obtain ⟨c, hp, hle, _⟩ := pack_totalR (lim := 336) fxTree [2, 0, 2] (by decide) rfl (by decide)
  exact ⟨c, hp, hle⟩

set_option maxRecDepth 8192 in
/-- Negative control: the v2 writer rejects a wrong commitment root. -/
theorem fx_packR_wrong_root_refuses :
    packR lrV2 fxH fxTag fxCols (fxDig 0) (([2, 0, 2].map fxTree.colOf).flatMap encColumn) =
      .error "compact proof extent or commitment root differs" := by
  rfl

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises ps := ps = [2, 0, 2] ∧ ps.length = fxCols.count ∧ ∀ i ∈ ps, i < 2 ^ fxCols.depth
  honestAccepts ps :=
    (∃ compact,
      packR lrV2 fxH fxTag fxCols (fxTree.treeOf 2 0) ((ps.map fxTree.colOf).flatMap encColumn) =
        .ok compact ∧ compact.length ≤ 336) ∧
    packR lrV2 fxH fxTag fxCols (fxDig 0) ((ps.map fxTree.colOf).flatMap encColumn) =
      .error "compact proof extent or commitment root differs"

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨[2, 0, 2], ⟨rfl, rfl, by decide⟩, fx_packR_total_witness, fx_packR_wrong_root_refuses⟩

end ZK60.Lib.SegmentRun.JHonest.TowerPackR2
