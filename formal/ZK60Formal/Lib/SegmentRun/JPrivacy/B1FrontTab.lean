/-
Route (b1), D110: retained-frontier pack and expand re-ask lemmas for `QLOpen.tableTreeOC` (`Table`), the endpoint
table twin of `B1Front` and `B1Pack`.

Every endpoint frame writer (`encodeBlockJOC`, `encodeInJOC`, `encodeJOutOC`) packs honest columns opened from a
committed `tableTreeOC` via `QLFront.packOCR`, and every receipt-verifier frame reader (`decodeBlockOC`, `decodeInOC`,
`decodeOutOC`) expands them via `QLFront.expandOCR`. Here:

* `tabPayB`, `payloadLeafOC_tabPayB`, `tabLvSize`, `tabLvLeaf`, `tabLvParent`;
* `tabHcW`, **`tableTreeOC_expandOCR_reaskOk`**: expanding the honest compact wire of a `tableTreeOC` re-asks the
  tree's leaves and nodes at `B1Front.expPs c (2 ^ depth) off lv positions depth`;
* **`tableTreeOC_packCandidate_hcW`**: `packCandidate` on honest encoded `Block.Column`s (`PcsColOk`) emits `tabHcW`;
* **`tableTreeOC_packOCR_reaskOk`**: `packOCR` on honest encoded `Block.Column`s re-asks `expPs` of the stored tree.

Fixture: `tabPayB` of a one-word column has length `40` (`8 + 32`); failure control: `tabPayB` length is not `32`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Pack
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1EpReask

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1FrontTab

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.HonestOpen (Table)
open ZK60.B6b.TowerExec (Col)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ocMap ocMap_run hq hq_run queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC treeLevelsOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (payloadLeafOC readInitOC readParentsOC readParentsOC_bounded readLevelOC
  readLevelsOC expandOCR packOCR)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (qbOf ReaskOk reaskOk_bind reaskOk_of_queries_nil)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCTree (lvlOff treeLevelsOC_run_head)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (nodeQ_fit)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited b1UpVal b1UpVal_getElem treeLevelsOC_level_succ leafPs
  qbOf_some liftH_of_fit sibI)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCMask (gTreeOC tableTreeOC_eq gTree_run gTree_leaf_getElem gTree_node_getElem)
open ZK60.Lib.SegmentRun.JPrivacy.B1Front (reaskOk_bind_or NOk nOk_empty nOk_insert node_ok_get b1HqQueries parPs
  sibFold_ok sibB queries_bind_eq_of_nil reaskOk_bind_nil frB lvlPs expPs flatMap_leafPs_length)
open ZK60.Lib.SegmentRun.JPrivacy.B1Pack (b1PackCand)
open ZK60.Lib.SegmentRun.JPrivacy.B1EpReask (PcsColOk)
open private Records Nodes sortedUnique sibling missingSiblings nativeTake nativeDig rdPosition node packCandidate
  nativeDig_enc rdPosition_enc jOutColumnsLimit_depth colBytes_eq_flatMap flatMap_toBytes_len
  from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private selectedAt mem_selectedAt_iff selectedAt_lt mem_missingSiblings_iff sibling_involutive
  from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal
open private plainRecord from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

variable {L : ℕ}

/-! ## 1. Honest table payloads and stored levels -/

section Levels

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- Honest payload of column `i` of a `Table`: its words, then its salt. -/
def tabPayB (T : Table) (i : ℕ) : List UInt8 :=
  (T.cols i).flatMap Fp.toBytes ++ (T.salts i).toList

theorem tabPayB_length (T : Table) (i : ℕ) : (tabPayB T i).length = 8 * (T.cols i).length + 32 := by
  unfold tabPayB
  rw [List.length_append, flatMap_toBytes_len, List.Vector.toList_length]

theorem payloadLeafOC_tabPayB (tag : MTag) (D : Columns) (T : Table) (i : ℕ)
    (hrows : (T.cols i).length = D.rows) (hcan : ∀ w ∈ T.cols i, w.Canon) :
    payloadLeafOC lo tag D (tabPayB T i) = (colLeafOC lo tag (T.cols i) (T.salts i)).bind fun d => .ret (.ok d) := by
  have hmany : rdMany rdFp D.rows (tabPayB T i) = .ok (T.cols i, (T.salts i).toList) := by
    have h := rdMany_enc (r := rdFp) (enc := Fp.toBytes) (P := Fp.Canon)
      (fun x r hx => rdFp_enc x hx r) (T.cols i) (T.salts i).toList hcan
    rw [hrows] at h
    exact h
  have hsalt : nativeDig (T.salts i).toList = .ok (T.salts i, []) := by
    simpa using nativeDig_enc (T.salts i) []
  have htake : (tabPayB T i).take (8 * D.rows) = colBytes (T.cols i) := by
    unfold tabPayB
    rw [colBytes_eq_flatMap, ← hrows, ← flatMap_toBytes_len, List.take_left]
  unfold payloadLeafOC
  rw [hmany]; dsimp only
  rw [hsalt]; dsimp only
  rw [htake]; rfl

theorem tabLvSize (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table) :
    ∀ l ≤ depth, (((tableTreeOC lo tag depth T).run G).getD l #[]).size = 2 ^ (depth - l)
  | 0, _ => by
      rw [tableTreeOC_eq, gTree_run, treeLevelsOC_run_head, ocMap_run, List.size_toArray, List.length_map,
        List.length_range]
      simp
  | l + 1, hl => by
      rw [tableTreeOC_eq, gTree_run, treeLevelsOC_level_succ G _ _ depth _ l (by omega), ← gTree_run, ← tableTreeOC_eq]
      unfold b1UpVal
      rw [List.size_toArray, List.length_map, List.length_range, tabLvSize G tag depth T l (by omega),
        show depth - l = depth - (l + 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide)]

theorem tabLvLeaf (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table) (i : ℕ) (hi : i < 2 ^ depth) :
    (((tableTreeOC lo tag depth T).run G).getD 0 #[])[i]? =
      some ((colLeafOC lo tag (T.cols i) (T.salts i)).run G) := by
  rw [tableTreeOC_eq, gTree_run, treeLevelsOC_run_head, ocMap_run]
  simp [List.getElem?_range hi]

theorem tabLvParent (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table) (l j : ℕ)
    (hl : l < depth) (hj : j < (((tableTreeOC lo tag depth T).run G).getD l #[]).size / 2) :
    (((tableTreeOC lo tag depth T).run G).getD (l + 1) #[])[j]? = some (liftH G ((merkleEnc tag).nodeQ
      ((((tableTreeOC lo tag depth T).run G).getD l #[])[2 * j]?.getD zeroDig)
      ((((tableTreeOC lo tag depth T).run G).getD l #[])[2 * j + 1]?.getD zeroDig))) := by
  rw [tableTreeOC_eq, gTree_run, treeLevelsOC_level_succ G _ _ depth _ l hl, ← gTree_run, ← tableTreeOC_eq]
  exact b1UpVal_getElem G _ _ _ j hj

end Levels

/-! ## 2. Expansion re-ask on `tableTreeOC` -/

section Expand

variable {lr : LeafRule} (lo : LeafOC lr L)

theorem tabReadInitOC_reaskOk (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table)
    (c : ℕ) (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (D : Columns) :
    ∀ (sel : List ℕ) (r : Records) (t : Nodes) (rest : List UInt8),
      (∀ i ∈ sel, i < 2 ^ depth) → (∀ i ∈ sel, (T.cols i).length = D.rows) →
      (∀ i ∈ sel, ∀ w ∈ T.cols i, w.Canon) →
      NOk ((tableTreeOC lo tag depth T).run G) t →
      ReaskOk G (sel.flatMap (leafPs c off)) (readInitOC lo tag D sel (r, t, sel.flatMap (tabPayB T) ++ rest)) log ∧
        (OC.queries G (readInitOC lo tag D sel (r, t, sel.flatMap (tabPayB T) ++ rest))).length = c * sel.length ∧
        ∃ r' t', (readInitOC lo tag D sel (r, t, sel.flatMap (tabPayB T) ++ rest)).run G = .ok (r', t', rest) ∧
          NOk ((tableTreeOC lo tag depth T).run G) t'
  | [], r, t, rest, _, _, _, ht => by
      refine ⟨reaskOk_of_queries_nil G _ _ log rfl, by simp [readInitOC, queries_ret], r, t, ?_, ht⟩
      simp [readInitOC, OC.run]
  | i :: is, r, t, rest, hB, hrows, hcan, ht => by
      have hi : i < 2 ^ depth := hB i (by simp)
      have hri : (T.cols i).length = D.rows := hrows i (by simp)
      have hpl : (tabPayB T i).length = 8 * D.rows + 32 := by rw [tabPayB_length, hri]
      have htake : nativeTake (8 * D.rows + 32) ((i :: is).flatMap (tabPayB T) ++ rest) =
          .ok (tabPayB T i, is.flatMap (tabPayB T) ++ rest) := by
        rw [List.flatMap_cons, List.append_assoc]
        unfold nativeTake
        rw [rdBytes_enc _ _ _ hpl]
      have hpay := payloadLeafOC_tabPayB lo tag D T i hri (hcan i (by simp))
      set v := (colLeafOC lo tag (T.cols i) (T.salts i)).run G with hv
      have ht' : NOk ((tableTreeOC lo tag depth T).run G) (t.insert (0, i) v) :=
        nOk_insert _ t 0 i v ht (tabLvLeaf lo G tag depth T i hi)
      obtain ⟨h1, h2, r', t', h3, h4⟩ := tabReadInitOC_reaskOk G tag depth T c hc off log hlog D is
        (r.insert i (tabPayB T i)) (t.insert (0, i) v) rest
        (fun j hj => hB j (by simp [hj])) (fun j hj => hrows j (by simp [hj]))
        (fun j hj => hcan j (by simp [hj])) ht'
      have heq : readInitOC lo tag D (i :: is) (r, t, (i :: is).flatMap (tabPayB T) ++ rest) =
          ((colLeafOC lo tag (T.cols i) (T.salts i)).bind fun d => (.ret (.ok d) : OC (QB L) Dig (Except String Dig))).bind
            fun (x : Except String Dig) =>
            match x with
            | .error e => (OC.ret (.error e) : OC (QB L) Dig (Except String (Records × Nodes × List UInt8)))
            | .ok h => readInitOC lo tag D is (r.insert i (tabPayB T i), t.insert (0, i) h,
                is.flatMap (tabPayB T) ++ rest) := by
        rw [readInitOC]; dsimp only
        rw [htake]; dsimp only
        rw [hpay]; congr 1
      have hrun : ((colLeafOC lo tag (T.cols i) (T.salts i)).bind fun d =>
          (.ret (.ok d) : OC (QB L) Dig (Except String Dig))).run G = .ok v := by
        rw [OC.run_bind]; rfl
      have hlq : (OC.queries G ((colLeafOC lo tag (T.cols i) (T.salts i)).bind fun d =>
          (.ret (.ok d) : OC (QB L) Dig (Except String Dig)))).length = c := by
        rw [OC.queries_bind, queries_ret, List.append_nil, hc i hi]
      rw [heq]
      refine ⟨?_, ?_, r', t', ?_, h4⟩
      · rw [List.flatMap_cons]
        refine reaskOk_bind G _ _ _ _ log (by rw [hlq]; simp [leafPs]) ?_ ?_
        · intro j hj hjA
          have hjc : j < c := by simpa [leafPs] using hj
          rw [OC.queries_bind, queries_ret, List.append_nil] at hjA ⊢
          obtain ⟨q, hq⟩ : ∃ q, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i)))[j]? = some q :=
            ⟨_, List.getElem?_eq_getElem hjA⟩
          have htr := gTree_leaf_getElem G tag (fun k => colLeafOC lo tag (T.cols k) (T.salts k)) (2 ^ depth) depth
            zeroDig c hc i j hi hjc
          rw [← tableTreeOC_eq, hq] at htr
          have hl := hlog _ _ htr
          simp only [leafPs, List.getElem_map, List.getElem_range]
          refine ⟨(List.getElem?_eq_some_iff.mp hl).1, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hl, hq]
        · rw [hrun]; exact h1
      · rw [OC.queries_bind, List.length_append, hlq, hrun]; dsimp only
        rw [h2, List.length_cons, Nat.mul_succ]; omega
      · rw [OC.run_bind, hrun]; exact h3

theorem tabReadParentsOC_reaskOk (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table)
    (c : ℕ) (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (l : ℕ) (hl : l < depth) :
    ∀ (ps : List ℕ) (t : Nodes), NOk ((tableTreeOC lo tag depth T).run G) t →
      ReaskOk G (parPs c (2 ^ depth) off ((tableTreeOC lo tag depth T).run G) l ps) (readParentsOC tag l ps t) log ∧
        ∀ t', (readParentsOC (L := L) tag l ps t).run G = .ok t' →
          NOk ((tableTreeOC lo tag depth T).run G) t' ∧
            (OC.queries G (readParentsOC (L := L) tag l ps t)).length = ps.length
  | [], t, ht => ⟨reaskOk_of_queries_nil G _ _ log rfl, fun t' h => by
      simp only [readParentsOC, OC.run, Except.ok.injEq] at h
      subst h; exact ⟨ht, rfl⟩⟩
  | j :: js, t, ht => by
      set lv := (tableTreeOC lo tag depth T).run G with hlv
      unfold readParentsOC
      cases hL : node t l (2 * j) with
      | error e =>
          dsimp only; exact ⟨reaskOk_of_queries_nil G _ _ log rfl, fun t' h => by simp [OC.run] at h⟩
      | ok left =>
          dsimp only
          cases hR : node t l (2 * j + 1) with
          | error e =>
              dsimp only; exact ⟨reaskOk_of_queries_nil G _ _ log rfl, fun t' h => by simp [OC.run] at h⟩
          | ok right =>
              dsimp only
              have hlv' := ht l _ _ (node_ok_get t l _ _ hL)
              have hrv := ht l _ _ (node_ok_get t l _ _ hR)
              have hjs : j < (lv.getD l #[]).size / 2 := by
                have := (Array.getElem?_eq_some_iff.mp hrv).1; omega
              set Q : HIn := ⟨tag.node, left.toList ++ right.toList⟩ with hQ
              have hQeq : Q = (merkleEnc tag).nodeQ ((lv.getD l #[])[2 * j]?.getD zeroDig)
                  ((lv.getD l #[])[2 * j + 1]?.getD zeroDig) := by rw [hlv', hrv]; rfl
              have hQfit : Q.msg.length ≤ L := by rw [hQeq]; exact nodeQ_fit tag h64 _ _
              have hpar : (lv.getD (l + 1) #[])[j]? = some (liftH G Q) := by
                rw [hQeq]; exact tabLvParent lo G tag depth T l j hl hjs
              have ht' : NOk lv (t.insert (l + 1, j) (liftH G Q)) := nOk_insert lv t (l + 1) j _ ht hpar
              obtain ⟨h1, h2⟩ := tabReadParentsOC_reaskOk G tag depth T c hc h64 off log hlog l hl js _ ht'
              have hrun : (hq (L := L) Q).run G = liftH G Q := hq_run G Q
              refine ⟨?_, fun t' h => ?_⟩
              · show ReaskOk G ([off + (c * 2 ^ depth + lvlOff lv l + j)] ++ parPs c (2 ^ depth) off lv l js) _ log
                refine reaskOk_bind G _ _ _ _ log (by rw [b1HqQueries G Q hQfit]; rfl) ?_ ?_
                · intro i hi1 _
                  have hi0 : i = 0 := by simp at hi1; omega
                  subst hi0
                  have hpos := gTree_node_getElem G tag (fun k => colLeafOC lo tag (T.cols k) (T.salts k)) (2 ^ depth)
                    depth zeroDig c hc h64 l j hl (by rwa [← tableTreeOC_eq, ← hlv])
                  rw [← tableTreeOC_eq, ← hlv, ← hQeq, qbOf_some Q hQfit] at hpos
                  have hl2 := hlog _ _ hpos
                  simp only [List.getElem_cons_zero]
                  refine ⟨(List.getElem?_eq_some_iff.mp hl2).1, ?_⟩
                  rw [b1HqQueries G Q hQfit, List.getD_eq_getElem?_getD, hl2]; rfl
                · rw [hrun]; exact h1
              · rw [OC.run_bind, hrun] at h
                obtain ⟨h3, h4⟩ := h2 t' h
                refine ⟨h3, ?_⟩
                rw [OC.queries_bind, List.length_append, b1HqQueries G Q hQfit, hrun, h4]
                simp only [List.length_cons, List.length_nil]; omega

theorem tabReadLevelOC_reaskOk (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table)
    (c : ℕ) (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (l : ℕ) (hl : l < depth) (act : List ℕ) (t : Nodes) (rest : List UInt8)
    (ht : NOk ((tableTreeOC lo tag depth T).run G) t)
    (hsib : ∀ k ∈ missingSiblings act, ∃ d, (((tableTreeOC lo tag depth T).run G).getD l #[])[k]? = some d) :
    ReaskOk G (parPs c (2 ^ depth) off ((tableTreeOC lo tag depth T).run G) l (sortedUnique (act.map fun i => i / 2)))
        (readLevelOC tag l (act, t, sibB ((tableTreeOC lo tag depth T).run G) l act ++ rest)) log ∧
      (OC.queries G (readLevelOC (L := L) tag l (act, t, sibB ((tableTreeOC lo tag depth T).run G) l act ++ rest))).length
        ≤ (sortedUnique (act.map fun i => i / 2)).length ∧
      ∀ a, (readLevelOC (L := L) tag l (act, t, sibB ((tableTreeOC lo tag depth T).run G) l act ++ rest)).run G = .ok a →
        ∃ next, a = (sortedUnique (act.map fun i => i / 2), next, rest) ∧
          NOk ((tableTreeOC lo tag depth T).run G) next ∧
          (OC.queries G (readLevelOC (L := L) tag l
            (act, t, sibB ((tableTreeOC lo tag depth T).run G) l act ++ rest))).length
            = (sortedUnique (act.map fun i => i / 2)).length := by
  set lv := (tableTreeOC lo tag depth T).run G with hlv
  obtain ⟨t', hf, ht'⟩ := sibFold_ok lv l (missingSiblings act) t rest ht hsib
  unfold readLevelOC
  split
  · rename_i e he; cases hf.symm.trans he
  · rename_i full rest' he
    have hfe := hf.symm.trans he
    cases hfe
    obtain ⟨h1, h2⟩ := tabReadParentsOC_reaskOk lo G tag depth T c hc h64 off log hlog l hl
      (sortedUnique (act.map fun i => i / 2)) t' ht'
    have hle := OC.length_queries_le G _ _ (readParentsOC_bounded (L := L) tag l
      (sortedUnique (act.map fun i => i / 2)) t')
    refine ⟨reaskOk_bind_nil G _ _ _ log h1 ?_, ?_, fun a ha => ?_⟩
    · cases (readParentsOC (L := L) tag l (sortedUnique (act.map fun i => i / 2)) t').run G <;> rfl
    · rw [queries_bind_eq_of_nil]
      · exact hle
      · intro x; cases x <;> rfl
    · rw [OC.run_bind] at ha
      cases hP : (readParentsOC (L := L) tag l (sortedUnique (act.map fun i => i / 2)) t').run G with
      | error e => rw [hP] at ha; cases ha
      | ok next =>
          rw [hP] at ha; cases ha
          obtain ⟨h3, h4⟩ := h2 next hP
          refine ⟨next, rfl, h3, ?_⟩
          rw [queries_bind_eq_of_nil, h4]
          intro x; cases x <;> rfl

theorem tabMissingStored (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table)
    (positions : List ℕ) (hB : ∀ i ∈ positions, i < 2 ^ depth) (l : ℕ) (hl : l < depth) :
    ∀ k ∈ missingSiblings (selectedAt positions l),
      ∃ d, (((tableTreeOC lo tag depth T).run G).getD l #[])[k]? = some d := by
  intro k hk
  have hsk := ((mem_missingSiblings_iff _ k).mp hk).1
  have hlt := selectedAt_lt positions depth hB l hl.le (sibling k) hsk
  have he : 2 ^ (depth - l) = 2 * 2 ^ (depth - l - 1) := by
    rw [← pow_succ', show depth - l - 1 + 1 = depth - l by omega]
  have hk2 : k < 2 ^ (depth - l) := by
    rw [← sibling_involutive k]
    generalize sibling k = m at hlt
    unfold sibling
    split <;> omega
  have hks : k < (((tableTreeOC lo tag depth T).run G).getD l #[]).size := by
    rw [tabLvSize lo G tag depth T l hl.le]
    exact hk2
  exact ⟨_, Array.getElem?_eq_getElem hks⟩

theorem tabReadLevelsOC_reaskOk (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table)
    (c : ℕ) (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (positions : List ℕ) (hB : ∀ i ∈ positions, i < 2 ^ depth) :
    ∀ (n a : ℕ) (t : Nodes) (rest : List UInt8), a + n ≤ depth → NOk ((tableTreeOC lo tag depth T).run G) t →
      ReaskOk G (lvlPs c (2 ^ depth) off ((tableTreeOC lo tag depth T).run G) positions a n)
        (readLevelsOC tag (List.range' a n)
          (selectedAt positions a, t, frB ((tableTreeOC lo tag depth T).run G) positions a n ++ rest)) log
  | 0, _, _, _, _, _ => reaskOk_of_queries_nil G _ _ log rfl
  | n + 1, a, t, rest, han, ht => by
      set lv := (tableTreeOC lo tag depth T).run G with hlv
      have hfr : frB lv positions a (n + 1) ++ rest =
          sibB lv a (selectedAt positions a) ++ (frB lv positions (a + 1) n ++ rest) := by
        unfold frB; rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
      have hps : lvlPs c (2 ^ depth) off lv positions a (n + 1) =
          parPs c (2 ^ depth) off lv a (selectedAt positions (a + 1)) ++ lvlPs c (2 ^ depth) off lv positions (a + 1) n := by
        unfold lvlPs; rw [List.range'_succ, List.flatMap_cons]
      rw [hfr, hps, List.range'_succ]
      obtain ⟨h1, h2, h3⟩ := tabReadLevelOC_reaskOk lo G tag depth T c hc h64 off log hlog a (by omega)
        (selectedAt positions a) t (frB lv positions (a + 1) n ++ rest) ht
        (tabMissingStored lo G tag depth T positions hB a (by omega))
      refine reaskOk_bind_or G _ _ _ _ log h1 ?_
      cases hr : (readLevelOC (L := L) tag a
          (selectedAt positions a, t, sibB lv a (selectedAt positions a) ++ (frB lv positions (a + 1) n ++ rest))).run G
        with
      | error e => exact Or.inr ⟨by rw [parPs, List.length_map]; exact h2, rfl⟩
      | ok x =>
          obtain ⟨next, rfl, h4, h5⟩ := h3 x hr
          exact Or.inl ⟨by rw [parPs, List.length_map]; exact h5,
            tabReadLevelsOC_reaskOk G tag depth T c hc h64 off log hlog positions hB n (a + 1) next rest (by omega) h4⟩

/-- Honest compact wire for a `Table` and stored levels `lv`. -/
def tabHcW (D : Columns) (positions : List ℕ) (T : Table) (lv : List (Array Dig)) : List UInt8 :=
  positions.flatMap (le64 ∘ UInt64.ofNat) ++
    ((sortedUnique positions).flatMap (tabPayB T) ++ frB lv positions 0 D.depth)

/-- **Expanding the honest compact wire of a `tableTreeOC` re-asks its leaves and nodes.** -/
theorem tableTreeOC_expandOCR_reaskOk (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table)
    (c : ℕ) (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (D : Columns) (hD : D.depth = depth) (positions : List ℕ) (hlen : positions.length = D.count)
    (hB : ∀ i ∈ positions, i < 2 ^ depth) (hrows : ∀ i ∈ positions, (T.cols i).length = D.rows)
    (hcan : ∀ i ∈ positions, ∀ w ∈ T.cols i, w.Canon) (root : Dig) :
    ReaskOk G (expPs c (2 ^ depth) off ((tableTreeOC lo tag depth T).run G) positions depth)
      (expandOCR lo tag D root (tabHcW D positions T ((tableTreeOC lo tag depth T).run G))) log := by
  set lv := (tableTreeOC lo tag depth T).run G with hlv
  unfold expandOCR
  split
  · exact reaskOk_of_queries_nil G _ _ log rfl
  · rename_i lim hlim
    have hd64 := jOutColumnsLimit_depth _ _ _ lim hlim
    have hBd : ∀ i ∈ positions, i < 2 ^ D.depth := fun i hi => by rw [hD]; exact hB i hi
    have hrd : rdMany (rdPosition D) D.count (tabHcW D positions T lv) =
        .ok (positions, (sortedUnique positions).flatMap (tabPayB T) ++ frB lv positions 0 D.depth) := by
      have h := rdMany_enc (r := rdPosition D) (enc := le64 ∘ UInt64.ofNat) (P := fun j => j < 2 ^ D.depth)
        (fun j r hj => rdPosition_enc D j hj hd64 r) positions
        ((sortedUnique positions).flatMap (tabPayB T) ++ frB lv positions 0 D.depth) hBd
      rw [hlen] at h; exact h
    rw [hrd]; dsimp only
    have hsel : ∀ i ∈ sortedUnique positions, i ∈ positions := fun i hi => ((sortedUnique_exact positions).2 i).mp hi
    obtain ⟨h1, h2, r', t', h3, h4⟩ := tabReadInitOC_reaskOk lo G tag depth T c hc off log hlog D
      (sortedUnique positions) ∅ ∅ (frB lv positions 0 D.depth)
      (fun i hi => hB i (hsel i hi)) (fun i hi => hrows i (hsel i hi)) (fun i hi => hcan i (hsel i hi)) (nOk_empty lv)
    unfold expPs
    refine reaskOk_bind G _ _ _ _ log (by rw [h2, flatMap_leafPs_length]) h1 ?_
    rw [h3]; dsimp only
    have hL := tabReadLevelsOC_reaskOk lo G tag depth T c hc h64 off log hlog positions hB D.depth 0 t' []
      (by omega) h4
    rw [List.append_nil, ← List.range_eq_range'] at hL
    have hsel0 : selectedAt positions 0 = sortedUnique positions := by
      simp [selectedAt]
    rw [hsel0, ← hlv] at hL
    rw [hD]
    rw [hD] at hL
    refine reaskOk_bind_nil G _ _ _ log hL ?_
    split <;> rfl

end Expand

/-! ## 3. `packCandidate` and `packOCR` on honest `Block.Column`s -/

section Pack

variable {lr : LeafRule} (lo : LeafOC lr L)

theorem encColumn_eq_plainRecord (c : Block.Column) :
    encColumn c = plainRecord c.j ⟨c.col, c.salt, c.path⟩ := by
  unfold encColumn plainRecord
  simp only [List.append_assoc]

theorem sibling_eq_sibI (k : ℕ) : sibling k = sibI k := by
  unfold sibling sibI
  by_cases h : k % 2 = 0
  · simp [h]
  · simp [h]

theorem path_of_pcsColOk (depth : ℕ) (T : Table) (lv : List (Array Dig)) (c : Block.Column)
    (hok : PcsColOk depth T lv (c.j, c.col, c.salt, c.path)) :
    c.path = (List.range depth).map (fun l => (lv.getD l #[])[sibling (c.j / 2 ^ l)]?.getD zeroDig) := by
  obtain ⟨_, _, _, hlen, hsib⟩ := hok
  refine List.ext_getElem (by rw [hlen, List.length_map, List.length_range]) fun u hu1 hu2 => ?_
  have hu : u < depth := by rw [← hlen]; exact hu1
  have h1 := hsib u hu
  rw [List.getElem?_eq_getElem hu1] at h1
  simp only [List.getElem_map, List.getElem_range, sibling_eq_sibI, h1, Option.getD_some]

/-- **`packCandidate` on honest encoded columns emits `tabHcW`.** -/
theorem tableTreeOC_packCandidate_hcW (D : Columns) (depth : ℕ) (T : Table) (lv : List (Array Dig))
    (lim : ℕ) (hLim : ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim)
    (hD : D.depth = depth) (cs : List Block.Column) (hlen : cs.length = D.count)
    (hrows : ∀ c ∈ cs, (T.cols c.j).length = D.rows)
    (hok : ∀ c ∈ cs, PcsColOk depth T lv (c.j, c.col, c.salt, c.path)) :
    packCandidate D (cs.flatMap encColumn) = .ok (tabHcW D (cs.map (·.j)) T lv) := by
  let xs : List (ℕ × Col) := cs.map fun c => (c.j, ⟨c.col, c.salt, c.path⟩)
  have hflat : cs.flatMap encColumn = xs.flatMap fun x => plainRecord x.1 x.2 := by
    simp only [xs, List.flatMap_map]
    refine List.flatMap_congr fun a _ => encColumn_eq_plainRecord a
  have hpos : xs.map Prod.fst = cs.map (·.j) := by simp [xs]
  rw [hflat]
  have hcand := b1PackCand D lim hLim (tabPayB T) (fun l q => (lv.getD l #[])[q]?.getD zeroDig) xs
    (by simp [xs, hlen]) (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      have hpc := hok c hc
      have hpc := hok c hc
      have h1 : c.j < 2 ^ depth := hpc.1
      have h2 : c.col = T.cols c.j := hpc.2.1
      have h3 : c.salt = T.salts c.j := hpc.2.2.1
      dsimp only
      refine ⟨by rw [hD]; exact h1, by rw [h2]; exact hrows c hc, ?_, ?_⟩
      · unfold tabPayB; rw [h2, h3]
      · rw [hD]; exact path_of_pcsColOk depth T lv c hpc)
  rw [hcand, hpos]
  congr 1
  unfold tabHcW frB sibB
  simp only [List.append_assoc, selectedAt, List.flatMap_def, List.range_eq_range']
  congr 2
  rw [List.map_flatten, List.flatten_flatten, List.map_map, List.map_map]
  refine congrArg List.flatten ?_
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_def, List.map_map]

/-- **`packOCR` on honest encoded columns re-asks `expPs` of the stored `tableTreeOC`.** -/
theorem tableTreeOC_packOCR_reaskOk (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table)
    (c : ℕ) (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (D : Columns) (hD : D.depth = depth) (cs : List Block.Column) (hlen : cs.length = D.count)
    (hrows : ∀ x ∈ cs, (T.cols x.j).length = D.rows)
    (hcan : ∀ x ∈ cs, ∀ w ∈ T.cols x.j, w.Canon)
    (hok : ∀ x ∈ cs, PcsColOk depth T ((tableTreeOC lo tag depth T).run G) (x.j, x.col, x.salt, x.path))
    (root : Dig) :
    ReaskOk G (expPs c (2 ^ depth) off ((tableTreeOC lo tag depth T).run G) (cs.map (·.j)) depth)
      (packOCR lo tag D root (cs.flatMap encColumn)) log := by
  unfold packOCR
  cases hlim : ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit D.count D.rows D.depth with
  | error e =>
      have hpc : packCandidate D (cs.flatMap encColumn) = .error e := by
        unfold packCandidate; rw [hlim]; rfl
      rw [hpc]
      exact reaskOk_of_queries_nil G _ _ log rfl
  | ok lim =>
      rw [tableTreeOC_packCandidate_hcW D depth T ((tableTreeOC lo tag depth T).run G) lim hlim hD cs hlen hrows hok]
      refine reaskOk_bind_nil G _ _ _ log ?_ (by cases (expandOCR lo tag D root _).run G <;> rfl)
      exact tableTreeOC_expandOCR_reaskOk lo G tag depth T c hc h64 off log hlog D hD (cs.map (·.j))
        (by simp [hlen])
        (fun i hi => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi; exact (hok x hx).1)
        (fun i hi => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi; exact hrows x hx)
        (fun i hi => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi; exact hcan x hx)
        root

end Pack

/-! ## 4. Non-vacuity: `tabPayB` length + failure control -/

section NonVac

def fxTab : Table where
  rows := [[Fp.zero]]
  cols _ := [Fp.zero]
  salts _ := zeroDig

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises i := i = 0
  honestAccepts i := (tabPayB fxTab i).length = 40 ∧ (tabPayB fxTab i).length ≠ 32

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, by rw [tabPayB_length]; rfl, by rw [tabPayB_length]; decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1FrontTab
