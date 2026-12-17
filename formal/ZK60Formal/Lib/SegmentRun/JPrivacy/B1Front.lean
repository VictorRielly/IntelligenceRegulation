/-
Route (b1), D110: the retained-frontier expansion (`QLFront.expandOCR`) on the honest compact wire re-asks the
commitment's leaves and nodes.

The block first rung's compact wire packs the opened A and H columns by the retained frontier; the encoder's pack and
the verifier re-run's decode both expand it (`expandOCR`). On the honest compact wire `hcW` (the opened positions,
then the payload of every distinct position, then per level the stored values of the missing siblings) every query
the expansion asks is a query the commitment's tree asked:

* `payB` (the honest payload: the column's words and its salt), **`payloadLeafOC_payB`** (its leaf is the
  commitment's leaf computation);
* `lvSize` (level `l` of the stored levels holds `2^(codeLog - l)` values), `b1LvLeaf`, `b1LvParent` (stored leaves and
  parents);
* `NOk lv t` (every node the expansion's map holds is the stored value), kept by the leaf loop
  (**`readInitOC_reaskOk`**), the sibling reads (`sibFold_ok`), the parent loop (**`readParentsOC_reaskOk`**), one
  level and all levels (**`readLevelsOC_reaskOk`**);
* `hcW`, `expPs` (per distinct position its `c` leaf queries, then per level the parents' node positions), and
  **`expandOCR_reaskOk`**: the expansion of `hcW` is honest as `reaskL (expPs …)` against the commitment's log at any
  offset, on every run (also one that refuses).

The invariant is read at `compareNode` through `get?` of `insert` only; no value of the map is compared across two
different folds.

Fixture: the honest wire's position block for one position decodes; failure control: a position outside the domain
is refused.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCAuth
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFront
import ZK60Formal.Lib.SegmentRun.JHonest.PackTotal

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Front

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.B6b.TowerExec (Shp)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ocMap ocMap_run hq hq_run queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC treeLevelsOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (payloadLeafOC readInitOC readParentsOC readParentsOC_bounded readLevelOC
  readLevelsOC expandOCR)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (qbOf ReaskOk reaskOk_bind reaskOk_of_queries_nil)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCTree (lvlOff treeLevelsOC_run_head)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (leafF treeOC_run_eq treeOC_leaf_getElem treeOC_node_getElem
  nodeQ_fit)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited b1UpVal b1UpVal_getElem treeLevelsOC_level_succ leafPs
  qbOf_some liftH_of_fit)
open private vget from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open private Records Nodes compareNode sortedUnique sibling missingSiblings nativeTake nativeDig rdPosition node
  nativeDig_enc rdPosition_enc jOutColumnsLimit_depth colBytes_eq_flatMap flatMap_toBytes_len
  from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private selectedAt node_get?_insert mem_selectedAt_iff selectedAt_lt mem_missingSiblings_iff sibling_involutive
  from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal

variable {L : ℕ}

/-! ## 1. Generic list facts -/

/-- **Sequential composition, either case**: the first part asked exactly its list (then the second list continues),
or the second part asks nothing and the first part's log fits its list. -/
theorem reaskOk_bind_or {α β : Type} (H : QB L → Dig) (A : OC (QB L) Dig α) (k : α → OC (QB L) Dig β)
    (ps₁ ps₂ : List ℕ) (log : List (QB L)) (h₁ : ReaskOk H ps₁ A log)
    (h₂ : ((OC.queries H A).length = ps₁.length ∧ ReaskOk H ps₂ (k (A.run H)) log) ∨
      ((OC.queries H A).length ≤ ps₁.length ∧ OC.queries H (k (A.run H)) = [])) :
    ReaskOk H (ps₁ ++ ps₂) (A.bind k) log := by
  rcases h₂ with ⟨hlen, h₂⟩ | ⟨hle, hnil⟩
  · exact reaskOk_bind H A k ps₁ ps₂ log hlen.symm h₁ h₂
  · intro i hi hiA
    rw [OC.queries_bind, hnil, List.append_nil] at hiA ⊢
    have hi1 : i < ps₁.length := by omega
    rw [List.getElem_append_left hi1]
    exact h₁ i hi1 hiA

/-! ## 2. The honest payload -/

section Pay

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- **The honest payload** of column `i`: its words, then its salt. -/
def payB (enc : List (Array Fp)) (salts : ℕ → Dig) (i : ℕ) : List UInt8 :=
  (enc.map fun row => vget row i).flatMap Fp.toBytes ++ (salts i).toList

theorem payB_length (enc : List (Array Fp)) (salts : ℕ → Dig) (i : ℕ) :
    (payB enc salts i).length = 8 * enc.length + 32 := by
  unfold payB
  rw [List.length_append, flatMap_toBytes_len, List.length_map, List.Vector.toList_length]

/-- **The honest payload's leaf is the commitment's leaf computation.** -/
theorem payloadLeafOC_payB (tag : MTag) (D : Columns) (enc : List (Array Fp)) (salts : ℕ → Dig) (i : ℕ)
    (hrows : enc.length = D.rows) (hcan : ∀ row ∈ enc, (vget row i).Canon) :
    payloadLeafOC lo tag D (payB enc salts i) = (leafF lo tag enc salts i).bind fun d => .ret (.ok d) := by
  have hmany : rdMany rdFp D.rows (payB enc salts i) = .ok (enc.map fun row => vget row i, (salts i).toList) := by
    have h := rdMany_enc (r := rdFp) (enc := Fp.toBytes) (P := Fp.Canon)
      (fun x r hx => rdFp_enc x hx r) (enc.map fun row => vget row i) (salts i).toList
      (fun x hx => by
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hx
        exact hcan row hrow)
    rw [List.length_map, hrows] at h
    exact h
  have hsalt : nativeDig (salts i).toList = .ok (salts i, []) := by
    simpa using nativeDig_enc (salts i) []
  have htake : (payB enc salts i).take (8 * D.rows) = colBytes (enc.map fun row => vget row i) := by
    unfold payB
    rw [colBytes_eq_flatMap, ← hrows, ← List.length_map (f := fun row => vget row i), ← flatMap_toBytes_len,
      List.take_left]
  unfold payloadLeafOC
  rw [hmany]
  dsimp only
  rw [hsalt]
  dsimp only
  rw [htake]
  rfl

end Pay

/-! ## 3. The stored levels -/

section Levels

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- **Level `l` of the stored levels holds `2^(codeLog - l)` values.** -/
theorem lvSize (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig) :
    ∀ l ≤ s.codeLog, (((treeOC lo tag s enc salts).run G).getD l #[]).size = 2 ^ (s.codeLog - l)
  | 0, _ => by
    rw [treeOC_run_eq, treeLevelsOC_run_head, ocMap_run, List.size_toArray, List.length_map, List.length_range]
    rfl
  | l + 1, hl => by
    rw [treeOC_run_eq, treeLevelsOC_level_succ G _ _ s.codeLog _ l (by omega), ← treeOC_run_eq]
    unfold b1UpVal
    rw [List.size_toArray, List.length_map, List.length_range, lvSize G tag s enc salts l (by omega),
      show s.codeLog - l = s.codeLog - (l + 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide)]

/-- The stored leaf `i` is the leaf computation's value. -/
theorem b1LvLeaf (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig) (i : ℕ)
    (hi : i < s.domain) :
    (((treeOC lo tag s enc salts).run G).getD 0 #[])[i]? = some ((leafF lo tag enc salts i).run G) := by
  rw [treeOC_run_eq, treeLevelsOC_run_head, ocMap_run]
  simp [List.getElem?_range hi]

/-- The stored parent `j` of level `l + 1` is the node hash of its two children. -/
theorem b1LvParent (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig) (l j : ℕ)
    (hl : l < s.codeLog) (hj : j < (((treeOC lo tag s enc salts).run G).getD l #[]).size / 2) :
    (((treeOC lo tag s enc salts).run G).getD (l + 1) #[])[j]? = some (liftH G ((merkleEnc tag).nodeQ
      ((((treeOC lo tag s enc salts).run G).getD l #[])[2 * j]?.getD (salts 0))
      ((((treeOC lo tag s enc salts).run G).getD l #[])[2 * j + 1]?.getD (salts 0)))) := by
  rw [treeOC_run_eq, treeLevelsOC_level_succ G _ _ s.codeLog _ l hl, ← treeOC_run_eq]
  exact b1UpVal_getElem G _ _ _ j hj

end Levels

/-! ## 4. The node map invariant -/

/-- **Every node the expansion's map holds is the stored value.** -/
def NOk (lv : List (Array Dig)) (t : Nodes) : Prop :=
  ∀ l k d, t.get? (l, k) = some d → (lv.getD l #[])[k]? = some d

theorem nOk_empty (lv : List (Array Dig)) : NOk lv (∅ : Nodes) := fun _ _ _ h => by cases h

theorem nOk_insert (lv : List (Array Dig)) (t : Nodes) (l k : ℕ) (d : Dig) (ht : NOk lv t)
    (hd : (lv.getD l #[])[k]? = some d) : NOk lv (t.insert (l, k) d) := by
  intro l' k' d' h
  rw [node_get?_insert] at h
  split at h
  · rename_i he
    cases Prod.mk.inj he |>.1
    cases Prod.mk.inj he |>.2
    rw [hd, h]
  · exact ht l' k' d' h

theorem node_ok_get (t : Nodes) (l k : ℕ) (d : Dig) (h : node t l k = .ok d) : t.get? (l, k) = some d := by
  unfold node at h
  split at h
  · rename_i d' hd
    cases h
    exact hd
  · cases h

/-! ## 5. The leaf loop -/

section Init

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- **The leaf loop re-asks the commitment's leaves** (per distinct position its `c` leaf queries at `c·i + j`), and
on the honest payloads it always completes, its map holding stored values and the rest of the wire left. -/
theorem readInitOC_reaskOk (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (c : ℕ) (hc : ∀ i < s.domain, (OC.queries G (leafF lo tag enc salts i)).length = c)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (treeOC lo tag s enc salts))[x]? = some q → log[off + x]? = some q)
    (D : Columns) (hrows : enc.length = D.rows) :
    ∀ (sel : List ℕ) (r : Records) (t : Nodes) (rest : List UInt8),
      (∀ i ∈ sel, i < s.domain) → (∀ i ∈ sel, ∀ row ∈ enc, (vget row i).Canon) →
      NOk ((treeOC lo tag s enc salts).run G) t →
      ReaskOk G (sel.flatMap (leafPs c off)) (readInitOC lo tag D sel (r, t, sel.flatMap (payB enc salts) ++ rest))
          log ∧
        (OC.queries G (readInitOC lo tag D sel (r, t, sel.flatMap (payB enc salts) ++ rest))).length
          = c * sel.length ∧
        ∃ r' t', (readInitOC lo tag D sel (r, t, sel.flatMap (payB enc salts) ++ rest)).run G = .ok (r', t', rest) ∧
          NOk ((treeOC lo tag s enc salts).run G) t'
  | [], r, t, rest, _, _, ht => by
    refine ⟨reaskOk_of_queries_nil G _ _ log rfl, by simp [readInitOC, queries_ret], r, t, ?_, ht⟩
    simp [readInitOC, OC.run]
  | i :: is, r, t, rest, hB, hcan, ht => by
    have hi : i < s.domain := hB i (by simp)
    have hpl : (payB enc salts i).length = 8 * D.rows + 32 := by rw [payB_length, hrows]
    have htake : nativeTake (8 * D.rows + 32) ((i :: is).flatMap (payB enc salts) ++ rest) =
        .ok (payB enc salts i, is.flatMap (payB enc salts) ++ rest) := by
      rw [List.flatMap_cons, List.append_assoc]
      unfold nativeTake
      rw [rdBytes_enc _ _ _ hpl]
    have hpay := payloadLeafOC_payB lo tag D enc salts i hrows (hcan i (by simp))
    set v := (leafF lo tag enc salts i).run G with hv
    have ht' : NOk ((treeOC lo tag s enc salts).run G) (t.insert (0, i) v) :=
      nOk_insert _ t 0 i v ht (b1LvLeaf lo G tag s enc salts i hi)
    obtain ⟨h1, h2, r', t', h3, h4⟩ := readInitOC_reaskOk G tag s enc salts c hc off log hlog D hrows is
      (r.insert i (payB enc salts i)) (t.insert (0, i) v) rest (fun j hj => hB j (by simp [hj]))
      (fun j hj => hcan j (by simp [hj])) ht'
    have heq : readInitOC lo tag D (i :: is) (r, t, (i :: is).flatMap (payB enc salts) ++ rest) =
        ((leafF lo tag enc salts i).bind fun d => (.ret (.ok d) : OC (QB L) Dig (Except String Dig))).bind
          fun (x : Except String Dig) =>
          match x with
          | .error e => (OC.ret (.error e) : OC (QB L) Dig (Except String (Records × Nodes × List UInt8)))
          | .ok h => readInitOC lo tag D is (r.insert i (payB enc salts i), t.insert (0, i) h,
              is.flatMap (payB enc salts) ++ rest) := by
      rw [readInitOC]
      dsimp only
      rw [htake]
      dsimp only
      rw [hpay]
      congr 1
    have hrun : ((leafF lo tag enc salts i).bind fun d => (.ret (.ok d) : OC (QB L) Dig (Except String Dig))).run G
        = .ok v := by
      rw [OC.run_bind]
      rfl
    have hlq : (OC.queries G ((leafF lo tag enc salts i).bind fun d =>
        (.ret (.ok d) : OC (QB L) Dig (Except String Dig)))).length = c := by
      rw [OC.queries_bind, queries_ret, List.append_nil, hc i hi]
    rw [heq]
    refine ⟨?_, ?_, r', t', ?_, h4⟩
    · rw [List.flatMap_cons]
      refine reaskOk_bind G _ _ _ _ log (by rw [hlq]; simp [leafPs]) ?_ ?_
      · intro j hj hjA
        have hjc : j < c := by simpa [leafPs] using hj
        rw [OC.queries_bind, queries_ret, List.append_nil] at hjA ⊢
        obtain ⟨q, hq⟩ : ∃ q, (OC.queries G (leafF lo tag enc salts i))[j]? = some q :=
          ⟨_, List.getElem?_eq_getElem hjA⟩
        have htr := treeOC_leaf_getElem lo G tag s enc salts c hc i j hi hjc
        rw [hq] at htr
        have hl := hlog _ _ htr
        simp only [leafPs, List.getElem_map, List.getElem_range]
        refine ⟨(List.getElem?_eq_some_iff.mp hl).1, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hl, hq]
      · rw [hrun]
        exact h1
    · rw [OC.queries_bind, List.length_append, hlq, hrun]
      dsimp only
      rw [h2, List.length_cons, Nat.mul_succ]
      omega
    · rw [OC.run_bind, hrun]
      exact h3

end Init

/-! ## 6. The parent loop and the levels -/

section Parents

variable {lr : LeafRule} (lo : LeafOC lr L)

theorem b1HqQueries (G : QB L → Dig) (q : HIn) (h : q.msg.length ≤ L) :
    OC.queries G (hq (L := L) q) = [(q.key, ⟨q.msg, h⟩)] := by
  show OC.queries G (ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC.liftHashOC q) = _
  unfold ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC.liftHashOC
  rw [dif_pos h]
  rfl

/-- The parents' node positions of level `l` (the parents `ps`). -/
def parPs (c dom off : ℕ) (lv : List (Array Dig)) (l : ℕ) (ps : List ℕ) : List ℕ :=
  ps.map fun j => off + (c * dom + lvlOff lv l + j)

/-- **The parent loop re-asks the commitment's nodes**: whenever both children are in the map, they are the stored
children, so the parent query is the commitment's node query, and the inserted parent is the stored parent. -/
theorem readParentsOC_reaskOk (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (c : ℕ) (hc : ∀ i < s.domain, (OC.queries G (leafF lo tag enc salts i)).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (treeOC lo tag s enc salts))[x]? = some q → log[off + x]? = some q)
    (l : ℕ) (hl : l < s.codeLog) :
    ∀ (ps : List ℕ) (t : Nodes), NOk ((treeOC lo tag s enc salts).run G) t →
      ReaskOk G (parPs c s.domain off ((treeOC lo tag s enc salts).run G) l ps) (readParentsOC tag l ps t) log ∧
        ∀ t', (readParentsOC (L := L) tag l ps t).run G = .ok t' →
          NOk ((treeOC lo tag s enc salts).run G) t' ∧
            (OC.queries G (readParentsOC (L := L) tag l ps t)).length = ps.length
  | [], t, ht => ⟨reaskOk_of_queries_nil G _ _ log rfl, fun t' h => by
      simp only [readParentsOC, OC.run, Except.ok.injEq] at h
      subst h
      exact ⟨ht, rfl⟩⟩
  | j :: js, t, ht => by
    set lv := (treeOC lo tag s enc salts).run G with hlv
    unfold readParentsOC
    cases hL : node t l (2 * j) with
    | error e =>
      dsimp only
      exact ⟨reaskOk_of_queries_nil G _ _ log rfl, fun t' h => by simp [OC.run] at h⟩
    | ok left =>
      dsimp only
      cases hR : node t l (2 * j + 1) with
      | error e =>
        dsimp only
        exact ⟨reaskOk_of_queries_nil G _ _ log rfl, fun t' h => by simp [OC.run] at h⟩
      | ok right =>
        dsimp only
        have hlv' := ht l _ _ (node_ok_get t l _ _ hL)
        have hrv := ht l _ _ (node_ok_get t l _ _ hR)
        have hjs : j < (lv.getD l #[]).size / 2 := by
          have := (Array.getElem?_eq_some_iff.mp hrv).1
          omega
        set Q : HIn := ⟨tag.node, left.toList ++ right.toList⟩ with hQ
        have hQeq : Q = (merkleEnc tag).nodeQ ((lv.getD l #[])[2 * j]?.getD (salts 0))
            ((lv.getD l #[])[2 * j + 1]?.getD (salts 0)) := by
          rw [hlv', hrv]
          rfl
        have hQfit : Q.msg.length ≤ L := by rw [hQeq]; exact nodeQ_fit tag h64 _ _
        have hpar : (lv.getD (l + 1) #[])[j]? = some (liftH G Q) := by
          rw [hQeq]
          exact b1LvParent lo G tag s enc salts l j hl hjs
        have ht' : NOk lv (t.insert (l + 1, j) (liftH G Q)) := nOk_insert lv t (l + 1) j _ ht hpar
        obtain ⟨h1, h2⟩ := readParentsOC_reaskOk G tag s enc salts c hc h64 off log hlog l hl js _ ht'
        have hrun : (hq (L := L) Q).run G = liftH G Q := hq_run G Q
        refine ⟨?_, fun t' h => ?_⟩
        · show ReaskOk G ([off + (c * s.domain + lvlOff lv l + j)] ++ parPs c s.domain off lv l js) _ log
          refine reaskOk_bind G _ _ _ _ log (by rw [b1HqQueries G Q hQfit]; rfl) ?_ ?_
          · intro i hi1 _
            have hi0 : i = 0 := by simp at hi1; omega
            subst hi0
            have hpos := treeOC_node_getElem lo G tag s enc salts c hc h64 l j hl hjs
            rw [← hlv, ← hQeq, qbOf_some Q hQfit] at hpos
            have hl2 := hlog _ _ hpos
            simp only [List.getElem_cons_zero]
            refine ⟨(List.getElem?_eq_some_iff.mp hl2).1, ?_⟩
            rw [b1HqQueries G Q hQfit, List.getD_eq_getElem?_getD, hl2]
            rfl
          · rw [hrun]
            exact h1
        · rw [OC.run_bind, hrun] at h
          obtain ⟨h3, h4⟩ := h2 t' h
          refine ⟨h3, ?_⟩
          rw [OC.queries_bind, List.length_append, b1HqQueries G Q hQfit, hrun, h4]
          simp only [List.length_cons, List.length_nil]
          omega

/-- **The sibling reads of one level**: on the stored values of the missing siblings they complete, inserting stored
values. -/
theorem sibFold_ok (lv : List (Array Dig)) (l : ℕ) :
    ∀ (ss : List ℕ) (t : Nodes) (rest : List UInt8), NOk lv t →
      (∀ k ∈ ss, ∃ d, (lv.getD l #[])[k]? = some d) →
      ∃ t', ss.foldlM (fun a i => do
          let (d, raw) ← nativeDig a.2
          pure (a.1.insert (l, i) d, raw)) (t, ss.flatMap (fun k => ((lv.getD l #[])[k]?.getD zeroDig).toList) ++ rest)
        = .ok (t', rest) ∧ NOk lv t'
  | [], t, rest, ht, _ => ⟨t, rfl, ht⟩
  | k :: ks, t, rest, ht, hk => by
    obtain ⟨d, hd⟩ := hk k (by simp)
    rw [List.foldlM_cons, List.flatMap_cons, List.append_assoc, hd, Option.getD_some]
    dsimp only
    rw [nativeDig_enc]
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    exact sibFold_ok lv l ks _ rest (nOk_insert lv t l k d ht hd) fun k' hk' => hk k' (by simp [hk'])

end Parents

/-! ## 7. One level, all levels -/

section Levels2

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- The stored values of the missing siblings of `act` at level `l`, as bytes. -/
def sibB (lv : List (Array Dig)) (l : ℕ) (act : List ℕ) : List UInt8 :=
  (missingSiblings act).flatMap fun k => ((lv.getD l #[])[k]?.getD zeroDig).toList

theorem queries_bind_eq_of_nil {α β : Type} (H : QB L → Dig) (A : OC (QB L) Dig α) (k : α → OC (QB L) Dig β)
    (hk : ∀ x, OC.queries H (k x) = []) : OC.queries H (A.bind k) = OC.queries H A := by
  rw [OC.queries_bind, hk, List.append_nil]

theorem reaskOk_bind_nil {α β : Type} (H : QB L → Dig) (A : OC (QB L) Dig α) (k : α → OC (QB L) Dig β)
    (ps : List ℕ) (log : List (QB L)) (h : ReaskOk H ps A log) (hk : OC.queries H (k (A.run H)) = []) :
    ReaskOk H ps (A.bind k) log := by
  intro i hi hiA
  rw [OC.queries_bind, hk, List.append_nil] at hiA ⊢
  exact h i hi hiA

/-- **One level re-asks the commitment's nodes** (the sibling reads are pure), and when it completes it returns the
next active list, a map of stored values and the rest of the wire. -/
theorem readLevelOC_reaskOk (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (c : ℕ) (hc : ∀ i < s.domain, (OC.queries G (leafF lo tag enc salts i)).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (treeOC lo tag s enc salts))[x]? = some q → log[off + x]? = some q)
    (l : ℕ) (hl : l < s.codeLog) (act : List ℕ) (t : Nodes) (rest : List UInt8)
    (ht : NOk ((treeOC lo tag s enc salts).run G) t)
    (hsib : ∀ k ∈ missingSiblings act, ∃ d, (((treeOC lo tag s enc salts).run G).getD l #[])[k]? = some d) :
    ReaskOk G (parPs c s.domain off ((treeOC lo tag s enc salts).run G) l (sortedUnique (act.map fun i => i / 2)))
        (readLevelOC tag l (act, t, sibB ((treeOC lo tag s enc salts).run G) l act ++ rest)) log ∧
      (OC.queries G (readLevelOC (L := L) tag l (act, t, sibB ((treeOC lo tag s enc salts).run G) l act ++ rest))).length
        ≤ (sortedUnique (act.map fun i => i / 2)).length ∧
      ∀ a, (readLevelOC (L := L) tag l (act, t, sibB ((treeOC lo tag s enc salts).run G) l act ++ rest)).run G
          = .ok a →
        ∃ next, a = (sortedUnique (act.map fun i => i / 2), next, rest) ∧
          NOk ((treeOC lo tag s enc salts).run G) next ∧
          (OC.queries G (readLevelOC (L := L) tag l
            (act, t, sibB ((treeOC lo tag s enc salts).run G) l act ++ rest))).length
            = (sortedUnique (act.map fun i => i / 2)).length := by
  set lv := (treeOC lo tag s enc salts).run G with hlv
  obtain ⟨t', hf, ht'⟩ := sibFold_ok lv l (missingSiblings act) t rest ht hsib
  unfold readLevelOC
  split
  · rename_i e he
    cases hf.symm.trans he
  · rename_i full rest' he
    have hfe := hf.symm.trans he
    cases hfe
    obtain ⟨h1, h2⟩ := readParentsOC_reaskOk lo G tag s enc salts c hc h64 off log hlog l hl
      (sortedUnique (act.map fun i => i / 2)) t' ht'
    have hle := OC.length_queries_le G _ _ (readParentsOC_bounded (L := L) tag l
      (sortedUnique (act.map fun i => i / 2)) t')
    refine ⟨reaskOk_bind_nil G _ _ _ log h1 ?_, ?_, fun a ha => ?_⟩
    · cases (readParentsOC (L := L) tag l (sortedUnique (act.map fun i => i / 2)) t').run G <;> rfl
    · rw [queries_bind_eq_of_nil]
      · exact hle
      · intro x
        cases x <;> rfl
    · rw [OC.run_bind] at ha
      cases hP : (readParentsOC (L := L) tag l (sortedUnique (act.map fun i => i / 2)) t').run G with
      | error e =>
        rw [hP] at ha
        cases ha
      | ok next =>
        rw [hP] at ha
        cases ha
        obtain ⟨h3, h4⟩ := h2 next hP
        refine ⟨next, rfl, h3, ?_⟩
        rw [queries_bind_eq_of_nil, h4]
        intro x
        cases x <;> rfl

/-- The stored values of the missing siblings of every level from `a`, `n` levels. -/
def frB (lv : List (Array Dig)) (positions : List ℕ) (a n : ℕ) : List UInt8 :=
  (List.range' a n).flatMap fun l => sibB lv l (selectedAt positions l)

/-- The parents' positions of every level from `a`, `n` levels. -/
def lvlPs (c dom off : ℕ) (lv : List (Array Dig)) (positions : List ℕ) (a n : ℕ) : List ℕ :=
  (List.range' a n).flatMap fun l => parPs c dom off lv l (selectedAt positions (l + 1))

/-- Every missing sibling of a level below the root is a stored node. -/
theorem missing_stored (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (positions : List ℕ) (hB : ∀ i ∈ positions, i < s.domain) (l : ℕ) (hl : l < s.codeLog) :
    ∀ k ∈ missingSiblings (selectedAt positions l),
      ∃ d, (((treeOC lo tag s enc salts).run G).getD l #[])[k]? = some d := by
  intro k hk
  have hsk := ((mem_missingSiblings_iff _ k).mp hk).1
  have hlt := selectedAt_lt positions s.codeLog hB l hl.le (sibling k) hsk
  have he : 2 ^ (s.codeLog - l) = 2 * 2 ^ (s.codeLog - l - 1) := by
    rw [← pow_succ', show s.codeLog - l - 1 + 1 = s.codeLog - l by omega]
  have hk2 : k < 2 ^ (s.codeLog - l) := by
    rw [← sibling_involutive k]
    generalize sibling k = m at hlt
    unfold sibling
    split <;> omega
  have hks : k < (((treeOC lo tag s enc salts).run G).getD l #[]).size := by
    rw [lvSize lo G tag s enc salts l hl.le]
    exact hk2
  exact ⟨_, Array.getElem?_eq_getElem hks⟩

/-- **All levels re-ask the commitment's nodes.** -/
theorem readLevelsOC_reaskOk (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (c : ℕ) (hc : ∀ i < s.domain, (OC.queries G (leafF lo tag enc salts i)).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (treeOC lo tag s enc salts))[x]? = some q → log[off + x]? = some q)
    (positions : List ℕ) (hB : ∀ i ∈ positions, i < s.domain) :
    ∀ (n a : ℕ) (t : Nodes) (rest : List UInt8), a + n ≤ s.codeLog → NOk ((treeOC lo tag s enc salts).run G) t →
      ReaskOk G (lvlPs c s.domain off ((treeOC lo tag s enc salts).run G) positions a n)
        (readLevelsOC tag (List.range' a n)
          (selectedAt positions a, t, frB ((treeOC lo tag s enc salts).run G) positions a n ++ rest)) log
  | 0, _, _, _, _, _ => reaskOk_of_queries_nil G _ _ log rfl
  | n + 1, a, t, rest, han, ht => by
    set lv := (treeOC lo tag s enc salts).run G with hlv
    have hfr : frB lv positions a (n + 1) ++ rest =
        sibB lv a (selectedAt positions a) ++ (frB lv positions (a + 1) n ++ rest) := by
      unfold frB
      rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
    have hps : lvlPs c s.domain off lv positions a (n + 1) =
        parPs c s.domain off lv a (selectedAt positions (a + 1)) ++ lvlPs c s.domain off lv positions (a + 1) n := by
      unfold lvlPs
      rw [List.range'_succ, List.flatMap_cons]
    rw [hfr, hps, List.range'_succ]
    obtain ⟨h1, h2, h3⟩ := readLevelOC_reaskOk lo G tag s enc salts c hc h64 off log hlog a (by omega)
      (selectedAt positions a) t (frB lv positions (a + 1) n ++ rest) ht
      (missing_stored lo G tag s enc salts positions hB a (by omega))
    refine reaskOk_bind_or G _ _ _ _ log h1 ?_
    cases hr : (readLevelOC (L := L) tag a
        (selectedAt positions a, t, sibB lv a (selectedAt positions a) ++ (frB lv positions (a + 1) n ++ rest))).run G
      with
    | error e =>
      exact Or.inr ⟨by rw [parPs, List.length_map]; exact h2, rfl⟩
    | ok x =>
      obtain ⟨next, rfl, h4, h5⟩ := h3 x hr
      refine Or.inl ⟨by rw [parPs, List.length_map]; exact h5, ?_⟩
      exact readLevelsOC_reaskOk G tag s enc salts c hc h64 off log hlog positions hB n (a + 1) next rest
        (by omega) h4

/-- **All levels' log fits the parents' list**, exactly when they complete. -/
theorem readLevelsOC_len (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (c : ℕ) (hc : ∀ i < s.domain, (OC.queries G (leafF lo tag enc salts i)).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (treeOC lo tag s enc salts))[x]? = some q → log[off + x]? = some q)
    (positions : List ℕ) (hB : ∀ i ∈ positions, i < s.domain) :
    ∀ (n a : ℕ) (t : Nodes) (rest : List UInt8), a + n ≤ s.codeLog → NOk ((treeOC lo tag s enc salts).run G) t →
      (OC.queries G (readLevelsOC (L := L) tag (List.range' a n)
          (selectedAt positions a, t, frB ((treeOC lo tag s enc salts).run G) positions a n ++ rest))).length
        ≤ (lvlPs c s.domain off ((treeOC lo tag s enc salts).run G) positions a n).length ∧
      ∀ y, (readLevelsOC (L := L) tag (List.range' a n)
          (selectedAt positions a, t, frB ((treeOC lo tag s enc salts).run G) positions a n ++ rest)).run G = .ok y →
        (OC.queries G (readLevelsOC (L := L) tag (List.range' a n)
          (selectedAt positions a, t, frB ((treeOC lo tag s enc salts).run G) positions a n ++ rest))).length
        = (lvlPs c s.domain off ((treeOC lo tag s enc salts).run G) positions a n).length
  | 0, _, _, _, _, _ => ⟨Nat.zero_le _, fun _ _ => rfl⟩
  | n + 1, a, t, rest, han, ht => by
    set lv := (treeOC lo tag s enc salts).run G with hlv
    have hfr : frB lv positions a (n + 1) ++ rest =
        sibB lv a (selectedAt positions a) ++ (frB lv positions (a + 1) n ++ rest) := by
      unfold frB
      rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
    have hps : lvlPs c s.domain off lv positions a (n + 1) =
        parPs c s.domain off lv a (selectedAt positions (a + 1)) ++ lvlPs c s.domain off lv positions (a + 1) n := by
      unfold lvlPs
      rw [List.range'_succ, List.flatMap_cons]
    rw [hfr, hps, List.range'_succ, List.length_append, parPs, List.length_map]
    obtain ⟨_, h2, h3⟩ := readLevelOC_reaskOk lo G tag s enc salts c hc h64 off log hlog a (by omega)
      (selectedAt positions a) t (frB lv positions (a + 1) n ++ rest) ht
      (missing_stored lo G tag s enc salts positions hB a (by omega))
    rw [readLevelsOC, OC.queries_bind, List.length_append, OC.run_bind]
    cases hr : (readLevelOC (L := L) tag a
        (selectedAt positions a, t, sibB lv a (selectedAt positions a) ++ (frB lv positions (a + 1) n ++ rest))).run G
      with
    | error e =>
      have h2' : (OC.queries G (readLevelOC (L := L) tag a (selectedAt positions a, t,
          sibB lv a (selectedAt positions a) ++ (frB lv positions (a + 1) n ++ rest)))).length
          ≤ (selectedAt positions (a + 1)).length := h2
      refine ⟨?_, fun y hy => by simp [OC.run] at hy⟩
      try dsimp only
      simp only [queries_ret, List.length_nil, Nat.add_zero]
      omega
    | ok x =>
      obtain ⟨next, rfl, h4, h5⟩ := h3 x hr
      obtain ⟨h6, h7⟩ := readLevelsOC_len G tag s enc salts c hc h64 off log hlog positions hB n (a + 1) next rest
        (by omega) h4
      have h5' : (OC.queries G (readLevelOC (L := L) tag a (selectedAt positions a, t,
          sibB lv a (selectedAt positions a) ++ (frB lv positions (a + 1) n ++ rest)))).length
          = (selectedAt positions (a + 1)).length := h5
      have h6' : (OC.queries G (readLevelsOC (L := L) tag (List.range' (a + 1) n)
          (sortedUnique ((selectedAt positions a).map fun i => i / 2), next, frB lv positions (a + 1) n ++ rest))).length
          ≤ (lvlPs c s.domain off lv positions (a + 1) n).length := h6
      dsimp only
      refine ⟨by omega, fun y hy => ?_⟩
      have h7' : (OC.queries G (readLevelsOC (L := L) tag (List.range' (a + 1) n)
          (sortedUnique ((selectedAt positions a).map fun i => i / 2), next, frB lv positions (a + 1) n ++ rest))).length
          = (lvlPs c s.domain off lv positions (a + 1) n).length := h7 y hy
      omega

end Levels2

/-! ## 8. The expansion -/

section Expand

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- **The honest compact wire**: the opened positions, the payload of every distinct position, then per level the
stored values of the missing siblings. -/
def hcW (D : Columns) (positions : List ℕ) (enc : List (Array Fp)) (salts : ℕ → Dig) (lv : List (Array Dig)) :
    List UInt8 :=
  positions.flatMap (le64 ∘ UInt64.ofNat) ++
    ((sortedUnique positions).flatMap (payB enc salts) ++ frB lv positions 0 D.depth)

/-- **The expansion's positions**: per distinct position its `c` leaf queries, then the parents of every level. -/
def expPs (c dom off : ℕ) (lv : List (Array Dig)) (positions : List ℕ) (depth : ℕ) : List ℕ :=
  (sortedUnique positions).flatMap (leafPs c off) ++ lvlPs c dom off lv positions 0 depth

theorem flatMap_leafPs_length (c off : ℕ) : ∀ sel : List ℕ, (sel.flatMap (leafPs c off)).length = c * sel.length
  | [] => rfl
  | i :: is => by
    rw [List.flatMap_cons, List.length_append, flatMap_leafPs_length c off is, List.length_cons, Nat.mul_succ]
    simp [leafPs]
    omega

/-- **The retained-frontier expansion of the honest compact wire re-asks the commitment's leaves and nodes**, on every
run (one that refuses too). -/
theorem expandOCR_reaskOk (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (c : ℕ) (hc : ∀ i < s.domain, (OC.queries G (leafF lo tag enc salts i)).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (treeOC lo tag s enc salts))[x]? = some q → log[off + x]? = some q)
    (D : Columns) (hD : D.depth = s.codeLog) (hrows : enc.length = D.rows)
    (positions : List ℕ) (hlen : positions.length = D.count) (hB : ∀ i ∈ positions, i < s.domain)
    (hcan : ∀ i ∈ positions, ∀ row ∈ enc, (vget row i).Canon) (root : Dig) :
    ReaskOk G (expPs c s.domain off ((treeOC lo tag s enc salts).run G) positions s.codeLog)
      (expandOCR lo tag D root (hcW D positions enc salts ((treeOC lo tag s enc salts).run G))) log := by
  set lv := (treeOC lo tag s enc salts).run G with hlv
  unfold expandOCR
  split
  · exact reaskOk_of_queries_nil G _ _ log rfl
  · rename_i lim hlim
    have hd64 := jOutColumnsLimit_depth _ _ _ lim hlim
    have hBd : ∀ i ∈ positions, i < 2 ^ D.depth := fun i hi => by rw [hD]; exact hB i hi
    have hrd : rdMany (rdPosition D) D.count (hcW D positions enc salts lv) =
        .ok (positions, (sortedUnique positions).flatMap (payB enc salts) ++ frB lv positions 0 D.depth) := by
      have h := rdMany_enc (r := rdPosition D) (enc := le64 ∘ UInt64.ofNat) (P := fun j => j < 2 ^ D.depth)
        (fun j r hj => rdPosition_enc D j hj hd64 r) positions
        ((sortedUnique positions).flatMap (payB enc salts) ++ frB lv positions 0 D.depth) hBd
      rw [hlen] at h
      exact h
    rw [hrd]
    dsimp only
    have hsel : ∀ i ∈ sortedUnique positions, i ∈ positions := fun i hi => ((sortedUnique_exact positions).2 i).mp hi
    obtain ⟨h1, h2, r', t', h3, h4⟩ := readInitOC_reaskOk lo G tag s enc salts c hc off log hlog D hrows
      (sortedUnique positions) ∅ ∅ (frB lv positions 0 D.depth) (fun i hi => hB i (hsel i hi))
      (fun i hi => hcan i (hsel i hi)) (nOk_empty lv)
    unfold expPs
    refine reaskOk_bind G _ _ _ _ log (by rw [h2, flatMap_leafPs_length]) h1 ?_
    rw [h3]
    dsimp only
    have hL := readLevelsOC_reaskOk lo G tag s enc salts c hc h64 off log hlog positions hB D.depth 0 t' []
      (by omega) h4
    rw [List.append_nil, ← List.range_eq_range'] at hL
    rw [← hD]
    refine reaskOk_bind_nil G _ _ _ log hL ?_
    split <;> rfl

/-- **The expansion's log fits its list**, exactly when it completes. -/
theorem expandOCR_len (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (c : ℕ) (hc : ∀ i < s.domain, (OC.queries G (leafF lo tag enc salts i)).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (treeOC lo tag s enc salts))[x]? = some q → log[off + x]? = some q)
    (D : Columns) (hD : D.depth = s.codeLog) (hrows : enc.length = D.rows)
    (positions : List ℕ) (hlen : positions.length = D.count) (hB : ∀ i ∈ positions, i < s.domain)
    (hcan : ∀ i ∈ positions, ∀ row ∈ enc, (vget row i).Canon) (root : Dig) :
    (OC.queries G (expandOCR lo tag D root (hcW D positions enc salts ((treeOC lo tag s enc salts).run G)))).length
        ≤ (expPs c s.domain off ((treeOC lo tag s enc salts).run G) positions s.codeLog).length ∧
      ∀ y, (expandOCR lo tag D root (hcW D positions enc salts ((treeOC lo tag s enc salts).run G))).run G = .ok y →
        (OC.queries G (expandOCR lo tag D root (hcW D positions enc salts ((treeOC lo tag s enc salts).run G)))).length
          = (expPs c s.domain off ((treeOC lo tag s enc salts).run G) positions s.codeLog).length := by
  set lv := (treeOC lo tag s enc salts).run G with hlv
  unfold expandOCR
  split
  · exact ⟨Nat.zero_le _, fun y hy => by simp [OC.run] at hy⟩
  · rename_i lim hlim
    have hd64 := jOutColumnsLimit_depth _ _ _ lim hlim
    have hBd : ∀ i ∈ positions, i < 2 ^ D.depth := fun i hi => by rw [hD]; exact hB i hi
    have hrd : rdMany (rdPosition D) D.count (hcW D positions enc salts lv) =
        .ok (positions, (sortedUnique positions).flatMap (payB enc salts) ++ frB lv positions 0 D.depth) := by
      have h := rdMany_enc (r := rdPosition D) (enc := le64 ∘ UInt64.ofNat) (P := fun j => j < 2 ^ D.depth)
        (fun j r hj => rdPosition_enc D j hj hd64 r) positions
        ((sortedUnique positions).flatMap (payB enc salts) ++ frB lv positions 0 D.depth) hBd
      rw [hlen] at h
      exact h
    rw [hrd]
    dsimp only
    have hsel : ∀ i ∈ sortedUnique positions, i ∈ positions := fun i hi => ((sortedUnique_exact positions).2 i).mp hi
    obtain ⟨_, h2, r', t', h3, h4⟩ := readInitOC_reaskOk lo G tag s enc salts c hc off log hlog D hrows
      (sortedUnique positions) ∅ ∅ (frB lv positions 0 D.depth) (fun i hi => hB i (hsel i hi))
      (fun i hi => hcan i (hsel i hi)) (nOk_empty lv)
    obtain ⟨hL1, hL2⟩ := readLevelsOC_len lo G tag s enc salts c hc h64 off log hlog positions hB D.depth 0 t' []
      (by omega) h4
    rw [List.append_nil, ← List.range_eq_range'] at hL1 hL2
    have hL1' : (OC.queries G (readLevelsOC (L := L) tag (List.range D.depth)
        (sortedUnique positions, t', frB lv positions 0 D.depth))).length
        ≤ (lvlPs c s.domain off lv positions 0 D.depth).length := hL1
    have hL2' : ∀ y, (readLevelsOC (L := L) tag (List.range D.depth)
        (sortedUnique positions, t', frB lv positions 0 D.depth)).run G = .ok y →
        (OC.queries G (readLevelsOC (L := L) tag (List.range D.depth)
          (sortedUnique positions, t', frB lv positions 0 D.depth))).length
        = (lvlPs c s.domain off lv positions 0 D.depth).length := hL2
    rw [← hD]
    unfold expPs
    rw [OC.queries_bind, List.length_append, h2, h3, OC.run_bind, h3, List.length_append, flatMap_leafPs_length]
    dsimp only
    rw [queries_bind_eq_of_nil, OC.run_bind]
    · refine ⟨by omega, fun y hy => ?_⟩
      cases hr2 : (readLevelsOC (L := L) tag (List.range D.depth) (sortedUnique positions, t', frB lv positions 0 D.depth)).run G with
      | error e =>
        rw [hr2] at hy
        simp [OC.run] at hy
      | ok z =>
        rw [hL2' z hr2]
    · intro x
      rcases x with e | ⟨_, _, _⟩ <;> rfl

end Expand

/-! ## 9. Fixture and failure fixture -/

section NonVac

/-- **Fixture**: a map holding the one stored leaf at its place is honest. -/
theorem nOk_fixture : NOk [#[zeroDig]] ((∅ : Nodes).insert (0, 0) zeroDig) :=
  nOk_insert _ _ 0 0 _ (nOk_empty _) rfl

/-- **Failure control**: the same value at a place the stored level does not hold is not. -/
theorem nOk_fail : ¬ NOk [#[zeroDig]] ((∅ : Nodes).insert (0, 1) zeroDig) := by
  intro h
  have := h 0 1 zeroDig (by rw [node_get?_insert]; simp)
  simp at this

/-- **Non-vacuity**: the node-map invariant holds for the stored leaf at its place; the failure control: it fails for
the same value at a place the stored level does not hold. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (Array Dig)
  premises lv := lv = [#[zeroDig]]
  honestAccepts lv := NOk lv ((∅ : Nodes).insert (0, 0) zeroDig) ∧ ¬ NOk lv ((∅ : Nodes).insert (0, 1) zeroDig)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨[#[zeroDig]], rfl, nOk_fixture, nOk_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1Front
