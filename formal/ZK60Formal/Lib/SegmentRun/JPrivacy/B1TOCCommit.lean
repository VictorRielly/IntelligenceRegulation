/-
Route (b1), D110: positions of a tower commitment's leaf and node queries, per leaf rule.

`QLCommit.treeOC` commits a tower tree once: one leaf computation per column (the rule's leaf: one query at Profile J
v2, two at v1), then the stored levels (`QLTree.treeLevelsOC`, one node query per parent). In the tagged twin the
commitment is fresh points (`B1TOCFresh.ofOC`); the verifier re-run's re-queries name these positions. This file gives
them:

* `b1Flatten_getElem_const`, **`ocMap_getElem_const`**, `ocMap_length_const`: in a map whose parts each ask exactly `c`
  queries, query `j < c` of part `i` sits at position `c·i + j`, and the map asks `c·|l|` queries.
* `treeOC_queries`, `treeOC_run_eq`: the tree's log is the leaves' log followed by the stored levels' log.
* **`treeOC_leaf_getElem`** (query `j` of leaf `i` at `c·i + j`), **`treeOC_node_getElem`** (the node of children
  `2i`, `2i + 1` of stored level `ℓ` at `c·domain + lvlOff lv ℓ + i`, `lv` the stored levels), `treeOC_length`
  (`c·domain + lvlOff lv codeLog`).
* Per leaf rule: `colLeafV2_queries` (v2: the one salted query `H(tag.leaf; salt ‖ column)`), `colLeafV1_queries` (v1:
  the column digest, then the salted leaf), and **`treeOCv2_leaf_getElem`**: at v2 the leaf of column `i` is query
  `i` of the tree.
* **`commitRowsWithOC_of_some`**: when the commitment returns `od`, its log is the tree's log over `od.rows` and
  `od.salts`, and `od.tree` is the tree's stored levels (so every opening `ProverCommit.opening od` reads levels whose
  node queries sit at the positions above).

Fixture: at v1 (two queries per leaf) the column digest query of leaf `1` sits at position `2`; failure control: at v2
(one query per leaf) a two-leaf map has no position `2` (the offset depends on the leaf rule).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCTree
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLCommit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit

open ZK60 ZK60.Exec
open ZK60.B6b.TowerExec (Role Shp)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData sourceRowsOkWith physicalRows encodeCoeffRow)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ocMap hq ocMap_run queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV1OC lrV2OC colLeafOC treeLevelsOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC commitRowsWithOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (qbOf ocMap_queries hq_queries_qbOf)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCTree (lvlOff treeLevelsOC_getElem treeLevelsOC_length)
open private vget wantMask from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 1. Positions in a map whose parts ask a fixed number of queries -/

section Map

variable {Q D α β : Type}

theorem b1Flatten_length_const (c : ℕ) : ∀ (ls : List (List Q)), (∀ x ∈ ls, x.length = c) →
    ls.flatten.length = c * ls.length
  | [], _ => by simp
  | x :: ls, h => by
    rw [List.flatten_cons, List.length_append, h x (by simp),
      b1Flatten_length_const c ls (fun y hy => h y (by simp [hy])), List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem b1Flatten_getElem_const (c : ℕ) : ∀ (ls : List (List Q)), (∀ x ∈ ls, x.length = c) →
    ∀ (i j : ℕ), j < c → ls.flatten[c * i + j]? = ls[i]?.bind (fun x => x[j]?)
  | [], _, i, j, _ => by simp
  | x :: ls, h, 0, j, hj => by
    rw [List.flatten_cons, Nat.mul_zero, Nat.zero_add,
      List.getElem?_append_left (by rw [h x (by simp)]; exact hj)]
    simp
  | x :: ls, h, i + 1, j, hj => by
    have hx := h x (by simp)
    have hge : x.length ≤ c * (i + 1) + j := by rw [hx, Nat.mul_succ]; omega
    rw [List.flatten_cons, List.getElem?_append_right hge, hx,
      show c * (i + 1) + j - c = c * i + j by rw [Nat.mul_succ]; omega,
      b1Flatten_getElem_const c ls (fun y hy => h y (by simp [hy])) i j hj]
    simp

/-- **Positions in a map of fixed-size parts**: query `j < c` of part `i` is at `c·i + j`. -/
theorem ocMap_getElem_const (G : Q → D) (f : α → OC Q D β) (l : List α) (c : ℕ)
    (hlen : ∀ a ∈ l, (OC.queries G (f a)).length = c) (i j : ℕ) (hj : j < c) :
    (OC.queries G (ocMap f l))[c * i + j]? = l[i]?.bind fun a => (OC.queries G (f a))[j]? := by
  rw [ocMap_queries, b1Flatten_getElem_const c _ (by simpa using hlen) i j hj, List.getElem?_map]
  cases l[i]? <;> rfl

theorem ocMap_length_const (G : Q → D) (f : α → OC Q D β) (l : List α) (c : ℕ)
    (hlen : ∀ a ∈ l, (OC.queries G (f a)).length = c) :
    (OC.queries G (ocMap f l)).length = c * l.length := by
  rw [ocMap_queries, b1Flatten_length_const c _ (by simpa using hlen), List.length_map]

end Map

/-! ## 2. A committed tree: the leaves, then the stored levels -/

section Tree

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The leaf computation of column `i` of the encoded rows `enc`. -/
def leafF (tag : MTag) (enc : List (Array Fp)) (salts : ℕ → Dig) (i : ℕ) : OC (QB L) Dig Dig :=
  colLeafOC lo tag (enc.map fun row => vget row i) (salts i)

theorem treeOC_eq (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig) :
    treeOC lo tag s enc salts = (ocMap (leafF lo tag enc salts) (List.range s.domain)).bind fun ls =>
      treeLevelsOC (merkleEnc tag).nodeQ (salts 0) s.codeLog ls.toArray := rfl

/-- The stored levels of the tree (its run) are the levels over the leaves' values. -/
theorem treeOC_run_eq (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig) :
    (treeOC lo tag s enc salts).run G = (treeLevelsOC (merkleEnc tag).nodeQ (salts 0) s.codeLog
      ((ocMap (leafF lo tag enc salts) (List.range s.domain)).run G).toArray).run G := by
  rw [treeOC_eq, OC.run_bind]

/-- **The tree's log**: the leaves' log, then the stored levels' log. -/
theorem treeOC_queries (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig) :
    OC.queries G (treeOC lo tag s enc salts) = OC.queries G (ocMap (leafF lo tag enc salts) (List.range s.domain)) ++
      OC.queries G (treeLevelsOC (merkleEnc tag).nodeQ (salts 0) s.codeLog
        ((ocMap (leafF lo tag enc salts) (List.range s.domain)).run G).toArray) := by
  rw [treeOC_eq, OC.queries_bind]

/-- Every node input of a tower tree is 64 bytes. -/
theorem nodeQ_fit (tag : MTag) (h64 : 64 ≤ L) (a b : Dig) : ((merkleEnc tag).nodeQ a b).msg.length ≤ L := by
  show (a.toList ++ b.toList).length ≤ L
  rw [List.length_append, List.Vector.toList_length, List.Vector.toList_length]
  exact h64

/-- **Leaf positions**: if every leaf asks exactly `c` queries, query `j < c` of leaf `i` is at `c·i + j`. -/
theorem treeOC_leaf_getElem (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (c : ℕ) (hc : ∀ i < s.domain, (OC.queries G (leafF lo tag enc salts i)).length = c) (i j : ℕ)
    (hi : i < s.domain) (hj : j < c) :
    (OC.queries G (treeOC lo tag s enc salts))[c * i + j]? = (OC.queries G (leafF lo tag enc salts i))[j]? := by
  have hlen : ∀ a ∈ List.range s.domain, (OC.queries G (leafF lo tag enc salts a)).length = c :=
    fun a ha => hc a (List.mem_range.mp ha)
  have hL := ocMap_length_const G (leafF lo tag enc salts) (List.range s.domain) c hlen
  rw [List.length_range] at hL
  have hlt : c * i + j < c * s.domain := by
    have : c * (i + 1) ≤ c * s.domain := Nat.mul_le_mul_left c hi
    rw [Nat.mul_succ] at this
    omega
  rw [treeOC_queries, List.getElem?_append_left (by rw [hL]; exact hlt),
    ocMap_getElem_const G _ _ c hlen i j hj, List.getElem?_range hi]
  rfl

/-- The leaves ask `c·domain` queries. -/
theorem treeOC_leaves_length (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (c : ℕ) (hc : ∀ i < s.domain, (OC.queries G (leafF lo tag enc salts i)).length = c) :
    (OC.queries G (ocMap (leafF lo tag enc salts) (List.range s.domain))).length = c * s.domain := by
  rw [ocMap_length_const G _ _ c (fun a ha => hc a (List.mem_range.mp ha)), List.length_range]

/-- **Node positions**: the node of children `2i`, `2i + 1` of stored level `ℓ` is at `c·domain + lvlOff lv ℓ + i`. -/
theorem treeOC_node_getElem (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (c : ℕ) (hc : ∀ i < s.domain, (OC.queries G (leafF lo tag enc salts i)).length = c) (h64 : 64 ≤ L) (ℓ i : ℕ)
    (hℓ : ℓ < s.codeLog) (hi : i < (((treeOC lo tag s enc salts).run G).getD ℓ #[]).size / 2) :
    (OC.queries G (treeOC lo tag s enc salts))[c * s.domain + lvlOff ((treeOC lo tag s enc salts).run G) ℓ + i]? =
      qbOf ((merkleEnc tag).nodeQ ((((treeOC lo tag s enc salts).run G).getD ℓ #[])[2 * i]?.getD (salts 0))
        ((((treeOC lo tag s enc salts).run G).getD ℓ #[])[2 * i + 1]?.getD (salts 0))) := by
  rw [treeOC_run_eq] at hi ⊢
  rw [treeOC_queries, Nat.add_assoc,
    List.getElem?_append_right (by rw [treeOC_leaves_length lo G tag s enc salts c hc]; omega),
    treeOC_leaves_length lo G tag s enc salts c hc, Nat.add_sub_cancel_left]
  exact treeLevelsOC_getElem G _ _ (nodeQ_fit tag h64) s.codeLog _ ℓ i hℓ hi

/-- **The tree asks `c·domain` leaf queries and every parent once.** -/
theorem treeOC_length (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (c : ℕ) (hc : ∀ i < s.domain, (OC.queries G (leafF lo tag enc salts i)).length = c) (h64 : 64 ≤ L) :
    (OC.queries G (treeOC lo tag s enc salts)).length =
      c * s.domain + lvlOff ((treeOC lo tag s enc salts).run G) s.codeLog := by
  rw [treeOC_queries, List.length_append, treeOC_leaves_length lo G tag s enc salts c hc,
    treeLevelsOC_length G _ _ (nodeQ_fit tag h64), treeOC_run_eq]

end Tree

/-! ## 3. Per leaf rule -/

section Rules

variable {L : ℕ}

/-- **v2 (D109)**: a column's leaf is the one salted query `H(tag.leaf; salt ‖ column)`. -/
theorem colLeafV2_queries (G : QB L → Dig) (tag : MTag) (col : List Fp) (salt : Dig) :
    OC.queries G (colLeafOC (lrV2OC (L := L)) tag col salt) = (qbOf ⟨tag.leaf, salt.toList ++ colBytes col⟩).toList :=
  hq_queries_qbOf G _

theorem colLeafV2_length (G : QB L → Dig) (tag : MTag) (col : List Fp) (salt : Dig)
    (hfit : (⟨tag.leaf, salt.toList ++ colBytes col⟩ : HIn).msg.length ≤ L) :
    (OC.queries G (colLeafOC (lrV2OC (L := L)) tag col salt)).length = 1 := by
  rw [colLeafV2_queries]
  unfold qbOf
  rw [dif_pos hfit]
  rfl

/-- v1: the column digest, then the salted leaf over the digest's answer. -/
theorem colLeafV1_queries (G : QB L → Dig) (tag : MTag) (col : List Fp) (salt : Dig) :
    OC.queries G (colLeafOC (lrV1OC (L := L)) tag col salt) = (qbOf ⟨tag.col, colBytes col⟩).toList ++
      (qbOf ⟨tag.leaf, (liftH G ⟨tag.col, colBytes col⟩).toList ++ salt.toList⟩).toList := by
  show OC.queries G ((hq ⟨tag.col, colBytes col⟩).bind fun d => hq ⟨tag.leaf, d.toList ++ salt.toList⟩) = _
  rw [OC.queries_bind, hq_queries_qbOf, hq_queries_qbOf, QLBase.hq_run]

variable {lr : LeafRule}

/-- **At v2 the leaf of column `i` is query `i` of the tree.** -/
theorem treeOCv2_leaf_getElem (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (hfit : ∀ i < s.domain,
      (⟨tag.leaf, (salts i).toList ++ colBytes (enc.map fun row => vget row i)⟩ : HIn).msg.length ≤ L)
    (i : ℕ) (hi : i < s.domain) :
    (OC.queries G (treeOC (lrV2OC (L := L)) tag s enc salts))[i]? =
      qbOf ⟨tag.leaf, (salts i).toList ++ colBytes (enc.map fun row => vget row i)⟩ := by
  have h := treeOC_leaf_getElem (lrV2OC (L := L)) G tag s enc salts 1
    (fun i hi => colLeafV2_length G tag _ _ (hfit i hi)) i 0 hi Nat.one_pos
  rw [Nat.one_mul, Nat.add_zero] at h
  rw [h]
  show (OC.queries G (colLeafOC (lrV2OC (L := L)) tag _ (salts i)))[0]? = _
  rw [colLeafV2_queries]
  unfold qbOf
  rw [dif_pos (hfit i hi)]
  rfl

end Rules

/-! ## 4. The commitment's result and log -/

section Commit

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **A commitment that returns `od`**: its log is the tree's log over `od.rows` and `od.salts`, `od.tree` is the
tree's stored levels, and `od` has the requested shape and salts. -/
theorem commitRowsWithOC_of_some (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ)
    (source : SourceRows) (salts : ℕ → Dig) (od : OracleData)
    (h : (commitRowsWithOC lo tags s uWords source salts).run G = some od) :
    OC.queries G (commitRowsWithOC lo tags s uWords source salts) =
        OC.queries G (treeOC lo (tags s.role) s od.rows od.salts)
      ∧ od.tree = (treeOC lo (tags s.role) s od.rows od.salts).run G ∧ od.shape = s ∧ od.salts = salts := by
  unfold commitRowsWithOC at h ⊢
  split_ifs at h ⊢ with h1 h2
  · rw [OC.run_bind] at h
    simp only [OC.run] at h
    obtain ⟨root, -, hod⟩ := Option.bind_eq_some_iff.mp h
    cases (Option.some.inj hod)
    refine ⟨?_, rfl, rfl, rfl⟩
    rw [OC.queries_bind, queries_ret, List.append_nil]
  · exact absurd h (by simp [OC.run])
  · exact absurd h (by simp [OC.run])

end Commit

/-! ## 5. Fixture and failure fixture -/

section NonVac

/-- The fixture's tag: no keys. -/
def ncTag : MTag := ⟨none, none, none⟩

/-- **Fixture**: at v1 (two queries per leaf: the column digest, then the salted leaf) the column digest query of
leaf `1` sits at position `2 · 1 + 0`. -/
theorem ncV1_pos (G : QB 64 → Dig) (s : Dig) :
    (OC.queries G (ocMap (fun b : UInt8 => (lrV1OC (L := 64)).oc ncTag s [b]) [0, 1]))[2 * 1 + 0]? =
      qbOf (L := 64) ⟨ncTag.col, [1]⟩ := by
  have hlen : ∀ a ∈ ([0, 1] : List UInt8), (OC.queries G ((lrV1OC (L := 64)).oc ncTag s [a])).length = 2 := by
    intro a _
    show (OC.queries G ((hq ⟨ncTag.col, [a]⟩).bind fun d => hq ⟨ncTag.leaf, d.toList ++ s.toList⟩)).length = 2
    rw [OC.queries_bind, hq_queries_qbOf, hq_queries_qbOf]
    simp [qbOf]
  rw [ocMap_getElem_const G _ _ 2 hlen 1 0 (by decide)]
  show (OC.queries G ((hq ⟨ncTag.col, [1]⟩).bind fun d => hq ⟨ncTag.leaf, d.toList ++ s.toList⟩))[0]? = _
  rw [OC.queries_bind, hq_queries_qbOf]
  simp [qbOf]

/-- **Failure control**: at v2 (one query per leaf) a two-leaf map has no position `2`. -/
theorem ncV2_no_pos (G : QB 64 → Dig) (s : Dig) :
    (OC.queries G (ocMap (fun b : UInt8 => (lrV2OC (L := 64)).oc ncTag s [b]) [0, 1]))[2 * 1 + 0]? = none := by
  have hlen : ∀ a ∈ ([0, 1] : List UInt8), (OC.queries G ((lrV2OC (L := 64)).oc ncTag s [a])).length = 1 := by
    intro a _
    show (OC.queries G (hq ⟨ncTag.leaf, s.toList ++ [a]⟩)).length = 1
    rw [hq_queries_qbOf]
    simp [qbOf]
  have hL := ocMap_length_const G (fun b : UInt8 => (lrV2OC (L := 64)).oc ncTag s [b]) [0, 1] 1 hlen
  exact List.getElem?_eq_none (by rw [hL]; decide)

/-- **Non-vacuity**: per leaf rule, the leaf offset is `c·i + j` (`c` the rule's query count): at v1 the column digest
of leaf `1` is at position `2`; the failure control: at v2 a two-leaf map has no position `2`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dig
  premises s := s = zeroDig
  honestAccepts s := ∀ G : QB 64 → Dig,
    (OC.queries G (ocMap (fun b : UInt8 => (lrV1OC (L := 64)).oc ncTag s [b]) [0, 1]))[2 * 1 + 0]? =
      qbOf (L := 64) ⟨ncTag.col, [1]⟩ ∧
    (OC.queries G (ocMap (fun b : UInt8 => (lrV2OC (L := 64)).oc ncTag s [b]) [0, 1]))[2 * 1 + 0]? = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨zeroDig, rfl, fun G => ⟨ncV1_pos G zeroDig, ncV2_no_pos G zeroDig⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit
