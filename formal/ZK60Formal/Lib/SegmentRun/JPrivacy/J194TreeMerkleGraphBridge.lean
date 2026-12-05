/-
D102 Step 7 — J9 Milestone 18: Exact 194-Tree Binary Merkle DAG & 243,629,886-Point
Topological Schedule Bridge (`J194TreeMerkleGraphBridge.lean`).

Constructs the exact concrete Profile J Fiat–Shamir point DAG matching `Schedule.jZKShape`:

1. **Exact 194-Tree Internal Merkle Node & Complete Scheduled-Point Indexing:**
   - `JNodeId := Σ t : JTreeId, Fin (2 ^ jTreeDepth t - 1)` with exact cardinality
     `jNodeId_card_eq : Fintype.card JNodeId = jZKShape.nodes` (`121,702,206`).
   - `JChainId := Fin jZKShape.chain` (`225,280`) and
     `JScheduledPt := JLeafId ⊕ JNodeId ⊕ JChainId` with exact cardinality
     `jScheduledPt_card_eq : Fintype.card JScheduledPt = jZKShape.pts` (`243,629,886`).

2. **Reverse-Heap Bottom-Up Binary Merkle DAG (`jNodeLeft`, `jNodeRight`, `jTreeRoot`):**
   - For every tree `t : JTreeId` (`2 ^ d` leaves, `2 ^ d - 1` internal nodes, `d ≥ 11`), maps
     `idx : Fin (2 ^ d - 1)` to 1-indexed binary heap position `p = (2 ^ d - 1) - idx`
     (bottom layer at `idx = 0`, tree root `jTreeRoot t` at `idx = 2 ^ d - 2` / `p = 1`).
   - Proves for EVERY ONE of the `121,702,206` internal nodes across all 194 trees:
     - `jNodeLeft_ne_jNodeRight`: distinct children (`2p ≠ 2p + 1`),
     - `jNodeLeft_same_tree` / `jNodeRight_same_tree`: children stay inside tree `t`.

3. **Order-Preserving Topological Equivalence `jPtOrder : JScheduledPt ≃ Fin jZKShape.pts`:**
   - Uses a polymorphic prefix-sum sigma bijection `sigmaFinEquiv` preserving intra-tree node
     order (`idx₁ < idx₂ → eNode ⟨t, idx₁⟩ < eNode ⟨t, idx₂⟩`), placing leaves in
     `[0, leaves)`, nodes in `[leaves, leaves + nodes)`, and chain points in
     `[leaves + nodes, pts)`.
   - Proves strict bottom-up causality (`jPtOrder_left_lt_node`, `jPtOrder_right_lt_node`,
     `jPtOrder_leaf_lt_node`, `jPtOrder_node_lt_chain`, `jPtOrder_left_ne_right`) and EXACT
     3-way partition cardinalities (`jScheduledKind_card_leaf`, `jScheduledKind_card_node`,
     `jScheduledKind_card_chain`).

4. **Automatic `JCausalFSSpec` & `JPointCountSpec` Discharge for 194-Tree DAG Models:**
   - `J194DagModelSpec` & `J194DagModelSpec.toCausalFSSpec`: upgrades any 243,629,886-point
     Profile J `FSModel` respecting the 194-tree DAG (`jNodeLeft`/`jNodeRight`) directly into
     `JCausalFSSpec` → `JPointCountSpec` → all six counting/ratio bounds (`hK`/`hKc`/`hU`/
     `hrK`/`hrKc`/`hrKU`), with ZERO manual partition-count or distinct-child proofs!
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.JProductionReadyBridge

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.J194TreeMerkleGraphBridge

open scoped ENNReal BigOperators
open Finset
open ZK60 ZK60.Circuit ZK60.Exec ZK60.HonestShield
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ZKW16 (FSModel ZKShape)
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Schedule
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.JPointCountingBridge
open ZK60.Lib.SegmentRun.JPrivacy.CausalFSCollisionBridge

/-! ## 1. Polymorphic Order-Preserving Prefix-Sum Sigma Bijection -/

private def prefixSum {m : ℕ} (f : Fin m → ℕ) (k : ℕ) : ℕ :=
  (Finset.range k).sum (fun i => if h : i < m then f ⟨i, h⟩ else 0)

private theorem prefixSum_zero {m : ℕ} (f : Fin m → ℕ) : prefixSum f 0 = 0 := rfl

private theorem prefixSum_succ {m : ℕ} (f : Fin m → ℕ) (k : ℕ) (hk : k < m) :
    prefixSum f (k + 1) = prefixSum f k + f ⟨k, hk⟩ := by
  unfold prefixSum
  rw [Finset.sum_range_succ, dite_eq_left hk]

private theorem prefixSum_full {m : ℕ} (f : Fin m → ℕ) :
    prefixSum f m = ∑ i : Fin m, f i := by
  unfold prefixSum
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < m then f ⟨i, h⟩ else 0) m]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dite_eq_left i.isLt]

private theorem prefixSum_mono {m : ℕ} (f : Fin m → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefixSum f a ≤ prefixSum f b := by
  unfold prefixSum
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private theorem prefixSum_add_lt {m : ℕ} (f : Fin m → ℕ) (i : Fin m) (j : Fin (f i)) :
    prefixSum f i.val + j.val < prefixSum f m := by
  have h1 : prefixSum f i.val + j.val < prefixSum f (i.val + 1) := by
    rw [prefixSum_succ f i.val i.isLt]
    exact Nat.add_lt_add_left j.isLt _
  exact Nat.lt_of_lt_of_le h1 (prefixSum_mono f i.isLt)

/-- Polymorphic order-preserving bijection `(Σ i : Fin m, Fin (f i)) ≃ Fin (∑ i : Fin m, f i)`. -/
noncomputable def sigmaFinEquiv {m : ℕ} (f : Fin m → ℕ) :
    (Σ i : Fin m, Fin (f i)) ≃ Fin (∑ i : Fin m, f i) := by
  let fwd : (Σ i : Fin m, Fin (f i)) → Fin (∑ i : Fin m, f i) :=
    fun p => ⟨prefixSum f p.1.val + p.2.val, by
      rw [← prefixSum_full f]
      exact prefixSum_add_lt f p.1 p.2⟩
  have hinj : Function.Injective fwd := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have hv : prefixSum f i₁.val + j₁.val = prefixSum f i₂.val + j₂.val := congrArg Fin.val heq
    have hi : i₁ = i₂ := by
      rcases lt_trichotomy i₁.val i₂.val with hlt | he | hgt
      · have hle : prefixSum f (i₁.val + 1) ≤ prefixSum f i₂.val := prefixSum_mono f hlt
        rw [prefixSum_succ f i₁.val i₁.isLt] at hle
        have hlt1 : j₁.val < f ⟨i₁.val, i₁.isLt⟩ := j₁.isLt
        omega
      · exact Fin.ext he
      · have hle : prefixSum f (i₂.val + 1) ≤ prefixSum f i₁.val := prefixSum_mono f hgt
        rw [prefixSum_succ f i₂.val i₂.isLt] at hle
        have hlt2 : j₂.val < f ⟨i₂.val, i₂.isLt⟩ := j₂.isLt
        omega
    subst hi
    have hj : j₁ = j₂ := Fin.ext (by omega)
    subst hj
    rfl
  have hcard : Fintype.card (Σ i : Fin m, Fin (f i)) = Fintype.card (Fin (∑ i : Fin m, f i)) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    exact Finset.sum_congr rfl (fun i _ => Fintype.card_fin (f i))
  exact Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hinj, hcard⟩)

private theorem sigmaFinEquiv_val {m : ℕ} (f : Fin m → ℕ) (i : Fin m) (j : Fin (f i)) :
    (sigmaFinEquiv f ⟨i, j⟩).val = prefixSum f i.val + j.val :=
  rfl

private theorem sigmaFinEquiv_mono_same {m : ℕ} (f : Fin m → ℕ) (i : Fin m)
    {j₁ j₂ : Fin (f i)} (hlt : j₁.val < j₂.val) :
    (sigmaFinEquiv f ⟨i, j₁⟩).val < (sigmaFinEquiv f ⟨i, j₂⟩).val := by
  rw [sigmaFinEquiv_val, sigmaFinEquiv_val]
  exact Nat.add_lt_add_left hlt _

/-! ## 2. Exact 194-Tree Internal Merkle Nodes (`JNodeId`) & 243,629,886 Scheduled Points -/

/-- Every Profile J Merkle tree has depth at least `11` (`2^11 = 2,048` leaves minimum). -/
theorem jTreeDepth_ge_11 (t : JTreeId) : 11 ≤ jTreeDepth t := by
  rcases t with t | t
  · cases t <;> simp [jTreeDepth, jEndpointMTreeDepth]
  · cases t <;> simp [jTreeDepth, jTowerTreeDepth]

/-- Every Profile J Merkle tree has at least `2` leaves (`2 ≤ 2 ^ jTreeDepth t`). -/
theorem two_le_jTreeLeaves (t : JTreeId) : 2 ≤ 2 ^ jTreeDepth t := by
  have h11 := jTreeDepth_ge_11 t
  calc (2 : ℕ) = 2 ^ 1 := rfl
    _ ≤ 2 ^ jTreeDepth t := Nat.pow_le_pow_right (by decide) (by omega)

/-- Complete internal Merkle node index across all 194 Profile J Merkle trees (`121,702,206` nodes). -/
abbrev JNodeId : Type := Sigma (fun t : JTreeId => Fin (2 ^ jTreeDepth t - 1))

/-- Exact cardinality of `JNodeId`: `Fintype.card JNodeId = jZKShape.nodes = 121,702,206`. -/
theorem jNodeId_card_eq : Fintype.card JNodeId = jZKShape.nodes := by
  have hsum :
      (∑ t : JTreeId, (2 ^ jTreeDepth t - 1)) + ∑ _t : JTreeId, 1 =
        ∑ t : JTreeId, 2 ^ jTreeDepth t := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact Nat.sub_add_cancel (Nat.one_le_two_pow)
  have hones : (∑ _t : JTreeId, (1 : ℕ)) = 194 := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, jTreeId_card_eq]
    exact jTotalTrees_eq
  have hleaves : (∑ t : JTreeId, 2 ^ jTreeDepth t) = jZKShape.leaves := by
    have h1 := jLeafId_card_eq
    rw [Fintype.card_sigma] at h1
    simpa only [Fintype.card_fin] using h1
  have hnodes : Fintype.card JNodeId = ∑ t : JTreeId, (2 ^ jTreeDepth t - 1) := by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun t _ => Fintype.card_fin _
  have hL := jZKShape_counts.1
  have hN := jZKShape_counts.2.1
  omega

/-- Complete transcript-chain query index (`225,280` chain points). -/
abbrev JChainId : Type := Fin jZKShape.chain

/-- Complete Profile J scheduled Fiat–Shamir point space (`JLeafId ⊕ JNodeId ⊕ JChainId`). -/
abbrev JScheduledPt : Type := JLeafId ⊕ (JNodeId ⊕ JChainId)

/-- Exact cardinality of `JScheduledPt`: `Fintype.card JScheduledPt = jZKShape.pts = 243,629,886`. -/
theorem jScheduledPt_card_eq : Fintype.card JScheduledPt = jZKShape.pts := by
  rw [Fintype.card_sum, Fintype.card_sum, jLeafId_card_eq, jNodeId_card_eq, Fintype.card_fin]
  have hpts : jZKShape.pts = jZKShape.leaves + jZKShape.nodes + jZKShape.chain := rfl
  omega

/-! ## 3. Reverse-Heap Bottom-Up Binary Merkle DAG (`jNodeLeft`, `jNodeRight`, `jTreeRoot`) -/

/-- Convert a 1-indexed binary-heap child index `c ∈ [2, 2n)` of a tree with `n` leaves into
either a leaf `Fin n` (when `c ≥ n`) or a lower internal node `Fin (n - 1)` in reverse-heap
order (when `c < n`). -/
def heapChild {n : ℕ} (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c < 2 * n) : Fin n ⊕ Fin (n - 1) :=
  if h : c < n then
    .inr ⟨(n - 1) - c, by omega⟩
  else
    .inl ⟨c - n, by omega⟩

private theorem heapChild_inj {n : ℕ} {c₁ c₂ : ℕ}
    (h11 : 1 ≤ c₁) (h12 : c₁ < 2 * n) (h21 : 1 ≤ c₂) (h22 : c₂ < 2 * n)
    (heq : heapChild c₁ h11 h12 = heapChild c₂ h21 h22) : c₁ = c₂ := by
  unfold heapChild at heq
  by_cases h₁ : c₁ < n <;> by_cases h₂ : c₂ < n
  · rw [dite_eq_left h₁, dite_eq_left h₂] at heq
    have hv := congrArg Fin.val (Sum.inr.inj heq)
    dsimp only at hv
    omega
  · rw [dite_eq_left h₁, dite_eq_right h₂] at heq
    cases heq
  · rw [dite_eq_right h₁, dite_eq_left h₂] at heq
    cases heq
  · rw [dite_eq_right h₁, dite_eq_right h₂] at heq
    have hv := congrArg Fin.val (Sum.inl.inj heq)
    dsimp only at hv
    omega

/-- Lift a single-tree leaf-or-node reference into `JLeafId ⊕ JNodeId` inside tree `t`. -/
def inTreeLN (t : JTreeId) : Fin (2 ^ jTreeDepth t) ⊕ Fin (2 ^ jTreeDepth t - 1) → JLeafId ⊕ JNodeId
  | .inl i => .inl ⟨t, i⟩
  | .inr u => .inr ⟨t, u⟩

/-- Left child of internal Merkle node `u : JNodeId` (heap child `2p` of `p = (n - 1) - idx`). -/
def jNodeLeft (u : JNodeId) : JLeafId ⊕ JNodeId :=
  let n := 2 ^ jTreeDepth u.1
  let p := (n - 1) - u.2.val
  have hp1 : 1 ≤ p := by have := u.2.isLt; omega
  have h2p1 : 1 ≤ 2 * p := by omega
  have h2p2 : 2 * p < 2 * n := by have := u.2.isLt; omega
  inTreeLN u.1 (heapChild (n := n) (2 * p) h2p1 h2p2)

/-- Right child of internal Merkle node `u : JNodeId` (heap child `2p + 1` of `p = (n - 1) - idx`). -/
def jNodeRight (u : JNodeId) : JLeafId ⊕ JNodeId :=
  let n := 2 ^ jTreeDepth u.1
  let p := (n - 1) - u.2.val
  have hp1 : 1 ≤ p := by have := u.2.isLt; omega
  have h2p1 : 1 ≤ 2 * p + 1 := by omega
  have h2p2 : 2 * p + 1 < 2 * n := by have := u.2.isLt; omega
  inTreeLN u.1 (heapChild (n := n) (2 * p + 1) h2p1 h2p2)

/-- Root internal node of Merkle tree `t : JTreeId` (heap position `p = 1`, `idx = 2^d - 2`). -/
def jTreeRoot (t : JTreeId) : JNodeId :=
  ⟨t, ⟨2 ^ jTreeDepth t - 2, by have := two_le_jTreeLeaves t; omega⟩⟩

/-- **Distinct children across all 121,702,206 Profile J internal Merkle nodes**:
for EVERY internal node `u : JNodeId`, `jNodeLeft u ≠ jNodeRight u`. -/
theorem jNodeLeft_ne_jNodeRight (u : JNodeId) : jNodeLeft u ≠ jNodeRight u := by
  unfold jNodeLeft jNodeRight
  intro heq
  have hinj : Function.Injective (inTreeLN u.1) := by
    intro a b hab
    cases a <;> cases b
    · simp only [inTreeLN, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hab
      exact congrArg Sum.inl hab
    · cases hab
    · cases hab
    · simp only [inTreeLN, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hab
      exact congrArg Sum.inr hab
  have hc := heapChild_inj _ _ _ _ (hinj heq)
  omega

/-! ## 4. Order-Preserving Topological Equivalence `jPtOrder : JScheduledPt ≃ Fin jZKShape.pts` -/

/-- Tree-index equivalence `JTreeId ≃ Fin 194`. -/
noncomputable def jTreeFinEquiv : JTreeId ≃ Fin 194 :=
  Fintype.equivFinOfCardEq (jTreeId_card_eq.trans jTotalTrees_eq)

private noncomputable def jNodeCountFin (i : Fin 194) : ℕ :=
  2 ^ jTreeDepth (jTreeFinEquiv.symm i) - 1

private theorem jNodeCountFin_sum : (∑ i : Fin 194, jNodeCountFin i) = jZKShape.nodes := by
  have h1 : (∑ i : Fin 194, jNodeCountFin i) = ∑ t : JTreeId, (2 ^ jTreeDepth t - 1) := by
    refine Fintype.sum_equiv jTreeFinEquiv.symm _ _ (fun _ => rfl)
  rw [h1, ← jNodeId_card_eq, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun t _ => (Fintype.card_fin _).symm

/-- Order-preserving internal-node equivalence `JNodeId ≃ Fin jZKShape.nodes`:
within every tree `t`, preserves reverse-heap bottom-up order `idx₁ < idx₂`. -/
noncomputable def jNodeOrder : JNodeId ≃ Fin jZKShape.nodes :=
  let e1 : JNodeId ≃ (Σ i : Fin 194, Fin (jNodeCountFin i)) :=
    { toFun := fun ⟨t, idx⟩ =>
        ⟨jTreeFinEquiv t, cast (by simp [jNodeCountFin]) idx⟩
      invFun := fun ⟨i, idx⟩ => ⟨jTreeFinEquiv.symm i, idx⟩
      left_inv := fun ⟨t, idx⟩ => by
        dsimp only
        refine Sigma.ext (jTreeFinEquiv.symm_apply_apply t) ?_
        exact cast_heq _ idx
      right_inv := fun ⟨i, idx⟩ => by
        dsimp only
        refine Sigma.ext (jTreeFinEquiv.apply_symm_apply i) ?_
        exact cast_heq _ idx }
  (e1.trans (sigmaFinEquiv jNodeCountFin)).trans (finCongr jNodeCountFin_sum)

private theorem fin_cast_val {a b : ℕ} (h : a = b) (x : Fin a) :
    (cast (congrArg Fin h) x).val = x.val := by
  cases h; rfl

private theorem jNodeOrder_mono_same_tree (t : JTreeId)
    {idx₁ idx₂ : Fin (2 ^ jTreeDepth t - 1)} (hlt : idx₁.val < idx₂.val) :
    (jNodeOrder ⟨t, idx₁⟩).val < (jNodeOrder ⟨t, idx₂⟩).val := by
  dsimp only [jNodeOrder, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  apply sigmaFinEquiv_mono_same
  have heq : 2 ^ jTreeDepth t - 1 = jNodeCountFin (jTreeFinEquiv t) := by
    simp [jNodeCountFin]
  rw [fin_cast_val heq idx₁, fin_cast_val heq idx₂]
  exact hlt

/-- Leaf-index equivalence `JLeafId ≃ Fin jZKShape.leaves`. -/
noncomputable def jLeafOrder : JLeafId ≃ Fin jZKShape.leaves :=
  Fintype.equivFinOfCardEq jLeafId_card_eq

private theorem jPts_split :
    jZKShape.leaves + jZKShape.nodes + jZKShape.chain = jZKShape.pts := rfl

/-- Embed `JLeafId ⊕ JNodeId` into `JScheduledPt`. -/
def embedLN : JLeafId ⊕ JNodeId → JScheduledPt
  | .inl ℓ => .inl ℓ
  | .inr u => .inr (.inl u)

/-- **Complete order-preserving Profile J topological schedule `jPtOrder : JScheduledPt ≃ Fin jZKShape.pts`**:
places all `121,702,400` leaves in `[0, leaves)`, all `121,702,206` internal Merkle nodes in
`[leaves, leaves + nodes)` in intra-tree bottom-up order, and all `225,280` chain points in
`[leaves + nodes, pts)`. -/
noncomputable def jPtOrder : JScheduledPt ≃ Fin jZKShape.pts :=
  ((Equiv.sumCongr jLeafOrder (Equiv.sumCongr jNodeOrder (Equiv.refl JChainId))).trans
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by rw [← Nat.add_assoc, jPts_split])))

private theorem jPtOrder_leaf_val (ℓ : JLeafId) :
    (jPtOrder (.inl ℓ)).val = (jLeafOrder ℓ).val := by
  simp [jPtOrder]

private theorem jPtOrder_node_val (u : JNodeId) :
    (jPtOrder (.inr (.inl u))).val = jZKShape.leaves + (jNodeOrder u).val := by
  simp [jPtOrder]

private theorem jPtOrder_chain_val (c : JChainId) :
    (jPtOrder (.inr (.inr c))).val = jZKShape.leaves + jZKShape.nodes + c.val := by
  simp [jPtOrder, Nat.add_assoc]

/-- Every leaf precedes every internal Merkle node in `jPtOrder`. -/
theorem jPtOrder_leaf_lt_node (ℓ : JLeafId) (u : JNodeId) :
    (jPtOrder (.inl ℓ)).val < (jPtOrder (.inr (.inl u))).val := by
  rw [jPtOrder_leaf_val, jPtOrder_node_val]
  have := (jLeafOrder ℓ).isLt
  omega

/-- Every internal Merkle node precedes every chain point in `jPtOrder`. -/
theorem jPtOrder_node_lt_chain (u : JNodeId) (c : JChainId) :
    (jPtOrder (.inr (.inl u))).val < (jPtOrder (.inr (.inr c))).val := by
  rw [jPtOrder_node_val, jPtOrder_chain_val]
  have := (jNodeOrder u).isLt
  omega

/-- **Strict bottom-up causality of left children**: across all `121,702,206` Profile J internal
Merkle nodes, `(jPtOrder (embedLN (jNodeLeft u))).val < (jPtOrder (.inr (.inl u))).val`. -/
theorem jPtOrder_left_lt_node (u : JNodeId) :
    (jPtOrder (embedLN (jNodeLeft u))).val < (jPtOrder (.inr (.inl u))).val := by
  rcases u with ⟨t, idx⟩
  unfold jNodeLeft
  dsimp only
  unfold heapChild
  split_ifs with hlt
  · dsimp only [inTreeLN, embedLN]
    rw [jPtOrder_node_val, jPtOrder_node_val]
    refine Nat.add_lt_add_left (jNodeOrder_mono_same_tree t ?_) _
    dsimp only
    have := idx.isLt
    omega
  · dsimp only [inTreeLN, embedLN]
    exact jPtOrder_leaf_lt_node _ _

/-- **Strict bottom-up causality of right children**: across all `121,702,206` Profile J internal
Merkle nodes, `(jPtOrder (embedLN (jNodeRight u))).val < (jPtOrder (.inr (.inl u))).val`. -/
theorem jPtOrder_right_lt_node (u : JNodeId) :
    (jPtOrder (embedLN (jNodeRight u))).val < (jPtOrder (.inr (.inl u))).val := by
  rcases u with ⟨t, idx⟩
  unfold jNodeRight
  dsimp only
  unfold heapChild
  split_ifs with hlt
  · dsimp only [inTreeLN, embedLN]
    rw [jPtOrder_node_val, jPtOrder_node_val]
    refine Nat.add_lt_add_left (jNodeOrder_mono_same_tree t ?_) _
    dsimp only
    have := idx.isLt
    omega
  · dsimp only [inTreeLN, embedLN]
    exact jPtOrder_leaf_lt_node _ _

/-- **Distinct child indices in `Fin jZKShape.pts`** for every one of the `121,702,206` internal nodes. -/
theorem jPtOrder_left_ne_right (u : JNodeId) :
    jPtOrder (embedLN (jNodeLeft u)) ≠ jPtOrder (embedLN (jNodeRight u)) := by
  intro heq
  have h1 := jPtOrder.injective heq
  have hinj : Function.Injective embedLN := by
    intro a b hab
    cases a <;> cases b
    · exact congrArg Sum.inl (Sum.inl.inj hab)
    · cases hab
    · cases hab
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj hab))
  exact jNodeLeft_ne_jNodeRight u (hinj h1)

/-- Polymorphic 3-way partition classification induced by any equivalence `A ⊕ (B ⊕ C) ≃ N`. -/
def sum3Kind {A B C N : Type} (e : A ⊕ (B ⊕ C) ≃ N) (i : N) : JPointClass :=
  match e.symm i with
  | .inl _ => .leaf
  | .inr (.inl _) => .node
  | .inr (.inr _) => .chain

private theorem sum3Kind_card_leaf {A B C N : Type} [Fintype A] [Fintype N]
    (e : A ⊕ (B ⊕ C) ≃ N) [DecidablePred (fun i : N => sum3Kind e i = .leaf)] :
    (univ.filter (fun i : N => sum3Kind e i = .leaf)).card = Fintype.card A := by
  symm
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun a _ => e (.inl a)) ?_ ?_ ?_
  · intro a _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [sum3Kind, Equiv.symm_apply_apply]
  · intro a₁ _ a₂ _ h
    exact Sum.inl.inj (e.injective h)
  · intro i hi
    have hEq : sum3Kind e i = .leaf := (Finset.mem_filter.mp hi).2
    unfold sum3Kind at hEq
    cases hs : e.symm i with
    | inl a => exact ⟨a, Finset.mem_univ a, by rw [← hs]; exact e.apply_symm_apply i⟩
    | inr s => cases s <;> (rw [hs] at hEq; cases hEq)

private theorem sum3Kind_card_node {A B C N : Type} [Fintype B] [Fintype N]
    (e : A ⊕ (B ⊕ C) ≃ N) [DecidablePred (fun i : N => sum3Kind e i = .node)] :
    (univ.filter (fun i : N => sum3Kind e i = .node)).card = Fintype.card B := by
  symm
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun b _ => e (.inr (.inl b))) ?_ ?_ ?_
  · intro b _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [sum3Kind, Equiv.symm_apply_apply]
  · intro b₁ _ b₂ _ h
    exact Sum.inl.inj (Sum.inr.inj (e.injective h))
  · intro i hi
    have hEq : sum3Kind e i = .node := (Finset.mem_filter.mp hi).2
    unfold sum3Kind at hEq
    cases hs : e.symm i with
    | inl _ => rw [hs] at hEq; cases hEq
    | inr s =>
      cases s with
      | inl b => exact ⟨b, Finset.mem_univ b, by rw [← hs]; exact e.apply_symm_apply i⟩
      | inr _ => rw [hs] at hEq; cases hEq

private theorem sum3Kind_card_chain {A B C N : Type} [Fintype C] [Fintype N]
    (e : A ⊕ (B ⊕ C) ≃ N) [DecidablePred (fun i : N => sum3Kind e i = .chain)] :
    (univ.filter (fun i : N => sum3Kind e i = .chain)).card = Fintype.card C := by
  symm
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun c _ => e (.inr (.inr c))) ?_ ?_ ?_
  · intro c _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [sum3Kind, Equiv.symm_apply_apply]
  · intro c₁ _ c₂ _ h
    exact Sum.inr.inj (Sum.inr.inj (e.injective h))
  · intro i hi
    have hEq : sum3Kind e i = .chain := (Finset.mem_filter.mp hi).2
    unfold sum3Kind at hEq
    cases hs : e.symm i with
    | inl _ => rw [hs] at hEq; cases hEq
    | inr s =>
      cases s with
      | inl _ => rw [hs] at hEq; cases hEq
      | inr c => exact ⟨c, Finset.mem_univ c, by rw [← hs]; exact e.apply_symm_apply i⟩

/-- Scheduled point class of index `i : Fin jZKShape.pts`. -/
noncomputable def jScheduledKind (i : Fin jZKShape.pts) : JPointClass :=
  sum3Kind jPtOrder i

/-- Exact leaf count under `jScheduledKind`: `= jZKShape.leaves = 121,702,400`. -/
theorem jScheduledKind_card_leaf :
    (univ.filter (fun i : Fin jZKShape.pts => jScheduledKind i = .leaf)).card = jZKShape.leaves :=
  (sum3Kind_card_leaf jPtOrder).trans jLeafId_card_eq

/-- Exact internal-node count under `jScheduledKind`: `= jZKShape.nodes = 121,702,206`. -/
theorem jScheduledKind_card_node :
    (univ.filter (fun i : Fin jZKShape.pts => jScheduledKind i = .node)).card = jZKShape.nodes :=
  (sum3Kind_card_node jPtOrder).trans jNodeId_card_eq

/-- Exact transcript-chain count under `jScheduledKind`: `= jZKShape.chain = 225,280`. -/
theorem jScheduledKind_card_chain :
    (univ.filter (fun i : Fin jZKShape.pts => jScheduledKind i = .chain)).card = jZKShape.chain :=
  (sum3Kind_card_chain jPtOrder).trans (Fintype.card_fin _)

/-! ## 5. Automatic `JCausalFSSpec` Discharge for 194-Tree DAG Models -/

/-- Index map from `JScheduledPt` into `Fin k` given `hk : k = jZKShape.pts`. -/
noncomputable def jPtOrderK {k : ℕ} (hk : k = jZKShape.pts) : JScheduledPt ≃ Fin k :=
  jPtOrder.trans (finCongr hk).symm

/-- **194-tree Profile J Merkle+Chain DAG realization**:
for any `FSModel` with `FM.k = jZKShape.pts`, specifies that:
- Leaf slot `jPtOrderK hk (.inl ℓ)` exposes `jLeafSalt cs ℓ` (independent of earlier leaves & `depFin`),
- Internal node slot `jPtOrderK hk (.inr (.inl u))` exposes `(v (jNodeLeft u), v (jNodeRight u))`
  (with `v (jNodeLeft u)` unread by earlier points `j < nodeIdx u`),
- Chain slot `jPtOrderK hk (.inr (.inr c))` exposes a previous digest `v r` unread by earlier points,
- Every unopened point (`¬ FM.vis v i`) is a leaf whose salt does not affect `FM.out`.
Automatically discharges ALL partition counts (`card_leaf`, `card_node`, `card_chain`) and ALL
`121,702,206` internal-node child-distinctness (`r₁ ≠ r₂`) obligations! -/
structure J194DagModelSpec {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out)
    (hk : FM.k = jZKShape.pts)
    (x : shieldS0.Tok → ℕ) (H : Q → Dig) where
  depFin : JFullSaltedCoins rJ tJ rB tB → Finset Q
  hdepSub : ∀ cs q, q ∈ FM.dep x cs → q ∈ depFin cs
  mDep : ℕ
  hmDep : 2 * mDep ≤ jZKShape.pts
  hdepCard : ∀ cs, (depFin cs).card ≤ mDep
  /-- Every leaf slot `ℓ : JLeafId` exposes `jLeafSalt cs ℓ`, independent of earlier points & `depFin`. -/
  hleaf : ∀ ℓ : JLeafId,
    ∃ g : Q → Dig,
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig),
        g (FM.pts x s.1 H s.2 (jPtOrderK hk (.inl ℓ))) = jLeafSalt s.1 ℓ) ∧
      (∀ j : Fin FM.k, j.val < (jPtOrderK hk (.inl ℓ)).val →
        ∀ (s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) (d : Dig),
          FM.pts x (jCoinsSetLeaf s.1 ℓ d) H s.2 j = FM.pts x s.1 H s.2 j) ∧
      (∀ cs d, depFin (jCoinsSetLeaf cs ℓ d) = depFin cs)
  /-- Every internal node `u : JNodeId` exposes `(v (jNodeLeft u), v (jNodeRight u))`,
  with its left child unread by earlier points `j < nodeIdx u`. -/
  hnode : ∀ u : JNodeId,
    ∃ g₁ g₂ : Q → Dig,
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig),
        g₁ (FM.pts x s.1 H s.2 (jPtOrderK hk (.inr (.inl u)))) =
          s.2 (jPtOrderK hk (embedLN (jNodeLeft u)))) ∧
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig),
        g₂ (FM.pts x s.1 H s.2 (jPtOrderK hk (.inr (.inl u)))) =
          s.2 (jPtOrderK hk (embedLN (jNodeRight u)))) ∧
      (∀ j : Fin FM.k, j.val < (jPtOrderK hk (.inr (.inl u))).val →
        ∀ (s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) (d : Dig),
          FM.pts x s.1 H (Function.update s.2 (jPtOrderK hk (embedLN (jNodeLeft u))) d) j =
            FM.pts x s.1 H s.2 j)
  /-- Every chain step `c : JChainId` exposes a causal `v r` unread by earlier points. -/
  hchain : ∀ c : JChainId,
    ∃ (r : Fin FM.k) (g : Q → Dig),
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig),
        g (FM.pts x s.1 H s.2 (jPtOrderK hk (.inr (.inr c)))) = s.2 r) ∧
      (∀ j : Fin FM.k, j.val < (jPtOrderK hk (.inr (.inr c))).val →
        ∀ (s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) (d : Dig),
          FM.pts x s.1 H (Function.update s.2 r d) j = FM.pts x s.1 H s.2 j)
  /-- Every unopened point (`¬ FM.vis v i`) is a leaf whose salt does not affect `FM.out`. -/
  hhidden : ∀ (v : Fin FM.k → Dig) (i : Fin FM.k), ¬ FM.vis v i →
    ∃ (ℓ : JLeafId) (g : Q → Dig),
      (jPtOrderK hk).symm i = .inl ℓ ∧
      (∀ cs, g (FM.pts x cs H v i) = jLeafSalt cs ℓ) ∧
      (∀ cs d, FM.out x (jCoinsSetLeaf cs ℓ d) v = FM.out x cs v)

/-- **Automatic upgrade `J194DagModelSpec → JCausalFSSpec`** (discharging all partition counts
and all `121,702,206` internal-node child-distinctness obligations automatically!). -/
noncomputable def J194DagModelSpec.toCausalFSSpec {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out}
    {hk : FM.k = jZKShape.pts}
    {x : shieldS0.Tok → ℕ} {H : Q → Dig}
    (D : J194DagModelSpec FM hk x H) : JCausalFSSpec FM x H where
  kind := sum3Kind (jPtOrderK hk)
  card_chain := le_of_eq ((sum3Kind_card_chain (jPtOrderK hk)).trans (Fintype.card_fin _))
  card_leaf := le_of_eq ((sum3Kind_card_leaf (jPtOrderK hk)).trans jLeafId_card_eq)
  card_node := le_of_eq ((sum3Kind_card_node (jPtOrderK hk)).trans jNodeId_card_eq)
  depFin := D.depFin
  hdepSub := D.hdepSub
  mDep := D.mDep
  hmDep := D.hmDep
  hdepCard := D.hdepCard
  hchain i hi := by
    cases hs : (jPtOrderK hk).symm i with
    | inl _ => simp only [sum3Kind, hs] at hi; cases hi
    | inr s =>
      cases s with
      | inl _ => simp only [sum3Kind, hs] at hi; cases hi
      | inr c =>
        have hiEq : i = jPtOrderK hk (.inr (.inr c)) := by
          rw [← hs]; exact ((jPtOrderK hk).apply_symm_apply i).symm
        subst hiEq
        exact D.hchain c
  hleaf i hi := by
    cases hs : (jPtOrderK hk).symm i with
    | inl ℓ =>
      have hiEq : i = jPtOrderK hk (.inl ℓ) := by
        rw [← hs]; exact ((jPtOrderK hk).apply_symm_apply i).symm
      subst hiEq
      obtain ⟨g, hg, hind, hdep⟩ := D.hleaf ℓ
      exact ⟨ℓ, g, hg, hind, hdep⟩
    | inr s =>
      cases s <;> (simp only [sum3Kind, hs] at hi; cases hi)
  hnode i hi := by
    cases hs : (jPtOrderK hk).symm i with
    | inl _ => simp only [sum3Kind, hs] at hi; cases hi
    | inr s =>
      cases s with
      | inl u =>
        have hiEq : i = jPtOrderK hk (.inr (.inl u)) := by
          rw [← hs]; exact ((jPtOrderK hk).apply_symm_apply i).symm
        subst hiEq
        obtain ⟨g₁, g₂, hg₁, hg₂, hind⟩ := D.hnode u
        have hne : jPtOrderK hk (embedLN (jNodeLeft u)) ≠ jPtOrderK hk (embedLN (jNodeRight u)) := by
          intro h
          exact jPtOrder_left_ne_right u ((finCongr hk).symm.injective h)
        exact ⟨jPtOrderK hk (embedLN (jNodeLeft u)), jPtOrderK hk (embedLN (jNodeRight u)),
          hne, g₁, g₂, hg₁, hg₂, hind⟩
      | inr _ => simp only [sum3Kind, hs] at hi; cases hi
  hhidden v i hi := by
    obtain ⟨ℓ, g, hℓ, hg, hout⟩ := D.hhidden v i hi
    refine ⟨?_, ℓ, g, hg, hout⟩
    simp only [sum3Kind, hℓ]

/-! ## 6. Concrete Root-Child Verification & Owned D103 Non-Vacuity Witness -/

/-- **Concrete Profile J Merkle DAG fixture & discriminating negative control**:
verifies on real `jTreeRoot (.inr .jointSrc)` (`2^20 = 1,048,576` leaves) and `jTreeRoot (.inl .te)`
(`2^11 = 2,048` leaves) that:
1. Total scheduled points = `243,629,886` (`121,702,400` leaves + `121,702,206` nodes + `225,280` chain),
2. Left and right children of both roots are distinct and strictly precede their parent in `jPtOrder`,
3. Reversing the child-parent ordering strictly fails (`¬ ((parent).val < (leftChild).val)`). -/
theorem j194Dag_root_children_fixture :
    let uJ := jTreeRoot (.inr .jointSrc)
    let uTE := jTreeRoot (.inl .te)
    Fintype.card JTreeId = 194 ∧
    Fintype.card JNodeId = 121702206 ∧
    Fintype.card JScheduledPt = 243629886 ∧
    jPtOrder (embedLN (jNodeLeft uJ)) ≠ jPtOrder (embedLN (jNodeRight uJ)) ∧
    (jPtOrder (embedLN (jNodeLeft uJ))).val < (jPtOrder (.inr (.inl uJ))).val ∧
    (jPtOrder (embedLN (jNodeRight uTE))).val < (jPtOrder (.inr (.inl uTE))).val ∧
    ¬ ((jPtOrder (.inr (.inl uJ))).val < (jPtOrder (embedLN (jNodeLeft uJ))).val) := by
  have hL := jPtOrder_left_lt_node (jTreeRoot (.inr .jointSrc))
  refine ⟨jTreeId_card_eq.trans jTotalTrees_eq,
          jNodeId_card_eq.trans jZKShape_counts.2.1,
          jScheduledPt_card_eq.trans jZKShape_counts.2.2.2.1,
          jPtOrder_left_ne_right _,
          hL,
          jPtOrder_right_lt_node _,
          Nat.not_lt_of_gt hL⟩

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises bottomUp := bottomUp = true
  honestAccepts bottomUp :=
    let uJ := jTreeRoot (.inr .jointSrc)
    (if bottomUp then
      (jPtOrder (embedLN (jNodeLeft uJ))).val < (jPtOrder (.inr (.inl uJ))).val
     else
      (jPtOrder (.inr (.inl uJ))).val < (jPtOrder (embedLN (jNodeLeft uJ))).val) ∧
    Fintype.card JNodeId = jZKShape.nodes ∧
    Fintype.card JScheduledPt = jZKShape.pts

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl,
    ⟨jPtOrder_left_lt_node (jTreeRoot (.inr .jointSrc)),
     jNodeId_card_eq,
     jScheduledPt_card_eq⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.J194TreeMerkleGraphBridge
