/-
D102 Step 7 — J9 Milestone 18: Exact 194-Tree Binary Merkle DAG, Stage/Tree-Interleaved
243,629,886-Point Causal Schedule & Fold-Dependent 2-Tree `FSModel` Witness
(`J194TreeMerkleGraphBridge.lean`).

Constructs the stage/tree-interleaved Profile J Fiat–Shamir point DAG matching `Schedule.jZKShape`:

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
   - Proves `jNodeLeft_ne_jNodeRight` across all `121,702,206` internal nodes.

3. **Explicit Protocol-Ordered 194-Tree Stage/Tree-Interleaved Schedule (`jStageTreeOrder`,
   `jInterleavedOrder`, `JScheduleOrder`):**
   - `jStageTreeOrder : JTreeId ≃ Fin 194` orders all 194 trees in Profile J's exact execution order
     (matching Rust `classify_joint_run.rs`/`stage_in_c.rs`/`stage_out_c.rs`/`joint.rs` and Lean
     `ProverTower.lean`/`Bookends.lean`):
     - `0..1`: `TE` (input token endpoint), `jointSrc` (bound at run entry before IN-C commits),
     - `2..4`: IN-C `A < M_0 < H` (each stage commits `A`, then `M`, draws `β, α`, then commits `H`),
     - `5 + 7k .. 5 + 7k + 6` (`k ∈ 0..25`): block `k` in exact rung order
       `blkA k < M_{k+1} < blkH k < blkW2 k < blkW3 k < blkW4 k < blkBaseMask k`
       (`proveBaseLine` commits `BaseMask` on `W4`),
     - `187..189`: OUT-C `A < M_27 < H`,
     - `190..193`: joint tower `jointW2 < jointW3 < jointW4 < jointBaseMask` (built in `run.finish`
       after OUT-C).
   - For ANY tree order `treeOrd : JTreeId ≃ Fin 194` and ANY chain-point allocation
     `chainAlloc : Fin 194 → ℕ` summing to `jZKShape.chain = 225,280`, `jInterleavedOrder`
     interleaves each tree `t`'s points as:
     `tree t leaves` → `tree t bottom-up Merkle nodes (ending at jTreeRoot t)` →
     `tree t post-root FS chain steps` → `tree (t+1) leaves`.
   - Proves strict intra-tree bottom-up causality (`jInterleavedOrder_left_lt_node`,
     `jInterleavedOrder_right_lt_node`), strict root-before-chain ordering
     (`jInterleavedOrder_root_lt_chain`), AND strict chain-before-later-tree-leaf ordering
     (`jInterleavedOrder_chain_lt_later_leaf`), so every stage's `H` leaves causally follow `M`'s
     root and `β, α` draws, every tower fold's `W2`/`W3`/`W4`/`BaseMask` leaves causally follow
     earlier tree roots and their post-root FS challenges, and the joint tower follows OUT-C!
   - Note: `jDefaultChainAlloc` is a balanced positive placeholder allocation summing to `225,280`
     (not J's per-stage transcript breakdown); `jInterleavedOrder` accepts any concrete allocation.
   - `J194DagModelSpec` is parameterized over ANY bottom-up `ord : JScheduleOrder` and upgrades
     cleanly via `J194DagModelSpec.toCausalFSSpec` → `JPointCountSpec` with exact partition counts
     (`121,702,400`, `121,702,206`, `225,280`). (Note: `J194DagModelSpec` is not yet instantiated
     for the full 243,629,886-point executable `jFullSaltedShieldProtocol`.)

4. **Concrete Fold-Dependent 2-Tree `FSModel` + `JCausalFSSpec` Witness & Monolithic Failure:**
   - Constructs a concrete 7-point 2-tree fold-dependent `FSModel` on `JFullSaltedCoins`
     (`L₀, L₁, r₀, c₀, L₂(α), L₃(α), r₁`) where Tree 1's fold leaves `L₂, L₃` explicitly depend
     on FS challenge `α = v c₀` drawn after Tree 0's root `r₀`:
     - `foldTower2_interleaved_causalSpec`: inhabits `JCausalFSSpec` (and `toPointCountSpec`)
       under the interleaved schedule;
     - `foldTower2_monolithic_not_causal`: proves that placing all leaves before chain point `c₀`
       (the naive monolithic leaf-before-chain order) strictly violates `FSModel.causal`!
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

private theorem sigmaFinEquiv_lt_of_fst_lt {m : ℕ} (f : Fin m → ℕ)
    {i₁ i₂ : Fin m} (hi : i₁.val < i₂.val) (j₁ : Fin (f i₁)) (j₂ : Fin (f i₂)) :
    (sigmaFinEquiv f ⟨i₁, j₁⟩).val < (sigmaFinEquiv f ⟨i₂, j₂⟩).val := by
  rw [sigmaFinEquiv_val, sigmaFinEquiv_val]
  have h1 : prefixSum f i₁.val + j₁.val < prefixSum f (i₁.val + 1) := by
    rw [prefixSum_succ f i₁.val i₁.isLt]
    exact Nat.add_lt_add_left j₁.isLt _
  have h2 : prefixSum f (i₁.val + 1) ≤ prefixSum f i₂.val := prefixSum_mono f hi
  omega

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

/-- Embed `JLeafId ⊕ JNodeId` into `JScheduledPt`. -/
def embedLN : JLeafId ⊕ JNodeId → JScheduledPt
  | .inl ℓ => .inl ℓ
  | .inr u => .inr (.inl u)

private theorem embedLN_inj : Function.Injective embedLN := by
  intro a b hab
  cases a <;> cases b
  · exact congrArg Sum.inl (Sum.inl.inj hab)
  · cases hab
  · cases hab
  · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj hab))

/-! ## 4. Explicit Protocol-Ordered 194-Tree Stage/Tree-Interleaved Schedule -/

/-- Explicit Profile J execution-order tree index `JTreeId → Fin 194`:
- `0..1`: `TE` (token endpoint), `jointSrc` (bound at run entry before IN-C commits),
- `2..4`: IN-C `A < M_0 < H` (`M` committed & absorbed before `β, α` draw and `H` commit),
- `5 + 7k .. 5 + 7k + 6` (`k ∈ 0..25`): block `k` in exact execution order
  `blkA k < M_{k+1} < blkH k < blkW2 k < blkW3 k < blkW4 k < blkBaseMask k`
  (`proveBaseLine` commits `BaseMask` after `W4`),
- `187..189`: OUT-C `A < M_27 < H`,
- `190..193`: joint tower `jointW2 < jointW3 < jointW4 < jointBaseMask` (built in `run.finish`
  after OUT-C). -/
def jStageTreeIdx : JTreeId → Fin 194
  | .inl .te => ⟨0, by decide⟩
  | .inr .jointSrc => ⟨1, by decide⟩
  | .inl .inA => ⟨2, by decide⟩
  | .inl (.segM s) =>
    if h0 : s.val = 0 then ⟨3, by decide⟩
    else if h27 : s.val = 27 then ⟨188, by decide⟩
    else ⟨5 + 7 * (s.val - 1) + 1, by have := s.isLt; omega⟩
  | .inl .inH => ⟨4, by decide⟩
  | .inr (.blkA k) => ⟨5 + 7 * k.val + 0, by have := k.isLt; change k.val < 26 at this; omega⟩
  | .inr (.blkH k) => ⟨5 + 7 * k.val + 2, by have := k.isLt; change k.val < 26 at this; omega⟩
  | .inr (.blkW2 k) => ⟨5 + 7 * k.val + 3, by have := k.isLt; change k.val < 26 at this; omega⟩
  | .inr (.blkW3 k) => ⟨5 + 7 * k.val + 4, by have := k.isLt; change k.val < 26 at this; omega⟩
  | .inr (.blkW4 k) => ⟨5 + 7 * k.val + 5, by have := k.isLt; change k.val < 26 at this; omega⟩
  | .inr (.blkBaseMask k) => ⟨5 + 7 * k.val + 6, by have := k.isLt; change k.val < 26 at this; omega⟩
  | .inl .outA => ⟨187, by decide⟩
  | .inl .outH => ⟨189, by decide⟩
  | .inr .jointW2 => ⟨190, by decide⟩
  | .inr .jointW3 => ⟨191, by decide⟩
  | .inr .jointW4 => ⟨192, by decide⟩
  | .inr .jointBaseMask => ⟨193, by decide⟩

/-- Inverse of `jStageTreeIdx`. -/
def jStageTreeOfIdx (i : Fin 194) : JTreeId :=
  if h5 : i.val < 5 then
    if i.val = 0 then .inl .te
    else if i.val = 1 then .inr .jointSrc
    else if i.val = 2 then .inl .inA
    else if i.val = 3 then .inl (.segM ⟨0, by decide⟩)
    else .inl .inH
  else if h187 : i.val < 187 then
    let off := i.val - 5
    let k : Fin blocks := ⟨off / 7, by change (i.val - 5) / 7 < 26; omega⟩
    let r := off % 7
    if r = 0 then .inr (.blkA k)
    else if r = 1 then .inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)
    else if r = 2 then .inr (.blkH k)
    else if r = 3 then .inr (.blkW2 k)
    else if r = 4 then .inr (.blkW3 k)
    else if r = 5 then .inr (.blkW4 k)
    else .inr (.blkBaseMask k)
  else if i.val = 187 then .inl .outA
  else if i.val = 188 then .inl (.segM ⟨27, by decide⟩)
  else if i.val = 189 then .inl .outH
  else if i.val = 190 then .inr .jointW2
  else if i.val = 191 then .inr .jointW3
  else if i.val = 192 then .inr .jointW4
  else .inr .jointBaseMask

private theorem jStageTree_left_segM : ∀ s : Fin 28,
    jStageTreeOfIdx (jStageTreeIdx (.inl (.segM s))) = .inl (.segM s) := by decide
private theorem jStageTree_left_blkA : ∀ k : Fin 26,
    jStageTreeOfIdx (jStageTreeIdx (.inr (.blkA k))) = .inr (.blkA k) := by decide
private theorem jStageTree_left_blkH : ∀ k : Fin 26,
    jStageTreeOfIdx (jStageTreeIdx (.inr (.blkH k))) = .inr (.blkH k) := by decide
private theorem jStageTree_left_blkW2 : ∀ k : Fin 26,
    jStageTreeOfIdx (jStageTreeIdx (.inr (.blkW2 k))) = .inr (.blkW2 k) := by decide
private theorem jStageTree_left_blkW3 : ∀ k : Fin 26,
    jStageTreeOfIdx (jStageTreeIdx (.inr (.blkW3 k))) = .inr (.blkW3 k) := by decide
private theorem jStageTree_left_blkBaseMask : ∀ k : Fin 26,
    jStageTreeOfIdx (jStageTreeIdx (.inr (.blkBaseMask k))) = .inr (.blkBaseMask k) := by decide
private theorem jStageTree_left_blkW4 : ∀ k : Fin 26,
    jStageTreeOfIdx (jStageTreeIdx (.inr (.blkW4 k))) = .inr (.blkW4 k) := by decide

/-- **Protocol-ordered 194-tree equivalence `jStageTreeOrder : JTreeId ≃ Fin 194`**. -/
def jStageTreeOrder : JTreeId ≃ Fin 194 where
  toFun := jStageTreeIdx
  invFun := jStageTreeOfIdx
  left_inv t := by
    rcases t with t | t
    · cases t with
      | te => rfl | inA => rfl | inH => rfl | outA => rfl | outH => rfl
      | segM s => exact jStageTree_left_segM s
    · cases t with
      | jointSrc => rfl | jointW2 => rfl | jointW3 => rfl
      | jointBaseMask => rfl | jointW4 => rfl
      | blkA k => exact jStageTree_left_blkA k
      | blkH k => exact jStageTree_left_blkH k
      | blkW2 k => exact jStageTree_left_blkW2 k
      | blkW3 k => exact jStageTree_left_blkW3 k
      | blkBaseMask k => exact jStageTree_left_blkBaseMask k
      | blkW4 k => exact jStageTree_left_blkW4 k
  right_inv := by decide

/-- Joint-tower rung order under `jStageTreeOrder`:
`jointSrc < jointW2 < jointW3 < jointW4 < jointBaseMask`. -/
theorem jStageTreeOrder_joint_rungs :
    (jStageTreeOrder (.inr .jointSrc)).val < (jStageTreeOrder (.inr .jointW2)).val ∧
    (jStageTreeOrder (.inr .jointW2)).val < (jStageTreeOrder (.inr .jointW3)).val ∧
    (jStageTreeOrder (.inr .jointW3)).val < (jStageTreeOrder (.inr .jointW4)).val ∧
    (jStageTreeOrder (.inr .jointW4)).val < (jStageTreeOrder (.inr .jointBaseMask)).val := by
  decide

/-- Cross-stage boundary order under `jStageTreeOrder`:
`TE < jointSrc < IN-C (A < M_0 < H) < blkA 0` and `blkBaseMask 25 < OUT-C (A < M_27 < H) < jointW2`. -/
theorem jStageTreeOrder_stage_boundaries :
    (jStageTreeOrder (.inl .te)).val < (jStageTreeOrder (.inr .jointSrc)).val ∧
    (jStageTreeOrder (.inr .jointSrc)).val < (jStageTreeOrder (.inl .inA)).val ∧
    (jStageTreeOrder (.inl .inA)).val < (jStageTreeOrder (.inl (.segM ⟨0, by decide⟩))).val ∧
    (jStageTreeOrder (.inl (.segM ⟨0, by decide⟩))).val < (jStageTreeOrder (.inl .inH)).val ∧
    (jStageTreeOrder (.inl .inH)).val < (jStageTreeOrder (.inr (.blkA ⟨0, by decide⟩))).val ∧
    (jStageTreeOrder (.inr (.blkBaseMask ⟨25, by decide⟩))).val < (jStageTreeOrder (.inl .outA)).val ∧
    (jStageTreeOrder (.inl .outA)).val < (jStageTreeOrder (.inl (.segM ⟨27, by decide⟩))).val ∧
    (jStageTreeOrder (.inl (.segM ⟨27, by decide⟩))).val < (jStageTreeOrder (.inl .outH)).val ∧
    (jStageTreeOrder (.inl .outH)).val < (jStageTreeOrder (.inr .jointW2)).val := by
  decide

/-- Per-block execution order under `jStageTreeOrder`: for every block `k`,
`blkA k < M_{k+1} < blkH k < blkW2 k < blkW3 k < blkW4 k < blkBaseMask k`. -/
theorem jStageTreeOrder_blk_rungs (k : Fin blocks) :
    (jStageTreeOrder (.inr (.blkA k))).val <
      (jStageTreeOrder (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))).val ∧
    (jStageTreeOrder (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))).val <
      (jStageTreeOrder (.inr (.blkH k))).val ∧
    (jStageTreeOrder (.inr (.blkH k))).val < (jStageTreeOrder (.inr (.blkW2 k))).val ∧
    (jStageTreeOrder (.inr (.blkW2 k))).val < (jStageTreeOrder (.inr (.blkW3 k))).val ∧
    (jStageTreeOrder (.inr (.blkW3 k))).val < (jStageTreeOrder (.inr (.blkW4 k))).val ∧
    (jStageTreeOrder (.inr (.blkW4 k))).val < (jStageTreeOrder (.inr (.blkBaseMask k))).val := by
  have hk : k.val < 26 := k.isLt
  have hne0 : ¬ (k.val + 1 = 0) := by omega
  have hne27 : ¬ (k.val + 1 = 27) := by omega
  simp only [jStageTreeOrder, Equiv.coe_fn_mk, jStageTreeIdx, hne0, hne27, ↓reduceDIte]
  omega

/-- General bottom-up topological schedule on `JScheduledPt` (any bijection `JScheduledPt ≃ Fin jZKShape.pts`
respecting intra-tree Merkle child-before-parent order). Does NOT constrain leaves to precede chain points. -/
structure JScheduleOrder where
  order : JScheduledPt ≃ Fin jZKShape.pts
  left_lt : ∀ u : JNodeId, (order (embedLN (jNodeLeft u))).val < (order (.inr (.inl u))).val
  right_lt : ∀ u : JNodeId, (order (embedLN (jNodeRight u))).val < (order (.inr (.inl u))).val

private abbrev slotSizeOf (treeOrd : JTreeId ≃ Fin 194) (chainAlloc : Fin 194 → ℕ) (i : Fin 194) : ℕ :=
  let t := treeOrd.symm i
  2 ^ jTreeDepth t + (2 ^ jTreeDepth t - 1) + chainAlloc i

private theorem slotSizeOf_sum (treeOrd : JTreeId ≃ Fin 194) (chainAlloc : Fin 194 → ℕ)
    (hchain : (∑ i : Fin 194, chainAlloc i) = jZKShape.chain) :
    (∑ i : Fin 194, slotSizeOf treeOrd chainAlloc i) = jZKShape.pts := by
  unfold slotSizeOf
  simp only [Finset.sum_add_distrib]
  have hL : (∑ i : Fin 194, 2 ^ jTreeDepth (treeOrd.symm i)) = jZKShape.leaves := by
    have h1 := Fintype.sum_equiv treeOrd.symm (fun i => 2 ^ jTreeDepth (treeOrd.symm i))
      (fun t => 2 ^ jTreeDepth t) (fun _ => rfl)
    rw [h1]
    have h2 := jLeafId_card_eq
    rw [Fintype.card_sigma] at h2
    simpa only [Fintype.card_fin] using h2
  have hN : (∑ i : Fin 194, (2 ^ jTreeDepth (treeOrd.symm i) - 1)) = jZKShape.nodes := by
    have h1 := Fintype.sum_equiv treeOrd.symm (fun i => 2 ^ jTreeDepth (treeOrd.symm i) - 1)
      (fun t => 2 ^ jTreeDepth t - 1) (fun _ => rfl)
    rw [h1]
    have h2 := jNodeId_card_eq
    rw [Fintype.card_sigma] at h2
    simpa only [Fintype.card_fin] using h2
  rw [hL, hN, hchain]
  rfl

private def fin3Equiv (a b c : ℕ) : (Fin a ⊕ (Fin b ⊕ Fin c)) ≃ Fin (a + b + c) :=
  ((Equiv.sumCongr (Equiv.refl (Fin a)) finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (Nat.add_assoc a b c).symm)

private theorem fin3Equiv_inl_val {a b c : ℕ} (x : Fin a) :
    (fin3Equiv a b c (.inl x)).val = x.val := by
  simp [fin3Equiv]

private theorem fin3Equiv_inr_inl_val {a b c : ℕ} (y : Fin b) :
    (fin3Equiv a b c (.inr (.inl y))).val = a + y.val := by
  simp [fin3Equiv]

private theorem fin3Equiv_inr_inr_val {a b c : ℕ} (z : Fin c) :
    (fin3Equiv a b c (.inr (.inr z))).val = a + b + z.val := by
  simp [fin3Equiv, Nat.add_assoc]

private theorem fin_cast_val {a b : ℕ} (h : a = b) (x : Fin a) :
    (cast (congrArg Fin h) x).val = x.val := by
  cases h; rfl

/-- **Stage/Tree-Interleaved Bijection `jInterleavedEquiv`** for ANY tree order `treeOrd : JTreeId ≃ Fin 194`
and ANY chain-point allocation `chainAlloc : Fin 194 → ℕ` summing to `jZKShape.chain = 225,280`:
places each tree `t`'s leaves, then its bottom-up internal Merkle nodes (ending at `jTreeRoot t`),
then its `chainAlloc (treeOrd t)` post-root FS chain points, strictly before tree `t+1`'s leaves! -/
noncomputable def jInterleavedEquiv (treeOrd : JTreeId ≃ Fin 194) (chainAlloc : Fin 194 → ℕ)
    (hchain : (∑ i : Fin 194, chainAlloc i) = jZKShape.chain) :
    JScheduledPt ≃ Fin jZKShape.pts :=
  let eLeaf : JLeafId ≃ (Σ i : Fin 194, Fin (2 ^ jTreeDepth (treeOrd.symm i))) :=
    { toFun := fun ⟨t, j⟩ => ⟨treeOrd t, cast (by simp) j⟩
      invFun := fun ⟨i, j⟩ => ⟨treeOrd.symm i, j⟩
      left_inv := fun ⟨t, j⟩ => Sigma.ext (treeOrd.symm_apply_apply t) (cast_heq _ j)
      right_inv := fun ⟨i, j⟩ => Sigma.ext (treeOrd.apply_symm_apply i) (cast_heq _ j) }
  let eNode : JNodeId ≃ (Σ i : Fin 194, Fin (2 ^ jTreeDepth (treeOrd.symm i) - 1)) :=
    { toFun := fun ⟨t, j⟩ => ⟨treeOrd t, cast (by simp) j⟩
      invFun := fun ⟨i, j⟩ => ⟨treeOrd.symm i, j⟩
      left_inv := fun ⟨t, j⟩ => Sigma.ext (treeOrd.symm_apply_apply t) (cast_heq _ j)
      right_inv := fun ⟨i, j⟩ => Sigma.ext (treeOrd.apply_symm_apply i) (cast_heq _ j) }
  let eChain : JChainId ≃ (Σ i : Fin 194, Fin (chainAlloc i)) :=
    (finCongr hchain.symm).trans (sigmaFinEquiv chainAlloc).symm
  let eSplit :
      (Σ i : Fin 194, Fin (2 ^ jTreeDepth (treeOrd.symm i))) ⊕
        ((Σ i : Fin 194, Fin (2 ^ jTreeDepth (treeOrd.symm i) - 1)) ⊕
          (Σ i : Fin 194, Fin (chainAlloc i))) ≃
      (Σ i : Fin 194,
        Fin (2 ^ jTreeDepth (treeOrd.symm i)) ⊕
          (Fin (2 ^ jTreeDepth (treeOrd.symm i) - 1) ⊕ Fin (chainAlloc i))) :=
    { toFun := fun
        | .inl ⟨i, x⟩ => ⟨i, .inl x⟩
        | .inr (.inl ⟨i, y⟩) => ⟨i, .inr (.inl y)⟩
        | .inr (.inr ⟨i, z⟩) => ⟨i, .inr (.inr z)⟩
      invFun := fun
        | ⟨i, .inl x⟩ => .inl ⟨i, x⟩
        | ⟨i, .inr (.inl y)⟩ => .inr (.inl ⟨i, y⟩)
        | ⟨i, .inr (.inr z)⟩ => .inr (.inr ⟨i, z⟩)
      left_inv := fun
        | .inl _ => rfl
        | .inr (.inl _) => rfl
        | .inr (.inr _) => rfl
      right_inv := fun
        | ⟨_, .inl _⟩ => rfl
        | ⟨_, .inr (.inl _)⟩ => rfl
        | ⟨_, .inr (.inr _)⟩ => rfl }
  let eSlot :
      (Σ i : Fin 194,
        Fin (2 ^ jTreeDepth (treeOrd.symm i)) ⊕
          (Fin (2 ^ jTreeDepth (treeOrd.symm i) - 1) ⊕ Fin (chainAlloc i))) ≃
      (Σ i : Fin 194, Fin (slotSizeOf treeOrd chainAlloc i)) :=
    Equiv.sigmaCongrRight fun i =>
      fin3Equiv (2 ^ jTreeDepth (treeOrd.symm i)) (2 ^ jTreeDepth (treeOrd.symm i) - 1) (chainAlloc i)
  ((Equiv.sumCongr eLeaf (Equiv.sumCongr eNode eChain)).trans (eSplit.trans eSlot)).trans
    ((sigmaFinEquiv (slotSizeOf treeOrd chainAlloc)).trans
      (finCongr (slotSizeOf_sum treeOrd chainAlloc hchain)))

/-- Chain point index corresponding to post-root step `c : Fin (chainAlloc (treeOrd t))` after tree `t`. -/
noncomputable def jChainOfTree (treeOrd : JTreeId ≃ Fin 194) (chainAlloc : Fin 194 → ℕ)
    (hchain : (∑ i : Fin 194, chainAlloc i) = jZKShape.chain)
    (t : JTreeId) (c : Fin (chainAlloc (treeOrd t))) : JChainId :=
  finCongr hchain (sigmaFinEquiv chainAlloc ⟨treeOrd t, c⟩)

private theorem jInterleavedEquiv_leaf_val (treeOrd : JTreeId ≃ Fin 194) (chainAlloc : Fin 194 → ℕ)
    (hchain : (∑ i : Fin 194, chainAlloc i) = jZKShape.chain) (ℓ : JLeafId) :
    (jInterleavedEquiv treeOrd chainAlloc hchain (.inl ℓ)).val =
      prefixSum (slotSizeOf treeOrd chainAlloc) (treeOrd ℓ.1).val + ℓ.2.val := by
  unfold jInterleavedEquiv
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.coe_fn_mk, Equiv.sigmaCongrRight_apply, finCongr_apply, Fin.val_cast]
  rw [sigmaFinEquiv_val, fin3Equiv_inl_val, fin_cast_val (by simp)]

private theorem jInterleavedEquiv_node_val (treeOrd : JTreeId ≃ Fin 194) (chainAlloc : Fin 194 → ℕ)
    (hchain : (∑ i : Fin 194, chainAlloc i) = jZKShape.chain) (u : JNodeId) :
    (jInterleavedEquiv treeOrd chainAlloc hchain (.inr (.inl u))).val =
      prefixSum (slotSizeOf treeOrd chainAlloc) (treeOrd u.1).val +
        2 ^ jTreeDepth u.1 + u.2.val := by
  unfold jInterleavedEquiv
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Sum.map_inl, Equiv.coe_fn_mk, Equiv.sigmaCongrRight_apply, finCongr_apply, Fin.val_cast]
  rw [sigmaFinEquiv_val, fin3Equiv_inr_inl_val, fin_cast_val (by simp), treeOrd.symm_apply_apply]
  omega

private theorem jInterleavedEquiv_chain_val (treeOrd : JTreeId ≃ Fin 194) (chainAlloc : Fin 194 → ℕ)
    (hchain : (∑ i : Fin 194, chainAlloc i) = jZKShape.chain)
    (t : JTreeId) (c : Fin (chainAlloc (treeOrd t))) :
    (jInterleavedEquiv treeOrd chainAlloc hchain (.inr (.inr (jChainOfTree treeOrd chainAlloc hchain t c)))).val =
      prefixSum (slotSizeOf treeOrd chainAlloc) (treeOrd t).val +
        2 ^ jTreeDepth t + (2 ^ jTreeDepth t - 1) + c.val := by
  unfold jInterleavedEquiv jChainOfTree
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.coe_fn_mk, Equiv.sigmaCongrRight_apply, finCongr_apply, Fin.val_cast]
  have hcancel :
      (sigmaFinEquiv chainAlloc).symm
        (Fin.cast hchain.symm (Fin.cast hchain (sigmaFinEquiv chainAlloc ⟨treeOrd t, c⟩))) =
        ⟨treeOrd t, c⟩ := by
    rw [Equiv.symm_apply_eq]
    ext
    rfl
  rw [hcancel]
  dsimp only
  rw [sigmaFinEquiv_val, fin3Equiv_inr_inr_val, treeOrd.symm_apply_apply]
  omega

/-- Strict bottom-up causality of left children under ANY stage/tree-interleaved schedule. -/
theorem jInterleavedEquiv_left_lt_node (treeOrd : JTreeId ≃ Fin 194) (chainAlloc : Fin 194 → ℕ)
    (hchain : (∑ i : Fin 194, chainAlloc i) = jZKShape.chain) (u : JNodeId) :
    (jInterleavedEquiv treeOrd chainAlloc hchain (embedLN (jNodeLeft u))).val <
      (jInterleavedEquiv treeOrd chainAlloc hchain (.inr (.inl u))).val := by
  rcases u with ⟨t, idx⟩
  unfold jNodeLeft
  dsimp only
  unfold heapChild
  split_ifs with hlt
  · dsimp only [inTreeLN, embedLN]
    rw [jInterleavedEquiv_node_val, jInterleavedEquiv_node_val]
    dsimp only
    have := idx.isLt
    omega
  · dsimp only [inTreeLN, embedLN]
    rw [jInterleavedEquiv_leaf_val, jInterleavedEquiv_node_val]
    dsimp only
    have := idx.isLt
    omega

/-- Strict bottom-up causality of right children under ANY stage/tree-interleaved schedule. -/
theorem jInterleavedEquiv_right_lt_node (treeOrd : JTreeId ≃ Fin 194) (chainAlloc : Fin 194 → ℕ)
    (hchain : (∑ i : Fin 194, chainAlloc i) = jZKShape.chain) (u : JNodeId) :
    (jInterleavedEquiv treeOrd chainAlloc hchain (embedLN (jNodeRight u))).val <
      (jInterleavedEquiv treeOrd chainAlloc hchain (.inr (.inl u))).val := by
  rcases u with ⟨t, idx⟩
  unfold jNodeRight
  dsimp only
  unfold heapChild
  split_ifs with hlt
  · dsimp only [inTreeLN, embedLN]
    rw [jInterleavedEquiv_node_val, jInterleavedEquiv_node_val]
    dsimp only
    have := idx.isLt
    omega
  · dsimp only [inTreeLN, embedLN]
    rw [jInterleavedEquiv_leaf_val, jInterleavedEquiv_node_val]
    dsimp only
    have := idx.isLt
    omega

/-- **Strict root-before-chain causality**: every tree `t`'s Merkle root `jTreeRoot t` strictly
precedes every post-root chain step assigned to tree `t`. -/
theorem jInterleavedEquiv_root_lt_chain (treeOrd : JTreeId ≃ Fin 194) (chainAlloc : Fin 194 → ℕ)
    (hchain : (∑ i : Fin 194, chainAlloc i) = jZKShape.chain)
    (t : JTreeId) (c : Fin (chainAlloc (treeOrd t))) :
    (jInterleavedEquiv treeOrd chainAlloc hchain (.inr (.inl (jTreeRoot t)))).val <
      (jInterleavedEquiv treeOrd chainAlloc hchain (.inr (.inr (jChainOfTree treeOrd chainAlloc hchain t c)))).val := by
  rw [jInterleavedEquiv_node_val, jInterleavedEquiv_chain_val]
  dsimp only [jTreeRoot]
  have := two_le_jTreeLeaves t
  omega

/-- **Strict chain-before-later-tree-leaf causality**: every post-root chain step assigned to
tree `t₁` strictly precedes EVERY leaf of EVERY later tree `t₂` (`(treeOrd t₁).val < (treeOrd t₂).val`),
enabling `W2`/`W3`/`W4` fold leaves to depend causally on FS challenges drawn after earlier roots! -/
theorem jInterleavedEquiv_chain_lt_later_leaf (treeOrd : JTreeId ≃ Fin 194) (chainAlloc : Fin 194 → ℕ)
    (hchain : (∑ i : Fin 194, chainAlloc i) = jZKShape.chain)
    {t₁ t₂ : JTreeId} (ht : (treeOrd t₁).val < (treeOrd t₂).val)
    (c : Fin (chainAlloc (treeOrd t₁))) (j : Fin (2 ^ jTreeDepth t₂)) :
    (jInterleavedEquiv treeOrd chainAlloc hchain (.inr (.inr (jChainOfTree treeOrd chainAlloc hchain t₁ c)))).val <
      (jInterleavedEquiv treeOrd chainAlloc hchain (.inl ⟨t₂, j⟩)).val := by
  rw [jInterleavedEquiv_chain_val, jInterleavedEquiv_leaf_val]
  dsimp only
  have h1 :
      prefixSum (slotSizeOf treeOrd chainAlloc) (treeOrd t₁).val +
          2 ^ jTreeDepth t₁ + (2 ^ jTreeDepth t₁ - 1) + c.val <
        prefixSum (slotSizeOf treeOrd chainAlloc) ((treeOrd t₁).val + 1) := by
    rw [prefixSum_succ (slotSizeOf treeOrd chainAlloc) (treeOrd t₁).val (treeOrd t₁).isLt]
    dsimp only [slotSizeOf]
    have hEq : (⟨(treeOrd t₁).val, (treeOrd t₁).isLt⟩ : Fin 194) = treeOrd t₁ := Fin.eta _ _
    rw [hEq, treeOrd.symm_apply_apply]
    have hc := c.isLt
    omega
  have h2 :
      prefixSum (slotSizeOf treeOrd chainAlloc) ((treeOrd t₁).val + 1) ≤
        prefixSum (slotSizeOf treeOrd chainAlloc) (treeOrd t₂).val :=
    prefixSum_mono (slotSizeOf treeOrd chainAlloc) ht
  omega

/-- Bundle any `(treeOrd, chainAlloc, hchain)` into a `JScheduleOrder`. -/
noncomputable def jInterleavedOrder (treeOrd : JTreeId ≃ Fin 194) (chainAlloc : Fin 194 → ℕ)
    (hchain : (∑ i : Fin 194, chainAlloc i) = jZKShape.chain) : JScheduleOrder where
  order := jInterleavedEquiv treeOrd chainAlloc hchain
  left_lt := jInterleavedEquiv_left_lt_node treeOrd chainAlloc hchain
  right_lt := jInterleavedEquiv_right_lt_node treeOrd chainAlloc hchain

/-- Concrete balanced positive placeholder chain allocation across all 194 trees:
`1,162` chain steps after each of the first `46` trees and `1,161` after each of the remaining `148`
(`46 * 1162 + 148 * 1161 = 225,280 = jZKShape.chain`). Note: this is a uniform placeholder
allocation (not J's exact per-stage transcript breakdown); `jInterleavedOrder` accepts any
concrete allocation summing to `jZKShape.chain`. -/
def jDefaultChainAlloc (i : Fin 194) : ℕ :=
  if i.val < 46 then 1162 else 1161

theorem jDefaultChainAlloc_pos (i : Fin 194) : 0 < jDefaultChainAlloc i := by
  unfold jDefaultChainAlloc
  split_ifs <;> omega

theorem jDefaultChainAlloc_sum : (∑ i : Fin 194, jDefaultChainAlloc i) = jZKShape.chain := by
  have hval : (∑ i : Fin 194, jDefaultChainAlloc i) = 225280 := by decide
  exact hval.trans jZKShape_counts.2.2.1.symm

/-- Default protocol-ordered stage/tree-interleaved 243,629,886-point schedule on Profile J. -/
noncomputable def jStageInterleavedOrder : JScheduleOrder :=
  jInterleavedOrder jStageTreeOrder jDefaultChainAlloc jDefaultChainAlloc_sum

/-! ## 5. Polymorphic 3-Way Partition Counts & General `J194DagModelSpec` -/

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

/-- Index map from `JScheduledPt` into `Fin k` for any `ord : JScheduleOrder` and `hk : k = jZKShape.pts`. -/
noncomputable def JScheduleOrder.orderK (ord : JScheduleOrder) {k : ℕ} (hk : k = jZKShape.pts) :
    JScheduledPt ≃ Fin k :=
  ord.order.trans (finCongr hk).symm

/-- Exact leaf count under ANY `ord : JScheduleOrder`: `= jZKShape.leaves = 121,702,400`. -/
theorem jScheduleOrder_card_leaf (ord : JScheduleOrder) :
    (univ.filter (fun i : Fin jZKShape.pts => sum3Kind ord.order i = .leaf)).card = jZKShape.leaves :=
  (sum3Kind_card_leaf ord.order).trans jLeafId_card_eq

/-- Exact internal-node count under ANY `ord : JScheduleOrder`: `= jZKShape.nodes = 121,702,206`. -/
theorem jScheduleOrder_card_node (ord : JScheduleOrder) :
    (univ.filter (fun i : Fin jZKShape.pts => sum3Kind ord.order i = .node)).card = jZKShape.nodes :=
  (sum3Kind_card_node ord.order).trans jNodeId_card_eq

/-- Exact chain count under ANY `ord : JScheduleOrder`: `= jZKShape.chain = 225,280`. -/
theorem jScheduleOrder_card_chain (ord : JScheduleOrder) :
    (univ.filter (fun i : Fin jZKShape.pts => sum3Kind ord.order i = .chain)).card = jZKShape.chain :=
  (sum3Kind_card_chain ord.order).trans (Fintype.card_fin _)

/-- **194-tree Profile J Merkle+Chain DAG realization** parameterized by ANY bottom-up schedule
`ord : JScheduleOrder` (such as `jStageInterleavedOrder`, where later fold-rung leaves follow
earlier tree roots and their post-root FS challenges):
automatically discharges ALL partition counts (`card_leaf`, `card_node`, `card_chain`) and ALL
`121,702,206` internal-node child-distinctness (`r₁ ≠ r₂`) obligations!
(Not yet instantiated for the full 243,629,886-point `jFullSaltedShieldProtocol`.) -/
structure J194DagModelSpec {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out)
    (hk : FM.k = jZKShape.pts)
    (ord : JScheduleOrder)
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
        g (FM.pts x s.1 H s.2 (ord.orderK hk (.inl ℓ))) = jLeafSalt s.1 ℓ) ∧
      (∀ j : Fin FM.k, j.val < (ord.orderK hk (.inl ℓ)).val →
        ∀ (s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) (d : Dig),
          FM.pts x (jCoinsSetLeaf s.1 ℓ d) H s.2 j = FM.pts x s.1 H s.2 j) ∧
      (∀ cs d, depFin (jCoinsSetLeaf cs ℓ d) = depFin cs)
  /-- Every internal node `u : JNodeId` exposes `(v (jNodeLeft u), v (jNodeRight u))`,
  with its left child unread by earlier points `j < nodeIdx u`. -/
  hnode : ∀ u : JNodeId,
    ∃ g₁ g₂ : Q → Dig,
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig),
        g₁ (FM.pts x s.1 H s.2 (ord.orderK hk (.inr (.inl u)))) =
          s.2 (ord.orderK hk (embedLN (jNodeLeft u)))) ∧
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig),
        g₂ (FM.pts x s.1 H s.2 (ord.orderK hk (.inr (.inl u)))) =
          s.2 (ord.orderK hk (embedLN (jNodeRight u)))) ∧
      (∀ j : Fin FM.k, j.val < (ord.orderK hk (.inr (.inl u))).val →
        ∀ (s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) (d : Dig),
          FM.pts x s.1 H (Function.update s.2 (ord.orderK hk (embedLN (jNodeLeft u))) d) j =
            FM.pts x s.1 H s.2 j)
  /-- Every chain step `c : JChainId` exposes a causal `v r` unread by earlier points. -/
  hchain : ∀ c : JChainId,
    ∃ (r : Fin FM.k) (g : Q → Dig),
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig),
        g (FM.pts x s.1 H s.2 (ord.orderK hk (.inr (.inr c)))) = s.2 r) ∧
      (∀ j : Fin FM.k, j.val < (ord.orderK hk (.inr (.inr c))).val →
        ∀ (s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) (d : Dig),
          FM.pts x s.1 H (Function.update s.2 r d) j = FM.pts x s.1 H s.2 j)
  /-- Every unopened point (`¬ FM.vis v i`) is a leaf whose salt does not affect `FM.out`. -/
  hhidden : ∀ (v : Fin FM.k → Dig) (i : Fin FM.k), ¬ FM.vis v i →
    ∃ (ℓ : JLeafId) (g : Q → Dig),
      (ord.orderK hk).symm i = .inl ℓ ∧
      (∀ cs, g (FM.pts x cs H v i) = jLeafSalt cs ℓ) ∧
      (∀ cs d, FM.out x (jCoinsSetLeaf cs ℓ d) v = FM.out x cs v)

/-- **Automatic upgrade `J194DagModelSpec → JCausalFSSpec`** for ANY bottom-up `ord : JScheduleOrder`. -/
noncomputable def J194DagModelSpec.toCausalFSSpec {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out}
    {hk : FM.k = jZKShape.pts} {ord : JScheduleOrder}
    {x : shieldS0.Tok → ℕ} {H : Q → Dig}
    (D : J194DagModelSpec FM hk ord x H) : JCausalFSSpec FM x H where
  kind := sum3Kind (ord.orderK hk)
  card_chain := le_of_eq ((sum3Kind_card_chain (ord.orderK hk)).trans (Fintype.card_fin _))
  card_leaf := le_of_eq ((sum3Kind_card_leaf (ord.orderK hk)).trans jLeafId_card_eq)
  card_node := le_of_eq ((sum3Kind_card_node (ord.orderK hk)).trans jNodeId_card_eq)
  depFin := D.depFin
  hdepSub := D.hdepSub
  mDep := D.mDep
  hmDep := D.hmDep
  hdepCard := D.hdepCard
  hchain i hi := by
    cases hs : (ord.orderK hk).symm i with
    | inl _ => simp only [sum3Kind, hs] at hi; cases hi
    | inr s =>
      cases s with
      | inl _ => simp only [sum3Kind, hs] at hi; cases hi
      | inr c =>
        have hiEq : i = ord.orderK hk (.inr (.inr c)) := by
          rw [← hs]; exact ((ord.orderK hk).apply_symm_apply i).symm
        subst hiEq
        exact D.hchain c
  hleaf i hi := by
    cases hs : (ord.orderK hk).symm i with
    | inl ℓ =>
      have hiEq : i = ord.orderK hk (.inl ℓ) := by
        rw [← hs]; exact ((ord.orderK hk).apply_symm_apply i).symm
      subst hiEq
      obtain ⟨g, hg, hind, hdep⟩ := D.hleaf ℓ
      exact ⟨ℓ, g, hg, hind, hdep⟩
    | inr s =>
      cases s <;> (simp only [sum3Kind, hs] at hi; cases hi)
  hnode i hi := by
    cases hs : (ord.orderK hk).symm i with
    | inl _ => simp only [sum3Kind, hs] at hi; cases hi
    | inr s =>
      cases s with
      | inl u =>
        have hiEq : i = ord.orderK hk (.inr (.inl u)) := by
          rw [← hs]; exact ((ord.orderK hk).apply_symm_apply i).symm
        subst hiEq
        obtain ⟨g₁, g₂, hg₁, hg₂, hind⟩ := D.hnode u
        have hne : ord.orderK hk (embedLN (jNodeLeft u)) ≠ ord.orderK hk (embedLN (jNodeRight u)) := by
          intro h
          exact jNodeLeft_ne_jNodeRight u (embedLN_inj ((ord.orderK hk).injective h))
        exact ⟨ord.orderK hk (embedLN (jNodeLeft u)), ord.orderK hk (embedLN (jNodeRight u)),
          hne, g₁, g₂, hg₁, hg₂, hind⟩
      | inr _ => simp only [sum3Kind, hs] at hi; cases hi
  hhidden v i hi := by
    obtain ⟨ℓ, g, hℓ, hg, hout⟩ := D.hhidden v i hi
    refine ⟨?_, ℓ, g, hg, hout⟩
    simp only [sum3Kind, hℓ]

/-! ## 6. Concrete Fold-Dependent 2-Tree `FSModel` Witness & Monolithic Order Counterexample -/

private def foldLeaf0 : JLeafId := ⟨.inr .jointSrc, ⟨0, by decide⟩⟩
private def foldLeaf1 : JLeafId := ⟨.inr .jointSrc, ⟨1, by decide⟩⟩
private def foldLeaf2 : JLeafId := ⟨.inr .jointW2, ⟨0, by decide⟩⟩
private def foldLeaf3 : JLeafId := ⟨.inr .jointW2, ⟨1, by decide⟩⟩

private theorem foldLeaves_ne :
    foldLeaf0 ≠ foldLeaf1 ∧ foldLeaf0 ≠ foldLeaf2 ∧ foldLeaf0 ≠ foldLeaf3 ∧
    foldLeaf1 ≠ foldLeaf2 ∧ foldLeaf1 ≠ foldLeaf3 ∧ foldLeaf2 ≠ foldLeaf3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- Tagged query space for a concrete 7-point 2-tree fold-dependent Merkle+FS model:
- `0, 1`: Tree 0 (`jointSrc`) leaves `(salt₀)`, `(salt₁)`,
- `2`: Tree 0 root node `(v 0, v 1)`,
- `3`: FS chain squeeze `(v 2)` drawing fold challenge `α := v 3`,
- `4, 5`: Tree 1 (`jointW2`) fold leaves `(α, salt₂)` and `(α, salt₃)` — **causally dependent on `v 3`!**
- `6`: Tree 1 root node `(v 4, v 5)`. -/
private def foldTower2Pts {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) (v : Fin 7 → Dig) (i : Fin 7) :
    Fin 7 × Dig × Dig :=
  match i.val with
  | 0 => (i, jLeafSalt cs foldLeaf0, zeroDig)
  | 1 => (i, jLeafSalt cs foldLeaf1, zeroDig)
  | 2 => (i, v ⟨0, by decide⟩, v ⟨1, by decide⟩)
  | 3 => (i, v ⟨2, by decide⟩, zeroDig)
  | 4 => (i, v ⟨3, by decide⟩, jLeafSalt cs foldLeaf2)
  | 5 => (i, v ⟨3, by decide⟩, jLeafSalt cs foldLeaf3)
  | _ => (i, v ⟨4, by decide⟩, v ⟨5, by decide⟩)

/-- **Concrete 7-point 2-tree fold-dependent `FSModel`** on `JFullSaltedCoins` in stage/tree-interleaved
order `[L₀, L₁, r₀, c₀, L₂(α), L₃(α), r₁]`: Tree 1's fold leaves `4, 5` explicitly read FS challenge
`v 3` drawn after Tree 0's root `v 2`, and `FSModel.causal` holds unconditionally! -/
noncomputable def foldTower2Model
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) :
    FSModel (Fin 7 × Dig × Dig) Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Dig where
  k := 7
  pts _ cs _ v i := foldTower2Pts cs v i
  dep _ _ := fun _ => False
  vis _ i := i.val = 2 ∨ i.val = 3 ∨ i.val = 6
  out _ _ v := v ⟨6, by decide⟩
  vp _ _ v i :=
    match i.val with
    | 2 => (i, v ⟨0, by decide⟩, v ⟨1, by decide⟩)
    | 3 => (i, v ⟨2, by decide⟩, zeroDig)
    | 6 => (i, v ⟨4, by decide⟩, v ⟨5, by decide⟩)
    | _ => (i, zeroDig, zeroDig)
  causal _ cs _ v₁ v₂ i hlt := by
    rcases i with ⟨iv, hilt⟩
    match iv, hilt with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ =>
      have h0 : v₁ ⟨0, by decide⟩ = v₂ ⟨0, by decide⟩ := hlt ⟨0, by decide⟩ (Fin.mk_lt_mk.mpr (by decide))
      have h1 : v₁ ⟨1, by decide⟩ = v₂ ⟨1, by decide⟩ := hlt ⟨1, by decide⟩ (Fin.mk_lt_mk.mpr (by decide))
      simp only [foldTower2Pts, h0, h1]
    | 3, _ =>
      have h2 : v₁ ⟨2, by decide⟩ = v₂ ⟨2, by decide⟩ := hlt ⟨2, by decide⟩ (Fin.mk_lt_mk.mpr (by decide))
      simp only [foldTower2Pts, h2]
    | 4, _ =>
      have h3 : v₁ ⟨3, by decide⟩ = v₂ ⟨3, by decide⟩ := hlt ⟨3, by decide⟩ (Fin.mk_lt_mk.mpr (by decide))
      simp only [foldTower2Pts, h3]
    | 5, _ =>
      have h3 : v₁ ⟨3, by decide⟩ = v₂ ⟨3, by decide⟩ := hlt ⟨3, by decide⟩ (Fin.mk_lt_mk.mpr (by decide))
      simp only [foldTower2Pts, h3]
    | 6, _ =>
      have h4 : v₁ ⟨4, by decide⟩ = v₂ ⟨4, by decide⟩ := hlt ⟨4, by decide⟩ (Fin.mk_lt_mk.mpr (by decide))
      have h5 : v₁ ⟨5, by decide⟩ = v₂ ⟨5, by decide⟩ := hlt ⟨5, by decide⟩ (Fin.mk_lt_mk.mpr (by decide))
      simp only [foldTower2Pts, h4, h5]
    | _ + 7, h => omega
  sep _ _ _ _ _ _ := rfl
  vis_pts _ _ _ _ i hi := by
    rcases i with ⟨iv, hilt⟩
    match iv, hilt with
    | 0, _ => rcases hi with h | h | h <;> cases h
    | 1, _ => rcases hi with h | h | h <;> cases h
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rcases hi with h | h | h <;> cases h
    | 5, _ => rcases hi with h | h | h <;> cases h
    | 6, _ => rfl
    | _ + 7, h => omega

/-- **Concrete `JCausalFSSpec` witness on `foldTower2Model`**: proves ALL leaf, node, chain, and
hidden-leaf obligations on the 2-tree fold-dependent model (where Tree 1 leaves read FS challenge `v 3`),
upgrading via `toPointCountSpec` to all six counting/ratio bounds! -/
noncomputable def foldTower2_interleaved_causalSpec
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (x : shieldS0.Tok → ℕ) (H : (Fin 7 × Dig × Dig) → Dig) :
    JCausalFSSpec (foldTower2Model rJ tJ rB tB) x H where
  kind i :=
    match i.val with
    | 0 | 1 | 4 | 5 => .leaf
    | 2 | 6 => .node
    | _ => .chain
  card_chain := by
    have hle : (univ.filter (fun i : Fin 7 =>
      (match i.val with | 0 | 1 | 4 | 5 => JPointClass.leaf | 2 | 6 => .node | _ => .chain) = .chain)).card ≤
      (univ : Finset (Fin 7)).card := Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_fin] at hle
    rw [jZKShape_counts.2.2.1]
    exact hle.trans (by decide)
  card_leaf := by
    have hle : (univ.filter (fun i : Fin 7 =>
      (match i.val with | 0 | 1 | 4 | 5 => JPointClass.leaf | 2 | 6 => .node | _ => .chain) = .leaf)).card ≤
      (univ : Finset (Fin 7)).card := Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_fin] at hle
    rw [jZKShape_counts.1]
    exact hle.trans (by decide)
  card_node := by
    have hle : (univ.filter (fun i : Fin 7 =>
      (match i.val with | 0 | 1 | 4 | 5 => JPointClass.leaf | 2 | 6 => .node | _ => .chain) = .node)).card ≤
      (univ : Finset (Fin 7)).card := Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_fin] at hle
    rw [jZKShape_counts.2.1]
    exact hle.trans (by decide)
  depFin _ := ∅
  hdepSub _ _ h := False.elim h
  mDep := 0
  hmDep := Nat.zero_le _
  hdepCard _ := Nat.le_refl 0
  hchain i hi := by
    rcases i with ⟨iv, hilt⟩
    change iv < 7 at hilt
    match iv, hilt with
    | 0, _ => cases hi
    | 1, _ => cases hi
    | 2, _ => cases hi
    | 3, _ =>
      refine ⟨(⟨2, by decide⟩ : Fin 7), fun q => q.2.1, fun _ => rfl, ?_⟩
      intro j hj s d
      rcases j with ⟨jv, hjlt⟩
      change jv < 7 at hjlt
      change jv < 3 at hj
      match jv, hjlt with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ =>
        simp only [foldTower2Model, foldTower2Pts, Function.update]
        split_ifs <;> rfl
      | _ + 3, _ => omega
    | 4, _ => cases hi
    | 5, _ => cases hi
    | 6, _ => cases hi
    | _ + 7, h => omega
  hleaf i hi := by
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := foldLeaves_ne
    rcases i with ⟨iv, hilt⟩
    change iv < 7 at hilt
    match iv, hilt with
    | 0, _ =>
      refine ⟨foldLeaf0, fun q => q.2.1, fun _ => rfl, ?_, fun _ _ => rfl⟩
      intro j hj _ _; change j.val < 0 at hj; omega
    | 1, _ =>
      refine ⟨foldLeaf1, fun q => q.2.1, fun _ => rfl, ?_, fun _ _ => rfl⟩
      intro j hj s d
      rcases j with ⟨jv, hjlt⟩
      change jv < 7 at hjlt
      change jv < 1 at hj
      match jv, hjlt with
      | 0, _ =>
        exact Prod.ext rfl (Prod.ext ((jFullSaltedSaltLens rJ tJ rB tB).get_set_ne s.1 d h01.symm) rfl)
      | _ + 1, _ => omega
    | 2, _ => cases hi
    | 3, _ => cases hi
    | 4, _ =>
      refine ⟨foldLeaf2, fun q => q.2.2, fun _ => rfl, ?_, fun _ _ => rfl⟩
      intro j hj s d
      rcases j with ⟨jv, hjlt⟩
      change jv < 7 at hjlt
      change jv < 4 at hj
      match jv, hjlt with
      | 0, _ =>
        exact Prod.ext rfl (Prod.ext ((jFullSaltedSaltLens rJ tJ rB tB).get_set_ne s.1 d h02.symm) rfl)
      | 1, _ =>
        exact Prod.ext rfl (Prod.ext ((jFullSaltedSaltLens rJ tJ rB tB).get_set_ne s.1 d h12.symm) rfl)
      | 2, _ => rfl
      | 3, _ => rfl
      | _ + 4, _ => omega
    | 5, _ =>
      refine ⟨foldLeaf3, fun q => q.2.2, fun _ => rfl, ?_, fun _ _ => rfl⟩
      intro j hj s d
      rcases j with ⟨jv, hjlt⟩
      change jv < 7 at hjlt
      change jv < 5 at hj
      match jv, hjlt with
      | 0, _ =>
        exact Prod.ext rfl (Prod.ext ((jFullSaltedSaltLens rJ tJ rB tB).get_set_ne s.1 d h03.symm) rfl)
      | 1, _ =>
        exact Prod.ext rfl (Prod.ext ((jFullSaltedSaltLens rJ tJ rB tB).get_set_ne s.1 d h13.symm) rfl)
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ =>
        exact Prod.ext rfl (Prod.ext rfl ((jFullSaltedSaltLens rJ tJ rB tB).get_set_ne s.1 d h23.symm))
      | _ + 5, _ => omega
    | 6, _ => cases hi
    | _ + 7, h => omega
  hnode i hi := by
    rcases i with ⟨iv, hilt⟩
    change iv < 7 at hilt
    match iv, hilt with
    | 0, _ => cases hi
    | 1, _ => cases hi
    | 2, _ =>
      refine ⟨(⟨0, by decide⟩ : Fin 7), (⟨1, by decide⟩ : Fin 7),
        fun h => absurd (congrArg Fin.val h) (by decide),
        fun q => q.2.1, fun q => q.2.2, fun _ => rfl, fun _ => rfl, ?_⟩
      intro j hj s d
      rcases j with ⟨jv, hjlt⟩
      change jv < 7 at hjlt
      change jv < 2 at hj
      match jv, hjlt with
      | 0, _ => rfl
      | 1, _ => rfl
      | _ + 2, _ => omega
    | 3, _ => cases hi
    | 4, _ => cases hi
    | 5, _ => cases hi
    | 6, _ =>
      refine ⟨(⟨4, by decide⟩ : Fin 7), (⟨5, by decide⟩ : Fin 7),
        fun h => absurd (congrArg Fin.val h) (by decide),
        fun q => q.2.1, fun q => q.2.2, fun _ => rfl, fun _ => rfl, ?_⟩
      intro j hj s d
      rcases j with ⟨jv, hjlt⟩
      change jv < 7 at hjlt
      change jv < 6 at hj
      match jv, hjlt with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ =>
        simp only [foldTower2Model, foldTower2Pts, Function.update]
        split_ifs <;> rfl
      | 3, _ =>
        simp only [foldTower2Model, foldTower2Pts, Function.update]
        split_ifs <;> rfl
      | 4, _ =>
        simp only [foldTower2Model, foldTower2Pts, Function.update]
        split_ifs <;> rfl
      | 5, _ =>
        simp only [foldTower2Model, foldTower2Pts, Function.update]
        split_ifs <;> rfl
      | _ + 6, _ => omega
    | _ + 7, h => omega
  hhidden v i hi := by
    rcases i with ⟨iv, hilt⟩
    change iv < 7 at hilt
    match iv, hilt with
    | 0, _ => exact ⟨rfl, foldLeaf0, fun q => q.2.1, fun _ => rfl, fun _ _ => rfl⟩
    | 1, _ => exact ⟨rfl, foldLeaf1, fun q => q.2.1, fun _ => rfl, fun _ _ => rfl⟩
    | 2, _ => exact absurd (Or.inl rfl) hi
    | 3, _ => exact absurd (Or.inr (Or.inl rfl)) hi
    | 4, _ => exact ⟨rfl, foldLeaf2, fun q => q.2.2, fun _ => rfl, fun _ _ => rfl⟩
    | 5, _ => exact ⟨rfl, foldLeaf3, fun q => q.2.2, fun _ => rfl, fun _ _ => rfl⟩
    | 6, _ => exact absurd (Or.inr (Or.inr rfl)) hi
    | _ + 7, h => omega

/-- **Discriminating negative control**: placing Tree 1's fold leaf `L₂(α)` (at index `2`) BEFORE
the FS chain challenge `c₀` (at index `6`, as in a monolithic all-leaves-before-chains ordering)
STRICTLY VIOLATES `FSModel.causal`! -/
theorem foldTower2_monolithic_not_causal
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    let monoPts : (Fin 7 → Dig) → Fin 7 → Fin 7 × Dig × Dig := fun v i =>
      match i.val with
      | 0 => (i, jLeafSalt cs foldLeaf0, zeroDig)
      | 1 => (i, jLeafSalt cs foldLeaf1, zeroDig)
      | 2 => (i, v ⟨6, by decide⟩, jLeafSalt cs foldLeaf2) -- fold leaf reading challenge at idx 6 > 2!
      | 3 => (i, v ⟨6, by decide⟩, jLeafSalt cs foldLeaf3)
      | 4 => (i, v ⟨0, by decide⟩, v ⟨1, by decide⟩)
      | 5 => (i, v ⟨2, by decide⟩, v ⟨3, by decide⟩)
      | _ => (i, v ⟨4, by decide⟩, zeroDig)
    ¬ (∀ (v₁ v₂ : Fin 7 → Dig) (i : Fin 7),
        (∀ j : Fin 7, j.val < i.val → v₁ j = v₂ j) → monoPts v₁ i = monoPts v₂ i) := by
  intro monoPts hcausal
  let d1 : Dig := ⟨List.replicate 32 1, by simp⟩
  have hne : zeroDig ≠ d1 := by
    intro h
    have h0 : (zeroDig.toList[0]?) = (d1.toList[0]?) := congrArg (fun d : Dig => d.toList[0]?) h
    simp [zeroDig, d1] at h0
  let v₁ : Fin 7 → Dig := fun _ => zeroDig
  let v₂ : Fin 7 → Dig := Function.update v₁ ⟨6, by decide⟩ d1
  have hlt : ∀ j : Fin 7, j.val < (⟨2, by decide⟩ : Fin 7).val → v₁ j = v₂ j := by
    intro j hj
    have hjne : j ≠ ⟨6, by decide⟩ := by
      intro he
      have hv : j.val = 6 := congrArg Fin.val he
      have hj2 : j.val < 2 := hj
      omega
    exact (Function.update_of_ne hjne d1 v₁).symm
  have heq := hcausal v₁ v₂ ⟨2, by decide⟩ hlt
  have hfst : (monoPts v₁ ⟨2, by decide⟩).2.1 = (monoPts v₂ ⟨2, by decide⟩).2.1 :=
    congrArg (fun q => q.2.1) heq
  simp [monoPts, v₁, v₂] at hfst
  exact hne hfst

/-! ## 7. Concrete Stage-Interleaved 194-Tree Fixture & Owned D103 Non-Vacuity Witness -/

/-- **Concrete Profile J Stage-Interleaved DAG fixture**:
verifies on `jStageInterleavedOrder` that:
1. All 194 trees (`121,702,206` nodes, `243,629,886` scheduled points) are accounted for exactly,
2. Within `jointSrc`, children are distinct and strictly precede `jTreeRoot (.inr .jointSrc)`,
3. `jTreeRoot (.inr .jointSrc)` strictly precedes post-`jointSrc` chain step `0`, which strictly
   precedes leaf `0` of `jointW2`, which strictly precedes `jTreeRoot (.inr .jointW2)`! -/
theorem j194Dag_stage_interleaved_fixture :
    let uSrc := jTreeRoot (.inr .jointSrc)
    let uW2 := jTreeRoot (.inr .jointW2)
    let c0 : JChainId :=
      jChainOfTree jStageTreeOrder jDefaultChainAlloc jDefaultChainAlloc_sum
        (.inr .jointSrc) ⟨0, jDefaultChainAlloc_pos _⟩
    let ord := jStageInterleavedOrder.order
    Fintype.card JTreeId = 194 ∧
    Fintype.card JNodeId = 121702206 ∧
    Fintype.card JScheduledPt = 243629886 ∧
    ord (embedLN (jNodeLeft uSrc)) ≠ ord (embedLN (jNodeRight uSrc)) ∧
    (ord (embedLN (jNodeLeft uSrc))).val < (ord (.inr (.inl uSrc))).val ∧
    (ord (.inr (.inl uSrc))).val < (ord (.inr (.inr c0))).val ∧
    (ord (.inr (.inr c0))).val < (ord (.inl ⟨.inr .jointW2, ⟨0, by decide⟩⟩)).val ∧
    (ord (.inl ⟨.inr .jointW2, ⟨0, by decide⟩⟩)).val < (ord (.inr (.inl uW2))).val := by
  dsimp only [jStageInterleavedOrder, jInterleavedOrder]
  refine ⟨jTreeId_card_eq.trans jTotalTrees_eq,
          jNodeId_card_eq.trans jZKShape_counts.2.1,
          jScheduledPt_card_eq.trans jZKShape_counts.2.2.2.1,
          fun h => jNodeLeft_ne_jNodeRight _ (embedLN_inj ((jInterleavedEquiv _ _ _).injective h)),
          jInterleavedEquiv_left_lt_node _ _ _ _,
          jInterleavedEquiv_root_lt_chain _ _ _ (.inr .jointSrc) ⟨0, jDefaultChainAlloc_pos _⟩,
          jInterleavedEquiv_chain_lt_later_leaf _ _ _ jStageTreeOrder_joint_rungs.1
            ⟨0, jDefaultChainAlloc_pos _⟩ ⟨0, by decide⟩,
          ?_⟩
  rw [jInterleavedEquiv_leaf_val, jInterleavedEquiv_node_val]
  dsimp only [jTreeRoot]
  have := two_le_jTreeLeaves (.inr .jointW2)
  omega

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises interleaved := interleaved = true
  honestAccepts interleaved :=
    let uSrc := jTreeRoot (.inr .jointSrc)
    let c0 : JChainId :=
      jChainOfTree jStageTreeOrder jDefaultChainAlloc jDefaultChainAlloc_sum
        (.inr .jointSrc) ⟨0, jDefaultChainAlloc_pos _⟩
    let ord := jStageInterleavedOrder.order
    (if interleaved then
      (ord (.inr (.inl uSrc))).val < (ord (.inr (.inr c0))).val ∧
      (ord (.inr (.inr c0))).val < (ord (.inl ⟨.inr .jointW2, ⟨0, by decide⟩⟩)).val
     else
      (ord (.inl ⟨.inr .jointW2, ⟨0, by decide⟩⟩)).val < (ord (.inr (.inr c0))).val) ∧
    Fintype.card JNodeId = jZKShape.nodes ∧
    Fintype.card JScheduledPt = jZKShape.pts

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl,
    ⟨⟨jInterleavedEquiv_root_lt_chain _ _ _ (.inr .jointSrc) ⟨0, jDefaultChainAlloc_pos _⟩,
      jInterleavedEquiv_chain_lt_later_leaf _ _ _ jStageTreeOrder_joint_rungs.1
        ⟨0, jDefaultChainAlloc_pos _⟩ ⟨0, by decide⟩⟩,
     jNodeId_card_eq,
     jScheduledPt_card_eq⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.J194TreeMerkleGraphBridge
