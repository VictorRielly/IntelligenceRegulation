/-
Relaxed chain freshness for the Profile J causal point specification: fresh, or always distinct.

`CausalFSCollisionBridge.JCausalFSSpec.hchain` asks that the value a chain point exposes is read by no earlier point.
The deployed run reads one transcript state twice (`WireRun.emitBlock`: a squeeze of a clone for `posTag`, and the
absorb of the block digest), so the later read has no fresh exposure (`JDagWitnessObstructions.no_fresh_exposure_of_fork`).
Freshness is used only to bound the collisions of a pair of points (`jCausalFSSpec_hpairs`). A pair whose two queries
are different for every coin draw and value vector has no collisions at all, so it needs no freshness. The two reads
of one state are such a pair: a squeeze input is 47 bytes and an absorb input at least 48 (`decodeLink`,
`ExecTranscript.lean`; the Rust tests `private_block/hash_domain_tests.rs`). Two reads that make the identical query
(block `k`'s end tag and block `k + 1`'s start tag) must be one point of the model.

**What is proved.**
* `JCausalFSSpecR`: `JCausalFSSpec` with `hchain` relaxed per earlier point to "does not read the exposed value, or its
  query always differs". `jCausalFSSpecR_hpairs` (the pair bound, re-proved), `jCausalFSSpecR_hdep`,
  `JCausalFSSpecR.toPointCountSpec`, and `jCausalFSSpec_toRelaxed` (the old specification implies the new one).
* `J194DagModelSpecR`: `J194DagModelSpec` with the same relaxation, `J194DagModelSpecR.toCausalFSSpecR`, and
  `j194DagModelSpec_toRelaxed`.
* Fixtures: the toy fork of `JDagWitnessObstructions` (no fresh exposure) meets the relaxed condition
  (`toyFork_relaxedExposure`); a fork whose two reads make the same query does not (`toySame_noRelaxedExposure`), and
  its pair collides on every draw, so the pair bound fails there (`toySame_hpairs_fails`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDagWitnessObstructions

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.RelaxedChainSpec

open scoped ENNReal BigOperators
open Classical
open Finset
open ZK60 ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.HonestShield
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ZKW16 (FSModel ZKShape)
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.Schedule hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JPointCountingBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.CausalFSCollisionBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.J194TreeMerkleGraphBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JDagWitnessObstructions hiding nonVacuitySpec nonVacuity

/-! ## 1. The pair bound when the two queries always differ -/

/-- Two point maps that never agree collide on no draw. -/
theorem distinct_coll_card {C Q : Type} [Fintype C] (P₁ P₂ : C → Q)
    [DecidablePred (fun s => P₁ s = P₂ s)] (hne : ∀ s, P₁ s ≠ P₂ s) (N : ℕ) :
    (univ.filter (fun s : C => P₁ s = P₂ s)).card * 2 ^ 256 ≤ N := by
  have h0 : univ.filter (fun s : C => P₁ s = P₂ s) = ∅ :=
    Finset.filter_false_of_mem fun s _ => hne s
  rw [h0, Finset.card_empty, Nat.zero_mul]
  exact Nat.zero_le N

/-! ## 2. The relaxed causal specification -/

/-- **`JCausalFSSpec` with relaxed chain freshness.** Every chain point `i` exposes some `v r`; each earlier point
`j < i` either does not read `v r`, or its query differs from point `i`'s for every draw. -/
structure JCausalFSSpecR {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out)
    (x : shieldS0.Tok → ℕ) (H : Q → Dig) where
  kind : Fin FM.k → JPointClass
  card_chain : (univ.filter (fun i => kind i = .chain)).card ≤ jZKShape.chain
  card_leaf : (univ.filter (fun i => kind i = .leaf)).card ≤ jZKShape.leaves
  card_node : (univ.filter (fun i => kind i = .node)).card ≤ jZKShape.nodes
  depFin : JFullSaltedCoins rJ tJ rB tB → Finset Q
  hdepSub : ∀ cs q, q ∈ FM.dep x cs → q ∈ depFin cs
  mDep : ℕ
  hmDep : 2 * mDep ≤ jZKShape.pts
  hdepCard : ∀ cs, (depFin cs).card ≤ mDep
  /-- Chain: exposes `v r`; each earlier point does not read `v r` or always queries elsewhere. -/
  hchain : ∀ i, kind i = .chain →
    ∃ (r : Fin FM.k) (g : Q → Dig),
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig), g (FM.pts x s.1 H s.2 i) = s.2 r) ∧
      (∀ j : Fin FM.k, j.val < i.val →
        (∀ (s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) (d : Dig),
          FM.pts x s.1 H (Function.update s.2 r d) j = FM.pts x s.1 H s.2 j) ∨
        (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig),
          FM.pts x s.1 H s.2 j ≠ FM.pts x s.1 H s.2 i))
  hleaf : ∀ i, kind i = .leaf →
    ∃ (ℓ : JLeafId) (g : Q → Dig),
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig),
        g (FM.pts x s.1 H s.2 i) = jLeafSalt s.1 ℓ) ∧
      (∀ j : Fin FM.k, j.val < i.val →
        ∀ (s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) (d : Dig),
          FM.pts x (jCoinsSetLeaf s.1 ℓ d) H s.2 j = FM.pts x s.1 H s.2 j) ∧
      (∀ cs d, depFin (jCoinsSetLeaf cs ℓ d) = depFin cs)
  hnode : ∀ i, kind i = .node →
    ∃ (r₁ r₂ : Fin FM.k) (_ : r₁ ≠ r₂) (g₁ g₂ : Q → Dig),
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig), g₁ (FM.pts x s.1 H s.2 i) = s.2 r₁) ∧
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig), g₂ (FM.pts x s.1 H s.2 i) = s.2 r₂) ∧
      (∀ j : Fin FM.k, j.val < i.val →
        ∀ (s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) (d : Dig),
          FM.pts x s.1 H (Function.update s.2 r₁ d) j = FM.pts x s.1 H s.2 j)
  hhidden : ∀ (v : Fin FM.k → Dig) (i : Fin FM.k), ¬ FM.vis v i →
    kind i = .leaf ∧
    ∃ (ℓ : JLeafId) (g : Q → Dig),
      (∀ cs, g (FM.pts x cs H v i) = jLeafSalt cs ℓ) ∧
      (∀ cs d, FM.out x (jCoinsSetLeaf cs ℓ d) v = FM.out x cs v)

section Relaxed

variable {Q Out : Type} [DecidableEq Q]
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  {FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out}
  {x : shieldS0.Tok → ℕ} {H : Q → Dig}

/-- **The pair bound from the relaxed specification**, for every pair `i < j`. -/
theorem jCausalFSSpecR_hpairs (S : JCausalFSSpecR FM x H) (i j : Fin FM.k) (hij : i.val < j.val) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
      FM.pts x s.1 H s.2 i = FM.pts x s.1 H s.2 j)).card * 2 ^ 256 ≤
      Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) := by
  cases hk : S.kind j with
  | chain =>
    obtain ⟨r, g, hg, hind⟩ := S.hchain j hk
    rcases hind i hij with hfresh | hdist
    · exact exposed1_coll_of_indep
        (fun s => FM.pts x s.1 H s.2 i) (fun s => FM.pts x s.1 H s.2 j) r g hg hfresh
    · have h0 : univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
          FM.pts x s.1 H s.2 i = FM.pts x s.1 H s.2 j) = ∅ :=
        Finset.filter_false_of_mem fun s _ => hdist s
      rw [h0, Finset.card_empty, Nat.zero_mul]
      exact Nat.zero_le _
  | leaf =>
    obtain ⟨ℓ, g, hg, hind, _⟩ := S.hleaf j hk
    exact jFullSalted_leaf_coll_of_indep rJ tJ rB tB ℓ
      (fun s => FM.pts x s.1 H s.2 i) (fun s => FM.pts x s.1 H s.2 j)
      g hg (hind i hij)
  | node =>
    obtain ⟨r₁, _, _, g₁, _, hg₁, _, hind⟩ := S.hnode j hk
    exact exposed1_coll_of_indep
      (fun s => FM.pts x s.1 H s.2 i) (fun s => FM.pts x s.1 H s.2 j)
      r₁ g₁ hg₁ (hind i hij)

/-- **The `dep`-hit bound from the relaxed specification** (as `jCausalFSSpec_hdep`: it uses the exposures only). -/
theorem jCausalFSSpecR_hdep (S : JCausalFSSpecR FM x H) (i : Fin FM.k) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
      FM.pts x s.1 H s.2 i ∈ FM.dep x s.1)).card * 2 ^ 256 ≤
      S.mDep * Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) := by
  have hsub :
      univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
        FM.pts x s.1 H s.2 i ∈ FM.dep x s.1) ⊆
      univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
        FM.pts x s.1 H s.2 i ∈ S.depFin s.1) := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact S.hdepSub s.1 _ hs
  refine (Nat.mul_le_mul_right (2 ^ 256) (Finset.card_le_card hsub)).trans ?_
  cases hk : S.kind i with
  | chain =>
    obtain ⟨r, g, hg, _⟩ := S.hchain i hk
    exact exposed1_dep_card (fun s => FM.pts x s.1 H s.2 i) r g hg S.depFin S.mDep S.hdepCard
  | leaf =>
    obtain ⟨ℓ, g, hg, _, hDepInv⟩ := S.hleaf i hk
    exact jFullSalted_leaf_dep_card rJ tJ rB tB ℓ S.mDep
      (fun s => FM.pts x s.1 H s.2 i) g hg S.depFin hDepInv S.hdepCard
  | node =>
    obtain ⟨r₁, _, _, g₁, _, hg₁, _, _⟩ := S.hnode i hk
    exact exposed1_dep_card (fun s => FM.pts x s.1 H s.2 i) r₁ g₁ hg₁ S.depFin S.mDep S.hdepCard

/-- **Upgrade `JCausalFSSpecR → JPointCountSpec`**. -/
noncomputable def JCausalFSSpecR.toPointCountSpec (S : JCausalFSSpecR FM x H) : JPointCountSpec FM x H where
  kind := S.kind
  card_chain := S.card_chain
  card_leaf := S.card_leaf
  card_node := S.card_node
  hchain i hk := by
    obtain ⟨r, g, hg, _⟩ := S.hchain i hk
    exact ⟨r, g, hg⟩
  hleaf i hk := by
    obtain ⟨ℓ, g, hg, _, _⟩ := S.hleaf i hk
    exact ⟨ℓ, g, hg⟩
  hnode i hk := by
    obtain ⟨r₁, r₂, hne, g₁, g₂, hg₁, hg₂, _⟩ := S.hnode i hk
    exact ⟨r₁, r₂, hne, g₁, g₂, hg₁, hg₂⟩
  hhidden := S.hhidden
  hpairs := jCausalFSSpecR_hpairs S
  mDep := S.mDep
  hmDep := S.hmDep
  hdep := jCausalFSSpecR_hdep S

/-- The old specification implies the relaxed one (take the "fresh" branch). -/
def jCausalFSSpec_toRelaxed (S : JCausalFSSpec FM x H) : JCausalFSSpecR FM x H where
  kind := S.kind
  card_chain := S.card_chain
  card_leaf := S.card_leaf
  card_node := S.card_node
  depFin := S.depFin
  hdepSub := S.hdepSub
  mDep := S.mDep
  hmDep := S.hmDep
  hdepCard := S.hdepCard
  hchain i hk := by
    obtain ⟨r, g, hg, hind⟩ := S.hchain i hk
    exact ⟨r, g, hg, fun j hj => Or.inl (hind j hj)⟩
  hleaf := S.hleaf
  hnode := S.hnode
  hhidden := S.hhidden

end Relaxed

/-! ## 3. The relaxed 194-tree DAG specification -/

/-! Local copies of three private counting lemmas of `J194TreeMerkleGraphBridge.lean`. -/

private theorem embedLNR_inj : Function.Injective embedLN := by
  intro a b hab
  cases a <;> cases b
  · exact congrArg Sum.inl (Sum.inl.inj hab)
  · cases hab
  · cases hab
  · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj hab))

private theorem sum3KindR_card_leaf {A B C N : Type} [Fintype A] [Fintype N]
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

private theorem sum3KindR_card_node {A B C N : Type} [Fintype B] [Fintype N]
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

private theorem sum3KindR_card_chain {A B C N : Type} [Fintype C] [Fintype N]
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


/-- **`J194DagModelSpec` with relaxed chain freshness** (same fields; `hchain` as in `JCausalFSSpecR`). -/
structure J194DagModelSpecR {Q Out : Type} [DecidableEq Q]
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
  hleaf : ∀ ℓ : JLeafId,
    ∃ g : Q → Dig,
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig),
        g (FM.pts x s.1 H s.2 (ord.orderK hk (.inl ℓ))) = jLeafSalt s.1 ℓ) ∧
      (∀ j : Fin FM.k, j.val < (ord.orderK hk (.inl ℓ)).val →
        ∀ (s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) (d : Dig),
          FM.pts x (jCoinsSetLeaf s.1 ℓ d) H s.2 j = FM.pts x s.1 H s.2 j) ∧
      (∀ cs d, depFin (jCoinsSetLeaf cs ℓ d) = depFin cs)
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
  /-- Every chain step exposes some `v r`; each earlier point does not read it or always queries elsewhere. -/
  hchain : ∀ c : JChainId,
    ∃ (r : Fin FM.k) (g : Q → Dig),
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig),
        g (FM.pts x s.1 H s.2 (ord.orderK hk (.inr (.inr c)))) = s.2 r) ∧
      (∀ j : Fin FM.k, j.val < (ord.orderK hk (.inr (.inr c))).val →
        (∀ (s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) (d : Dig),
          FM.pts x s.1 H (Function.update s.2 r d) j = FM.pts x s.1 H s.2 j) ∨
        (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig),
          FM.pts x s.1 H s.2 j ≠ FM.pts x s.1 H s.2 (ord.orderK hk (.inr (.inr c)))))
  hhidden : ∀ (v : Fin FM.k → Dig) (i : Fin FM.k), ¬ FM.vis v i →
    ∃ (ℓ : JLeafId) (g : Q → Dig),
      (ord.orderK hk).symm i = .inl ℓ ∧
      (∀ cs, g (FM.pts x cs H v i) = jLeafSalt cs ℓ) ∧
      (∀ cs d, FM.out x (jCoinsSetLeaf cs ℓ d) v = FM.out x cs v)

section RelaxedDag

variable {Q Out : Type} [DecidableEq Q]
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  {FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out}
  {hk : FM.k = jZKShape.pts} {ord : JScheduleOrder}
  {x : shieldS0.Tok → ℕ} {H : Q → Dig}

/-- **Upgrade `J194DagModelSpecR → JCausalFSSpecR`** (the proof of `J194DagModelSpec.toCausalFSSpec`). -/
noncomputable def J194DagModelSpecR.toCausalFSSpecR (D : J194DagModelSpecR FM hk ord x H) :
    JCausalFSSpecR FM x H where
  kind := sum3Kind (ord.orderK hk)
  card_chain := le_of_eq ((sum3KindR_card_chain (ord.orderK hk)).trans (Fintype.card_fin _))
  card_leaf := le_of_eq ((sum3KindR_card_leaf (ord.orderK hk)).trans jLeafId_card_eq)
  card_node := le_of_eq ((sum3KindR_card_node (ord.orderK hk)).trans jNodeId_card_eq)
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
          exact jNodeLeft_ne_jNodeRight u (embedLNR_inj ((ord.orderK hk).injective h))
        exact ⟨ord.orderK hk (embedLN (jNodeLeft u)), ord.orderK hk (embedLN (jNodeRight u)),
          hne, g₁, g₂, hg₁, hg₂, hind⟩
      | inr _ => simp only [sum3Kind, hs] at hi; cases hi
  hhidden v i hi := by
    obtain ⟨ℓ, g, hℓ, hg, hout⟩ := D.hhidden v i hi
    refine ⟨?_, ℓ, g, hg, hout⟩
    simp only [sum3Kind, hℓ]

/-- The old DAG specification implies the relaxed one. -/
def j194DagModelSpec_toRelaxed (D : J194DagModelSpec FM hk ord x H) : J194DagModelSpecR FM hk ord x H where
  depFin := D.depFin
  hdepSub := D.hdepSub
  mDep := D.mDep
  hmDep := D.hmDep
  hdepCard := D.hdepCard
  hleaf := D.hleaf
  hnode := D.hnode
  hchain c := by
    obtain ⟨r, g, hg, hind⟩ := D.hchain c
    exact ⟨r, g, hg, fun j hj => Or.inl (hind j hj)⟩
  hhidden := D.hhidden

end RelaxedDag

/-! ## 4. Fixtures -/

/-- **Fixture (format-separated fork).** In the toy fork, point `2` exposes `v 0`, which point `1` reads; but the two
queries carry different tags, so the relaxed condition holds for both earlier points. -/
theorem toyFork_relaxedExposure :
    ∃ (r : Fin 3) (g : Fin 3 × Dig → Dig), (∀ s, g (toyForkPts s 2) = s.2 r) ∧
      ∀ j : Fin 3, j.val < 2 →
        (∀ (s : Bool × (Fin 3 → Dig)) (d : Dig),
          toyForkPts (s.1, Function.update s.2 r d) j = toyForkPts s j) ∨
        (∀ s : Bool × (Fin 3 → Dig), toyForkPts s j ≠ toyForkPts s 2) := by
  refine ⟨0, Prod.snd, fun s => rfl, fun j _ => Or.inr fun s h => ?_⟩
  have h1 := congrArg Prod.fst h
  have hj : (toyForkPts s j).1 = j := by
    unfold toyForkPts
    split <;> rfl
  have h2 : (toyForkPts s 2).1 = 2 := rfl
  rw [hj, h2] at h1
  subst h1
  omega

/-- A fork whose two reads make the identical query (as block `k`'s end tag and block `k + 1`'s start tag do). -/
def toySamePts (s : Bool × (Fin 3 → Dig)) (i : Fin 3) : Fin 3 × Dig :=
  if i.val = 0 then (0, zeroDig) else (1, s.2 0)

/-- **Failure fixture (same query).** When the two reads make the same query, the relaxed condition fails: point `1`
reads the exposed value and always queries where point `2` does. Such reads must be one point of the model. -/
theorem toySame_noRelaxedExposure :
    ¬ ∃ (r : Fin 3) (g : Fin 3 × Dig → Dig), (∀ s, g (toySamePts s 2) = s.2 r) ∧
      ((∀ (s : Bool × (Fin 3 → Dig)) (d : Dig),
          toySamePts (s.1, Function.update s.2 r d) 1 = toySamePts s 1) ∨
        (∀ s : Bool × (Fin 3 → Dig), toySamePts s 1 ≠ toySamePts s 2)) := by
  rintro ⟨r, g, hg, hfresh | hdist⟩
  · refine no_fresh_exposure_of_fork (fun s => toySamePts s 1) (fun s => toySamePts s 2) 0
      (fun s s' h => ?_) ⟨(true, fun _ => zeroDig), obsOneDig, fun h => ?_⟩ ⟨r, g, hg, hfresh⟩
    · simp only [toySamePts, h]
    · have h2 := congrArg Prod.snd h
      simp only [toySamePts, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, Function.update_self] at h2
      exact obsOneDig_ne_zeroDig h2
  · exact hdist (true, fun _ => zeroDig) rfl

/-- **The pair bound fails for the same-query pair**: the two points collide on every draw, which has probability
`1`, far above `2^-256`. -/
theorem toySame_hpairs_fails :
    ¬ (univ.filter (fun s : Bool × (Fin 3 → Dig) => toySamePts s 1 = toySamePts s 2)).card * 2 ^ 256 ≤
      Fintype.card (Bool × (Fin 3 → Dig)) := by
  have hall : univ.filter (fun s : Bool × (Fin 3 → Dig) => toySamePts s 1 = toySamePts s 2) = univ :=
    Finset.filter_true_of_mem fun s _ => rfl
  rw [hall, Finset.card_univ]
  have hpos : 0 < Fintype.card (Bool × (Fin 3 → Dig)) := Fintype.card_pos
  intro h
  have h2 : Fintype.card (Bool × (Fin 3 → Dig)) * 2 ≤ Fintype.card (Bool × (Fin 3 → Dig)) * 2 ^ 256 :=
    Nat.mul_le_mul_left _ (by norm_num)
  omega

/-! ## 5. Non-vacuity -/

/-- The format-separated toy fork meets the relaxed chain condition (which the strict one refuses,
`toyFork_noFreshExposure`); the same-query fork does not (the conclusion discriminates). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = true ∧
    ¬ ∃ (r : Fin 3) (g : Fin 3 × Dig → Dig), (∀ s, g (toyForkPts s 2) = s.2 r) ∧
      ∀ (s : Bool × (Fin 3 → Dig)) (d : Dig), toyForkPts (s.1, Function.update s.2 r d) 1 = toyForkPts s 1
  honestAccepts _ :=
    (∃ (r : Fin 3) (g : Fin 3 × Dig → Dig), (∀ s, g (toyForkPts s 2) = s.2 r) ∧
      ∀ j : Fin 3, j.val < 2 →
        (∀ (s : Bool × (Fin 3 → Dig)) (d : Dig),
          toyForkPts (s.1, Function.update s.2 r d) j = toyForkPts s j) ∨
        (∀ s : Bool × (Fin 3 → Dig), toyForkPts s j ≠ toyForkPts s 2)) ∧
    ¬ ∃ (r : Fin 3) (g : Fin 3 × Dig → Dig), (∀ s, g (toySamePts s 2) = s.2 r) ∧
      ((∀ (s : Bool × (Fin 3 → Dig)) (d : Dig),
          toySamePts (s.1, Function.update s.2 r d) 1 = toySamePts s 1) ∨
        (∀ s : Bool × (Fin 3 → Dig), toySamePts s 1 ≠ toySamePts s 2))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, ⟨rfl, toyFork_noFreshExposure⟩, toyFork_relaxedExposure, toySame_noRelaxedExposure⟩

end ZK60.Lib.SegmentRun.JPrivacy.RelaxedChainSpec
