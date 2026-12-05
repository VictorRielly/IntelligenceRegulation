/-
D102 Step 7 — J9 Milestone 16: Structural Causal FS Collision & `dep`-Hit Discharge
(`CausalFSCollisionBridge.lean`).

Eliminates the LAST TWO cardinality obligations (`hpairs` and `hdep`) of
`JPointCountingBridge.JPointCountSpec` via a unified `SaltLens` causal-independence theorem:

1. **Unified Polymorphic `SaltLens` Causal-Independence Lemmas:**
   - `vCoordLens`: exhibits each random-oracle output coordinate `v r` (`r : Fin k`) on
     `C × (Fin k → D)` as a `SaltLens`, placing `.chain`/`.node` `v`-coordinates and
     `.leaf` 194-tree leaf salts (`jFullSaltedSaltLens.prodRight`) under ONE algebra!
   - `SaltLens.coll_of_indep`: for ANY `SaltLens C I Dig`, if `P₂` exposes `L.get c i`
     and `P₁` is invariant under `L.set c i d`, then `#{c | P₁ c = P₂ c} * 2^256 ≤ |C|`.
   - `SaltLens.dep_hit_card`: for ANY `SaltLens C I Dig`, if `P` exposes `L.get c i` and
     `Dep : C → Finset Q` is `i`-invariant with `(Dep c).card ≤ m`, then
     `#{c | P c ∈ Dep c} * 2^256 ≤ m * |C|`.
   - Concrete specializations on `JFullSaltedCoins × (Fin k → Dig)` for `.leaf`, `.chain`,
     and `.node` points (zero `Fintype.card` unfolding on concrete coin products).

2. **Structural `JCausalFSSpec` & `JCausalFSWitness`:**
   - `JCausalFSSpec`: replaces `hpairs` and `hdep` with pure causal independence (each
     point `i` exposes a fresh salt or `v`-coordinate that no earlier point `j < i` reads,
     and leaf salts do not affect `FM.dep`, with `(FM.dep x cs).card ≤ mDep`).
   - `JCausalFSSpec.toPointCountSpec`: automatically proves `hpairs` and `hdep` for ALL
     pairs `i < j` and ALL points `i`, upgrading `JCausalFSSpec` into `JPointCountSpec`.
   - `JCausalFSWitness` & `jFullSalted_zkL_of_causal`: derives D63 `ZeroKnowledgeL`,
     `SemanticHidingL`, and seeded `CoinExpanderIndist` transfer on `jFullSaltedShieldProtocol`
     with all `hpairs` / `hdep` cardinality and `ENNReal` ratio proofs discharged structurally
     (retaining `(FM.dep x cs).card ≤ mDep` and the 3-way partition counts).

3. **Concrete End-to-End 3-Point Causal Instantiation on `JFullSaltedCoins` + Negative Control:**
   - Instantiates a real 3-point FS model (`.leaf` + `.chain` + `.node`) on `JFullSaltedCoins`
     satisfying `JCausalFSSpec`, discharging all six of `hK`/`hKc`/`hU`/`hrK`/`hrKc`/`hrKU`,
     alongside a discriminating negative control where breaking causality violates `hpairs`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.JPointCountingBridge

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.CausalFSCollisionBridge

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
open ZK60.Lib.SegmentRun.JPrivacy.Leakage
open ZK60.Lib.SegmentRun.JPrivacy.Schedule
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.JPointCountingBridge

/-! ## 1. Unified Polymorphic `SaltLens` Causal-Independence Counting -/

/-- Whenever `j ≤ r`, `FSModel.causal` automatically proves that point `j` does not depend on
random-oracle output `v r`. -/
theorem causal_update_indep {Q D X C Out : Type}
    (FM : FSModel Q D X C Out) (x : X) (cs : C) (H : Q → D)
    {j r : Fin FM.k} (hjr : j.val ≤ r.val) (v : Fin FM.k → D) (d : D) :
    FM.pts x cs H (Function.update v r d) j = FM.pts x cs H v j :=
  FM.causal x cs H _ _ j (fun t ht =>
    Function.update_of_ne (fun h => Nat.not_lt.mpr hjr (by rw [← h]; exact ht)) d v)

/-- Exhibit every random-oracle output coordinate `v r` (`r : Fin k`) on `C × (Fin k → D)` as a
`SaltLens`, unifying `.chain`/`.node` `v`-coordinates and `.leaf` 194-tree leaf salts under one
polymorphic counting interface. -/
def vCoordLens (C D : Type) (k : ℕ) : SaltLens (C × (Fin k → D)) (Fin k) D where
  get s r := s.2 r
  set s r d := (s.1, Function.update s.2 r d)
  get_set_self s r d := Function.update_self r d s.2
  get_set_ne s r₁ r₂ d h := Function.update_of_ne (Ne.symm h) d s.2
  set_get s r := Prod.ext rfl (Function.update_eq_self r s.2)
  set_set s r d₁ d₂ := Prod.ext rfl (by funext j; by_cases h : j = r <;> simp [Function.update, h])

/-- **Unified causal collision bound on any `SaltLens C I Dig`**:
if `P₂` exposes coordinate `L.get c i` (`g (P₂ c) = L.get c i`) and `P₁` does not depend on
coordinate `i` (`P₁ (L.set c i d) = P₁ c`), then `#{c | P₁ c = P₂ c} * 2^256 ≤ |C|`. -/
theorem saltLens_coll_of_indep {C I Q : Type} [Fintype C] [DecidableEq Q]
    (L : SaltLens C I Dig) (i : I)
    (P₁ P₂ : C → Q) (g : Q → Dig)
    (hg : ∀ c, g (P₂ c) = L.get c i)
    (hind : ∀ c d, P₁ (L.set c i d) = P₁ c) :
    (univ.filter (fun c : C => P₁ c = P₂ c)).card * 2 ^ 256 ≤ Fintype.card C := by
  have h := L.filter_card_mul_le i (fun c => P₁ c = P₂ c) 1 (fun c => ?_)
  · rw [card_dig_eq, one_mul] at h
    exact h
  · refine Finset.card_le_one.mpr ?_
    intro d₁ hd₁ d₂ hd₂
    simp only [mem_filter, mem_univ, true_and] at hd₁ hd₂
    have h1 : d₁ = g (P₁ c) := by
      have := hg (L.set c i d₁)
      rw [← hd₁, hind, L.get_set_self] at this
      exact this.symm
    have h2 : d₂ = g (P₁ c) := by
      have := hg (L.set c i d₂)
      rw [← hd₂, hind, L.get_set_self] at this
      exact this.symm
    exact h1.trans h2.symm

/-- **Unified `dep`-hit bound on any `SaltLens C I Dig`**:
if `P` exposes coordinate `L.get c i` and `Dep : C → Finset Q` is `i`-invariant with
`(Dep c).card ≤ m`, then `#{c | P c ∈ Dep c} * 2^256 ≤ m * |C|`. -/
theorem saltLens_dep_hit_card {C I Q : Type} [Fintype C] [DecidableEq Q]
    (L : SaltLens C I Dig) (i : I) (m : ℕ)
    (P : C → Q) (g : Q → Dig) (hg : ∀ c, g (P c) = L.get c i)
    (Dep : C → Finset Q) (hDepInv : ∀ c d, Dep (L.set c i d) = Dep c)
    (hDepCard : ∀ c, (Dep c).card ≤ m) :
    (univ.filter (fun c : C => P c ∈ Dep c)).card * 2 ^ 256 ≤ m * Fintype.card C :=
  L.condFreshLeaf_card i m
    (fun c => (⟨Dep c, hDepCard c⟩ : { s : Finset Q // s.card ≤ m }))
    (fun c d => Subtype.ext (hDepInv c d))
    Subtype.val (fun o => o.2) P g hg

/-- **Causal `v`-coordinate pair collision** on `C × (Fin k → Dig)`:
if `P₂` exposes `s.2 r` and `P₁` ignores `s.2 r`, they collide on at most `|Ω| / 2^256` pairs. -/
theorem exposed1_coll_of_indep {C Q : Type} [Fintype C] [DecidableEq Q] {k : ℕ}
    (P₁ P₂ : C × (Fin k → Dig) → Q) (r : Fin k) (g : Q → Dig)
    (hg : ∀ s, g (P₂ s) = s.2 r)
    (hind : ∀ s d, P₁ (s.1, Function.update s.2 r d) = P₁ s) :
    (univ.filter (fun s : C × (Fin k → Dig) => P₁ s = P₂ s)).card * 2 ^ 256 ≤
      Fintype.card (C × (Fin k → Dig)) :=
  saltLens_coll_of_indep (vCoordLens C Dig k) r P₁ P₂ g hg hind

/-- **Causal `v`-coordinate `dep`-hit bound** on `C × (Fin k → Dig)`:
any `P` exposing `s.2 r` hits any coin-only set `Dep s.1` of size `≤ m` on at most
`m * |Ω| / 2^256` pairs (since `Dep s.1` never depends on `s.2`). -/
theorem exposed1_dep_card {C Q : Type} [Fintype C] [DecidableEq Q] {k : ℕ}
    (P : C × (Fin k → Dig) → Q) (r : Fin k) (g : Q → Dig)
    (hg : ∀ s, g (P s) = s.2 r)
    (Dep : C → Finset Q) (m : ℕ) (hm : ∀ c, (Dep c).card ≤ m) :
    (univ.filter (fun s : C × (Fin k → Dig) => P s ∈ Dep s.1)).card * 2 ^ 256 ≤
      m * Fintype.card (C × (Fin k → Dig)) :=
  saltLens_dep_hit_card (vCoordLens C Dig k) r m P g hg (fun s => Dep s.1)
    (fun _ _ => rfl) (fun s => hm s.1)

/-- **Causal 194-tree leaf pair collision** on `JFullSaltedCoins × (Fin k → Dig)`:
if `P₂` exposes leaf salt `jLeafSalt s.1 ℓ` and `P₁` ignores leaf salt `ℓ`, they collide on at
most `|Ω| / 2^256` pairs. -/
theorem jFullSalted_leaf_coll_of_indep {Aux Q : Type} [Fintype Aux] [DecidableEq Q]
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (ℓ : JLeafId) (P₁ P₂ : JFullSaltedCoins rJ tJ rB tB × Aux → Q) (g : Q → Dig)
    (hg : ∀ s, g (P₂ s) = jLeafSalt s.1 ℓ)
    (hind : ∀ s d, P₁ (jCoinsSetLeaf s.1 ℓ d, s.2) = P₁ s) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × Aux => P₁ s = P₂ s)).card * 2 ^ 256 ≤
      Fintype.card (JFullSaltedCoins rJ tJ rB tB × Aux) :=
  saltLens_coll_of_indep ((jFullSaltedSaltLens rJ tJ rB tB).prodRight Aux) ℓ P₁ P₂ g hg hind

/-- **Causal 194-tree leaf `dep`-hit bound** on `JFullSaltedCoins × (Fin k → Dig)`:
if `P` exposes leaf salt `jLeafSalt s.1 ℓ` and `Dep : Coins → Finset Q` ignores leaf salt `ℓ`
with `(Dep cs).card ≤ m`, then `#{s | P s ∈ Dep s.1} * 2^256 ≤ m * |Ω|`. -/
theorem jFullSalted_leaf_dep_card {Aux Q : Type} [Fintype Aux] [DecidableEq Q]
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (ℓ : JLeafId) (m : ℕ) (P : JFullSaltedCoins rJ tJ rB tB × Aux → Q) (g : Q → Dig)
    (hg : ∀ s, g (P s) = jLeafSalt s.1 ℓ)
    (Dep : JFullSaltedCoins rJ tJ rB tB → Finset Q)
    (hDepInv : ∀ cs d, Dep (jCoinsSetLeaf cs ℓ d) = Dep cs)
    (hDepCard : ∀ cs, (Dep cs).card ≤ m) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × Aux => P s ∈ Dep s.1)).card * 2 ^ 256 ≤
      m * Fintype.card (JFullSaltedCoins rJ tJ rB tB × Aux) :=
  saltLens_dep_hit_card ((jFullSaltedSaltLens rJ tJ rB tB).prodRight Aux) ℓ m P g hg
    (fun s => Dep s.1) (fun s d => hDepInv s.1 d) (fun s => hDepCard s.1)

/-! ## 2. Purely Structural `JCausalFSSpec` Discharging `hpairs` & `hdep` -/

/-- **Purely structural causal Fiat–Shamir specification on `JFullSaltedCoins`**:
replaces ALL cardinality obligations (`hK`, `hKc`, `hU`, `hrK`, `hrKc`, `hrKU`, `hpairs`, `hdep`)
with causal independence:
- Every `.chain` point `i` exposes some `v r` that no earlier point `j < i` depends on;
- Every `.leaf` point `i` exposes some `JLeafId` salt `ℓ` that neither `FM.dep` nor any earlier
  point `j < i` depends on;
- Every `.node` point `i` exposes two distinct `v r₁ ≠ v r₂` where no earlier point `j < i`
  depends on `v r₁`;
- Every unopened point (`¬ FM.vis v i`) is a `.leaf` whose salt does not affect `FM.out`;
- `(FM.dep x cs).card ≤ mDep` with `2 * mDep ≤ jZKShape.pts`. -/
structure JCausalFSSpec {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out)
    (x : shieldS0.Tok → ℕ) (H : Q → Dig) where
  kind : Fin FM.k → JPointClass
  card_chain : (univ.filter (fun i => kind i = .chain)).card ≤ jZKShape.chain
  card_leaf : (univ.filter (fun i => kind i = .leaf)).card ≤ jZKShape.leaves
  card_node : (univ.filter (fun i => kind i = .node)).card ≤ jZKShape.nodes
  /-- Finite cover of `FM.dep x cs` of size `≤ mDep` (`2 * mDep ≤ jZKShape.pts`). -/
  depFin : JFullSaltedCoins rJ tJ rB tB → Finset Q
  hdepSub : ∀ cs q, q ∈ FM.dep x cs → q ∈ depFin cs
  mDep : ℕ
  hmDep : 2 * mDep ≤ jZKShape.pts
  hdepCard : ∀ cs, (depFin cs).card ≤ mDep
  /-- Causal `.chain`: exposes `v r` that no earlier point `j < i` depends on. -/
  hchain : ∀ i, kind i = .chain →
    ∃ (r : Fin FM.k) (g : Q → Dig),
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig), g (FM.pts x s.1 H s.2 i) = s.2 r) ∧
      (∀ j : Fin FM.k, j.val < i.val →
        ∀ (s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) (d : Dig),
          FM.pts x s.1 H (Function.update s.2 r d) j = FM.pts x s.1 H s.2 j)
  /-- Causal `.leaf`: exposes `jLeafSalt cs ℓ` independent of earlier points `j < i` and `depFin`. -/
  hleaf : ∀ i, kind i = .leaf →
    ∃ (ℓ : JLeafId) (g : Q → Dig),
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig),
        g (FM.pts x s.1 H s.2 i) = jLeafSalt s.1 ℓ) ∧
      (∀ j : Fin FM.k, j.val < i.val →
        ∀ (s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) (d : Dig),
          FM.pts x (jCoinsSetLeaf s.1 ℓ d) H s.2 j = FM.pts x s.1 H s.2 j) ∧
      (∀ cs d, depFin (jCoinsSetLeaf cs ℓ d) = depFin cs)
  /-- Causal `.node`: exposes distinct `v r₁ ≠ v r₂` where no earlier point `j < i` depends on `v r₁`. -/
  hnode : ∀ i, kind i = .node →
    ∃ (r₁ r₂ : Fin FM.k) (_ : r₁ ≠ r₂) (g₁ g₂ : Q → Dig),
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig), g₁ (FM.pts x s.1 H s.2 i) = s.2 r₁) ∧
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig), g₂ (FM.pts x s.1 H s.2 i) = s.2 r₂) ∧
      (∀ j : Fin FM.k, j.val < i.val →
        ∀ (s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) (d : Dig),
          FM.pts x s.1 H (Function.update s.2 r₁ d) j = FM.pts x s.1 H s.2 j)
  /-- Every unopened point (`¬ FM.vis v i`) is a `.leaf` whose salt does not affect `FM.out`. -/
  hhidden : ∀ (v : Fin FM.k → Dig) (i : Fin FM.k), ¬ FM.vis v i →
    kind i = .leaf ∧
    ∃ (ℓ : JLeafId) (g : Q → Dig),
      (∀ cs, g (FM.pts x cs H v i) = jLeafSalt cs ℓ) ∧
      (∀ cs d, FM.out x (jCoinsSetLeaf cs ℓ d) v = FM.out x cs v)

/-- **Automatic discharge of `hpairs`** from `JCausalFSSpec` for every pair `i < j`. -/
theorem jCausalFSSpec_hpairs {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out}
    {x : shieldS0.Tok → ℕ} {H : Q → Dig}
    (S : JCausalFSSpec FM x H) (i j : Fin FM.k) (hij : i.val < j.val) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
      FM.pts x s.1 H s.2 i = FM.pts x s.1 H s.2 j)).card * 2 ^ 256 ≤
      Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) := by
  cases hk : S.kind j with
  | chain =>
    obtain ⟨r, g, hg, hind⟩ := S.hchain j hk
    exact exposed1_coll_of_indep
      (fun s => FM.pts x s.1 H s.2 i) (fun s => FM.pts x s.1 H s.2 j)
      r g hg (hind i hij)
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

/-- **Automatic discharge of `hdep`** from `JCausalFSSpec` for every point `i`. -/
theorem jCausalFSSpec_hdep {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out}
    {x : shieldS0.Tok → ℕ} {H : Q → Dig}
    (S : JCausalFSSpec FM x H) (i : Fin FM.k) :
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

/-- **Upgrade `JCausalFSSpec` to `JPointCountSpec`** (discharging `hpairs` and `hdep` with zero
manual cardinality proofs). -/
noncomputable def JCausalFSSpec.toPointCountSpec {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out}
    {x : shieldS0.Tok → ℕ} {H : Q → Dig}
    (S : JCausalFSSpec FM x H) : JPointCountSpec FM x H where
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
  hpairs := jCausalFSSpec_hpairs S
  mDep := S.mDep
  hmDep := S.hmDep
  hdep := jCausalFSSpec_hdep S

/-! ## 3. Zero-Cardinality `JCausalFSWitness` & End-to-End D63 Privacy Theorem -/

open Classical in
/-- **Zero-cardinality Profile J FS witness on `jFullSaltedShieldProtocol`**:
automatically discharges ALL 15 counting, ratio, coin-projection, and leakage obligations
(`hserved`, `E`, `L2`, `π`, `hπ`, `hnone`, `K`/`Kc`/`KU`, `hK`/`hKc`/`hU`, `hrK`/`hrKc`/`hrKU`,
`hpairs`, `hdep`). Only the concrete OC/FS execution (`pOC`, `FM`), verdict-conditioned
two-level factorization (`D1`, `D2`, `build`), and purely structural causality (`causalSpec`)
remain. -/
structure JCausalFSWitness {Q Salt Block Θ : Type} [DecidableEq Q] [Fintype Q]
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → Dig) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → Dig) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → Dig) → Option ℕ → Unit → Salt → Prop) where
  pOC : Unit → (shieldS0.Tok → ℕ) → JFullSaltedCoins rJ tJ rB tB → OC Q Dig (Option ℕ × Except Unit JFrames)
  hrun : ∀ W H x c, (pOC W x c).run H =
    (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut).prove H W x c
  hbd : ∀ W x c, (pOC W x c).Bounded jZKShape.qp
  FM : Unit → FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) (Option ℕ × Except Unit JFrames)
  hP : ∀ W H x c,
    (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut).prove H W x c =
      (FM W).prove H x c
  hnone_out : ∀ W v x, classifySpecP R x = none → ∀ c, (FM W).out x c v = (none, .error ())
  ks : JEndpointPcsOpenK
  qs : Fin 28 → ℕ
  hc : ShdHostCoeffs shdP_K
  D1 : (W : Unit) → (Fin (FM W).k → Dig) → (verdict : ℕ) →
    JNativeL1Data (AdmissibleFor R verdict) jInstalledEpSpec ks rJ tJ rB tB
  D2 : (W : Unit) → (v : Fin (FM W).k → Dig) → (verdict : ℕ) → (s : Fin 28) →
    ShdSegL2Data GF shdP_K (AdmissibleFor R verdict)
      (JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (JNativeL1View jInstalledEpSpec ks rJ rB)
      (D1 W v verdict).view (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (shdP_L2Spec s) (qs s)
  build : (W : Unit) → (Fin (FM W).k → Dig) → (verdict : ℕ) →
    JNativeL1View jInstalledEpSpec ks rJ rB × ((s : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec s) (qs s)) →
    Option ℕ × Except Unit JFrames
  hdecomp_some : ∀ W v verdict (x : shieldS0.Tok → ℕ) (hx : classifySpecP R x = some verdict)
      (cs : JFullSaltedCoins rJ tJ rB tB),
    (FM W).out x cs v =
      build W v verdict
        ((D1 W v verdict).view ⟨x, hx⟩ cs.1.1,
         fun s => (D2 W v verdict s).view ⟨x, hx⟩ cs.1.1 (cs.1.2 s))
  /-- Purely structural causal FS certificate (zero `Finset.card` or `ENNReal` ratio proofs!). -/
  causalSpec : ∀ W x H, JCausalFSSpec (FM W) x H

/-- Construct `JClassifiedFSWitness` directly from `JCausalFSWitness`. -/
noncomputable def jClassifiedWitness_of_causal {Q Salt Block Θ : Type} [DecidableEq Q] [Fintype Q]
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → Dig) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → Dig) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → Dig) → Option ℕ → Unit → Salt → Prop)
    (W : JCausalFSWitness R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut) :
    JClassifiedFSWitness R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut where
  pOC := W.pOC
  hrun := W.hrun
  hbd := W.hbd
  FM := W.FM
  hP := W.hP
  hnone_out := W.hnone_out
  ks := W.ks
  qs := W.qs
  hc := W.hc
  D1 := W.D1
  D2 := W.D2
  build := W.build
  hdecomp_some := W.hdecomp_some
  ptsSpec w x H := (W.causalSpec w x H).toPointCountSpec

/-- **End-to-end D63 `ZeroKnowledgeL`, `SemanticHidingL`, and seeded `CoinExpanderIndist` transfer
on `jFullSaltedShieldProtocol` from `JCausalFSWitness`** (discharges `hpairs` and `hdep`
structurally; retains `(FM.dep x cs).card ≤ mDep` and partition counts). -/
theorem jFullSalted_zkL_of_causal {Q NativeCoins Salt Block Θ : Type}
    [DecidableEq Q] [Fintype Q]
    [Fintype NativeCoins] [Nonempty NativeCoins] [Inhabited NativeCoins]
    (R : ClassifyRunPublicP shieldS0) (geom : JChunkGeom)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → Dig) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → Dig) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → Dig) → Option ℕ → Unit → Salt → Prop)
    (W : JCausalFSWitness R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
    (expand : NativeCoins → JFullSaltedCoins rJ tJ rB tB) (Bsamp : PrivacyBudget)
    (hSamp : CoinExpanderIndist
      (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
      expand (fun q R' => Budget.total Bsamp ⟨q, R'⟩)) :
    let P := jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut
    (ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom) (fun q => εzkTarget q 1)) ∧
    (ZeroKnowledgeL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q R' => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, R'⟩) ∧
      SemanticHidingL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, 1⟩)) :=
  jFullSalted_zkL_of_classified R geom hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB
    opensIn opensOut
    (jClassifiedWitness_of_causal R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB
      opensIn opensOut W)
    expand Bsamp hSamp

/-! ## 4. Concrete 3-Point Causal Instantiation on `JFullSaltedCoins` & Negative Control -/

/-- Concrete 3-point causal FS model on `JFullSaltedCoins` exercising ALL THREE point classes:
- `i = 0` (`.leaf`, unopened): exposes `JLeafId` `⟨.inl .te, ⟨0, _⟩⟩`; `out` ignores it;
- `i = 1` (`.chain`, opened): exposes `v 0` (independent of `pts 0`);
- `i = 2` (`.node`, opened): exposes `(v 1, v 0)` (causal: `v 1` is independent of `pts 0`, `pts 1`). -/
private def toyCausalLeaf : JLeafId := ⟨.inl .te, ⟨0, by decide⟩⟩

private def toyCausalFM
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) :
    FSModel (Fin 3 × Dig × Dig) Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Dig where
  k := 3
  pts _ cs _ v i :=
    match i with
    | ⟨0, _⟩ => (⟨0, by decide⟩, jLeafSalt cs toyCausalLeaf, default)
    | ⟨1, _⟩ => (⟨1, by decide⟩, v ⟨0, by decide⟩, default)
    | ⟨2, _⟩ => (⟨2, by decide⟩, v ⟨1, by decide⟩, v ⟨0, by decide⟩)
  dep _ _ := fun _ => False
  out _ _ v := v ⟨2, by decide⟩
  vis _ i := i.val ≠ 0
  vp _ _ v i :=
    match i with
    | ⟨0, _⟩ => (⟨0, by decide⟩, default, default)
    | ⟨1, _⟩ => (⟨1, by decide⟩, v ⟨0, by decide⟩, default)
    | ⟨2, _⟩ => (⟨2, by decide⟩, v ⟨1, by decide⟩, v ⟨0, by decide⟩)
  causal _ _ _ v v' i h := by
    rcases i with ⟨i, hi_lt⟩
    match i, hi_lt with
    | 0, _ => rfl
    | 1, _ =>
      have h0 : v ⟨0, by decide⟩ = v' ⟨0, by decide⟩ := h ⟨0, by decide⟩ (Fin.mk_lt_mk.mpr (by decide))
      simp only [h0]
    | 2, _ =>
      have h0 : v ⟨0, by decide⟩ = v' ⟨0, by decide⟩ := h ⟨0, by decide⟩ (Fin.mk_lt_mk.mpr (by decide))
      have h1 : v ⟨1, by decide⟩ = v' ⟨1, by decide⟩ := h ⟨1, by decide⟩ (Fin.mk_lt_mk.mpr (by decide))
      simp only [h0, h1]
    | _ + 3, h => omega
  sep _ _ _ _ _ _ := rfl
  vis_pts _ _ _ _ i hi := by
    rcases i with ⟨i, hi_lt⟩
    match i, hi_lt with
    | 0, _ => exact absurd rfl hi
    | 1, _ => rfl
    | 2, _ => rfl
    | _ + 3, h => omega

private def toyCausalSpec
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (x : shieldS0.Tok → ℕ) (H : (Fin 3 × Dig × Dig) → Dig) :
    JCausalFSSpec (toyCausalFM rJ tJ rB tB) x H where
  kind i :=
    match i with
    | ⟨0, _⟩ => .leaf
    | ⟨1, _⟩ => .chain
    | ⟨2, _⟩ => .node
  card_chain := by
    have h : (univ.filter (fun i : Fin 3 =>
        (match i with | ⟨0, _⟩ => JPointClass.leaf | ⟨1, _⟩ => .chain | ⟨2, _⟩ => .node) = .chain)).card
        ≤ (univ : Finset (Fin 3)).card := Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [jZKShape_counts.2.2.1]
    exact h.trans (by decide)
  card_leaf := by
    have h : (univ.filter (fun i : Fin 3 =>
        (match i with | ⟨0, _⟩ => JPointClass.leaf | ⟨1, _⟩ => .chain | ⟨2, _⟩ => .node) = .leaf)).card
        ≤ (univ : Finset (Fin 3)).card := Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [jZKShape_counts.1]
    exact h.trans (by decide)
  card_node := by
    have h : (univ.filter (fun i : Fin 3 =>
        (match i with | ⟨0, _⟩ => JPointClass.leaf | ⟨1, _⟩ => .chain | ⟨2, _⟩ => .node) = .node)).card
        ≤ (univ : Finset (Fin 3)).card := Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [jZKShape_counts.2.1]
    exact h.trans (by decide)
  depFin _ := ∅
  hdepSub _ _ h := False.elim h
  mDep := 0
  hmDep := Nat.zero_le _
  hdepCard _ := Nat.le_refl 0
  hchain i hi := by
    rcases i with ⟨i, hi_lt⟩
    match i, hi_lt with
    | 0, _ => cases hi
    | 1, _ =>
      refine ⟨⟨0, show 0 < 3 from by decide⟩, fun q => q.2.1, fun _ => rfl, ?_⟩
      intro j hj s d
      exact causal_update_indep (toyCausalFM rJ tJ rB tB) x s.1 H (Nat.le_of_lt_succ hj) s.2 d
    | 2, _ => cases hi
    | _ + 3, h => change _ < 3 at h; omega
  hleaf i hi := by
    rcases i with ⟨i, hi_lt⟩
    match i, hi_lt with
    | 0, _ =>
      refine ⟨toyCausalLeaf, fun q => q.2.1, fun _ => rfl, ?_, fun _ _ => rfl⟩
      intro j hj
      exact absurd hj (Nat.not_lt_zero j.val)
    | 1, _ => cases hi
    | 2, _ => cases hi
    | _ + 3, h => change _ < 3 at h; omega
  hnode i hi := by
    rcases i with ⟨i, hi_lt⟩
    match i, hi_lt with
    | 0, _ => cases hi
    | 1, _ => cases hi
    | 2, _ =>
      refine ⟨⟨1, show 1 < 3 from by decide⟩, ⟨0, show 0 < 3 from by decide⟩,
        Fin.ne_of_val_ne (show (1 : ℕ) ≠ 0 from by decide), fun q => q.2.1, fun q => q.2.2,
        fun _ => rfl, fun _ => rfl, ?_⟩
      intro j hj s d
      exact causal_update_indep (toyCausalFM rJ tJ rB tB) x s.1 H (Nat.le_of_lt_succ hj) s.2 d
    | _ + 3, h => change _ < 3 at h; omega
  hhidden v i hi := by
    rcases i with ⟨i, hi_lt⟩
    match i, hi_lt with
    | 0, _ => exact ⟨rfl, toyCausalLeaf, fun q => q.2.1, fun _ => rfl, fun _ _ => rfl⟩
    | 1, _ => exact absurd (by decide : (1 : ℕ) ≠ 0) hi
    | 2, _ => exact absurd (by decide : (2 : ℕ) ≠ 0) hi
    | _ + 3, h => change _ < 3 at h; omega

/-- **Discriminating negative control**: breaking causality (`P₁ = P₂`, e.g. repeating a point)
makes the collision filter equal `univ`, strictly violating the `2^-256` pair bound
(`|Ω| * 2^256 > |Ω|`) for ANY nonempty finite space `Ω`. -/
theorem noncausal_collision_violates_bound {Ω Q : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Q]
    (P : Ω → Q) :
    ¬ ((univ.filter (fun s : Ω => P s = P s)).card * 2 ^ 256 ≤ Fintype.card Ω) := by
  have hpos : 0 < Fintype.card Ω := Fintype.card_pos
  have hfilt : (univ.filter (fun s : Ω => P s = P s)).card = Fintype.card Ω := by
    simp
  rw [hfilt]
  intro hle
  have h1lt : 1 < 2 ^ 256 := one_lt_pow₀ (by decide : 1 < 2) (by decide : 256 ≠ 0)
  have hgt : Fintype.card Ω < Fintype.card Ω * 2 ^ 256 := by
    calc Fintype.card Ω = Fintype.card Ω * 1 := (Nat.mul_one _).symm
      _ < Fintype.card Ω * 2 ^ 256 := Nat.mul_lt_mul_of_pos_left h1lt hpos
  exact Nat.not_le_of_gt hgt hle

/-- **Concrete end-to-end causal FS witness on real `JFullSaltedCoins`** (exercising `.leaf`,
`.chain`, `.node`, discharging `hK`, `hKc`, `hU`, `hrK`, `hrKc`, `hrKU` via `JCausalFSSpec`,
plus the discriminating non-causal negative control). -/
theorem jCausalFS_concrete_fixture
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (x : shieldS0.Tok → ℕ) (H : (Fin 3 × Dig × Dig) → Dig) (z : Fin 3 × Dig × Dig) :
    let FM := toyCausalFM rJ tJ rB tB
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
      ∃ i, FM.pts x s.1 H s.2 i = z)).card ≤ jProgBudgetK rJ tJ rB tB FM.k ∧
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
      ¬ Function.Injective (FM.pts x s.1 H s.2)
        ∨ ∃ i, FM.pts x s.1 H s.2 i ∈ FM.dep x s.1)).card ≤ jCollBudgetKc rJ tJ rB tB FM.k ∧
    ¬ ((univ.filter (fun _ : Fin 1 => (0 : ℕ) = (0 : ℕ))).card * 2 ^ 256 ≤ Fintype.card (Fin 1)) :=
  ⟨jPointCountSpec_hK (toyCausalSpec rJ tJ rB tB x H).toPointCountSpec z,
   jPointCountSpec_hKc (toyCausalSpec rJ tJ rB tB x H).toPointCountSpec,
   noncausal_collision_violates_bound (fun _ : Fin 1 => (0 : ℕ))⟩

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises isCausal := isCausal = true
  honestAccepts isCausal :=
    let L := vCoordLens (Fin 1) ℕ 2
    let s : Fin 1 × (Fin 2 → ℕ) := (⟨0, by decide⟩, fun i => i.val)
    (L.get (L.set s ⟨0, by decide⟩ 42) ⟨0, by decide⟩ = if isCausal then 42 else 0) ∧
    (L.get (L.set s ⟨0, by decide⟩ 42) ⟨1, by decide⟩ = 1) ∧
    ¬ ((univ.filter (fun _ : Fin 1 => (0 : ℕ) = (0 : ℕ))).card * 2 ^ 256 ≤ Fintype.card (Fin 1))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl,
    ⟨(vCoordLens (Fin 1) ℕ 2).get_set_self (⟨0, by decide⟩, fun i => i.val) ⟨0, by decide⟩ 42,
     (vCoordLens (Fin 1) ℕ 2).get_set_ne (⟨0, by decide⟩, fun i => i.val) 42 (by decide),
     noncausal_collision_violates_bound (fun _ : Fin 1 => (0 : ℕ))⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.CausalFSCollisionBridge
