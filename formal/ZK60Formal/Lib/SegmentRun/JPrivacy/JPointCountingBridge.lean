/-
D102 Step 7 — J9 Milestone 15: Automatic Discharge of `hK`, `hKc`, `hU`, `hrK`, `hrKc`, `hrKU`
on `JFullSaltedCoins` & `jFullSaltedShieldProtocol` via Point Classification (`JClassifiedFSWitness`).

Eliminates ALL SIX raw counting/ratio obligations (`K`, `Kc`, `KU`, `hK`, `hKc`, `hU`, `hrK`,
`hrKc`, `hrKU`) plus `hserved`, `π`, `hπ`, and `hnone` of `ShieldProtocolBridge.JVerdictNativeFSWitness`
for `jFullSaltedShieldProtocol`:

1. **Polymorphic 256-bit `exposed1_card` & Exact-Divisor `ENNReal` Ratio Identities:**
   - `exposed1_card`: any point exposing a single `v`-coordinate `v j` hits any fixed query `z` on
     at most `|C × D^k| / |D|` pairs (complementing `HonestShieldZKCount.exposed2_card` at `|D|^2`
     and `FullSaltedCoinsCountBridge.jFullSalted_freshLeaf_card` at `2^256`).
   - `jShape_ratio_K`, `jShape_ratio_Kc`, `jShape_ratio_KU`: for ANY `N` with `2^512 ∣ N` and `N ≠ 0`,
     the exact integer budgets
     - `K := (Z.chain + Z.leaves) * (N / 2^256) + Z.nodes * (N / 2^512)`
     - `Kc := (Z.pts * Z.pts) * (N / 2^256)`
     - `KU := Z.leaves * (M / 2^256)`
     satisfy exact `ENNReal` equalities `K / N = Z.δprog`, `Kc / N = Z.εcoll`, and `KU / M = Z.δhid`.
   - Polymorphic in `N`/`M` so Lean never unfolds `Fintype.card (JFullSaltedCoins ...)`.

2. **Structural Point Classification (`JPointClass`, `JPointCountSpec`):**
   Classifies each programmed point `i : Fin FM.k` into `.chain` (exposing `v j`), `.leaf`
   (exposing a `JLeafId` salt via `jLeafSalt`), or `.node` (exposing two distinct `v`-coordinates
   `j₁ ≠ j₂`), with counts bounded by `jZKShape.chain`, `jZKShape.leaves`, `jZKShape.nodes`
   (automatically implying `FM.k ≤ jZKShape.pts`):
   - `jPointCountSpec_hK` & `jPointCountSpec_hrK`: discharges `hK` and `hrK` against `jZKShape.δprog`,
   - `jPointCountSpec_hKc` & `jPointCountSpec_hrKc`: discharges `hKc` and `hrKc` against `jZKShape.εcoll`,
   - `jPointCountSpec_hU` & `jPointCountSpec_hrKU`: discharges `hU` and `hrKU` against `jZKShape.δhid`,
   using `jFullSalted_freshLeaf_card`, `exposed1_card`, `HonestShieldZKCount.exposed2_card`,
   `jFullSalted_condFreshLeaf_card`, and `jFullSalted_h512`.

3. **Streamlined `JClassifiedFSWitness` & End-to-End D63 Privacy on `jFullSaltedShieldProtocol`:**
   - `jVerdictWitness_of_classified`: constructs a complete `JVerdictNativeFSWitness` on
     `jFullSaltedShieldProtocol` automatically discharging `hserved`, `π := Prod.fst`, `hπ`, `hnone`,
     `K`/`Kc`/`KU`, `hK`/`hKc`/`hU`, and `hrK`/`hrKc`/`hrKU`!
   - `jFullSalted_zkL_of_classified`: directly derives D63 `ZeroKnowledgeL`, `SemanticHidingL`, and
     seeded `CoinExpanderIndist` transfer on `jFullSaltedShieldProtocol` from `JClassifiedFSWitness`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.JPointCountingBridge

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

/-! ## 1. Polymorphic 256-Bit `exposed1_card` & Exact-Divisor `ENNReal` Ratios -/

/-- **256-bit `v`-coordinate freshness (`exposed1_card`)**: any point exposing a single
random-oracle output coordinate `s.2 j` hits any fixed query `z` on at most `|C × D^k| / |D|`
pairs. Complements `HonestShieldZKCount.exposed2_card` (`|D|^2`) and `SaltLens.freshLeaf_card`. -/
theorem exposed1_card {C D Q : Type} [Fintype C] [Fintype D] [DecidableEq Q] {k : ℕ}
    (P : C × (Fin k → D) → Q) (j : Fin k) (g : Q → D)
    (hg : ∀ s, g (P s) = s.2 j) (z : Q) :
    Fintype.card D * (univ.filter (fun s : C × (Fin k → D) => P s = z)).card
      ≤ Fintype.card (C × (Fin k → D)) := by
  have hfib : ∀ s ∈ univ.filter (fun s : C × (Fin k → D) => P s = z), s.2 j = g z := by
    intro s hs; rw [← hg s, (mem_filter.mp hs).2]
  have hcard : ((univ : Finset D) ×ˢ univ.filter (fun s : C × (Fin k → D) => P s = z)).card
      ≤ (univ : Finset (C × (Fin k → D))).card := by
    refine Finset.card_le_card_of_injOn
      (fun p : D × (C × (Fin k → D)) => (p.2.1, Function.update p.2.2 j p.1))
      (fun _ _ => mem_univ _) ?_
    intro p hp p' hp' heq
    have hp2 := (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2
    have hp2' := (Finset.mem_product.mp (Finset.mem_coe.mp hp')).2
    have h1 : p.2.1 = p'.2.1 := (Prod.mk.inj heq).1
    have h2 : Function.update p.2.2 j p.1 = Function.update p'.2.2 j p'.1 := (Prod.mk.inj heq).2
    have hd : p.1 = p'.1 := by
      have h := congrFun h2 j
      rwa [Function.update_self, Function.update_self] at h
    have hv : p.2.2 = p'.2.2 := by
      funext i
      by_cases hi : i = j
      · rw [hi, hfib p.2 hp2, hfib p'.2 hp2']
      · have h := congrFun h2 i
        rwa [Function.update_of_ne hi, Function.update_of_ne hi] at h
    exact Prod.ext hd (Prod.ext h1 hv)
  rwa [Finset.card_product, Finset.card_univ, Finset.card_univ] at hcard

/-- Exact quotient bound: if `a * d ≤ N` (with `0 < d`), then `a ≤ N / d`. -/
theorem le_div_of_mul_le_pos {a d N : ℕ} (hd : 0 < d) (h : a * d ≤ N) : a ≤ N / d :=
  (Nat.le_div_iff_mul_le hd).mpr h

/-- Exact `ENNReal` ratio when `2 ^ e ∣ N` and `N ≠ 0`:
`((m * (N / 2 ^ e) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) = (m : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ e`. -/
theorem ennreal_exact_div_pow2 {m e N : ℕ} (hN : N ≠ 0) (hdvd : 2 ^ e ∣ N) :
    ((m * (N / 2 ^ e) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) = (m : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ e := by
  obtain ⟨q, hq⟩ := hdvd
  have h2pos : 0 < 2 ^ e := Nat.pos_of_ne_zero (by positivity)
  have hdiv : N / 2 ^ e = q := by
    rw [hq, Nat.mul_div_cancel_left q h2pos]
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hN hq
  have hqCast0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hqTop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have h2Cast0 : ((2 : ℝ≥0∞) ^ e) ≠ 0 := by positivity
  have h2Top : ((2 : ℝ≥0∞) ^ e) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [hdiv, hq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl h2Cast0) (Or.inl h2Top)]
  calc (m : ℝ≥0∞) * (q : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ e)⁻¹ * (q : ℝ≥0∞)⁻¹)
      = (m : ℝ≥0∞) * ((q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹) * ((2 : ℝ≥0∞) ^ e)⁻¹ := by ring
    _ = (m : ℝ≥0∞) * 1 * ((2 : ℝ≥0∞) ^ e)⁻¹ := by rw [ENNReal.mul_inv_cancel hqCast0 hqTop]
    _ = (m : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ e := by rw [mul_one, ENNReal.inv_pow]

/-- Exact `δprog` ratio identity for any `Z : ZKShape` and `N ≠ 0` divisible by `2 ^ 512`. -/
theorem jShape_ratio_K (Z : ZKShape) {N : ℕ} (hN : N ≠ 0) (h512 : 2 ^ 512 ∣ N) :
    (((Z.chain + Z.leaves) * (N / 2 ^ 256) + Z.nodes * (N / 2 ^ 512) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) =
      Z.δprog := by
  have h256 : 2 ^ 256 ∣ N := dvd_trans (pow_dvd_pow 2 (by decide : 256 ≤ 512)) h512
  rw [Nat.cast_add, ENNReal.add_div, ennreal_exact_div_pow2 hN h256, ennreal_exact_div_pow2 hN h512]
  rfl

/-- Exact `εcoll` ratio identity for any `Z : ZKShape` and `N ≠ 0` divisible by `2 ^ 256`. -/
theorem jShape_ratio_Kc (Z : ZKShape) {N : ℕ} (hN : N ≠ 0) (h256 : 2 ^ 256 ∣ N) :
    (((Z.pts * Z.pts) * (N / 2 ^ 256) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) = Z.εcoll := by
  rw [ennreal_exact_div_pow2 hN h256]
  rfl

/-- Exact `δhid` ratio identity for any `Z : ZKShape` and `M ≠ 0` divisible by `2 ^ 256`. -/
theorem jShape_ratio_KU (Z : ZKShape) {M : ℕ} (hM : M ≠ 0) (h256 : 2 ^ 256 ∣ M) :
    ((Z.leaves * (M / 2 ^ 256) : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞) = Z.δhid := by
  rw [ennreal_exact_div_pow2 hM h256]
  rfl

/-! ## 2. Structural Point Classification (`JPointClass`, `JPointCountSpec`) -/

/-- Cryptographic freshness class of a programmed point in a Profile J `FSModel`:
- `.chain`: transcript chain absorb/squeeze exposing one prior `v`-coordinate (`2^-256`),
- `.leaf`: salted Merkle leaf exposing a `JLeafId` salt in `JFullSaltedCoins` (`2^-256`),
- `.node`: internal Merkle node exposing two distinct `v`-coordinates (`2^-512`). -/
inductive JPointClass
  | chain
  | leaf
  | node
  deriving DecidableEq, Repr

/-- **Structural point-classification certificate** on `(FM, x, H)` over `JFullSaltedCoins`
(zero raw `K`/`Kc`/`KU` or ratio obligations): classifies every programmed point into
`.chain`/`.leaf`/`.node` within `jZKShape` counts and records per-point coordinate exposure,
unopened-leaf invariance, and pairwise/dep 256-bit collision bounds. -/
structure JPointCountSpec {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out)
    (x : shieldS0.Tok → ℕ) (H : Q → Dig) where
  kind : Fin FM.k → JPointClass
  card_chain : (univ.filter (fun i => kind i = .chain)).card ≤ jZKShape.chain
  card_leaf : (univ.filter (fun i => kind i = .leaf)).card ≤ jZKShape.leaves
  card_node : (univ.filter (fun i => kind i = .node)).card ≤ jZKShape.nodes
  /-- Every `.chain` point exposes one `v`-coordinate (`2^-256` fresh). -/
  hchain : ∀ i, kind i = .chain →
    ∃ (j : Fin FM.k) (g : Q → Dig), ∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig),
      g (FM.pts x s.1 H s.2 i) = s.2 j
  /-- Every `.leaf` point exposes one of the 121,702,400 `JLeafId` salts (`2^-256` fresh). -/
  hleaf : ∀ i, kind i = .leaf →
    ∃ (ℓ : JLeafId) (g : Q → Dig), ∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig),
      g (FM.pts x s.1 H s.2 i) = jLeafSalt s.1 ℓ
  /-- Every `.node` point exposes two distinct `v`-coordinates (`2^-512` fresh). -/
  hnode : ∀ i, kind i = .node →
    ∃ (j₁ j₂ : Fin FM.k) (_ : j₁ ≠ j₂) (g₁ g₂ : Q → Dig),
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig), g₁ (FM.pts x s.1 H s.2 i) = s.2 j₁) ∧
      (∀ s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig), g₂ (FM.pts x s.1 H s.2 i) = s.2 j₂)
  /-- Every unopened point (`¬ FM.vis v i`) is a `.leaf` whose salt does not affect `FM.out`. -/
  hhidden : ∀ (v : Fin FM.k → Dig) (i : Fin FM.k), ¬ FM.vis v i →
    kind i = .leaf ∧
    ∃ (ℓ : JLeafId) (g : Q → Dig),
      (∀ cs, g (FM.pts x cs H v i) = jLeafSalt cs ℓ) ∧
      (∀ cs d, FM.out x (jCoinsSetLeaf cs ℓ d) v = FM.out x cs v)
  /-- Per-pair collision bound (`2^-256` for every pair `i < j`; discharged by `SaltLens.collPair_card`,
  `coll_pair_causal_exposed_card`, `coll_pair_diff_exposed_card`, or disjoint domain tags). -/
  hpairs : ∀ i j : Fin FM.k, i.val < j.val →
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
      FM.pts x s.1 H s.2 i = FM.pts x s.1 H s.2 j)).card * 2 ^ 256 ≤
      Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig))
  /-- Per-point `dep`-hit budget (`mDep` independent 256-bit hits per point, `2 * mDep ≤ jZKShape.pts`). -/
  mDep : ℕ
  hmDep : 2 * mDep ≤ jZKShape.pts
  hdep : ∀ i : Fin FM.k,
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
      FM.pts x s.1 H s.2 i ∈ FM.dep x s.1)).card * 2 ^ 256 ≤
      mDep * Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig))

private theorem dvd_512_prod_left {A B : Type} [Fintype A] [Fintype B]
    (h : 2 ^ 512 ∣ Fintype.card A) : 2 ^ 512 ∣ Fintype.card (A × B) := by
  rw [Fintype.card_prod]
  exact dvd_mul_of_dvd_left h _

private theorem card_ne_zero_of_nonempty {A : Type} [Fintype A] [Nonempty A] :
    Fintype.card A ≠ 0 :=
  Nat.pos_iff_ne_zero.mp Fintype.card_pos

/-- Automatic point-count cap `FM.k ≤ jZKShape.pts` from the 3-way partition `kind`. -/
theorem JPointCountSpec.k_le_pts {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out}
    {x : shieldS0.Tok → ℕ} {H : Q → Dig}
    (S : JPointCountSpec FM x H) :
    FM.k ≤ jZKShape.pts := by
  have hpart : (univ : Finset (Fin FM.k)).card ≤
      (univ.filter (fun i => S.kind i = .chain)).card +
      (univ.filter (fun i => S.kind i = .leaf)).card +
      (univ.filter (fun i => S.kind i = .node)).card := by
    have hsub : (univ : Finset (Fin FM.k)) ⊆
        (univ.filter (fun i => S.kind i = .chain)) ∪
        ((univ.filter (fun i => S.kind i = .leaf)) ∪
         (univ.filter (fun i => S.kind i = .node))) := by
      intro i _
      cases hk : S.kind i <;> simp [hk]
    calc (univ : Finset (Fin FM.k)).card
        ≤ ((univ.filter (fun i => S.kind i = .chain)) ∪
            ((univ.filter (fun i => S.kind i = .leaf)) ∪
             (univ.filter (fun i => S.kind i = .node)))).card := Finset.card_le_card hsub
      _ ≤ (univ.filter (fun i => S.kind i = .chain)).card +
            ((univ.filter (fun i => S.kind i = .leaf)) ∪
             (univ.filter (fun i => S.kind i = .node))).card := Finset.card_union_le _ _
      _ ≤ (univ.filter (fun i => S.kind i = .chain)).card +
            ((univ.filter (fun i => S.kind i = .leaf)).card +
             (univ.filter (fun i => S.kind i = .node)).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = _ := by omega
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hpts : jZKShape.pts = jZKShape.leaves + jZKShape.nodes + jZKShape.chain := rfl
  have h1 := S.card_chain
  have h2 := S.card_leaf
  have h3 := S.card_node
  omega

/-- Exact natural-number `K` budget matching `jZKShape.δprog`. -/
noncomputable def jProgBudgetK
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (k : ℕ) : ℕ :=
  let N := Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin k → Dig))
  (jZKShape.chain + jZKShape.leaves) * (N / 2 ^ 256) + jZKShape.nodes * (N / 2 ^ 512)

/-- Exact natural-number `Kc` budget matching `jZKShape.εcoll`. -/
noncomputable def jCollBudgetKc
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (k : ℕ) : ℕ :=
  let N := Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin k → Dig))
  (jZKShape.pts * jZKShape.pts) * (N / 2 ^ 256)

/-- Exact natural-number `KU` budget matching `jZKShape.δhid`. -/
noncomputable def jHidBudgetKU
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) : ℕ :=
  let M := Fintype.card (JFullSaltedCoins rJ tJ rB tB)
  jZKShape.leaves * (M / 2 ^ 256)

/-- **Automatic discharge of `hK`** from `JPointCountSpec`. -/
theorem jPointCountSpec_hK {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out}
    {x : shieldS0.Tok → ℕ} {H : Q → Dig}
    (S : JPointCountSpec FM x H) (z : Q) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
      ∃ i, FM.pts x s.1 H s.2 i = z)).card ≤ jProgBudgetK rJ tJ rB tB FM.k := by
  let Ω := JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)
  let N := Fintype.card Ω
  have hsub : univ.filter (fun s : Ω => ∃ i, FM.pts x s.1 H s.2 i = z) ⊆
      (univ : Finset (Fin FM.k)).biUnion (fun i => univ.filter (fun s : Ω => FM.pts x s.1 H s.2 i = z)) := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hs ⊢
    exact hs
  have hbi : (univ.filter (fun s : Ω => ∃ i, FM.pts x s.1 H s.2 i = z)).card ≤
      ∑ i : Fin FM.k, (univ.filter (fun s : Ω => FM.pts x s.1 H s.2 i = z)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hpt : ∀ i : Fin FM.k,
      (univ.filter (fun s : Ω => FM.pts x s.1 H s.2 i = z)).card ≤
        match S.kind i with
        | .chain => N / 2 ^ 256
        | .leaf => N / 2 ^ 256
        | .node => N / 2 ^ 512 := by
    intro i
    cases hk : S.kind i with
    | chain =>
      obtain ⟨j, g, hg⟩ := S.hchain i hk
      have h1 := exposed1_card (fun s : Ω => FM.pts x s.1 H s.2 i) j g hg z
      rw [card_dig_eq, Nat.mul_comm] at h1
      exact le_div_of_mul_le_pos (by positivity) h1
    | leaf =>
      obtain ⟨ℓ, g, hg⟩ := S.hleaf i hk
      have h1 := jFullSalted_freshLeaf_card rJ tJ rB tB ℓ (fun s : Ω => FM.pts x s.1 H s.2 i) g hg z
      exact le_div_of_mul_le_pos (by positivity) h1
    | node =>
      obtain ⟨j₁, j₂, hj, g₁, g₂, hg₁, hg₂⟩ := S.hnode i hk
      have h2 := exposed2_card (fun s : Ω => FM.pts x s.1 H s.2 i) j₁ j₂ hj g₁ g₂ hg₁ hg₂ z
      have h512 : (256 : ℕ) + 256 = 512 := rfl
      rw [card_dig_eq, ← pow_add, h512, Nat.mul_comm] at h2
      exact le_div_of_mul_le_pos (pow_pos (by decide : (0 : ℕ) < 2) 512) h2
  have hsum : (∑ i : Fin FM.k,
      match S.kind i with
      | .chain => N / 2 ^ 256
      | .leaf => N / 2 ^ 256
      | .node => N / 2 ^ 512) =
      ((univ.filter (fun i => S.kind i = .chain)).card +
       (univ.filter (fun i => S.kind i = .leaf)).card) * (N / 2 ^ 256) +
      (univ.filter (fun i => S.kind i = .node)).card * (N / 2 ^ 512) := by
    rw [Nat.add_mul]
    have hsplit : ∀ i : Fin FM.k,
        (match S.kind i with | .chain => N / 2 ^ 256 | .leaf => N / 2 ^ 256 | .node => N / 2 ^ 512) =
        (if S.kind i = .chain then N / 2 ^ 256 else 0) +
        (if S.kind i = .leaf then N / 2 ^ 256 else 0) +
        (if S.kind i = .node then N / 2 ^ 512 else 0) := by
      intro i; cases S.kind i <;> simp only [↓reduceIte, add_zero, zero_add, reduceCtorEq]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  calc (univ.filter (fun s : Ω => ∃ i, FM.pts x s.1 H s.2 i = z)).card
      ≤ ∑ i : Fin FM.k, (univ.filter (fun s : Ω => FM.pts x s.1 H s.2 i = z)).card := hbi
    _ ≤ ∑ i : Fin FM.k, match S.kind i with | .chain => N / 2 ^ 256 | .leaf => N / 2 ^ 256 | .node => N / 2 ^ 512 :=
        Finset.sum_le_sum (fun i _ => hpt i)
    _ = ((univ.filter (fun i => S.kind i = .chain)).card +
         (univ.filter (fun i => S.kind i = .leaf)).card) * (N / 2 ^ 256) +
        (univ.filter (fun i => S.kind i = .node)).card * (N / 2 ^ 512) := hsum
    _ ≤ (jZKShape.chain + jZKShape.leaves) * (N / 2 ^ 256) + jZKShape.nodes * (N / 2 ^ 512) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add S.card_chain S.card_leaf))
          (Nat.mul_le_mul_right _ S.card_node)

/-- **Automatic discharge of `hrK`** (`jProgBudgetK / |Coins × D^k| ≤ jZKShape.δprog`). -/
theorem jPointCountSpec_hrK
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (k : ℕ) :
    (jProgBudgetK rJ tJ rB tB k : ℝ≥0∞) /
        Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin k → Dig)) ≤ jZKShape.δprog :=
  le_of_eq (jShape_ratio_K jZKShape card_ne_zero_of_nonempty
    (dvd_512_prod_left (jFullSalted_h512 rJ tJ rB tB)))

/-- **Automatic discharge of `hKc`** from `JPointCountSpec`. -/
theorem jPointCountSpec_hKc {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out}
    {x : shieldS0.Tok → ℕ} {H : Q → Dig}
    (S : JPointCountSpec FM x H) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
      ¬ Function.Injective (FM.pts x s.1 H s.2)
        ∨ ∃ i, FM.pts x s.1 H s.2 i ∈ FM.dep x s.1)).card ≤ jCollBudgetKc rJ tJ rB tB FM.k := by
  let Ω := JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)
  let N := Fintype.card Ω
  let pairs : Finset (Fin FM.k × Fin FM.k) := univ.filter (fun p => p.1.val < p.2.val)
  let badPairs : Finset Ω :=
    pairs.biUnion (fun p => univ.filter (fun s : Ω => FM.pts x s.1 H s.2 p.1 = FM.pts x s.1 H s.2 p.2))
  let badDep : Finset Ω :=
    (univ : Finset (Fin FM.k)).biUnion (fun i => univ.filter (fun s : Ω => FM.pts x s.1 H s.2 i ∈ FM.dep x s.1))
  have hsub : univ.filter (fun s : Ω =>
      ¬ Function.Injective (FM.pts x s.1 H s.2) ∨ ∃ i, FM.pts x s.1 H s.2 i ∈ FM.dep x s.1) ⊆
      badPairs ∪ badDep := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    rw [Finset.mem_union]
    rcases hs with hni | hdp
    · left
      simp only [Function.Injective, not_forall] at hni
      obtain ⟨i, j, hij, hne⟩ := hni
      have hneVal : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
      simp only [badPairs, mem_biUnion, pairs, mem_filter, mem_univ, true_and]
      rcases Nat.lt_or_gt_of_ne hneVal with hlt | hgt
      · exact ⟨(i, j), hlt, hij⟩
      · exact ⟨(j, i), hgt, hij.symm⟩
    · right
      simp only [badDep, mem_biUnion, mem_filter, mem_univ, true_and]
      exact hdp
  have hpCard : badPairs.card ≤ pairs.card * (N / 2 ^ 256) := by
    calc badPairs.card
        ≤ ∑ p ∈ pairs, (univ.filter (fun s : Ω => FM.pts x s.1 H s.2 p.1 = FM.pts x s.1 H s.2 p.2)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, (N / 2 ^ 256) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hlt : p.1.val < p.2.val := (mem_filter.mp hp).2
          exact le_div_of_mul_le_pos (by positivity) (S.hpairs p.1 p.2 hlt)
      _ = pairs.card * (N / 2 ^ 256) := by simp
  have hdCard : badDep.card ≤ FM.k * (S.mDep * (N / 2 ^ 256)) := by
    have h256 : 2 ^ 256 ∣ N :=
      dvd_trans (pow_dvd_pow 2 (by decide : 256 ≤ 512)) (dvd_512_prod_left (jFullSalted_h512 rJ tJ rB tB))
    have hmulDiv : S.mDep * N / 2 ^ 256 = S.mDep * (N / 2 ^ 256) :=
      Nat.mul_div_assoc S.mDep h256
    calc badDep.card
        ≤ ∑ i : Fin FM.k, (univ.filter (fun s : Ω => FM.pts x s.1 H s.2 i ∈ FM.dep x s.1)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin FM.k, (S.mDep * (N / 2 ^ 256)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := le_div_of_mul_le_pos (by positivity) (S.hdep i)
          rwa [hmulDiv] at h1
      _ = FM.k * (S.mDep * (N / 2 ^ 256)) := by simp
  have h2pairs : 2 * pairs.card ≤ FM.k * FM.k := by
    let sw : Fin FM.k × Fin FM.k → Fin FM.k × Fin FM.k := fun p => (p.2, p.1)
    have hdisj : Disjoint pairs (pairs.image sw) := by
      rw [Finset.disjoint_left]
      intro p hp him
      rw [Finset.mem_image] at him
      obtain ⟨q, hq, hqp⟩ := him
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      subst hqp
      dsimp [sw] at hp'
      omega
    have himCard : (pairs.image sw).card = pairs.card :=
      Finset.card_image_of_injective _ (fun a b h => by cases a; cases b; cases h; rfl)
    have hunion : (pairs ∪ pairs.image sw).card ≤ (univ : Finset (Fin FM.k × Fin FM.k)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj, himCard, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin] at hunion
    omega
  have htotCount : pairs.card + FM.k * S.mDep ≤ jZKShape.pts * jZKShape.pts := by
    have hk := S.k_le_pts
    have hm := S.hmDep
    have h1 : 2 * (pairs.card + FM.k * S.mDep) ≤ 2 * (jZKShape.pts * jZKShape.pts) := by
      calc 2 * (pairs.card + FM.k * S.mDep)
          = 2 * pairs.card + FM.k * (2 * S.mDep) := by ring
        _ ≤ FM.k * FM.k + FM.k * jZKShape.pts :=
            Nat.add_le_add h2pairs (Nat.mul_le_mul_left _ hm)
        _ ≤ jZKShape.pts * jZKShape.pts + jZKShape.pts * jZKShape.pts :=
            Nat.add_le_add (Nat.mul_le_mul hk hk) (Nat.mul_le_mul_right _ hk)
        _ = 2 * (jZKShape.pts * jZKShape.pts) := by ring
    omega
  calc (univ.filter (fun s : Ω =>
        ¬ Function.Injective (FM.pts x s.1 H s.2) ∨ ∃ i, FM.pts x s.1 H s.2 i ∈ FM.dep x s.1)).card
      ≤ (badPairs ∪ badDep).card := Finset.card_le_card hsub
    _ ≤ badPairs.card + badDep.card := Finset.card_union_le _ _
    _ ≤ pairs.card * (N / 2 ^ 256) + FM.k * (S.mDep * (N / 2 ^ 256)) := Nat.add_le_add hpCard hdCard
    _ = (pairs.card + FM.k * S.mDep) * (N / 2 ^ 256) := by ring
    _ ≤ (jZKShape.pts * jZKShape.pts) * (N / 2 ^ 256) := Nat.mul_le_mul_right _ htotCount

/-- **Automatic discharge of `hrKc`** (`jCollBudgetKc / |Coins × D^k| ≤ jZKShape.εcoll`). -/
theorem jPointCountSpec_hrKc
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (k : ℕ) :
    (jCollBudgetKc rJ tJ rB tB k : ℝ≥0∞) /
        Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin k → Dig)) ≤ jZKShape.εcoll :=
  le_of_eq (jShape_ratio_Kc jZKShape card_ne_zero_of_nonempty
    (dvd_trans (pow_dvd_pow 2 (by decide : 256 ≤ 512))
      (dvd_512_prod_left (jFullSalted_h512 rJ tJ rB tB))))

/-- **Automatic discharge of `hU`** from `JPointCountSpec` + `jFullSalted_condFreshLeaf_card`. -/
theorem jPointCountSpec_hU {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out}
    {x : shieldS0.Tok → ℕ} {H : Q → Dig}
    (S : JPointCountSpec FM x H) (q₂ : ℕ) (v : Fin FM.k → Dig)
    (Z' : Out → Finset Q) (hZ : ∀ o, (Z' o).card ≤ q₂) :
    (univ.filter (fun cs : JFullSaltedCoins rJ tJ rB tB =>
      ∃ i, ¬ FM.vis v i ∧ FM.pts x cs H v i ∈ Z' (FM.out x cs v))).card ≤
      q₂ * jHidBudgetKU rJ tJ rB tB := by
  let C := JFullSaltedCoins rJ tJ rB tB
  let M := Fintype.card C
  have h256 : 2 ^ 256 ∣ M :=
    dvd_trans (pow_dvd_pow 2 (by decide : 256 ≤ 512)) (jFullSalted_h512 rJ tJ rB tB)
  have hmulDiv : q₂ * M / 2 ^ 256 = q₂ * (M / 2 ^ 256) := Nat.mul_div_assoc q₂ h256
  let hid : Finset (Fin FM.k) := univ.filter (fun i => ¬ FM.vis v i)
  have hhid_sub : hid ⊆ univ.filter (fun i => S.kind i = .leaf) := by
    intro i hi
    simp only [hid, mem_filter, mem_univ, true_and] at hi ⊢
    exact (S.hhidden v i hi).1
  have hsub : univ.filter (fun cs : C => ∃ i, ¬ FM.vis v i ∧ FM.pts x cs H v i ∈ Z' (FM.out x cs v)) ⊆
      hid.biUnion (fun i => univ.filter (fun cs : C => FM.pts x cs H v i ∈ Z' (FM.out x cs v))) := by
    intro cs hcs
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, hid] at hcs ⊢
    exact hcs
  calc (univ.filter (fun cs : C => ∃ i, ¬ FM.vis v i ∧ FM.pts x cs H v i ∈ Z' (FM.out x cs v))).card
      ≤ ∑ i ∈ hid, (univ.filter (fun cs : C => FM.pts x cs H v i ∈ Z' (FM.out x cs v))).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ hid, (q₂ * (M / 2 ^ 256)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hnv : ¬ FM.vis v i := (mem_filter.mp hi).2
        obtain ⟨_, ℓ, g, hg, hout⟩ := S.hhidden v i hnv
        have h1 := jFullSalted_condFreshLeaf_card rJ tJ rB tB ℓ q₂ (fun cs => FM.out x cs v) hout Z' hZ
          (fun cs => FM.pts x cs H v i) g hg
        have h2 := le_div_of_mul_le_pos (by positivity) h1
        rwa [hmulDiv] at h2
    _ = hid.card * (q₂ * (M / 2 ^ 256)) := by simp
    _ = q₂ * (hid.card * (M / 2 ^ 256)) := by ring
    _ ≤ q₂ * (jZKShape.leaves * (M / 2 ^ 256)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((Finset.card_le_card hhid_sub).trans S.card_leaf))

/-- **Automatic discharge of `hrKU`** (`jHidBudgetKU / |Coins| ≤ jZKShape.δhid`). -/
theorem jPointCountSpec_hrKU
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) :
    (jHidBudgetKU rJ tJ rB tB : ℝ≥0∞) / Fintype.card (JFullSaltedCoins rJ tJ rB tB) ≤ jZKShape.δhid :=
  le_of_eq (jShape_ratio_KU jZKShape card_ne_zero_of_nonempty
    (dvd_trans (pow_dvd_pow 2 (by decide : 256 ≤ 512)) (jFullSalted_h512 rJ tJ rB tB)))

/-! ## 3. Streamlined `JClassifiedFSWitness` & End-to-End D63 Privacy on `jFullSaltedShieldProtocol` -/

open Classical in
/-- **Streamlined Profile J FS witness on `jFullSaltedShieldProtocol`**:
automatically discharges 13 obligations of `JVerdictNativeFSWitness` (`hserved`, `E`, `L2`, `π`,
`hπ`, `hnone`, `K`, `Kc`, `KU`, `hK`, `hKc`, `hU`, `hrK`, `hrKc`, `hrKU`)! Only the concrete
OC/FS model (`pOC`, `FM`), verdict-conditioned `(D1, D2, build)` factorization, and structural
`JPointCountSpec` remain. -/
structure JClassifiedFSWitness {Q Salt Block Θ : Type} [DecidableEq Q] [Fintype Q]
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
  /-- Query-bounded oracle computation implementing `jFullSaltedShieldProtocol.prove`. -/
  pOC : Unit → (shieldS0.Tok → ℕ) → JFullSaltedCoins rJ tJ rB tB → OC Q Dig (Option ℕ × Except Unit JFrames)
  hrun : ∀ W H x c, (pOC W x c).run H =
    (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut).prove H W x c
  hbd : ∀ W x c, (pOC W x c).Bounded jZKShape.qp
  /-- Fiat–Shamir receipt model matching `jFullSaltedShieldProtocol.prove`. -/
  FM : Unit → FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) (Option ℕ × Except Unit JFrames)
  hP : ∀ W H x c,
    (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut).prove H W x c =
      (FM W).prove H x c
  /-- Inadmissible outputs of `FM.out` match `jFullSaltedShieldProtocol`'s refusal `(none, .error ())`. -/
  hnone_out : ∀ W v x, classifySpecP R x = none → ∀ c, (FM W).out x c v = (none, .error ())
  /-- Opened column counts and host coefficients for the two-level view. -/
  ks : JEndpointPcsOpenK
  qs : Fin 28 → ℕ
  hc : ShdHostCoeffs shdP_K
  /-- Verdict-conditioned Level-1 & Level-2 views over `AdmissibleFor R verdict`. -/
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
  /-- Structural point-classification certificate discharging `hK`, `hKc`, `hU`, `hrK`, `hrKc`, `hrKU`. -/
  ptsSpec : ∀ W x H, JPointCountSpec (FM W) x H

/-- **Constructive `JVerdictNativeFSWitness` on `jFullSaltedShieldProtocol`** from
`JClassifiedFSWitness` (automatically discharging `hserved`, `π := Prod.fst`, `hπ`, `hnone`,
and all six counting/ratio bounds `hK`/`hKc`/`hU`/`hrK`/`hrKc`/`hrKU`). -/
noncomputable def jVerdictWitness_of_classified {Q Salt Block Θ : Type} [DecidableEq Q] [Fintype Q]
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
    (W : JClassifiedFSWitness R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut) :
    JVerdictNativeFSWitness R
      (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut) where
  hserved a b hab := congrArg (fun t => t.2.2.2) hab
  pOC := W.pOC
  hrun := W.hrun
  hbd := W.hbd
  FM := W.FM
  hP := W.hP
  E := jInstalledEpSpec
  L2 := shdP_L2Spec
  rJ := rJ
  restJ := tJ
  rB := rB
  restB := tB
  ks := W.ks
  qs := W.qs
  hc := W.hc
  π := Prod.fst
  hπ := jFullSalted_hpi rJ tJ rB tB
  D1 := W.D1
  D2 := W.D2
  build := W.build
  hdecomp_some := W.hdecomp_some
  hnone w v x x' hx hx' c := by
    rw [W.hnone_out w v x hx c, W.hnone_out w v x' hx' c]
  K w := jProgBudgetK rJ tJ rB tB (W.FM w).k
  Kc w := jCollBudgetKc rJ tJ rB tB (W.FM w).k
  KU _ := jHidBudgetKU rJ tJ rB tB
  hK w x H z := jPointCountSpec_hK (W.ptsSpec w x H) z
  hKc w x H := jPointCountSpec_hKc (W.ptsSpec w x H)
  hU w q₂ x H v Z' hZ := jPointCountSpec_hU (W.ptsSpec w x H) q₂ v Z' hZ
  hrK w := jPointCountSpec_hrK rJ tJ rB tB (W.FM w).k
  hrKc w := jPointCountSpec_hrKc rJ tJ rB tB (W.FM w).k
  hrKU _ := jPointCountSpec_hrKU rJ tJ rB tB

/-- **Direct D63 `ZeroKnowledgeL`, `SemanticHidingL`, and seeded `CoinExpanderIndist` transfer on
`jFullSaltedShieldProtocol` from `JClassifiedFSWitness`** (zero raw counting or ratio premises). -/
theorem jFullSalted_zkL_of_classified {Q NativeCoins Salt Block Θ : Type}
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
    (W : JClassifiedFSWitness R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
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
  jFullSaltedShieldProtocol_ideal_and_seeded R geom hR hWeights hIn hOut fam liftH dBase
    rJ tJ rB tB opensIn opensOut
    (jVerdictWitness_of_classified R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut W)
    expand Bsamp hSamp

/-! ## 4. Owned D103 Non-Vacuity Witness & Discriminating Negative Control -/

/-- Exact ratio witness & discriminating negative control on `jZKShape`:
at `N = 2 ^ 512`, `jShape_ratio_K`/`jShape_ratio_Kc`/`jShape_ratio_KU` match `jZKShape.δprog`,
`jZKShape.εcoll`, `jZKShape.δhid` exactly, whereas overshooting `jZKShape.leaves` by even `+ 1`
strictly exceeds `jZKShape.δhid` (`jZKShape.δhid < (leaves + 1) * 2^-256`). -/
theorem jPointCounting_ratio_fixture :
    let N : ℕ := 2 ^ 512
    (((jZKShape.chain + jZKShape.leaves) * (N / 2 ^ 256) + jZKShape.nodes * (N / 2 ^ 512) : ℕ) : ℝ≥0∞) /
        (N : ℝ≥0∞) = jZKShape.δprog ∧
      (((jZKShape.pts * jZKShape.pts) * (N / 2 ^ 256) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) = jZKShape.εcoll ∧
      ((jZKShape.leaves * (N / 2 ^ 256) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) = jZKShape.δhid ∧
      jZKShape.δhid < (((jZKShape.leaves + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256) := by
  have hN0 : (2 ^ 512 : ℕ) ≠ 0 := by positivity
  have h512 : 2 ^ 512 ∣ (2 ^ 512 : ℕ) := dvd_rfl
  have h256 : 2 ^ 256 ∣ (2 ^ 512 : ℕ) := pow_dvd_pow 2 (by decide)
  refine ⟨jShape_ratio_K jZKShape hN0 h512,
          jShape_ratio_Kc jZKShape hN0 h256,
          jShape_ratio_KU jZKShape hN0 h256, ?_⟩
  unfold ZKShape.δhid
  have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ 256 := ENNReal.pow_pos (by norm_num) 256
  have htop : ((2⁻¹ : ℝ≥0∞) ^ 256) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hlt : (jZKShape.leaves : ℝ≥0∞) < ((jZKShape.leaves + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.lt_succ_self jZKShape.leaves
  rw [mul_comm (jZKShape.leaves : ℝ≥0∞), mul_comm ((jZKShape.leaves + 1 : ℕ) : ℝ≥0∞)]
  exact ENNReal.mul_lt_mul_right (ne_of_gt hpos) htop hlt

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises withinBudget := withinBudget = true
  honestAccepts withinBudget :=
    let L := if withinBudget then jZKShape.leaves else jZKShape.leaves + 1
    ((L * (2 ^ 256 / 2 ^ 256) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) ≤ jZKShape.δhid ∧
      jZKShape.δhid < (((jZKShape.leaves + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl,
    ⟨le_of_eq (jShape_ratio_KU jZKShape (by positivity) dvd_rfl),
     jPointCounting_ratio_fixture.2.2.2⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.JPointCountingBridge
