/-
D102 Step 7 — J9 Milestone 14: Complete 194-Tree Salted Ideal Coin Space (`JFullSaltedCoins`),
Zero-Default Salt Wiring into `ShieldSample.Draws`, & Universal 121,702,400-Leaf Combinatorial
Freshness / Collision / Hidden-Leaf Counting (`hK`, `hKc`, `hU`).

Closes the remaining salt-space and combinatorial counting obligations on Profile J's concrete
coin space (`w16b6j-dev-v1`):

1. **Exact 194-Tree / 121,702,400-Leaf Index (`JTreeId`, `JLeafId`, `jTreeDepth`):**
   Enumerates ALL 194 Merkle trees across Profile J (`33` endpoint/`M` trees already in
   `JCompleteIdealCoins` + `5` joint tower trees + `26 × 6 = 156` compact `/2` block tower
   trees) with exact depths matching `JPrivacy.Schedule.jAllTrees`:
   - `jTreeId_card_eq : Fintype.card JTreeId = jTotalTrees` (`= 194`),
   - `jLeafId_card_eq : Fintype.card JLeafId = jZKShape.leaves` (`= 121,702,400`).

2. **Complete Salted Ideal Coin Space (`JTowerSaltCoins`, `JFullSaltedCoins`):**
   Pairs `JCompleteIdealCoins rJ tJ rB tB` (M13) with `JTowerSaltCoins` (independent 256-bit
   leaf-salt vectors `Fin (2 ^ jTowerTreeDepth t) → Dig` for all 161 tower Merkle trees):
   - `jFullSalted_hpi`: `(PMF.uniformOfFintype (JFullSaltedCoins rJ tJ rB tB)).map Prod.fst =
     PMF.uniformOfFintype (JCompleteIdealCoins rJ tJ rB tB)` (exact uniform marginal onto M13),
   - `jFullSalted_h512`: `2 ^ 512 ∣ Fintype.card (JFullSaltedCoins rJ tJ rB tB)`.

3. **194-Tree Active Salt Installer (`jInstallTowerSalts`, `jInstallFullSaltedDraws`):**
   Wires ALL 194 active Profile J Merkle trees' leaf salts AND all Level-1/Level-2 ideal coins from ONE sample
   `cs : JFullSaltedCoins rJ tJ rB tB` into `ShieldSample.Draws` (retaining `dBase`'s legacy unused `b*`
   fields in `jIncCoinsToRand` and legacy unused `a*/h*/bnd` fields in `jBlkL2ToRand`, which Profile J
   replaces with the joint/compact towers):
   - Proves exact leaf-salt recovery for every one of the 194 trees (`TE`, `IN-C A/H`, `OUT-C A/H`,
     all 28 `M` tables, all 5 joint tower trees `src`/`w2`/`w3`/`w4`/`baseMask`, and all `26 × 6`
     block tower trees `a`/`h`/`w2`/`w3`/`w4`/`baseMask`).
   - Transfers all M11/M12/M13 custody, 26-block packing, 81 `switchPack` rungs, BASE masks,
     and concrete `jFullSaltedShieldProtocol` (`LeaksAtMost`, `prove_ok_verifies`,
     `ideal_and_seeded`).

4. **Polymorphic Coordinate-Lens Counting (`SaltLens`) & Universal 194-Tree Discharges:**
   Proves the three combinatorial counting bounds once over an abstract `SaltLens C I Dig`
   via the exact fiber-swap bijection `C × Dig ≃ C × Dig` (keeping kernel memory < 5 GiB),
   then instantiates `jFullSaltedSaltLens : SaltLens (JFullSaltedCoins rJ tJ rB tB) JLeafId Dig`:
   - `jFullSalted_freshLeaf_card`: for EVERY leaf `ℓ : JLeafId`, `#{(cs, v) | P (cs, v) = z} * 2^256 ≤ |Coins × D^k|` (`hK`),
   - `jFullSalted_collPair_card`: for EVERY distinct leaf pair `ℓ₁ ≠ ℓ₂`, `#{cs | P₁ cs = P₂ cs} * 2^256 ≤ |Coins|` (`hKc`),
   - `jFullSalted_condFreshLeaf_card`: for EVERY hidden leaf `ℓ : JLeafId` and any `ℓ`-invariant
     output `out` with `(Z' o).card ≤ q₂`, `#{cs | P cs ∈ Z' (out cs)} * 2^256 ≤ q₂ * |Coins|` (`hU`/`hrKU`).
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge

open scoped ENNReal BigOperators
open Finset
open ZK60 ZK60.B6b ZK60.B6b.TowerExec ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.HonestShield
open ZK60.HonestShieldU1 ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JHonest.NativeWiring
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.ProverFold
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage
open ZK60.Lib.SegmentRun.JPrivacy.Schedule
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace
open ZK60.Lib.SegmentRun.JPrivacy.InstalledProducerBridge
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.ShieldSampleBridge
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge

/-! ## 1. Polymorphic Coordinate-Lens Combinatorial Counting (`SaltLens`) -/

/-- An independent coordinate lens indexing a family `I` of independent `V`-valued coordinates
inside a finite product space `C`. Proving counting bounds once over `SaltLens` keeps all
combinatorial proofs polymorphic in `C` so Lean never unfolds `Fintype.card` on giant coin types. -/
structure SaltLens (C I V : Type) where
  get : C → I → V
  set : C → I → V → C
  get_set_self : ∀ c i v, get (set c i v) i = v
  get_set_ne : ∀ c {i j} v, i ≠ j → get (set c i v) j = get c j
  set_get : ∀ c i, set c i (get c i) = c
  set_set : ∀ c i v₁ v₂, set (set c i v₁) i v₂ = set c i v₂

/-- Exact fiber-swap bijection `C × V ≃ C × V` induced by coordinate `i` of a `SaltLens`:
`(c, v) ↦ (set c i v, get c i)`. Self-inverse! -/
def SaltLens.swapEquiv {C I V : Type} (L : SaltLens C I V) (i : I) : C × V ≃ C × V where
  toFun p := (L.set p.1 i p.2, L.get p.1 i)
  invFun p := (L.set p.1 i p.2, L.get p.1 i)
  left_inv p := by
    ext
    · dsimp only
      rw [L.set_set, L.set_get]
    · exact L.get_set_self p.1 i p.2
  right_inv p := by
    ext
    · dsimp only
      rw [L.set_set, L.set_get]
    · exact L.get_set_self p.1 i p.2

/-- General `q₂`-bounded conditional fiber counting over any `SaltLens`:
if for every `c : C`, at most `q₂` values `v : V` satisfy `P (L.set c i v)`, then
`#{c | P c} * |V| ≤ q₂ * |C|`. -/
theorem SaltLens.filter_card_mul_le {C I V : Type} [Fintype C] [Fintype V]
    (L : SaltLens C I V) (i : I) (P : C → Prop) [DecidablePred P] (q₂ : ℕ)
    (hfib : ∀ c : C, (Finset.univ.filter (fun v : V => P (L.set c i v))).card ≤ q₂) :
    (Finset.univ.filter P).card * Fintype.card V ≤ q₂ * Fintype.card C := by
  classical
  let e := L.swapEquiv i
  let A : Finset (C × V) := Finset.univ.filter (fun p : C × V => P (L.set p.1 i p.2))
  let B : Finset (C × V) := (Finset.univ.filter P) ×ˢ (Finset.univ : Finset V)
  have hcardAB : A.card = B.card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [B, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact hp
    · intro p₁ _ p₂ _ h
      exact e.injective h
    · intro b hb
      simp only [B, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      have hfst : (e (e.symm b)).1 = b.1 := congrArg Prod.fst (e.apply_symm_apply b)
      change P (e (e.symm b)).1
      rw [hfst]
      exact hb
  have hB : B.card = (Finset.univ.filter P).card * Fintype.card V := by
    rw [Finset.card_product, Finset.card_univ]
  have hA : A.card = ∑ c : C, (Finset.univ.filter (fun v : V => P (L.set c i v))).card := by
    have hEq : A = (Finset.univ.sigma (fun c : C => Finset.univ.filter (fun v : V => P (L.set c i v)))).map
        ⟨fun s => (s.1, s.2), fun a b h => by cases a; cases b; cases h; rfl⟩ := by
      ext ⟨c, v⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
      constructor
      · intro h; exact ⟨⟨c, v⟩, h, rfl⟩
      · rintro ⟨⟨a, b⟩, h, hab⟩; cases hab; exact h
    rw [hEq, Finset.card_map, Finset.card_sigma]
  calc (Finset.univ.filter P).card * Fintype.card V
      = B.card := hB.symm
    _ = A.card := hcardAB.symm
    _ = ∑ c : C, (Finset.univ.filter (fun v : V => P (L.set c i v))).card := hA
    _ ≤ ∑ _c : C, q₂ := Finset.sum_le_sum (fun c _ => hfib c)
    _ = Fintype.card C * q₂ := by simp
    _ = q₂ * Fintype.card C := Nat.mul_comm _ _

/-- Lift a `SaltLens` on `C` to `C × Aux` (leaving `Aux`, e.g. `Fin k → D`, untouched). -/
def SaltLens.prodRight {C I V : Type} (L : SaltLens C I V) (Aux : Type) : SaltLens (C × Aux) I V where
  get p i := L.get p.1 i
  set p i v := (L.set p.1 i v, p.2)
  get_set_self p i v := L.get_set_self p.1 i v
  get_set_ne p _ _ v hij := L.get_set_ne p.1 v hij
  set_get p i := Prod.ext (L.set_get p.1 i) rfl
  set_set p i v₁ v₂ := Prod.ext (L.set_set p.1 i v₁ v₂) rfl

/-- **Fresh-leaf bound (`hK`) on any `SaltLens C I Dig`**:
any query `P : C × Aux → Q` exposing `L.get c i` hits any fixed `z : Q` on at most
`|C × Aux| / 2 ^ 256` pairs. -/
theorem SaltLens.freshLeaf_card {C I Aux Q : Type} [Fintype C] [Fintype Aux] [DecidableEq Q]
    (L : SaltLens C I Dig) (i : I)
    (P : C × Aux → Q) (extract : Q → Dig)
    (hex : ∀ p, extract (P p) = L.get p.1 i) (z : Q) :
    (Finset.univ.filter (fun p : C × Aux => P p = z)).card * 2 ^ 256 ≤
      Fintype.card (C × Aux) := by
  have h := (L.prodRight Aux).filter_card_mul_le i (fun p => P p = z) 1 (fun p => ?_)
  · rw [card_dig_eq, one_mul] at h
    exact h
  · refine Finset.card_le_one.mpr ?_
    intro d₁ hd₁ d₂ hd₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
    have h1 : d₁ = extract z := by
      have := hex ((L.prodRight Aux).set p i d₁)
      rw [hd₁] at this
      exact (L.get_set_self p.1 i d₁).symm.trans this.symm
    have h2 : d₂ = extract z := by
      have := hex ((L.prodRight Aux).set p i d₂)
      rw [hd₂] at this
      exact (L.get_set_self p.1 i d₂).symm.trans this.symm
    exact h1.trans h2.symm

/-- **Distinct-leaf pair-collision bound (`hKc`) on any `SaltLens C I Dig`**:
for any two distinct leaves `i ≠ j`, any query `P₁` exposing `L.get c i` and any query `P₂`
invariant under changing leaf `i` (for instance depending only on `L.get c j` and other non-`i`
coordinates) collide on at most `|C| / 2 ^ 256` coins. -/
theorem SaltLens.collPair_card {C I Q : Type} [Fintype C] [DecidableEq Q]
    (L : SaltLens C I Dig) {i j : I} (_hij : i ≠ j)
    (P₁ P₂ : C → Q) (extract : Q → Dig)
    (hex₁ : ∀ c, extract (P₁ c) = L.get c i)
    (hinv₂ : ∀ c d, P₂ (L.set c i d) = P₂ c) :
    (Finset.univ.filter (fun c : C => P₁ c = P₂ c)).card * 2 ^ 256 ≤ Fintype.card C := by
  have h := L.filter_card_mul_le i (fun c => P₁ c = P₂ c) 1 (fun c => ?_)
  · rw [card_dig_eq, one_mul] at h
    exact h
  · refine Finset.card_le_one.mpr ?_
    intro d₁ hd₁ d₂ hd₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
    have h1 : d₁ = extract (P₂ c) := by
      have := hex₁ (L.set c i d₁)
      rw [hd₁, hinv₂, L.get_set_self] at this
      exact this.symm
    have h2 : d₂ = extract (P₂ c) := by
      have := hex₁ (L.set c i d₂)
      rw [hd₂, hinv₂, L.get_set_self] at this
      exact this.symm
    exact h1.trans h2.symm

/-- Direct leaf-salt equality collision corollary (`L.get c i = L.get c j` for `i ≠ j`). -/
theorem SaltLens.collSalts_card {C I : Type} [Fintype C]
    (L : SaltLens C I Dig) {i j : I} (hij : i ≠ j) :
    (Finset.univ.filter (fun c : C => L.get c i = L.get c j)).card * 2 ^ 256 ≤ Fintype.card C :=
  L.collPair_card hij (fun c => L.get c i) (fun c => L.get c j) id (fun _ => rfl)
    (fun c d => L.get_set_ne c d hij)

/-- **Conditional hidden-leaf query bound (`hU` / `hrKU`) on any `SaltLens C I Dig`**:
for any hidden leaf `i`, any `i`-invariant output `out : C → Out`, any adaptive query set
`Z' : Out → Finset Q` with `(Z' o).card ≤ q₂`, and any query `P : C → Q` exposing `L.get c i`:
`#{c | P c ∈ Z' (out c)} * 2 ^ 256 ≤ q₂ * |C|`. -/
theorem SaltLens.condFreshLeaf_card {C I Out Q : Type} [Fintype C] [DecidableEq Q]
    (L : SaltLens C I Dig) (i : I) (q₂ : ℕ)
    (out : C → Out) (hout : ∀ c d, out (L.set c i d) = out c)
    (Z' : Out → Finset Q) (hZ : ∀ o, (Z' o).card ≤ q₂)
    (P : C → Q) (extract : Q → Dig) (hex : ∀ c, extract (P c) = L.get c i) :
    (Finset.univ.filter (fun c : C => P c ∈ Z' (out c))).card * 2 ^ 256 ≤ q₂ * Fintype.card C := by
  have h := L.filter_card_mul_le i (fun c => P c ∈ Z' (out c)) q₂ (fun c => ?_)
  · rw [card_dig_eq] at h
    exact h
  · have hle : (Finset.univ.filter (fun d : Dig => P (L.set c i d) ∈ Z' (out (L.set c i d)))).card ≤
        (Z' (out c)).card := by
      refine Finset.card_le_card_of_injOn (fun d => P (L.set c i d)) ?_ ?_
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd
        rw [hout] at hd
        exact hd
      · intro d₁ _ d₂ _ heq
        dsimp only at heq
        have h1 : extract (P (L.set c i d₁)) = d₁ := by rw [hex, L.get_set_self]
        have h2 : extract (P (L.set c i d₂)) = d₂ := by rw [hex, L.get_set_self]
        rw [← h1, ← h2, heq]
    exact hle.trans (hZ (out c))

/-! ## 2. Exact 194-Tree & 121,702,400-Leaf Index Matching `Schedule.jZKShape` -/

/-- The 33 endpoint & segment-`M` Merkle trees whose leaf salts already reside in
`JCompleteIdealCoins`: `TE` (`1`), `IN-C A/H` (`2`), `OUT-C A/H` (`2`), and `28` `M` trees. -/
inductive JEndpointMTreeId
  | te
  | inA
  | inH
  | outA
  | outH
  | segM (s : Fin 28)
  deriving DecidableEq, Repr

/-- Exact log-leaf depth of each endpoint/`M` tree (`11` for `TE`, `14` for `IN-C`/`OUT-C A/H`,
`12` for all `28` `M` trees). -/
def jEndpointMTreeDepth : JEndpointMTreeId → ℕ
  | .te => 11
  | .inA => 14
  | .inH => 14
  | .outA => 14
  | .outH => 14
  | .segM _ => 12

/-- The 161 Profile J tower Merkle trees (`5` joint trees + `26 × 6 = 156` compact block trees). -/
inductive JTowerTreeId
  | jointSrc
  | jointW2
  | jointW3
  | jointW4
  | jointBaseMask
  | blkA (k : Fin blocks)
  | blkH (k : Fin blocks)
  | blkW2 (k : Fin blocks)
  | blkW3 (k : Fin blocks)
  | blkW4 (k : Fin blocks)
  | blkBaseMask (k : Fin blocks)
  deriving DecidableEq, Repr

/-- Exact log-leaf depth of each of the 161 tower Merkle trees, matching
`Schedule.towerTrees ZK60.J.tower` and `Schedule.towerTrees blockTowerV2`. -/
def jTowerTreeDepth : JTowerTreeId → ℕ
  | .jointSrc => 20
  | .jointW2 => 18
  | .jointW3 => 14
  | .jointW4 => 15
  | .jointBaseMask => 15
  | .blkA _ => 21
  | .blkH _ => 21
  | .blkW2 _ => 18
  | .blkW3 _ => 15
  | .blkW4 _ => 16
  | .blkBaseMask _ => 16

/-- All 194 Merkle trees in Profile J (`33` endpoint/`M` + `161` tower trees). -/
abbrev JTreeId : Type := JEndpointMTreeId ⊕ JTowerTreeId

/-- Exact log-leaf depth of any Profile J Merkle tree `t : JTreeId`. -/
def jTreeDepth : JTreeId → ℕ
  | .inl t => jEndpointMTreeDepth t
  | .inr t => jTowerTreeDepth t

/-- Complete leaf index across all 194 Profile J Merkle trees (`121,702,400` leaves). -/
abbrev JLeafId : Type := Sigma (fun t : JTreeId => Fin (2 ^ jTreeDepth t))

/-- Explicit equivalence `JEndpointMTreeId ≃ Fin 5 ⊕ Fin segments` (giving instant `Fintype`). -/
def jEndpointMTreeEquiv : JEndpointMTreeId ≃ Fin 5 ⊕ Fin 28 where
  toFun
    | .te => .inl ⟨0, by decide⟩
    | .inA => .inl ⟨1, by decide⟩
    | .inH => .inl ⟨2, by decide⟩
    | .outA => .inl ⟨3, by decide⟩
    | .outH => .inl ⟨4, by decide⟩
    | .segM s => .inr s
  invFun
    | .inl ⟨0, _⟩ => .te
    | .inl ⟨1, _⟩ => .inA
    | .inl ⟨2, _⟩ => .inH
    | .inl ⟨3, _⟩ => .outA
    | .inl ⟨4, _⟩ => .outH
    | .inr s => .segM s
  left_inv t := by cases t <;> rfl
  right_inv x := by
    rcases x with ⟨i, hi⟩ | s
    · match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
    · rfl

instance instFintypeJEndpointMTreeId : Fintype JEndpointMTreeId :=
  Fintype.ofEquiv _ jEndpointMTreeEquiv.symm

/-- Explicit equivalence `JTowerTreeId ≃ Fin 5 ⊕ Fin 6 × Fin blocks` (giving instant `Fintype`). -/
def jTowerTreeEquiv : JTowerTreeId ≃ Fin 5 ⊕ Fin 6 × Fin blocks where
  toFun
    | .jointSrc => .inl ⟨0, by decide⟩
    | .jointW2 => .inl ⟨1, by decide⟩
    | .jointW3 => .inl ⟨2, by decide⟩
    | .jointW4 => .inl ⟨3, by decide⟩
    | .jointBaseMask => .inl ⟨4, by decide⟩
    | .blkA k => .inr (⟨0, by decide⟩, k)
    | .blkH k => .inr (⟨1, by decide⟩, k)
    | .blkW2 k => .inr (⟨2, by decide⟩, k)
    | .blkW3 k => .inr (⟨3, by decide⟩, k)
    | .blkW4 k => .inr (⟨4, by decide⟩, k)
    | .blkBaseMask k => .inr (⟨5, by decide⟩, k)
  invFun
    | .inl ⟨0, _⟩ => .jointSrc
    | .inl ⟨1, _⟩ => .jointW2
    | .inl ⟨2, _⟩ => .jointW3
    | .inl ⟨3, _⟩ => .jointW4
    | .inl ⟨4, _⟩ => .jointBaseMask
    | .inr (⟨0, _⟩, k) => .blkA k
    | .inr (⟨1, _⟩, k) => .blkH k
    | .inr (⟨2, _⟩, k) => .blkW2 k
    | .inr (⟨3, _⟩, k) => .blkW3 k
    | .inr (⟨4, _⟩, k) => .blkW4 k
    | .inr (⟨5, _⟩, k) => .blkBaseMask k
  left_inv t := by cases t <;> rfl
  right_inv x := by
    rcases x with ⟨i, hi⟩ | ⟨⟨j, hj⟩, k⟩
    · match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
    · match j, hj with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl

instance instFintypeJTowerTreeId : Fintype JTowerTreeId :=
  Fintype.ofEquiv _ jTowerTreeEquiv.symm

/-- Exact tree count: `Fintype.card JTreeId = 194 = jTotalTrees`. -/
theorem jTreeId_card_eq : Fintype.card JTreeId = jTotalTrees := by
  rw [jTotalTrees_eq, Fintype.card_sum,
      Fintype.card_congr jEndpointMTreeEquiv, Fintype.card_congr jTowerTreeEquiv]
  decide

private theorem sum_endpointM_leaves :
    ∑ t : JEndpointMTreeId, 2 ^ jEndpointMTreeDepth t = 182272 := by
  rw [← jEndpointMTreeEquiv.symm.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_five]
  dsimp only [jEndpointMTreeEquiv, jEndpointMTreeDepth]
  decide

private theorem sum_tower_leaves :
    ∑ t : JTowerTreeId, 2 ^ jTowerTreeDepth t = 121520128 := by
  rw [← jTowerTreeEquiv.symm.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_five,
      Fintype.sum_prod_type, Fin.sum_univ_six]
  dsimp only [jTowerTreeEquiv, jTowerTreeDepth]
  decide

/-- **Exact leaf count across all 194 trees**: `Fintype.card JLeafId = 121,702,400 = jZKShape.leaves`! -/
theorem jLeafId_card_eq : Fintype.card JLeafId = jZKShape.leaves := by
  rw [jZKShape_counts.1, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fintype.sum_sum_type]
  change (∑ t : JEndpointMTreeId, 2 ^ jEndpointMTreeDepth t) +
    (∑ t : JTowerTreeId, 2 ^ jTowerTreeDepth t) = 121702400
  rw [sum_endpointM_leaves, sum_tower_leaves]

/-! ## 3. Complete 194-Tree Salted Coin Space (`JTowerSaltCoins`, `JFullSaltedCoins`) -/

/-- Independent 256-bit Merkle leaf salts for all 161 Profile J tower trees (`5` joint + `156` block). -/
abbrev JTowerSaltCoins : Type :=
  (t : JTowerTreeId) → Fin (2 ^ jTowerTreeDepth t) → Dig

noncomputable instance instInhabitedJTowerSaltCoins : Inhabited JTowerSaltCoins :=
  ⟨fun _ _ => zeroDig⟩

/-- **Complete 194-tree salted Profile J ideal coin space**:
all Level-1 and Level-2 ideal coins (`JCompleteIdealCoins`, containing the `33` endpoint/`M`
salt vectors) paired with `JTowerSaltCoins` (all `161` tower Merkle salt vectors). -/
abbrev JFullSaltedCoins
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) : Type :=
  JCompleteIdealCoins rJ tJ rB tB × JTowerSaltCoins

noncomputable instance instInhabitedJFullSaltedCoins
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) :
    Inhabited (JFullSaltedCoins rJ tJ rB tB) :=
  ⟨Classical.choice inferInstance⟩

/-- Exact uniform marginal `π := Prod.fst` from `JFullSaltedCoins` onto `JCompleteIdealCoins`
(directly discharging `hπ` of `JVerdictNativeFSWitness`). -/
theorem jFullSalted_hpi
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) :
    (PMF.uniformOfFintype (JFullSaltedCoins rJ tJ rB tB)).map Prod.fst =
      PMF.uniformOfFintype (JCompleteIdealCoins rJ tJ rB tB) :=
  ZK60.Hiding.map_fst_uniform

private theorem dvd_card_fst_salted {A B : Type} [Fintype A] [Fintype B] {n : ℕ}
    (h : n ∣ Fintype.card A) : n ∣ Fintype.card (A × B) := by
  rw [Fintype.card_prod]
  exact dvd_mul_of_dvd_left h _

/-- `2 ^ 512 ∣ Fintype.card (JFullSaltedCoins rJ tJ rB tB)` (polymorphic product lift from M13). -/
theorem jFullSalted_h512
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) :
    2 ^ 512 ∣ Fintype.card (JFullSaltedCoins rJ tJ rB tB) :=
  dvd_card_fst_salted (jCompleteCoins_h512 rJ tJ rB tB)

/-! ## 4. Zero-Default 194-Tree Salt Installer into `ShieldSample.Draws` -/

/-- Install all 161 tower Merkle salt arrays from `s : JTowerSaltCoins` into `ShieldSample.Draws`
(leaving all non-salt fields intact). -/
def jInstallTowerSalts (d : ShieldSample.Draws) (s : JTowerSaltCoins) : ShieldSample.Draws :=
  { d with
    joint :=
      { d.joint with
        sourceSalt := extSalt (s .jointSrc)
        switch :=
          { firstSwitch := { d.joint.switch.firstSwitch with salts := extSalt (s .jointW2) }
            secondSwitch := { d.joint.switch.secondSwitch with salts := extSalt (s .jointW3) }
            thirdSwitch := { d.joint.switch.thirdSwitch with salts := extSalt (s .jointW4) }
            base := { d.joint.switch.base with salts := extSalt (s .jointBaseMask) } } }
    compact := fun k =>
      { d.compact k with
        aSalt := extSalt (s (.blkA k))
        hSalt := extSalt (s (.blkH k))
        tower :=
          { firstSwitch := { (d.compact k).tower.firstSwitch with salts := extSalt (s (.blkW2 k)) }
            secondSwitch := { (d.compact k).tower.secondSwitch with salts := extSalt (s (.blkW3 k)) }
            thirdSwitch := { (d.compact k).tower.thirdSwitch with salts := extSalt (s (.blkW4 k)) }
            base := { (d.compact k).tower.base with salts := extSalt (s (.blkBaseMask k)) } } } }

/-- **Complete 194-tree salted Profile J draw installer**:
wires ALL Level-1 coins, ALL 28 segments' Level-2 coins, AND ALL 194 Merkle trees' leaf salts
from ONE sample `cs : JFullSaltedCoins rJ tJ rB tB` into `ShieldSample.Draws`.
Factored as `jInstallCompleteDraws (jInstallTowerSalts d cs.2) cs.1` so every M11/M12/M13
custody, packing, 81-switch, BASE-mask, and endpoint/L2 theorem transfers in one line! -/
noncomputable def jInstallFullSaltedDraws (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) : ShieldSample.Draws :=
  jInstallCompleteDraws (jInstallTowerSalts d cs.2) cs.1

/-- Exact salt installation on all 5 joint tower Merkle trees (`src`, `w2`, `w3`, `w4`, `baseMask`)
inside `jInstallFullSaltedDraws d cs`. -/
theorem jFullSalted_joint_salts_exact (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    let dr := jInstallFullSaltedDraws d cs
    (∀ i : Fin (2 ^ 20), dr.joint.sourceSalt i.val = cs.2 .jointSrc i) ∧
    (∀ i : Fin (2 ^ 18), dr.joint.switch.firstSwitch.salts i.val = cs.2 .jointW2 i) ∧
    (∀ i : Fin (2 ^ 14), dr.joint.switch.secondSwitch.salts i.val = cs.2 .jointW3 i) ∧
    (∀ i : Fin (2 ^ 15), dr.joint.switch.thirdSwitch.salts i.val = cs.2 .jointW4 i) ∧
    (∀ i : Fin (2 ^ 15), dr.joint.switch.base.salts i.val = cs.2 .jointBaseMask i) :=
  ⟨fun i => extSalt_lt _ i.isLt,
   fun i => extSalt_lt _ i.isLt,
   fun i => extSalt_lt _ i.isLt,
   fun i => extSalt_lt _ i.isLt,
   fun i => extSalt_lt _ i.isLt⟩

/-- Exact salt installation on all `26 × 6 = 156` compact block tower Merkle trees
(`a`, `h`, `w2`, `w3`, `w4`, `baseMask`) inside `jInstallFullSaltedDraws d cs`. -/
theorem jFullSalted_block_salts_exact (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) :
    let ck := (jInstallFullSaltedDraws d cs).compact k
    (∀ i : Fin (2 ^ 21), ck.aSalt i.val = cs.2 (.blkA k) i) ∧
    (∀ i : Fin (2 ^ 21), ck.hSalt i.val = cs.2 (.blkH k) i) ∧
    (∀ i : Fin (2 ^ 18), ck.tower.firstSwitch.salts i.val = cs.2 (.blkW2 k) i) ∧
    (∀ i : Fin (2 ^ 15), ck.tower.secondSwitch.salts i.val = cs.2 (.blkW3 k) i) ∧
    (∀ i : Fin (2 ^ 16), ck.tower.thirdSwitch.salts i.val = cs.2 (.blkW4 k) i) ∧
    (∀ i : Fin (2 ^ 16), ck.tower.base.salts i.val = cs.2 (.blkBaseMask k) i) :=
  ⟨fun i => extSalt_lt _ i.isLt,
   fun i => extSalt_lt _ i.isLt,
   fun i => extSalt_lt _ i.isLt,
   fun i => extSalt_lt _ i.isLt,
   fun i => extSalt_lt _ i.isLt,
   fun i => extSalt_lt _ i.isLt⟩

/-- Exact salt installation on all `33` endpoint & `M` Merkle trees (`TE`, `IN-C A/H`, `OUT-C A/H`,
and all 28 `M` tables) inside `jInstallFullSaltedDraws d cs`. -/
theorem jFullSalted_endpointM_salts_exact (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    let dr := jInstallFullSaltedDraws d cs
    (∀ i : Fin (2 ^ 11), dr.token.salts i = cs.1.1.1.1.2 i) ∧
    (∀ i : Fin (2 ^ 14), dr.input.aSalts i.val = cs.1.1.1.2.1.2.1 i) ∧
    (∀ i : Fin (2 ^ 14), dr.input.hSalts i.val = cs.1.1.1.2.1.2.2 i) ∧
    (∀ i : Fin (2 ^ 14), dr.output.aSalts i.val = cs.1.1.1.2.2.2.1 i) ∧
    (∀ i : Fin (2 ^ 14), dr.output.hSalts i.val = cs.1.1.1.2.2.2.2 i) ∧
    (∀ i : Fin (2 ^ 12), dr.input.mSalts i.val = (cs.1.2 ⟨0, by decide⟩).2 i) ∧
    (∀ (k : Fin blocks) (i : Fin (2 ^ 12)),
      (dr.block k).mSalts i.val = (cs.1.2 ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩).2 i) ∧
    (∀ i : Fin (2 ^ 12), dr.output.mSalts i.val = (cs.1.2 ⟨27, by decide⟩).2 i) :=
  ⟨fun _ => rfl,
   fun i => extSalt_lt _ i.isLt,
   fun i => extSalt_lt _ i.isLt,
   fun i => extSalt_lt _ i.isLt,
   fun i => extSalt_lt _ i.isLt,
   fun i => extSalt_lt _ i.isLt,
   fun _ i => extSalt_lt _ i.isLt,
   fun i => extSalt_lt _ i.isLt⟩

/-! ## 5. Exact 194-Tree `SaltLens` on `JFullSaltedCoins` & Universal Counting Theorems -/

private def updFun {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

private theorem updFun_self {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    updFun f a b a = b := by
  unfold updFun; rw [ite_eq_left rfl]

private theorem updFun_ne {α β : Type} [DecidableEq α] (f : α → β) {x a : α} (h : x ≠ a) (b : β) :
    updFun f a b x = f x := by
  unfold updFun; rw [ite_eq_right h]

private theorem updFun_eq_self {α β : Type} [DecidableEq α] (f : α → β) (a : α) :
    updFun f a (f a) = f := by
  funext x; unfold updFun
  by_cases h : x = a
  · subst h; rw [ite_eq_left rfl]
  · rw [ite_eq_right h]

private theorem updFun_idem {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b₁ b₂ : β) :
    updFun (updFun f a b₁) a b₂ = updFun f a b₂ := by
  funext x; unfold updFun
  by_cases h : x = a
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]

/-- Read leaf salt `ℓ : JLeafId` from `JFullSaltedCoins` across all 194 Profile J Merkle trees. -/
def jLeafSalt
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) : JLeafId → Dig
  | ⟨.inl .te, i⟩ => cs.1.1.1.1.2 i
  | ⟨.inl .inA, i⟩ => cs.1.1.1.2.1.2.1 i
  | ⟨.inl .inH, i⟩ => cs.1.1.1.2.1.2.2 i
  | ⟨.inl .outA, i⟩ => cs.1.1.1.2.2.2.1 i
  | ⟨.inl .outH, i⟩ => cs.1.1.1.2.2.2.2 i
  | ⟨.inl (.segM s), i⟩ => (cs.1.2 s).2 i
  | ⟨.inr t, i⟩ => cs.2 t i

/-- Update leaf salt `ℓ : JLeafId` to `d : Dig` in `JFullSaltedCoins`, leaving all non-salt coins
and all other `121,702,399` leaf salts completely unchanged. -/
def jCoinsSetLeaf
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) : JLeafId → Dig → JFullSaltedCoins rJ tJ rB tB
  | ⟨.inl .te, i⟩, d =>
    (((((cs.1.1.1.1.1, updFun cs.1.1.1.1.2 i d), cs.1.1.1.2), cs.1.1.2), cs.1.2), cs.2)
  | ⟨.inl .inA, i⟩, d =>
    ((((cs.1.1.1.1, ((cs.1.1.1.2.1.1, (updFun cs.1.1.1.2.1.2.1 i d, cs.1.1.1.2.1.2.2)), cs.1.1.1.2.2)), cs.1.1.2), cs.1.2), cs.2)
  | ⟨.inl .inH, i⟩, d =>
    ((((cs.1.1.1.1, ((cs.1.1.1.2.1.1, (cs.1.1.1.2.1.2.1, updFun cs.1.1.1.2.1.2.2 i d)), cs.1.1.1.2.2)), cs.1.1.2), cs.1.2), cs.2)
  | ⟨.inl .outA, i⟩, d =>
    ((((cs.1.1.1.1, (cs.1.1.1.2.1, (cs.1.1.1.2.2.1, (updFun cs.1.1.1.2.2.2.1 i d, cs.1.1.1.2.2.2.2)))), cs.1.1.2), cs.1.2), cs.2)
  | ⟨.inl .outH, i⟩, d =>
    ((((cs.1.1.1.1, (cs.1.1.1.2.1, (cs.1.1.1.2.2.1, (cs.1.1.1.2.2.2.1, updFun cs.1.1.1.2.2.2.2 i d)))), cs.1.1.2), cs.1.2), cs.2)
  | ⟨.inl (.segM s), i⟩, d =>
    ((cs.1.1, fun s' => if s' = s then ((cs.1.2 s').1, updFun (cs.1.2 s').2 i d) else cs.1.2 s'), cs.2)
  | ⟨.inr t, i⟩, d =>
    (cs.1, fun t' => if h : t' = t then updFun (cs.2 t') (h ▸ i) d else cs.2 t')

private theorem jLeafSalt_setLeaf_self
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) (ℓ : JLeafId) (d : Dig) :
    jLeafSalt (jCoinsSetLeaf cs ℓ d) ℓ = d := by
  rcases ℓ with ⟨t, i⟩
  rcases t with t | t
  · cases t with
    | te => exact updFun_self _ _ _
    | inA => exact updFun_self _ _ _
    | inH => exact updFun_self _ _ _
    | outA => exact updFun_self _ _ _
    | outH => exact updFun_self _ _ _
    | segM s =>
      dsimp only [jLeafSalt, jCoinsSetLeaf]
      rw [ite_eq_left rfl]
      exact updFun_self _ _ _
  · dsimp only [jLeafSalt, jCoinsSetLeaf]
    rw [dite_eq_left rfl]
    exact updFun_self _ _ _

private theorem jLeafSalt_setLeaf_ne
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) {ℓ₁ ℓ₂ : JLeafId} (h : ℓ₁ ≠ ℓ₂) (d : Dig) :
    jLeafSalt (jCoinsSetLeaf cs ℓ₁ d) ℓ₂ = jLeafSalt cs ℓ₂ := by
  rcases ℓ₁ with ⟨t₁, i₁⟩
  rcases ℓ₂ with ⟨t₂, i₂⟩
  rcases t₁ with t₁ | t₁ <;> rcases t₂ with t₂ | t₂
  · cases t₁ <;> cases t₂ <;> try rfl
    · exact updFun_ne _ (fun hi => h (congrArg (Sigma.mk _) hi.symm)) _
    · exact updFun_ne _ (fun hi => h (congrArg (Sigma.mk _) hi.symm)) _
    · exact updFun_ne _ (fun hi => h (congrArg (Sigma.mk _) hi.symm)) _
    · exact updFun_ne _ (fun hi => h (congrArg (Sigma.mk _) hi.symm)) _
    · exact updFun_ne _ (fun hi => h (congrArg (Sigma.mk _) hi.symm)) _
    · rename_i s₁ s₂
      dsimp only [jLeafSalt, jCoinsSetLeaf]
      by_cases hs : s₂ = s₁
      · subst hs
        rw [ite_eq_left rfl]
        exact updFun_ne _ (fun hi => h (congrArg (Sigma.mk _) hi.symm)) _
      · rw [ite_eq_right hs]
  · cases t₁ <;> rfl
  · cases t₂ <;> rfl
  · dsimp only [jLeafSalt, jCoinsSetLeaf]
    by_cases ht : t₂ = t₁
    · subst ht
      rw [dite_eq_left rfl]
      exact updFun_ne _ (fun hi => h (congrArg (Sigma.mk _) hi.symm)) _
    · rw [dite_eq_right ht]

private theorem jCoinsSetLeaf_get
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) (ℓ : JLeafId) :
    jCoinsSetLeaf cs ℓ (jLeafSalt cs ℓ) = cs := by
  rcases ℓ with ⟨t, i⟩
  rcases t with t | t
  · cases t with
    | te =>
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl) rfl) rfl
      exact updFun_eq_self (cs.1.1.1.1.2 : Fin (2 ^ 11) → Dig) i
    | inA =>
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl)) rfl) rfl) rfl
      exact updFun_eq_self (cs.1.1.1.2.1.2.1 : Fin (2 ^ 14) → Dig) i
    | inH =>
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl)) rfl) rfl) rfl
      exact updFun_eq_self (cs.1.1.1.2.1.2.2 : Fin (2 ^ 14) → Dig) i
    | outA =>
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))) rfl) rfl) rfl
      exact updFun_eq_self (cs.1.1.1.2.2.2.1 : Fin (2 ^ 14) → Dig) i
    | outH =>
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))) rfl) rfl) rfl
      exact updFun_eq_self (cs.1.1.1.2.2.2.2 : Fin (2 ^ 14) → Dig) i
    | segM s =>
      refine Prod.ext (Prod.ext rfl ?_) rfl
      funext s'
      by_cases hs : s' = s
      · subst hs
        dsimp only [jCoinsSetLeaf, jLeafSalt]
        rw [ite_eq_left rfl]
        exact Prod.ext rfl (updFun_eq_self _ _)
      · dsimp only [jCoinsSetLeaf]
        rw [ite_eq_right hs]
  · refine Prod.ext rfl ?_
    funext t'
    by_cases ht : t' = t
    · subst ht
      dsimp only [jCoinsSetLeaf, jLeafSalt]
      rw [dite_eq_left rfl]
      exact updFun_eq_self _ _
    · dsimp only [jCoinsSetLeaf]
      rw [dite_eq_right ht]

private theorem jCoinsSetLeaf_idem
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) (ℓ : JLeafId) (d₁ d₂ : Dig) :
    jCoinsSetLeaf (jCoinsSetLeaf cs ℓ d₁) ℓ d₂ = jCoinsSetLeaf cs ℓ d₂ := by
  rcases ℓ with ⟨t, i⟩
  rcases t with t | t
  · cases t with
    | te =>
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl) rfl) rfl
      exact updFun_idem (cs.1.1.1.1.2 : Fin (2 ^ 11) → Dig) i d₁ d₂
    | inA =>
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl)) rfl) rfl) rfl
      exact updFun_idem (cs.1.1.1.2.1.2.1 : Fin (2 ^ 14) → Dig) i d₁ d₂
    | inH =>
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl)) rfl) rfl) rfl
      exact updFun_idem (cs.1.1.1.2.1.2.2 : Fin (2 ^ 14) → Dig) i d₁ d₂
    | outA =>
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))) rfl) rfl) rfl
      exact updFun_idem (cs.1.1.1.2.2.2.1 : Fin (2 ^ 14) → Dig) i d₁ d₂
    | outH =>
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))) rfl) rfl) rfl
      exact updFun_idem (cs.1.1.1.2.2.2.2 : Fin (2 ^ 14) → Dig) i d₁ d₂
    | segM s =>
      refine Prod.ext (Prod.ext rfl ?_) rfl
      funext s'
      by_cases hs : s' = s
      · subst hs
        dsimp only [jCoinsSetLeaf]
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
        exact Prod.ext rfl (updFun_idem _ _ _ _)
      · dsimp only [jCoinsSetLeaf]
        rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hs]
  · refine Prod.ext rfl ?_
    funext t'
    by_cases ht : t' = t
    · subst ht
      dsimp only [jCoinsSetLeaf]
      rw [dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl]
      exact updFun_idem _ _ _ _
    · dsimp only [jCoinsSetLeaf]
      rw [dite_eq_right ht, dite_eq_right ht, dite_eq_right ht]

/-- The exact 194-tree / 121,702,400-leaf `SaltLens` on `JFullSaltedCoins`. -/
def jFullSaltedSaltLens
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) :
    SaltLens (JFullSaltedCoins rJ tJ rB tB) JLeafId Dig where
  get := jLeafSalt
  set := jCoinsSetLeaf
  get_set_self := jLeafSalt_setLeaf_self
  get_set_ne := fun cs _ _ d h => jLeafSalt_setLeaf_ne cs h d
  set_get := jCoinsSetLeaf_get
  set_set := jCoinsSetLeaf_idem

/-- **Universal 194-tree fresh-leaf counting (`hK`) on `JFullSaltedCoins`**:
for ANY of the `121,702,400` leaves `ℓ : JLeafId`, any query `P` exposing `jLeafSalt cs ℓ`
hits any fixed `z : Q` on at most `|Coins × Aux| / 2 ^ 256` pairs. -/
theorem jFullSalted_freshLeaf_card {Aux Q : Type} [Fintype Aux] [DecidableEq Q]
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (ℓ : JLeafId) (P : JFullSaltedCoins rJ tJ rB tB × Aux → Q)
    (extract : Q → Dig) (hex : ∀ p, extract (P p) = jLeafSalt p.1 ℓ) (z : Q) :
    (Finset.univ.filter (fun p : JFullSaltedCoins rJ tJ rB tB × Aux => P p = z)).card * 2 ^ 256 ≤
      Fintype.card (JFullSaltedCoins rJ tJ rB tB × Aux) :=
  (jFullSaltedSaltLens rJ tJ rB tB).freshLeaf_card ℓ P extract hex z

/-- **Universal 194-tree distinct-leaf collision counting (`hKc`) on `JFullSaltedCoins`**:
for ANY two distinct leaves `ℓ₁ ≠ ℓ₂` across any of the 194 Profile J Merkle trees,
`#{cs | P₁ cs = P₂ cs} * 2 ^ 256 ≤ |JFullSaltedCoins|`. -/
theorem jFullSalted_collPair_card {Q : Type} [DecidableEq Q]
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    {ℓ₁ ℓ₂ : JLeafId} (h : ℓ₁ ≠ ℓ₂)
    (P₁ P₂ : JFullSaltedCoins rJ tJ rB tB → Q) (extract : Q → Dig)
    (hex₁ : ∀ cs, extract (P₁ cs) = jLeafSalt cs ℓ₁)
    (hinv₂ : ∀ cs d, P₂ (jCoinsSetLeaf cs ℓ₁ d) = P₂ cs) :
    (Finset.univ.filter (fun cs : JFullSaltedCoins rJ tJ rB tB => P₁ cs = P₂ cs)).card * 2 ^ 256 ≤
      Fintype.card (JFullSaltedCoins rJ tJ rB tB) :=
  (jFullSaltedSaltLens rJ tJ rB tB).collPair_card h P₁ P₂ extract hex₁ hinv₂

/-- **Universal 194-tree hidden-leaf conditional query bound (`hU` / `hrKU`) on `JFullSaltedCoins`**:
for ANY unopened leaf `ℓ : JLeafId` across any of the 194 Profile J Merkle trees, any
`ℓ`-invariant receipt output `out`, and any adversary query set `Z' (out cs)` of size `≤ q₂`,
`#{cs | P cs ∈ Z' (out cs)} * 2 ^ 256 ≤ q₂ * |JFullSaltedCoins|`. -/
theorem jFullSalted_condFreshLeaf_card {Out Q : Type} [DecidableEq Q]
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (ℓ : JLeafId) (q₂ : ℕ)
    (out : JFullSaltedCoins rJ tJ rB tB → Out)
    (hout : ∀ cs d, out (jCoinsSetLeaf cs ℓ d) = out cs)
    (Z' : Out → Finset Q) (hZ : ∀ o, (Z' o).card ≤ q₂)
    (P : JFullSaltedCoins rJ tJ rB tB → Q) (extract : Q → Dig)
    (hex : ∀ cs, extract (P cs) = jLeafSalt cs ℓ) :
    (Finset.univ.filter (fun cs : JFullSaltedCoins rJ tJ rB tB => P cs ∈ Z' (out cs))).card * 2 ^ 256 ≤
      q₂ * Fintype.card (JFullSaltedCoins rJ tJ rB tB) :=
  (jFullSaltedSaltLens rJ tJ rB tB).condFreshLeaf_card ℓ q₂ out hout Z' hZ P extract hex

/-! ## 6. Concrete `jFullSaltedShieldProtocol` on `JFullSaltedCoins` -/

/-- **Full 194-tree salted concrete `ZK60.Protocol` wrapping `ShieldSample.receiptFromAdmissible`**:
instantiates `jShieldProtocol` directly on `Coins := JFullSaltedCoins rJ tJ rB tB` with
`drawsOf := fun _ _ _ cs => jInstallFullSaltedDraws dBase cs` (all 194 active Profile J tree salts
come from `cs`; legacy unused `b*` / `a*/h*/bnd` fields remain from `dBase`). -/
noncomputable def jFullSaltedShieldProtocol {Q D Salt Block Θ : Type}
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop) :
    Protocol Q D (JFullSaltedCoins rJ tJ rB tB) (classifyModelP R) :=
  jShieldProtocol R hR hWeights hIn hOut fam liftH
    (fun _ _ _ cs => jInstallFullSaltedDraws dBase cs) opensIn opensOut

/-- `jFullSaltedShieldProtocol` unconditionally satisfies `LeaksAtMost _ (classifyLeakP R)`. -/
theorem jFullSaltedShieldProtocol_leaksAtMost {Q D Salt Block Θ : Type}
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop) :
    LeaksAtMost
      (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
      (classifyLeakP R) :=
  jShieldProtocol_leaksAtMost R hR hWeights hIn hOut fam liftH
    (fun _ _ _ cs => jInstallFullSaltedDraws dBase cs) opensIn opensOut

/-- Successful release on `jFullSaltedShieldProtocol` verifies (`verify = true`), emits `28`
frames, and binds the exact public verdict. -/
theorem jFullSaltedShieldProtocol_prove_ok_verifies {Q D Salt Block Θ : Type}
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop)
    (H : Q → D) (tok : shieldS0.Tok → ℕ) (cs : JFullSaltedCoins rJ tJ rB tB)
    (v : ℕ) (fs : JFrames)
    (hok : (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut).prove
      H () tok cs = (some v, .ok fs)) :
    (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut).verify
      H () (some v) (.ok fs) = true ∧
      fs.length = segments ∧
      classifySpecP R tok = some v :=
  jShieldProtocol_prove_ok_verifies R hR hWeights hIn hOut fam liftH
    (fun _ _ _ cs => jInstallFullSaltedDraws dBase cs) opensIn opensOut H tok cs v fs hok

/-- Direct D63 `ZeroKnowledgeL`, `SemanticHidingL`, and seeded `CoinExpanderIndist` transfer on
`jFullSaltedShieldProtocol` from any `JVerdictNativeFSWitness`. -/
theorem jFullSaltedShieldProtocol_ideal_and_seeded {Q D NativeCoins Salt Block Θ : Type}
    [DecidableEq Q] [Fintype Q] [Fintype D] [Nonempty D] [Inhabited D]
    [Fintype NativeCoins] [Nonempty NativeCoins] [Inhabited NativeCoins]
    (R : ClassifyRunPublicP shieldS0) (geom : JChunkGeom)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop)
    (W : JVerdictNativeFSWitness R
      (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut))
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
  jShieldProtocol_ideal_and_seeded R geom hR hWeights hIn hOut fam liftH
    (fun _ _ _ cs => jInstallFullSaltedDraws dBase cs) opensIn opensOut W expand Bsamp hSamp

/-! ## 7. Owned D103 Non-Vacuity Witness & Discriminating Negative Control -/

/-- Discriminating negative control on `SaltLens`: two distinct leaves (`jointSrc` leaf 0 vs
`blkA 0` leaf 0) remain strictly distinct in `JLeafId`, and `Fintype.card JTreeId = 194 ≠ 193`. -/
theorem jFullSalted_distinct_leaves_fixture :
    let ℓ₁ : JLeafId := ⟨.inr .jointSrc, ⟨0, by decide⟩⟩
    let ℓ₂ : JLeafId := ⟨.inr (.blkA ⟨0, by decide⟩), ⟨0, by decide⟩⟩
    ℓ₁ ≠ ℓ₂ ∧
      Fintype.card JTreeId = 194 ∧
      Fintype.card JTreeId ≠ 193 ∧
      Fintype.card JLeafId = jZKShape.leaves := by
  refine ⟨by decide, ?_, ?_, jLeafId_card_eq⟩
  · rw [jTreeId_card_eq, jTotalTrees_eq]
  · rw [jTreeId_card_eq, jTotalTrees_eq]; decide

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises exactCount := exactCount = true
  honestAccepts exactCount :=
    let targetTrees := if exactCount then 194 else 193
    Fintype.card JTreeId = targetTrees ∧
      Fintype.card JLeafId = jZKShape.leaves ∧
      (∀ (rJ : JJointFirstRung) (tJ : JJointTailChain)
         (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain),
        2 ^ 512 ∣ Fintype.card (JFullSaltedCoins rJ tJ rB tB))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl,
    ⟨jFullSalted_distinct_leaves_fixture.2.1,
     jLeafId_card_eq,
     fun rJ tJ rB tB => jFullSalted_h512 rJ tJ rB tB⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
