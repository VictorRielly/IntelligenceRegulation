/-
D63 for profile J (`w16b6j-dev-v1`), lane J3 (the B6b tower's zero knowledge), MILESTONE 3: the tower's Merkle layer
composed with milestone 2's view, and the view at a value vector of the random oracle (the form the W16R2 Fiat–Shamir
step consumes). The first rung is NOT modelled (D89 may change it); W2's data matrix is taken as given.

Read 2026-12-01 at head 7bd807d98 (paths relative to `ops/zkp-mvp/gpu-metal/`; nothing there is changed):
* the commitments: `wide/row_fold/native.rs:470-534` (`Oracle::commit_with`: every physical row is encoded, each of the
  `2^code_log` columns is hashed under the role's COLUMN key (`:496`), each column gets its own fresh 32-byte salt
  `coins.salt()` (`:503`, `:192-194`), the leaf is `salt_leaf_keyed(column digest, salt)` under the role's LEAF key
  (`:505-509`, `zkp-core/src/pcs.rs:725-730`), the tree is `MerkleTree::build_keyed` under the role's NODE key (`:511`);
  `open(at)` gives the column's words, its salt and its path (`:522-533`)); the role tags `switch-w2`, `switch-w3`,
  `switch-w4`, `switch-base-mask` (`:159-170`), each a keyed profile with distinct column, leaf, node and transcript
  keys (`zkp-core/src/hashtag.rs:92-101`);
* what the tower sends from them (`wide/row_fold/native/tower.rs:280-301`, `:455-460`; wire
  `multiproof/src/wide/tower.rs:23-55`): per later transition the NEXT rung's root (`next_root`, `:138`) and, at each
  sampled position, the SOURCE rung's column, salt and path (`:139-146`); at BASE the independent mask's root (`:369-379`)
  and, at each BASE position, W4's column and the mask's column with their salts and paths (`:390-397`). W2's root is
  sent by the first rung (`first.w2_root`, `:678`); the same `Transition` and `prove_base` serve J (`joint.rs:203-223`).
  Every W2, W3, W4 and mask oracle is opened at exactly one place (`tower.rs:144`, `:394-395`; checked by `grep`).
* the transcripts (for part (2)): each transition and BASE run on `batch.transcript()` (`tower.rs:91`, `:168`, `:321`),
  a clone of the BAT draws' state (`bat.rs:35-37`); the tower's own chain starts from the parent digest
  (`tower.rs:557-564` `context`, `native.rs:388-397` the rung transcript), which `source.rs:251-271` derives from the
  classifier transcript (`Transcript::new_tagged("b6b-source-bat-outer-anchor", K_open)`, then the profile key, the
  outer STATE and the outer COUNTER absorbed); J's from `joint.rs:120-130` (key `K_joint`, outer key, outer state,
  counter, J's root, the shapes). Back in the parent, the tower's terminal state and draw count are absorbed
  (`tower.rs:898-901`). `Transcript::new_tagged` starts from `H_K("hashline-v1/" ‖ domain)`, a constant; `absorb`
  hashes `state ‖ len ‖ label ‖ len ‖ data` and a squeeze `state ‖ "squeeze" ‖ counter` (`zkp-core/src/transcript.rs:
  40-45`, `:59-75`, `:120-130`).

The model.
* (1) **Fixed challenges, the random-oracle Merkle layer** (`HidingMerkle.lean`'s model, unchanged: one uniform oracle
  `H : Q → Dg`, an injective leaf encoding `enc` of (content, salt), `q`-query distinguishers `OC`). The four trees
  the tower's view touches are W2's, W3's, W4's and BASE's mask (`TowerLeaf`). A leaf's content is `(tree tag,
  H(colQ column))`: the tag stands for the role's leaf key, `colQ` for the role's keyed column hash (the column's
  `TowerCol` constructor names the tree); `hsep` says no column-hash query is a salted-leaf query (distinct keys, D19
  T-1). Each column is exactly what the oracle commits: every data row's coefficient-form value and U's (W2, W3), W4's
  one row, the mask's one row (`TowerAt.cols`). The distinguisher sees milestone 2's whole view, EVERY level of the
  four trees (so every root and every path) and the opened leaves' salts.
* (2) **At a value vector** (`ZKW16Step.lean`'s model): a receipt is `out x c v`, a function of the input, the coins and
  the values `v` the oracle returns at the programmed points (transcript absorbs and squeezes, salted leaves, nodes).
  At a fixed `v` the challenges (`ε`, `ρ`, the positions, the BAT draws, `λ`) are functions of `v`, and so are every
  root and path (node values); the opened salts are coins. `fs_step`'s premise `hHV` is a law equality of `out` at
  every `v`.

What is proved:
* `tsum_mul_map_eq`, `tsum_avg_le`, `viewLeafReal_eq_tsum`, `leafIdeal_congr_opened`: averaging lemmas.
* **`viewLeaf_hiding`**: a view whose law is the same for two inputs, together with salted leaves whose OPENED contents
  are a function of the view, is told apart by a `q`-query distinguisher that sees the view, every leaf digest and the
  opened salts with advantage at most `2·n·(n + q)/|S|`. The proof applies `saltedLeaves_real_ideal` for each fixed
  value of the view's coins, and the law equality to the ideal worlds (which depend on the coins only through the view).
* `towerTrees`, `towerTrees_bounded`: the four trees as one oracle computation, `Σ (2^h − 1)` node queries.
* `TowerAt` (one set of challenges and layouts on three rungs), `TowerAt.Ok` (milestone 2's premises), `TowerAt.law_eq`
  (milestone 2 restated on it), `TowerAt.cols`, `TowerAt.openedCol`, **`TowerAt.cols_opened`** (an opened column is read
  off the view).
* **`TowerAt.merkle_hiding_of_law`**, **`TowerAt.merkle_hiding`**, `blockTowerV2_merkle_hiding`,
  `jointTower_merkle_hiding`: **the tower's view from W2 down to BASE together with the four trees (every root and
  path) and the opened salts, for two W2 matrices with the same claimed value, is told apart by a `q`-query
  distinguisher with advantage at most `2·n·(n + t + q)/|S|`**, `n` the total leaf count (`2^18 + 2^15 + 2·2^16` for
  the /2 block tower, `2^18 + 2^14 + 2·2^15` for J: `blockTowerV2_leafCount`, `jointTower_leafCount`), `t = n − 4` the
  node queries. With 256-bit salts: below `q·2^-236 + 2^-216`.
* `law_eq_salts`, **`TowerAt.receipt_law_eq_at`**: (2) at every value vector `v`, with every challenge and layout a
  function of `v` (`chal v`), the opened set the positions of `chal v`, and any receipt `out v view (opened salts)`:
  the receipt's law over all the coins (the tower's coins and the salts) is the same for two W2 matrices with the same
  claimed value at `chal v`. This is `fs_step`'s `hHV` for the tower's layer.

What is NOT proved here, and is needed for the Fiat–Shamir statement of the tower (part (2) of the lane):
* `fs_step` itself is applied to a whole receipt (`FSModel`): its points `pts` (every absorb and squeeze of the
  classifier transcript AND of each nested tower transcript, every salted leaf, every node), `dep` (the column-hash
  points), `causal`, `sep`, the visible set and `vp`/`vis_pts` (each visible point read off the receipt: needs the
  byte encoding of every tower absorb, i.e. J5's executable tower verifier on the nested chain, `FSTree*`), and the
  counts `hK`, `hKc`, `hU`. They are statements about the whole J receipt (J9), as they were for W16R2
  (`HonestShieldU1ZK*`); the tower contributes this file's law at `v`.
* The NESTED TRANSCRIPT KEY DERIVATION (the plan's "assumed injective"), stated precisely: `hKc` needs the programmed
  points pairwise distinct and outside `dep`. For the tower's chains this holds when (K1) the transcript keys
  `K_open`, `K_joint` and the classifier's key are pairwise distinct (`blake3::derive_key` of distinct profile strings;
  modelled as distinct members of the keyed family, D19 T-1), (K2) within one key the start domains are distinct
  (`"b6b-source-bat-outer-anchor"`, `"b6b-native-tower-plan"`, the profile string) and no start input decodes as an
  absorb or squeeze input (`FSChain`'s `decodeLink_none_of_long` pattern), and (K3) the 32-byte parent STATES absorbed
  as the first links of the 26 block towers' anchors (`source.rs:267`) are pairwise distinct, and so are J's
  (`joint.rs:123`). (K3) is the injectivity the plan assumes: every tower's chain starts from the SAME constant under
  `K_open`, so two towers' chains are separated only by the parent state each absorbs; the parent states are
  programmed values (squeeze or absorb outputs), so (K3) fails only on an output collision, which `hKc`'s collision
  count bounds by about `(number of points)²/2^256`. No absorbed value is hidden: the tower absorbs only roots,
  `batch.target` (recomputed by the verifier), the U sum, the round words, BASE's mask target and responses, the shapes
  and the parent state and counter (`tower.rs:48-73`, `:303-345`), all in the receipt or functions of it.
* The first rung, and the joint form with it (W2's carried pads and U are its coins; W2's claimed value is a public
  function of its view): its coin shift must keep W2's claimed value, then `law_compose` with this file's law.

KILL line (plan §4, the lane brief): NOT met. Every leaf of the four trees is salted with its own fresh salt (`:503`),
no salt is reused (one `coins.salt()` per column, per tree), every column hash and leaf hash is keyed per role and per
kind, every opened leaf's content is in milestone 2's view, and no challenge is derived from a hidden value without a
salted commitment in between (above).
-/
import ZK60Formal.B6bTowerHiding

namespace ZK60.B6b

open scoped ENNReal
open ZK60.Hiding

/-! ## Averages -/

section Avg

/-- An average against a pushforward is the average of the composite. -/
theorem tsum_mul_map_eq {α β : Type} (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) :
    ∑' b, (p.map f) b * g b = ∑' a, p a * g (f a) := by
  classical
  simp only [PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (f a) (fun b hb => by simp [hb])]
  simp

/-- A pointwise bound up to `β` is a bound on average up to `β`. -/
theorem tsum_avg_le {α : Type} (p : PMF α) (u w : α → ℝ≥0∞) (β : ℝ≥0∞) (h : ∀ c, u c ≤ w c + β) :
    ∑' c, p c * u c ≤ ∑' c, p c * w c + β := by
  calc ∑' c, p c * u c ≤ ∑' c, p c * (w c + β) := ENNReal.tsum_le_tsum (fun c => by gcongr; exact h c)
    _ = ∑' c, p c * w c + ∑' c, p c * β := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun c => ?_
        ring
    _ = ∑' c, p c * w c + β := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Avg

/-! ## A view with a data-independent law, and salted leaves over it -/

section ViewLeaves

variable {Q Dg X S C V : Type} {n : ℕ}
variable [Fintype Q] [DecidableEq Q] [Fintype Dg] [Nonempty Dg] [Fintype S] [Nonempty S] [Fintype C] [Nonempty C]

/-- The real world with a view: uniform coins `c` (the view's), a uniform oracle and uniform salts; the distinguisher
gets the view, every salted leaf digest and the opened salts. -/
noncomputable def viewLeafReal (enc : X → S → Q) (O : Finset (Fin n)) (view : C → V)
    (x : C → (Q → Dg) → Fin n → X) (A : V → (Fin n → Dg) → (Fin n → Option S) → OC Q Dg Bool) : ℝ≥0∞ :=
  (PMF.uniformOfFintype (C × ((Q → Dg) × (Fin n → S)))).toOuterMeasure
    {ω | (A (view ω.1) (saltedLeaves enc ω.2.1 (x ω.1 ω.2.1) ω.2.2) (revealSalts O ω.2.2)).run ω.2.1 = true}

/-- The real world with a view is the average over the view's coins of `HidingMerkle.lean`'s real world. -/
theorem viewLeafReal_eq_tsum (enc : X → S → Q) (O : Finset (Fin n)) (view : C → V)
    (x : C → (Q → Dg) → Fin n → X) (A : V → (Fin n → Dg) → (Fin n → Option S) → OC Q Dg Bool) :
    viewLeafReal enc O view x A = ∑' c, (PMF.uniformOfFintype C) c * leafReal enc O (x c) (A (view c)) := by
  rw [viewLeafReal, uniform_prod_eq_bind, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun c => ?_
  rw [PMF.toOuterMeasure_map_apply]
  rfl

/-- The ideal world reads the contents only at the opened leaves. -/
theorem leafIdeal_congr_opened (enc : X → S → Q) (O : Finset (Fin n)) (x x' : (Q → Dg) → Fin n → X)
    (hxO : ∀ H j, j ∈ O → x H j = x' H j) (A : (Fin n → Dg) → (Fin n → Option S) → OC Q Dg Bool) :
    leafIdeal enc O x A = leafIdeal enc O x' A := by
  have hl : ∀ H σ L, idealLeaves enc O H (x H) σ L = idealLeaves enc O H (x' H) σ L := by
    intro H σ L
    funext j
    simp only [idealLeaves]
    by_cases hj : j ∈ O
    · rw [ite_eq_left hj, ite_eq_left hj, hxO H j hj]
    · rw [ite_eq_right hj, ite_eq_right hj]
  simp only [leafIdeal, hl]

/-- **A view with a data-independent law, together with salted leaves whose opened contents it shows.** Let two inputs
give views `view`, `view'` with the same law over the coins `C`, and leaf contents `x`, `x'` (functions of the coins and
of the oracle, reading the oracle only away from the salted-leaf points) whose OPENED entries are a function `xo` of
the view. Then a distinguisher that sees the view, every leaf digest and the opened salts, and makes at most `q` oracle
queries, tells the two inputs apart with advantage at most `2·n·(n + q)/|S|`, in both directions. -/
theorem viewLeaf_hiding [DecidableEq S] (enc : X → S → Q)
    (henc : ∀ a b a' b', enc a b = enc a' b' → a = a' ∧ b = b') (O : Finset (Fin n)) (view view' : C → V)
    (hlaw : (PMF.uniformOfFintype C).map view = (PMF.uniformOfFintype C).map view')
    (x x' : C → (Q → Dg) → Fin n → X)
    (hx : ∀ c (H H' : Q → Dg), (∀ y, (∀ a b, enc a b ≠ y) → H y = H' y) → x c H = x c H')
    (hx' : ∀ c (H H' : Q → Dg), (∀ y, (∀ a b, enc a b ≠ y) → H y = H' y) → x' c H = x' c H')
    (xo : V → (Q → Dg) → Fin n → X)
    (hxo : ∀ c H j, j ∈ O → x c H j = xo (view c) H j) (hxo' : ∀ c H j, j ∈ O → x' c H j = xo (view' c) H j)
    (q : ℕ) (A : V → (Fin n → Dg) → (Fin n → Option S) → OC Q Dg Bool) (hA : ∀ v ℓ ρ, (A v ℓ ρ).Bounded q) :
    viewLeafReal enc O view x A ≤ viewLeafReal enc O view' x' A + 2 * leafBound n q S
      ∧ viewLeafReal enc O view' x' A ≤ viewLeafReal enc O view x A + 2 * leafBound n q S := by
  obtain ⟨g, hgdef⟩ : ∃ g : V → ℝ≥0∞, g = fun v => leafIdeal enc O (xo v) (A v) := ⟨_, rfl⟩
  have side : ∀ (vw : C → V) (xx : C → (Q → Dg) → Fin n → X),
      (∀ c (H H' : Q → Dg), (∀ y, (∀ a b, enc a b ≠ y) → H y = H' y) → xx c H = xx c H') →
      (∀ c H j, j ∈ O → xx c H j = xo (vw c) H j) →
      viewLeafReal enc O vw xx A ≤ ∑' c, (PMF.uniformOfFintype C) c * g (vw c) + leafBound n q S
        ∧ ∑' c, (PMF.uniformOfFintype C) c * g (vw c) ≤ viewLeafReal enc O vw xx A + leafBound n q S := by
    intro vw xx hxx hxxo
    have hI : ∀ c, leafIdeal enc O (xx c) (A (vw c)) = g (vw c) := fun c => by
      rw [hgdef]
      exact leafIdeal_congr_opened enc O (xx c) (xo (vw c)) (hxxo c) (A (vw c))
    have hRI := fun c => saltedLeaves_real_ideal enc henc O (xx c) (hxx c) q (A (vw c)) (hA (vw c))
    rw [viewLeafReal_eq_tsum]
    exact ⟨tsum_avg_le _ _ _ _ (fun c => by rw [← hI c]; exact (hRI c).1),
      tsum_avg_le _ _ _ _ (fun c => by rw [← hI c]; exact (hRI c).2)⟩
  have hg : ∑' c, (PMF.uniformOfFintype C) c * g (view c) = ∑' c, (PMF.uniformOfFintype C) c * g (view' c) := by
    rw [← tsum_mul_map_eq (PMF.uniformOfFintype C) view g, hlaw, tsum_mul_map_eq]
  obtain ⟨a1, a2⟩ := side view x hx hxo
  obtain ⟨b1, b2⟩ := side view' x' hx' hxo'
  rw [two_mul]
  constructor
  · calc viewLeafReal enc O view x A ≤ ∑' c, (PMF.uniformOfFintype C) c * g (view c) + leafBound n q S := a1
      _ = ∑' c, (PMF.uniformOfFintype C) c * g (view' c) + leafBound n q S := by rw [hg]
      _ ≤ (viewLeafReal enc O view' x' A + leafBound n q S) + leafBound n q S := by gcongr
      _ = viewLeafReal enc O view' x' A + (leafBound n q S + leafBound n q S) := by rw [add_assoc]
  · calc viewLeafReal enc O view' x' A ≤ ∑' c, (PMF.uniformOfFintype C) c * g (view' c) + leafBound n q S := b1
      _ = ∑' c, (PMF.uniformOfFintype C) c * g (view c) + leafBound n q S := by rw [hg]
      _ ≤ (viewLeafReal enc O view x A + leafBound n q S) + leafBound n q S := by gcongr
      _ = viewLeafReal enc O view x A + (leafBound n q S + leafBound n q S) := by rw [add_assoc]

end ViewLeaves

/-! ## The four trees of the tower from W2 down -/

section Trees

variable {Q Dg : Type}

/-- The leaves of the four trees the view from W2 down touches: W2's (opened by the second transition), W3's (by the
third), W4's and BASE's independent mask (both at BASE's positions). -/
abbrev TowerLeaf (N2 N3 N4 : ℕ) := Fin N2 ⊕ Fin N3 ⊕ Fin N4 ⊕ Fin N4

/-- A column of one of the four trees: W2's (every data row and U), W3's (every data row and U), W4's one row, the
mask's one row. The constructor names the tree (the role whose keys hash it). -/
abbrev TowerCol (F : Type) (r2 r3 : ℕ) := ((Fin r2 → F) × F) ⊕ ((Fin r3 → F) × F) ⊕ F ⊕ F

/-- The tree a leaf belongs to (the role's leaf key). -/
def leafTag {N2 N3 N4 : ℕ} : TowerLeaf N2 N3 N4 → Fin 4 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2) (fun _ => 3)))

/-- The four trees' levels (every root and every path), each tree from its leaves with its own node encoding
(the role's node key). -/
def towerTrees (node : Fin 4 → Dg → Dg → Q) (h2 h3 h4 : ℕ) {nl : ℕ}
    (eL : Fin nl ≃ TowerLeaf (2 ^ h2) (2 ^ h3) (2 ^ h4)) (ℓ : Fin nl → Dg) :
    OC Q Dg (List (List Dg) × List (List Dg) × List (List Dg) × List (List Dg)) :=
  (merkleLevels (node 0) h2 (fun j => ℓ (eL.symm (Sum.inl j)))).bind fun t2 =>
    (merkleLevels (node 1) h3 (fun j => ℓ (eL.symm (Sum.inr (Sum.inl j))))).bind fun t3 =>
      (merkleLevels (node 2) h4 (fun j => ℓ (eL.symm (Sum.inr (Sum.inr (Sum.inl j)))))).bind fun t4 =>
        (merkleLevels (node 3) h4 (fun j => ℓ (eL.symm (Sum.inr (Sum.inr (Sum.inr j)))))).bind fun tM =>
          .ret (t2, t3, t4, tM)

/-- The four trees cost `Σ (2^h − 1)` node queries. -/
theorem towerTrees_bounded (node : Fin 4 → Dg → Dg → Q) (h2 h3 h4 : ℕ) {nl : ℕ}
    (eL : Fin nl ≃ TowerLeaf (2 ^ h2) (2 ^ h3) (2 ^ h4)) (ℓ : Fin nl → Dg) :
    (towerTrees node h2 h3 h4 eL ℓ).Bounded ((2 ^ h2 - 1) + (2 ^ h3 - 1) + (2 ^ h4 - 1) + (2 ^ h4 - 1)) := by
  have h := OC.Bounded.bind (merkleLevels_bounded (node 0) h2 (fun j => ℓ (eL.symm (Sum.inl j)))) fun t2 =>
    OC.Bounded.bind (merkleLevels_bounded (node 1) h3 (fun j => ℓ (eL.symm (Sum.inr (Sum.inl j))))) fun t3 =>
      OC.Bounded.bind (merkleLevels_bounded (node 2) h4 (fun j => ℓ (eL.symm (Sum.inr (Sum.inr (Sum.inl j))))))
        fun t4 => OC.Bounded.bind (merkleLevels_bounded (node 3) h4
          (fun j => ℓ (eL.symm (Sum.inr (Sum.inr (Sum.inr j)))))) fun tM =>
            (show (OC.ret (t2, t3, t4, tM) : OC Q Dg (List (List Dg) × List (List Dg) × List (List Dg) ×
              List (List Dg))).Bounded 0 from trivial)
  refine h.mono ?_
  omega

end Trees

/-! ## One tower at one set of challenges -/

/-- The tower from W2 down to BASE at one set of challenges and layouts (milestone 2's parameters of `TowerHides`):
W2's transition (`P`, `G`), the layout `e3` of W2's carried cells into W3 (`fl3` fill words), W3's transition (`P3`,
`G3`), the layout `e4` of W3's carried cells into W4 (`fl4` fill words), BASE's positions `s4` and `λ`, and the coset
`h·⟨ω⟩` of each domain. -/
structure TowerAt (F : Type) (a b c : Rung) (fl3 fl4 : ℕ) where
  P : LaterPub F a.rows a.width a.checks (2 ^ a.codeLog)
  G : (Fin a.rows → Fin a.width → F) → ℕ → F × F × F
  e3 : Fin b.rows × Fin b.width ≃ Cells a.width a.pads a.foldRounds fl3
  P3 : LaterPub F b.rows b.width b.checks (2 ^ b.codeLog)
  G3 : (Fin b.rows → Fin b.width → F) → ℕ → F × F × F
  e4 : Fin c.width ≃ Cells b.width b.pads b.foldRounds fl4
  s4 : Fin c.checks → Fin (2 ^ c.codeLog)
  lam : F
  h : F
  ω2 : F
  ω3 : F
  ω4 : F

/-- The view's type: W2's transition view, W3's, and BASE's (milestone 2's `towerView`). -/
abbrev TowerViewT (F : Type) (a b c : Rung) :=
  (F × (Fin a.foldRounds → F × F) × (Fin a.rows → Fin a.checks → F) × (Fin a.checks → F)) ×
    ((F × (Fin b.foldRounds → F × F) × (Fin b.rows → Fin b.checks → F) × (Fin b.checks → F)) ×
      (F × (Fin c.width → F) × (Fin c.pads → F) × (Fin c.checks → F) × (Fin c.checks → F)))

/-- The coins of the view (milestone 2's): W2's coins and W3's fill, W3's coins and W4's fill, BASE's coins. -/
abbrev TowerCoins (F : Type) (a b c : Rung) (fl3 fl4 : ℕ) :=
  (LaterCoins F a.rows a.pads a.foldRounds × (Fin fl3 → F)) ×
    ((LaterCoins F b.rows b.pads b.foldRounds × (Fin fl4 → F)) × BaseCoins F c.width c.pads)

namespace TowerAt

variable {F : Type} [Field F] {a b c : Rung} {fl3 fl4 : ℕ} (t : TowerAt F a b c fl3 fl4)

/-- BASE's domain. -/
def X4 : Fin (2 ^ c.codeLog) → F := fun j => t.h * t.ω4 ^ (j : ℕ)

/-- The view from W2 down to BASE (milestone 2's `towerView`). -/
def view (D : Fin a.rows → Fin a.width → F) : TowerCoins F a b c fl3 fl4 → TowerViewT F a b c :=
  towerView (Q4 := c.pads) t.P t.G t.e3 t.P3 t.G3 t.e4 t.X4 t.s4 t.lam D

/-- Milestone 2's premises on one set of challenges: `2 ≠ 0`, the coset conditions, the domains, W3's claimed weights
through the layout, and the honest unmasked rounds of W2 and W3. -/
def Ok : Prop :=
  (2 : F) ≠ 0 ∧ t.h ≠ 0 ∧ t.h ^ 2 ^ a.codeLog ≠ 1 ∧ t.h ^ 2 ^ b.codeLog ≠ 1 ∧ t.h ^ 2 ^ c.codeLog ≠ 1 ∧
    IsPrimitiveRoot t.ω2 (2 ^ a.codeLog) ∧ IsPrimitiveRoot t.ω3 (2 ^ b.codeLog) ∧
    IsPrimitiveRoot t.ω4 (2 ^ c.codeLog) ∧
    t.P.X = (fun j : Fin (2 ^ a.codeLog) => t.h * t.ω2 ^ (j : ℕ)) ∧
    t.P3.X = (fun j : Fin (2 ^ b.codeLog) => t.h * t.ω3 ^ (j : ℕ)) ∧
    t.P3.w = (fun i j => batWeight t.P (t.e3 (i, j))) ∧
    (∀ D, FoldChain a.foldRounds t.P.rho (t.G D) (rowClaim t.P.w D) (∑ j, t.P.cf j * rowFold t.P.L D j)) ∧
    (∀ D, FoldChain b.foldRounds t.P3.rho (t.G3 D) (rowClaim t.P3.w D) (∑ j, t.P3.cf j * rowFold t.P3.L D j))

/-- **Milestone 2 on one set of challenges**: the view's law depends on W2's data only through its claimed value. -/
theorem law_eq [Fintype F] (hok : Rung.towerOk a b c = true) (ht : t.Ok) (D D' : Fin a.rows → Fin a.width → F)
    (hD : rowClaim t.P.w D = rowClaim t.P.w D') :
    (PMF.uniformOfFintype (TowerCoins F a b c fl3 fl4)).map (t.view D)
      = (PMF.uniformOfFintype (TowerCoins F a b c fl3 fl4)).map (t.view D') := by
  obtain ⟨h2, hh0, hha, hhb, hhc, hωa, hωb, hωc, hPX, hP3X, hw3, hG, hG3⟩ := ht
  exact towerHides_of_rungs a b c hok fl3 fl4 t.P t.G t.e3 t.P3 t.G3 t.e4 t.s4 t.lam t.h t.ω2 t.ω3 t.ω4 h2 hh0 hha
    hhb hhc hωa hωb hωc hPX hP3X hw3 hG hG3 D D' hD

/-- W3's data: W2's carried cells under the layout (as in `towerView`). -/
def d3 (D : Fin a.rows → Fin a.width → F) (p : TowerCoins F a b c fl3 fl4) : Fin b.rows → Fin b.width → F :=
  fun i j => carryCells t.P D p.1.1 p.1.2 (t.e3 (i, j))

/-- W4's one row: W3's carried cells under the layout (as in `lowerView`). -/
def d4 (D : Fin a.rows → Fin a.width → F) (p : TowerCoins F a b c fl3 fl4) : Fin c.width → F :=
  fun j => carryCells t.P3 (t.d3 D p) p.2.1.1 p.2.1.2 (t.e4 j)

/-- **Every column of the four trees**, as the oracles commit them: at W2's point `X j`, every data row's
coefficient-form value with its own pads and U's (the U row: U's words zero to the width, U's pads); the same at W3
on W2's carried cells with W3's coins; W4's row with W4's pads; the mask `(dm, dp)`. -/
def cols (D : Fin a.rows → Fin a.width → F) (p : TowerCoins F a b c fl3 fl4) :
    TowerLeaf (2 ^ a.codeLog) (2 ^ b.codeLog) (2 ^ c.codeLog) → TowerCol F a.rows b.rows :=
  Sum.elim (fun j => Sum.inl (fun i => rungEval (D i) (p.1.1.1 i) (t.P.X j),
      rungEval (uRow a.width p.1.1.2.1) p.1.1.2.2 (t.P.X j)))
    (Sum.elim (fun j => Sum.inr (Sum.inl (fun i => rungEval (t.d3 D p i) (p.2.1.1.1 i) (t.P3.X j),
        rungEval (uRow b.width p.2.1.1.2.1) p.2.1.1.2.2 (t.P3.X j))))
      (Sum.elim (fun j => Sum.inr (Sum.inr (Sum.inl (rungEval (t.d4 D p) p.2.2.2.2 (t.X4 j)))))
        (fun j => Sum.inr (Sum.inr (Sum.inr (rungEval p.2.2.1 p.2.2.2.1 (t.X4 j)))))))

/-- The opened leaves: W2's at the second transition's positions, W3's at the third's, W4's and the mask's at BASE's. -/
def Opened : TowerLeaf (2 ^ a.codeLog) (2 ^ b.codeLog) (2 ^ c.codeLog) → Prop :=
  Sum.elim (fun j => ∃ u, t.P.s u = j)
    (Sum.elim (fun j => ∃ u, t.P3.s u = j) (Sum.elim (fun j => ∃ u, t.s4 u = j) (fun j => ∃ u, t.s4 u = j)))

open Classical in
/-- An opened column read off the view (at any position that sampled it; zero at an unopened leaf, never used). -/
noncomputable def openedCol (v : TowerViewT F a b c) :
    TowerLeaf (2 ^ a.codeLog) (2 ^ b.codeLog) (2 ^ c.codeLog) → TowerCol F a.rows b.rows :=
  Sum.elim
    (fun j => if hj : ∃ u, t.P.s u = j then Sum.inl (fun i => v.1.2.2.1 i hj.choose, v.1.2.2.2 hj.choose)
      else Sum.inl 0)
    (Sum.elim
      (fun j => if hj : ∃ u, t.P3.s u = j then
          Sum.inr (Sum.inl (fun i => v.2.1.2.2.1 i hj.choose, v.2.1.2.2.2 hj.choose))
        else Sum.inr (Sum.inl 0))
      (Sum.elim
        (fun j => if hj : ∃ u, t.s4 u = j then Sum.inr (Sum.inr (Sum.inl (v.2.2.2.2.2.1 hj.choose)))
          else Sum.inr (Sum.inr (Sum.inl 0)))
        (fun j => if hj : ∃ u, t.s4 u = j then Sum.inr (Sum.inr (Sum.inr (v.2.2.2.2.2.2 hj.choose)))
          else Sum.inr (Sum.inr (Sum.inr 0)))))

/-- **An opened column is read off the view**: W2's and W3's opened columns are the transitions' `rungColumns` and U
values, W4's and the mask's are BASE's two columns. -/
theorem cols_opened (D : Fin a.rows → Fin a.width → F) (p : TowerCoins F a b c fl3 fl4) :
    ∀ ℓ, t.Opened ℓ → t.cols D p ℓ = t.openedCol (t.view D p) ℓ := by
  rintro (j | j | j | j) hj
  · simp only [Opened, Sum.elim_inl] at hj
    simp only [openedCol, Sum.elim_inl, dite_eq_left hj]
    generalize hu : hj.choose = u
    have hs : t.P.s u = j := hu ▸ hj.choose_spec
    subst hs
    rfl
  · simp only [Opened, Sum.elim_inl, Sum.elim_inr] at hj
    simp only [openedCol, Sum.elim_inl, Sum.elim_inr, dite_eq_left hj]
    generalize hu : hj.choose = u
    have hs : t.P3.s u = j := hu ▸ hj.choose_spec
    subst hs
    rfl
  · simp only [Opened, Sum.elim_inl, Sum.elim_inr] at hj
    simp only [openedCol, Sum.elim_inl, Sum.elim_inr, dite_eq_left hj]
    generalize hu : hj.choose = u
    have hs : t.s4 u = j := hu ▸ hj.choose_spec
    subst hs
    rfl
  · simp only [Opened, Sum.elim_inr] at hj
    simp only [openedCol, Sum.elim_inr, dite_eq_left hj]
    generalize hu : hj.choose = u
    have hs : t.s4 u = j := hu ▸ hj.choose_spec
    subst hs
    rfl

variable {Q Dg S : Type}

/-- The leaf contents: the tree's tag and the keyed column digest `H(colQ column)`. -/
def leaves (colQ : TowerCol F a.rows b.rows → Q) {nl : ℕ}
    (eL : Fin nl ≃ TowerLeaf (2 ^ a.codeLog) (2 ^ b.codeLog) (2 ^ c.codeLog)) (D : Fin a.rows → Fin a.width → F)
    (p : TowerCoins F a b c fl3 fl4) (H : Q → Dg) : Fin nl → Fin 4 × Dg :=
  fun j => (leafTag (eL j), H (colQ (t.cols D p (eL j))))

/-- The opened leaves' contents, from the view. -/
noncomputable def openedLeaves (colQ : TowerCol F a.rows b.rows → Q) {nl : ℕ}
    (eL : Fin nl ≃ TowerLeaf (2 ^ a.codeLog) (2 ^ b.codeLog) (2 ^ c.codeLog)) (v : TowerViewT F a b c)
    (H : Q → Dg) : Fin nl → Fin 4 × Dg :=
  fun j => (leafTag (eL j), H (colQ (t.openedCol v (eL j))))

open Classical in
/-- The opened leaves as a set. -/
noncomputable def openedSet {nl : ℕ} (eL : Fin nl ≃ TowerLeaf (2 ^ a.codeLog) (2 ^ b.codeLog) (2 ^ c.codeLog)) :
    Finset (Fin nl) :=
  Finset.univ.filter (fun j => t.Opened (eL j))

variable [Fintype F] [Fintype Q] [DecidableEq Q] [Fintype Dg] [Nonempty Dg] [Fintype S] [Nonempty S]

/-- The real world of the tower with its Merkle layer at fixed challenges: uniform tower coins, oracle and salts; the
distinguisher `B` gets the view, the four trees' levels (every root and path) and the opened salts. -/
noncomputable def merkleReal (enc : Fin 4 × Dg → S → Q) (colQ : TowerCol F a.rows b.rows → Q)
    (node : Fin 4 → Dg → Dg → Q) {nl : ℕ} (eL : Fin nl ≃ TowerLeaf (2 ^ a.codeLog) (2 ^ b.codeLog) (2 ^ c.codeLog))
    (B : TowerViewT F a b c → List (List Dg) × List (List Dg) × List (List Dg) × List (List Dg) →
      (Fin nl → Option S) → OC Q Dg Bool)
    (D : Fin a.rows → Fin a.width → F) : ℝ≥0∞ :=
  viewLeafReal enc (t.openedSet eL) (t.view D) (t.leaves colQ eL D)
    (fun v ℓ ρ => (towerTrees node a.codeLog b.codeLog c.codeLog eL ℓ).bind (fun ts => B v ts ρ))

/-- **The tower with its Merkle layer, from the view's law.** If the view's law is the same for two W2 matrices, then
the view together with every root and path of the four trees and the opened salts is told apart by a `q`-query
distinguisher with advantage at most `2·n·(n + t + q)/|S|`, `t = Σ (2^h − 1)` the node queries. Hypotheses: an
injective leaf encoding, and no column-hash query is a salted-leaf query. -/
theorem merkle_hiding_of_law [DecidableEq S] (enc : Fin 4 × Dg → S → Q)
    (henc : ∀ a b a' b', enc a b = enc a' b' → a = a' ∧ b = b') (colQ : TowerCol F a.rows b.rows → Q)
    (hsep : ∀ u w k, enc u w ≠ colQ k) (node : Fin 4 → Dg → Dg → Q) {nl : ℕ}
    (eL : Fin nl ≃ TowerLeaf (2 ^ a.codeLog) (2 ^ b.codeLog) (2 ^ c.codeLog)) (D D' : Fin a.rows → Fin a.width → F)
    (hlaw : (PMF.uniformOfFintype (TowerCoins F a b c fl3 fl4)).map (t.view D)
      = (PMF.uniformOfFintype (TowerCoins F a b c fl3 fl4)).map (t.view D'))
    (q : ℕ) (B : TowerViewT F a b c → List (List Dg) × List (List Dg) × List (List Dg) × List (List Dg) →
      (Fin nl → Option S) → OC Q Dg Bool) (hB : ∀ v ts ρ, (B v ts ρ).Bounded q) :
    t.merkleReal enc colQ node eL B D ≤ t.merkleReal enc colQ node eL B D'
        + 2 * leafBound nl ((2 ^ a.codeLog - 1) + (2 ^ b.codeLog - 1) + (2 ^ c.codeLog - 1) + (2 ^ c.codeLog - 1)
          + q) S
      ∧ t.merkleReal enc colQ node eL B D' ≤ t.merkleReal enc colQ node eL B D
        + 2 * leafBound nl ((2 ^ a.codeLog - 1) + (2 ^ b.codeLog - 1) + (2 ^ c.codeLog - 1) + (2 ^ c.codeLog - 1)
          + q) S := by
  have hx : ∀ E : Fin a.rows → Fin a.width → F, ∀ p (H H' : Q → Dg),
      (∀ y, (∀ u w, enc u w ≠ y) → H y = H' y) → t.leaves colQ eL E p H = t.leaves colQ eL E p H' := by
    intro E p H H' hH
    funext j
    simp only [leaves]
    rw [hH _ (fun u w => hsep u w _)]
  have hxo : ∀ E : Fin a.rows → Fin a.width → F, ∀ p (H : Q → Dg) j, j ∈ t.openedSet eL →
      t.leaves colQ eL E p H j = t.openedLeaves colQ eL (t.view E p) H j := by
    intro E p H j hj
    simp only [openedSet, Finset.mem_filter] at hj
    simp only [leaves, openedLeaves, t.cols_opened E p (eL j) hj.2]
  exact viewLeaf_hiding enc henc (t.openedSet eL) (t.view D) (t.view D') hlaw (t.leaves colQ eL D)
    (t.leaves colQ eL D') (hx D) (hx D') (t.openedLeaves colQ eL) (hxo D) (hxo D') _ _
    (fun v ℓ ρ => OC.Bounded.bind (towerTrees_bounded node a.codeLog b.codeLog c.codeLog eL ℓ) (fun ts => hB v ts ρ))

/-- **The tower from W2 down to BASE with its Merkle layer: a function of W2's claimed value only, up to the salted
leaves' term.** On three rungs meeting the side conditions, at challenges meeting milestone 2's premises, two W2
matrices with the same claimed value give views, roots, paths and opened salts that a `q`-query distinguisher tells
apart with advantage at most `2·n·(n + t + q)/|S|`. -/
theorem merkle_hiding [DecidableEq S] (hok : Rung.towerOk a b c = true) (ht : t.Ok) (enc : Fin 4 × Dg → S → Q)
    (henc : ∀ a b a' b', enc a b = enc a' b' → a = a' ∧ b = b') (colQ : TowerCol F a.rows b.rows → Q)
    (hsep : ∀ u w k, enc u w ≠ colQ k) (node : Fin 4 → Dg → Dg → Q) {nl : ℕ}
    (eL : Fin nl ≃ TowerLeaf (2 ^ a.codeLog) (2 ^ b.codeLog) (2 ^ c.codeLog)) (D D' : Fin a.rows → Fin a.width → F)
    (hD : rowClaim t.P.w D = rowClaim t.P.w D')
    (q : ℕ) (B : TowerViewT F a b c → List (List Dg) × List (List Dg) × List (List Dg) × List (List Dg) →
      (Fin nl → Option S) → OC Q Dg Bool) (hB : ∀ v ts ρ, (B v ts ρ).Bounded q) :
    t.merkleReal enc colQ node eL B D ≤ t.merkleReal enc colQ node eL B D'
        + 2 * leafBound nl ((2 ^ a.codeLog - 1) + (2 ^ b.codeLog - 1) + (2 ^ c.codeLog - 1) + (2 ^ c.codeLog - 1)
          + q) S
      ∧ t.merkleReal enc colQ node eL B D' ≤ t.merkleReal enc colQ node eL B D
        + 2 * leafBound nl ((2 ^ a.codeLog - 1) + (2 ^ b.codeLog - 1) + (2 ^ c.codeLog - 1) + (2 ^ c.codeLog - 1)
          + q) S :=
  t.merkle_hiding_of_law enc henc colQ hsep node eL D D' (t.law_eq hok ht D D' hD) q B hB

end TowerAt

/-- **The /2 block tower with its Merkle layer.** -/
theorem blockTowerV2_merkle_hiding {F : Type} [Field F] [Fintype F] {fl3 fl4 : ℕ} {Q Dg S : Type} [Fintype Q]
    [DecidableEq Q] [Fintype Dg] [Nonempty Dg] [Fintype S] [Nonempty S] [DecidableEq S]
    (t : TowerAt F w2V2 w3V2 baseV2 fl3 fl4) (ht : t.Ok) (enc : Fin 4 × Dg → S → Q)
    (henc : ∀ a b a' b', enc a b = enc a' b' → a = a' ∧ b = b') (colQ : TowerCol F w2V2.rows w3V2.rows → Q)
    (hsep : ∀ u w k, enc u w ≠ colQ k) (node : Fin 4 → Dg → Dg → Q) {nl : ℕ}
    (eL : Fin nl ≃ TowerLeaf (2 ^ w2V2.codeLog) (2 ^ w3V2.codeLog) (2 ^ baseV2.codeLog))
    (D D' : Fin w2V2.rows → Fin w2V2.width → F) (hD : rowClaim t.P.w D = rowClaim t.P.w D') (q : ℕ)
    (B : TowerViewT F w2V2 w3V2 baseV2 → List (List Dg) × List (List Dg) × List (List Dg) × List (List Dg) →
      (Fin nl → Option S) → OC Q Dg Bool) (hB : ∀ v ts ρ, (B v ts ρ).Bounded q) :
    t.merkleReal enc colQ node eL B D ≤ t.merkleReal enc colQ node eL B D'
        + 2 * leafBound nl ((2 ^ w2V2.codeLog - 1) + (2 ^ w3V2.codeLog - 1) + (2 ^ baseV2.codeLog - 1)
          + (2 ^ baseV2.codeLog - 1) + q) S
      ∧ t.merkleReal enc colQ node eL B D' ≤ t.merkleReal enc colQ node eL B D
        + 2 * leafBound nl ((2 ^ w2V2.codeLog - 1) + (2 ^ w3V2.codeLog - 1) + (2 ^ baseV2.codeLog - 1)
          + (2 ^ baseV2.codeLog - 1) + q) S :=
  t.merkle_hiding blockTowerV2_towerOk ht enc henc colQ hsep node eL D D' hD q B hB

/-- **J's tower with its Merkle layer.** -/
theorem jointTower_merkle_hiding {F : Type} [Field F] [Fintype F] {fl3 fl4 : ℕ} {Q Dg S : Type} [Fintype Q]
    [DecidableEq Q] [Fintype Dg] [Nonempty Dg] [Fintype S] [Nonempty S] [DecidableEq S]
    (t : TowerAt F ZK60.J.w2 ZK60.J.w3 ZK60.J.base fl3 fl4) (ht : t.Ok) (enc : Fin 4 × Dg → S → Q)
    (henc : ∀ a b a' b', enc a b = enc a' b' → a = a' ∧ b = b') (colQ : TowerCol F ZK60.J.w2.rows ZK60.J.w3.rows → Q)
    (hsep : ∀ u w k, enc u w ≠ colQ k) (node : Fin 4 → Dg → Dg → Q) {nl : ℕ}
    (eL : Fin nl ≃ TowerLeaf (2 ^ ZK60.J.w2.codeLog) (2 ^ ZK60.J.w3.codeLog) (2 ^ ZK60.J.base.codeLog))
    (D D' : Fin ZK60.J.w2.rows → Fin ZK60.J.w2.width → F) (hD : rowClaim t.P.w D = rowClaim t.P.w D') (q : ℕ)
    (B : TowerViewT F ZK60.J.w2 ZK60.J.w3 ZK60.J.base → List (List Dg) × List (List Dg) × List (List Dg) ×
      List (List Dg) → (Fin nl → Option S) → OC Q Dg Bool) (hB : ∀ v ts ρ, (B v ts ρ).Bounded q) :
    t.merkleReal enc colQ node eL B D ≤ t.merkleReal enc colQ node eL B D'
        + 2 * leafBound nl ((2 ^ ZK60.J.w2.codeLog - 1) + (2 ^ ZK60.J.w3.codeLog - 1) + (2 ^ ZK60.J.base.codeLog - 1)
          + (2 ^ ZK60.J.base.codeLog - 1) + q) S
      ∧ t.merkleReal enc colQ node eL B D' ≤ t.merkleReal enc colQ node eL B D
        + 2 * leafBound nl ((2 ^ ZK60.J.w2.codeLog - 1) + (2 ^ ZK60.J.w3.codeLog - 1)
          + (2 ^ ZK60.J.base.codeLog - 1) + (2 ^ ZK60.J.base.codeLog - 1) + q) S :=
  t.merkle_hiding jointTower_towerOk ht enc henc colQ hsep node eL D D' hD q B hB

/-- The /2 block tower's four trees hold `2^18 + 2^15 + 2·2^16 = 425,984` leaves. -/
theorem blockTowerV2_leafCount :
    Fintype.card (TowerLeaf (2 ^ w2V2.codeLog) (2 ^ w3V2.codeLog) (2 ^ baseV2.codeLog)) = 425984 := by
  simp only [TowerLeaf, Fintype.card_sum, Fintype.card_fin]
  rfl

/-- J's four trees hold `2^18 + 2^14 + 2·2^15 = 344,064` leaves. -/
theorem jointTower_leafCount :
    Fintype.card (TowerLeaf (2 ^ ZK60.J.w2.codeLog) (2 ^ ZK60.J.w3.codeLog) (2 ^ ZK60.J.base.codeLog)) = 344064 := by
  simp only [TowerLeaf, Fintype.card_sum, Fintype.card_fin]
  rfl

/-! ## (2) At a value vector of the random oracle -/

/-- A receipt that reads independent uniform salts besides a view has the same law for two inputs whose views have the
same law. -/
theorem law_eq_salts {C T V W : Type} [Fintype C] [Nonempty C] [Fintype T] [Nonempty T] (f f' : C → V)
    (hf : (PMF.uniformOfFintype C).map f = (PMF.uniformOfFintype C).map f') (out : V → T → W) :
    (PMF.uniformOfFintype (C × T)).map (fun ω => out (f ω.1) ω.2)
      = (PMF.uniformOfFintype (C × T)).map (fun ω => out (f' ω.1) ω.2) := by
  have e : ∀ g : C → V, (PMF.uniformOfFintype (C × T)).map (fun ω => out (g ω.1) ω.2)
      = ((PMF.uniformOfFintype C).map g).bind (fun w => (PMF.uniformOfFintype T).map (out w)) := by
    intro g
    rw [uniform_prod_eq_bind, PMF.map_bind, PMF.bind_map]
    congr 1
    funext a
    rw [PMF.map_comp]
    rfl
  rw [e f, e f', hf]

/-- **The tower's layer at a value vector** (the `hHV` premise of `ZKW16Step.fs_step`, for the tower's part of the
receipt). At a value vector `v` the challenges and layouts are `chal v`, the opened leaves are the positions of
`chal v`, and the receipt is any function `out v` of the view and the opened salts (the roots, the paths and the
transcript states are values, so `out` reads them off `v`). For two W2 matrices with the same claimed value at
`chal v`, the receipt has the same law over the tower's coins and the salts. -/
theorem TowerAt.receipt_law_eq_at {F : Type} [Field F] [Fintype F] {a b c : Rung} {fl3 fl4 : ℕ}
    {Val W S : Type} [Fintype S] [Nonempty S] (hok : Rung.towerOk a b c = true)
    (chal : Val → TowerAt F a b c fl3 fl4) (hchal : ∀ v, (chal v).Ok) {nl : ℕ}
    (eL : Fin nl ≃ TowerLeaf (2 ^ a.codeLog) (2 ^ b.codeLog) (2 ^ c.codeLog))
    (out : Val → TowerViewT F a b c → (Fin nl → Option S) → W) (v : Val) (D D' : Fin a.rows → Fin a.width → F)
    (hD : rowClaim (chal v).P.w D = rowClaim (chal v).P.w D') :
    (PMF.uniformOfFintype (TowerCoins F a b c fl3 fl4 × (Fin nl → S))).map
        (fun ω => out v ((chal v).view D ω.1) (revealSalts ((chal v).openedSet eL) ω.2))
      = (PMF.uniformOfFintype (TowerCoins F a b c fl3 fl4 × (Fin nl → S))).map
        (fun ω => out v ((chal v).view D' ω.1) (revealSalts ((chal v).openedSet eL) ω.2)) :=
  law_eq_salts ((chal v).view D) ((chal v).view D') ((chal v).law_eq hok (hchal v) D D' hD)
    (fun w σ => out v w (revealSalts ((chal v).openedSet eL) σ))

end ZK60.B6b
