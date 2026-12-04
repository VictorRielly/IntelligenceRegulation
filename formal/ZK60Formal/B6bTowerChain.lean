/-
D102 step 4 (`ZK60_D102_LEAN_COMPONENTS.md` §3.3 item 3, §4 row 4; D63 profile J, lane J3): **the B6b row-fold tower as
one component, its zero knowledge proved by induction on the list of its rungs**, with the first rung folded in as the
list's head.

`B6bTowerHiding.lean` proved the tower's hiding for EXACTLY three rungs (W2, W3, BASE): `towerView_law_eq` takes one set
of 6 numbers per rung (18 in all) and composes two stages by hand. Here the tower is a list:
* `FoldShape` (the six numbers a folded rung's transition is generic in: rows `r`, width `n`, opened positions `q`,
  domain `N`, pads `Q`, fold rounds `k`), `BaseShape` (BASE's four), `Rung.foldShape`, `Rung.baseShape`;
* `RungAt F a I` (one folded rung's challenges, honest unmasked rounds `G`, fill size and the layout `e` of its carried
  cells into the next rung's data, indexed by `I`), `BaseAt F c` (BASE's domain, positions, weights, `λ`);
* **`ChainAt F l c`**, an inductive family over `l : List FoldShape`: BASE alone, or one folded rung's `RungAt` in front
  of a chain. `NextIdx l c` is the next rung's data index (rows × width, or BASE's one row), so the layouts of a chain
  of any length are typed without casts (D102 §6, "dependent types indexed by the geometry");
* `ChainAt.Coins` (each rung's coins and the next rung's fill, then BASE's), `ChainAt.view` (each rung's `laterView`,
  then BASE's `baseView`), `ChainAt.claim` (the head rung's claimed value), all by recursion on the chain, and
  `ChainAt.Ok` (per rung: `q ≤ Q`, distinct points outside the `n`-th roots of unity, U's words within the width, a
  fold round, honest unmasked rounds, and the next rung's claimed weights are the next claim's through the layout).

**What is proved.**
* `laterView_stageShift`: one later transition is a `StageShift` (`Lib/TowerHiding.lean`) of its view, keeping the next
  claim `Σ batWeight·cells` (from `laterView_shift`). `baseView_lawHides`: BASE hides up to its claimed value.
* **`ChainAt.lawHides`**, `ChainAt.law_eq`: **for a chain of ANY length, the tower's whole view has the same law for
  any two head data with the same claimed value**, by induction on the chain: each step is `StageShift.cons` of the
  rung's stage shift and the hiding of the chain below, read through the layout (`claim_toHead_layout`).
* **Moved here from `B6bTowerHiding.lean`** (same names, exact statements): `law_compose` (now
  `LawHides.cons_of_shift`), `lowerView_law_eq` and the 18-parameter `towerView_law_eq` (now one term each: the chain at
  one and at two folded rungs), and, with their proofs unchanged, `lowerView`, `towerView`, `towerView_law_eq_tab`,
  `Rung.towerOk`, `TowerHides`, `towerHides_of_rungs`, `blockTowerV2_hides`, `jointTower_hides` and the layouts and
  row bits.
* **The whole tower, first rung included** (on `Rung`s, coset domains): `ChainAt.Coset` (every domain `h·⟨ω⟩`, `ω` of
  order `N`, `h^N ≠ 1`), `ChainAt.Honest` (the unmasked rounds and next weights), `ShapesOk`, `ChainAt.ok_of_coset`
  (`coset_hyps` at every rung); `Rung.foldOk`, `TowerGeom.chainOk` (Boolean side conditions on `g.folded = g.first ::
  g.mids` and `g.base`), **`TowerGeom.Hides`**, **`TowerGeom.hides_of_chainOk`** (any number of rungs), and the installed
  instances **`blockTowerV2_hidesAll`** (first rung, W2, W3, BASE: the view depends on A's and H's rows only through the
  batched claimed value) and **`jointTower_hidesAll`** (J's source rung, W2, W3, BASE), with `blockTowerV2_chainOk`,
  `jointTower_chainOk` (`decide` on the Boolean side conditions) and the first rungs' layouts and row bits
  (`blockTowerV2_firstLayout`, `jointTower_firstLayout`). The first rung's transition is a later rung's (`start`,
  `advance`, positions, `bat`, as `B6bFirstSound.lean` records); its data are the source rows, its claimed weights the
  bind's batched weights.
* Witnesses. `chainWitness`, `chainWitness_ok`, `chainWitness_law_eq`: a one-rung chain over `ZMod 3` (one row of width
  3, one fold round with the Rust's own rounds `tabRounds`, BASE of width 8 through a layout), its `Ok` premise, and
  `ChainAt.law_eq` applied to two different rows with the same claimed value. `toyTower`, `toyChain`,
  `toyChain_coset`, `toyChain_honest`, `toyTower_law_eq`: a two-rung tower geometry over `ZMod 97` (source width 4 on
  `5·⟨64⟩`, BASE width 16 on `5·⟨28⟩`; the orders 8 and 32 and `5^N ≠ 1` read off the naturals mod 97, no field
  evaluation), meeting `TowerGeom.chainOk`, `Coset` and `Honest`, and `hides_of_chainOk` applied to two different
  source rows with the same claimed value.

Hiding is an exact law equality (no error term); the challenges are fixed parameters (interactive, as in
`B6bTowerHiding.lean`). Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bTowerHiding
import ZK60Formal.Lib.TowerHiding
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace ZK60.B6b

open ZK60.Hiding ZK60.Lib

/-! ## Shapes -/

/-- The numbers a folded rung's transition is generic in: rows `r`, width `n`, opened positions `q`, domain size `N`,
pads `Q`, fold rounds `k` (`LaterPub F r n q N`, `LaterCoins F r Q k`). -/
structure FoldShape where
  r : ℕ
  n : ℕ
  q : ℕ
  N : ℕ
  Q : ℕ
  k : ℕ
  deriving DecidableEq, Repr

/-- BASE's numbers: width `n`, opened positions `q`, domain size `N`, pads `Q` (`baseView`, `BaseCoins F n Q`). -/
structure BaseShape where
  n : ℕ
  q : ℕ
  N : ℕ
  Q : ℕ
  deriving DecidableEq, Repr

/-- A folded rung's shape: its rows, width, opened columns, domain `2^code_log`, pads and fold rounds. -/
def Rung.foldShape (a : Rung) : FoldShape := ⟨a.rows, a.width, a.checks, 2 ^ a.codeLog, a.pads, a.foldRounds⟩

/-- BASE's shape. -/
def Rung.baseShape (c : Rung) : BaseShape := ⟨c.width, c.checks, 2 ^ c.codeLog, c.pads⟩

/-- The index type of the data of the rung after the folded rungs `l`: the next folded rung's rows × width, or
BASE's one row. -/
def NextIdx : List FoldShape → BaseShape → Type
  | [], c => Fin c.n
  | b :: _, _ => Fin b.r × Fin b.n

/-- The data of the head of `l`: a matrix of rows × width, or BASE's one row. -/
def HeadData (F : Type) : List FoldShape → BaseShape → Type
  | [], c => Fin c.n → F
  | a :: _, _ => Fin a.r → Fin a.n → F

/-- The head's data from values on its index type. -/
def toHead {F : Type} : (l : List FoldShape) → (c : BaseShape) → (NextIdx l c → F) → HeadData F l c
  | [], _, v => v
  | _ :: _, _, v => fun i j => v (i, j)

/-! ## One rung's and BASE's parameters, and the chain -/

/-- One folded rung at one set of challenges: the next rung's fill size `fl`, the transition's public data `P`
(`LaterPub`: domain, positions, `ε`, fold point, row weights, folded coefficient, claimed weights, BAT draws), the
prover's unmasked rounds `G`, and the layout `e` of the carried cells into the next rung's data (index type `I`). -/
structure RungAt (F : Type) (a : FoldShape) (I : Type) where
  fl : ℕ
  P : LaterPub F a.r a.n a.q a.N
  G : (Fin a.r → Fin a.n → F) → ℕ → F × F × F
  e : I ≃ Cells a.n a.Q a.k fl

/-- BASE at one set of challenges: its domain, positions, the claimed weights on W4's row, and `λ`. -/
structure BaseAt (F : Type) (c : BaseShape) where
  X : Fin c.N → F
  s : Fin c.q → Fin c.N
  w : Fin c.n → F
  lam : F

/-- **A tower at one set of challenges, as a list**: BASE alone, or one folded rung in front of the tower below it. -/
inductive ChainAt (F : Type) : List FoldShape → BaseShape → Type
  | base {c : BaseShape} (b : BaseAt F c) : ChainAt F [] c
  | cons {a : FoldShape} {l : List FoldShape} {c : BaseShape} (r : RungAt F a (NextIdx l c)) (rest : ChainAt F l c) :
      ChainAt F (a :: l) c

namespace ChainAt

variable {F : Type}

/-- The coins of the tower: each folded rung's coins (`LaterCoins`: its rows' pads, U, U's pads) and the next rung's
fill, then BASE's (`dm`, `dp`, W4's pads). -/
def Coins : {l : List FoldShape} → {c : BaseShape} → ChainAt F l c → Type
  | [], c, .base _ => BaseCoins F c.n c.Q
  | a :: _, _, .cons r rest => (LaterCoins F a.r a.Q a.k × (Fin r.fl → F)) × rest.Coins

/-- The coins are finite. -/
@[instance_reducible] def coinsFintype [Fintype F] : {l : List FoldShape} → {c : BaseShape} → (p : ChainAt F l c) → Fintype p.Coins
  | [], c, .base _ => inferInstanceAs (Fintype (BaseCoins F c.n c.Q))
  | a :: _, _, .cons r rest =>
    letI := coinsFintype rest
    inferInstanceAs (Fintype ((LaterCoins F a.r a.Q a.k × (Fin r.fl → F)) × rest.Coins))

instance instFintypeCoins [Fintype F] {l : List FoldShape} {c : BaseShape} (p : ChainAt F l c) : Fintype p.Coins :=
  coinsFintype p

/-- The coins are inhabited. -/
theorem coinsNonempty [Nonempty F] : ∀ {l : List FoldShape} {c : BaseShape} (p : ChainAt F l c), Nonempty p.Coins
  | [], c, .base _ => inferInstanceAs (Nonempty (BaseCoins F c.n c.Q))
  | a :: _, _, .cons r rest =>
    haveI := coinsNonempty rest
    inferInstanceAs (Nonempty ((LaterCoins F a.r a.Q a.k × (Fin r.fl → F)) × rest.Coins))

instance instNonemptyCoins [Nonempty F] {l : List FoldShape} {c : BaseShape} (p : ChainAt F l c) :
    Nonempty p.Coins :=
  coinsNonempty p

/-- The type of the tower's view: each folded rung's transition view, then BASE's opening. -/
def ViewT (F : Type) : List FoldShape → BaseShape → Type
  | [], c => F × (Fin c.n → F) × (Fin c.Q → F) × (Fin c.q → F) × (Fin c.q → F)
  | a :: l, c => (F × (Fin a.k → F × F) × (Fin a.r → Fin a.q → F) × (Fin a.q → F)) × ViewT F l c

variable [Field F]

/-- **The tower's view** (`towerView` for any number of rungs): the head rung's transition view (`laterView`), then the
view of the tower below on the carried cells read through the layout; at BASE, its opening (`baseView`). -/
def view : {l : List FoldShape} → {c : BaseShape} → (p : ChainAt F l c) → HeadData F l c → p.Coins → ViewT F l c
  | [], c, .base b => fun (D : Fin c.n → F) (z : BaseCoins F c.n c.Q) => baseView b.X b.s b.w b.lam D z
  | a :: l, c, .cons r rest => fun (D : Fin a.r → Fin a.n → F)
      (z : (LaterCoins F a.r a.Q a.k × (Fin r.fl → F)) × rest.Coins) =>
    (laterView r.P r.G D z.1.1, rest.view (toHead l c (fun i => carryCells r.P D z.1.1 z.1.2 (r.e i))) z.2)

/-- The head's claimed value: `Σ w·D` on the head rung (`rowClaim`), or on BASE's one row. -/
def claim : {l : List FoldShape} → {c : BaseShape} → (p : ChainAt F l c) → HeadData F l c → F
  | [], c, .base b => fun (D : Fin c.n → F) => ∑ i, b.w i * D i
  | a :: _, _, .cons r _ => fun (D : Fin a.r → Fin a.n → F) => rowClaim r.P.w D

/-- The head's claimed weights are `wt` (on the head's index type): BASE's `w`, or the head rung's `P.w`. -/
def NextOk : {l : List FoldShape} → {c : BaseShape} → ChainAt F l c → (NextIdx l c → F) → Prop
  | [], _, .base b, wt => b.w = wt
  | a :: _, _, .cons r _, wt => r.P.w = fun (i : Fin a.r) (j : Fin a.n) => wt (i, j)

/-- **The premises of the tower at one set of challenges**, rung by rung: `q ≤ Q`, distinct points outside the
`n`-th roots of unity, U's `2k + 1` words within the width and at least one fold round, the unmasked rounds an honest
chain, and the next rung's claimed weights the next claim's through the layout (`replay`); at BASE, `q ≤ Q` and its
domain. -/
def Ok : {l : List FoldShape} → {c : BaseShape} → ChainAt F l c → Prop
  | [], c, .base b => c.q ≤ c.Q ∧ Function.Injective b.X ∧ ∀ j, b.X j ^ c.n - 1 ≠ 0
  | a :: _, _, .cons r rest => a.q ≤ a.Q ∧ Function.Injective r.P.X ∧ (∀ j, r.P.X j ^ a.n - 1 ≠ 0) ∧
      2 * a.k + 1 ≤ a.n ∧ 1 ≤ a.k ∧
      (∀ D, FoldChain a.k r.P.rho (r.G D) (rowClaim r.P.w D) (∑ j, r.P.cf j * rowFold r.P.L D j)) ∧
      rest.NextOk (fun i => batWeight r.P (r.e i)) ∧ rest.Ok

end ChainAt

/-! ## The two steps: one transition is a stage shift, BASE hides -/

section Steps

variable {F : Type} [Field F]

/-- **One later transition is a stage shift** (`laterView_shift`): its coins are the source rung's coins and the next
rung's fill; for two data with the same claimed value one shift (the fill unchanged) makes the view equal and keeps
the next claim `Σ batWeight·cells`. -/
theorem laterView_stageShift {r n q N Q k fl : ℕ} (P : LaterPub F r n q N) (G : (Fin r → Fin n → F) → ℕ → F × F × F)
    (hq : q ≤ Q) (hX : Function.Injective P.X) (hz : ∀ j, P.X j ^ n - 1 ≠ 0) (hmn : 2 * k + 1 ≤ n)
    (h2 : (2 : F) ≠ 0) (hk : 1 ≤ k)
    (hG : ∀ D, FoldChain k P.rho (G D) (rowClaim P.w D) (∑ j, P.cf j * rowFold P.L D j)) :
    StageShift (fun D (a : LaterCoins F r Q k × (Fin fl → F)) => laterView P G D a.1) (rowClaim P.w)
      (fun D a => carryCells P D a.1 a.2) (fun x => ∑ y, batWeight P y * x y) where
  shift D D' hD := by
    obtain ⟨Δ, hΔ⟩ := laterView_shift (fl := fl) P G hq hX hz hmn h2 hk hG D D' hD
    refine ⟨(Δ, 0), fun a => ⟨?_, ?_⟩⟩
    · simp only [Prod.fst_add]
      exact (hΔ a.1).1
    · simp only [Prod.fst_add, Prod.snd_add, add_zero]
      exact (hΔ a.1).2 a.2

/-- **BASE hides W4's row up to its claimed value** (`baseView_law_eq`, as `LawHides`). -/
theorem baseView_lawHides [Fintype F] {n q N Q : ℕ} (hq : q ≤ Q) (X : Fin N → F) (hX : Function.Injective X)
    (hz : ∀ j, X j ^ n - 1 ≠ 0) (s : Fin q → Fin N) (w : Fin n → F) (lam : F) :
    LawHides (baseView (Q := Q) X s w lam) (fun D => ∑ i, w i * D i) :=
  fun D D' hD => baseView_law_eq hq X hX hz s w lam D D' hD

/-- **The claim below, on the carried cells through the layout**, is the next claim `Σ batWeight·cells`, when the
head's claimed weights are `batWeight` through the layout (`sum_batWeight_layout`, `rowClaim_layout`). -/
theorem claim_toHead_layout {r0 n0 q0 N0 Q0 k0 fl : ℕ} :
    ∀ {l : List FoldShape} {c : BaseShape} (rest : ChainAt F l c) (P : LaterPub F r0 n0 q0 N0)
      (e : NextIdx l c ≃ Cells n0 Q0 k0 fl), rest.NextOk (fun i => batWeight P (e i)) →
      ∀ x : Cells n0 Q0 k0 fl → F, rest.claim (toHead l c (fun i => x (e i))) = ∑ y, batWeight P y * x y
  | [], _, .base b, P, e, hw, x => by
    simp only [ChainAt.NextOk] at hw
    simp only [ChainAt.claim, toHead, hw]
    exact sum_batWeight_layout P e x
  | _ :: _, _, .cons r _, P, e, hw, x => by
    simp only [ChainAt.NextOk] at hw
    change rowClaim r.P.w (fun i j => x (e (i, j))) = _
    rw [hw]
    exact rowClaim_layout P e x

end Steps

/-! ## The induction -/

namespace ChainAt

variable {F : Type} [Field F] [Fintype F]

/-- **The tower hides, for any number of rungs.** For every chain meeting its premises, the law of the whole view
depends on the head data only through its claimed value. By induction on the chain: BASE is `baseView_lawHides`; a
rung in front of a hiding chain is `StageShift.cons` of `laterView_stageShift` and the chain's hiding read through
the layout. -/
theorem lawHides (h2 : (2 : F) ≠ 0) :
    ∀ {l : List FoldShape} {c : BaseShape} (p : ChainAt F l c), p.Ok → LawHides p.view p.claim
  | [], _, .base b, hp => by
    obtain ⟨hq, hX, hz⟩ := hp
    exact baseView_lawHides hq b.X hX hz b.s b.w b.lam
  | a :: l, c, .cons r rest, hp => by
    obtain ⟨hq, hX, hz, hmn, hk, hG, hn, hok⟩ := hp
    have ht := (lawHides h2 rest hok).comap (fun x : Cells a.n a.Q a.k r.fl → F => toHead l c (fun i => x (r.e i)))
    exact (laterView_stageShift (fl := r.fl) r.P r.G hq hX hz hmn h2 hk hG).cons
      (ht.congr (fun x => claim_toHead_layout rest r.P r.e hn x))

/-- **The tower hides**, as a law equality. -/
theorem law_eq (h2 : (2 : F) ≠ 0) {l : List FoldShape} {c : BaseShape} (p : ChainAt F l c) (hp : p.Ok)
    (D D' : HeadData F l c) (hD : p.claim D = p.claim D') :
    (PMF.uniformOfFintype p.Coins).map (p.view D) = (PMF.uniformOfFintype p.Coins).map (p.view D') :=
  p.lawHides h2 hp D D' hD

end ChainAt

/-! ## The three-rung tower of `B6bTowerHiding.lean` (moved here by D102 step 4; exact statements, the composites now
corollaries of the chain) -/

/-- **Composing a stage with the stages below it.** Let a stage's view and carried data be functions of its data and
its coins `a` (uniform on a finite group), and let the law of everything below depend on the carried data only through
its claim. If one coin shift `Δ` makes the stage's view equal for `D` and `D'` and keeps the carried claim, then the
joint law of the stage's view and everything below is the same for `D` and `D'`. Since D102 step 4 a corollary of
`LawHides.cons_of_shift` (`Lib/TowerHiding.lean`). -/
theorem law_compose {Dt Dn A C V W β : Type} [Fintype A] [Nonempty A] [AddGroup A] [Fintype C] [Nonempty C]
    (view : Dt → A → V) (carry : Dt → A → Dn) (down : Dn → C → W) (claim : Dn → β)
    (hdown : ∀ x y, claim x = claim y →
      (PMF.uniformOfFintype C).map (down x) = (PMF.uniformOfFintype C).map (down y))
    (D D' : Dt) (Δ : A) (hv : ∀ a, view D a = view D' (a + Δ))
    (hc : ∀ a, claim (carry D a) = claim (carry D' (a + Δ))) :
    (PMF.uniformOfFintype (A × C)).map (fun p => (view D p.1, down (carry D p.1) p.2))
      = (PMF.uniformOfFintype (A × C)).map (fun p => (view D' p.1, down (carry D' p.1) p.2)) :=
  LawHides.cons_of_shift hdown view carry D D' Δ hv hc

/-! ## The tower from W2 down to BASE -/

section Tower

variable {F : Type} [Field F] [Fintype F]

/-- The view from W3 down to BASE (`third`, then `prove_base`): the transition's view of W3, then BASE's whole opening
of W4, whose one row is the carried cells under the layout `e4`, against the next claim's weights. Coins: W3's coins
and W4's fill, then BASE's coins (`dm`, `dp`, W4's pads). -/
def lowerView {r n q N Q k fl n4 q4 N4 Q4 : ℕ} (P : LaterPub F r n q N) (G : (Fin r → Fin n → F) → ℕ → F × F × F)
    (e4 : Fin n4 ≃ Cells n Q k fl) (X4 : Fin N4 → F) (s4 : Fin q4 → Fin N4) (lam : F) (D : Fin r → Fin n → F)
    (p : (LaterCoins F r Q k × (Fin fl → F)) × BaseCoins F n4 Q4) :=
  (laterView P G D p.1.1,
    baseView X4 s4 (fun j => batWeight P (e4 j)) lam (fun j => carryCells P D p.1.1 p.1.2 (e4 j)) p.2)

/-- **W3 down to BASE depends on W3's data only through its claimed value.** Since D102 step 4 the chain at one folded
rung (`ChainAt.law_eq`). -/
theorem lowerView_law_eq {r n q N Q k fl n4 q4 N4 Q4 : ℕ} (P : LaterPub F r n q N)
    (G : (Fin r → Fin n → F) → ℕ → F × F × F) (e4 : Fin n4 ≃ Cells n Q k fl) (X4 : Fin N4 → F)
    (s4 : Fin q4 → Fin N4) (lam : F)
    (hq : q ≤ Q) (hX : Function.Injective P.X) (hz : ∀ j, P.X j ^ n - 1 ≠ 0) (hmn : 2 * k + 1 ≤ n)
    (h2 : (2 : F) ≠ 0) (hk : 1 ≤ k)
    (hG : ∀ D, FoldChain k P.rho (G D) (rowClaim P.w D) (∑ j, P.cf j * rowFold P.L D j))
    (hq4 : q4 ≤ Q4) (hX4 : Function.Injective X4) (hz4 : ∀ j, X4 j ^ n4 - 1 ≠ 0)
    (D D' : Fin r → Fin n → F) (hD : rowClaim P.w D = rowClaim P.w D') :
    (PMF.uniformOfFintype _).map (lowerView (Q4 := Q4) P G e4 X4 s4 lam D)
      = (PMF.uniformOfFintype _).map (lowerView (Q4 := Q4) P G e4 X4 s4 lam D') :=
  (ChainAt.cons (a := ⟨r, n, q, N, Q, k⟩) (l := []) (c := ⟨n4, q4, N4, Q4⟩) ⟨fl, P, G, e4⟩
    (.base ⟨X4, s4, fun j => batWeight P (e4 j), lam⟩)).law_eq h2
    ⟨hq, hX, hz, hmn, hk, hG, rfl, hq4, hX4, hz4⟩ D D' hD

/-- The tower's view from W2 down to BASE (`second`, `third`, `prove_base`): W2's transition view, then the view from W3
down, W3's data being W2's carried cells under the layout `e3`. Coins: W2's coins and W3's fill, then W3's coins and
W4's fill, then BASE's coins. -/
def towerView {r n q N Q k fl r3 n3 q3 N3 Q3 k3 fl4 n4 q4 N4 Q4 : ℕ} (P : LaterPub F r n q N)
    (G : (Fin r → Fin n → F) → ℕ → F × F × F) (e3 : Fin r3 × Fin n3 ≃ Cells n Q k fl)
    (P3 : LaterPub F r3 n3 q3 N3) (G3 : (Fin r3 → Fin n3 → F) → ℕ → F × F × F)
    (e4 : Fin n4 ≃ Cells n3 Q3 k3 fl4) (X4 : Fin N4 → F) (s4 : Fin q4 → Fin N4) (lam : F) (D : Fin r → Fin n → F)
    (p : (LaterCoins F r Q k × (Fin fl → F)) × ((LaterCoins F r3 Q3 k3 × (Fin fl4 → F)) × BaseCoins F n4 Q4)) :=
  (laterView P G D p.1.1, lowerView P3 G3 e4 X4 s4 lam (fun i j => carryCells P D p.1.1 p.1.2 (e3 (i, j))) p.2)

/-- **The tower's view from W2 down to BASE depends on W2's data only through its claimed value**: for any two W2 data
matrices with the same `Σ w·D`, the law of the whole view over all the coins is the same. Hypotheses: each rung's
side conditions (`checks ≤ pads`, distinct points outside the `width`-th roots of unity, U's words fit the width, at
least one fold round), the unmasked rounds of W2 and W3 are honest chains, and W3's claimed weights are the next claim's
weights through the layout (`P3.w`, as `replay` builds them). Since D102 step 4 the chain at two folded rungs
(`ChainAt.law_eq`), no longer a proof of its own. -/
theorem towerView_law_eq {r n q N Q k fl r3 n3 q3 N3 Q3 k3 fl4 n4 q4 N4 Q4 : ℕ} (P : LaterPub F r n q N)
    (G : (Fin r → Fin n → F) → ℕ → F × F × F) (e3 : Fin r3 × Fin n3 ≃ Cells n Q k fl)
    (P3 : LaterPub F r3 n3 q3 N3) (G3 : (Fin r3 → Fin n3 → F) → ℕ → F × F × F)
    (e4 : Fin n4 ≃ Cells n3 Q3 k3 fl4) (X4 : Fin N4 → F) (s4 : Fin q4 → Fin N4) (lam : F) (h2 : (2 : F) ≠ 0)
    (hq : q ≤ Q) (hX : Function.Injective P.X) (hz : ∀ j, P.X j ^ n - 1 ≠ 0) (hmn : 2 * k + 1 ≤ n) (hk : 1 ≤ k)
    (hG : ∀ D, FoldChain k P.rho (G D) (rowClaim P.w D) (∑ j, P.cf j * rowFold P.L D j))
    (hq3 : q3 ≤ Q3) (hX3 : Function.Injective P3.X) (hz3 : ∀ j, P3.X j ^ n3 - 1 ≠ 0) (hmn3 : 2 * k3 + 1 ≤ n3)
    (hk3 : 1 ≤ k3) (hG3 : ∀ D, FoldChain k3 P3.rho (G3 D) (rowClaim P3.w D) (∑ j, P3.cf j * rowFold P3.L D j))
    (hw3 : P3.w = fun i j => batWeight P (e3 (i, j)))
    (hq4 : q4 ≤ Q4) (hX4 : Function.Injective X4) (hz4 : ∀ j, X4 j ^ n4 - 1 ≠ 0)
    (D D' : Fin r → Fin n → F) (hD : rowClaim P.w D = rowClaim P.w D') :
    (PMF.uniformOfFintype _).map (towerView (Q4 := Q4) P G e3 P3 G3 e4 X4 s4 lam D)
      = (PMF.uniformOfFintype _).map (towerView (Q4 := Q4) P G e3 P3 G3 e4 X4 s4 lam D') :=
  (ChainAt.cons (a := ⟨r, n, q, N, Q, k⟩) (l := [⟨r3, n3, q3, N3, Q3, k3⟩]) (c := ⟨n4, q4, N4, Q4⟩) ⟨fl, P, G, e3⟩
    (ChainAt.cons ⟨fl4, P3, G3, e4⟩ (.base ⟨X4, s4, fun j => batWeight P3 (e4 j), lam⟩))).law_eq h2
    ⟨hq, hX, hz, hmn, hk, hG, hw3, hq3, hX3, hz3, hmn3, hk3, hG3, rfl, hq4, hX4, hz4⟩ D D' hD

/-- **The tower statement with the Rust's own unmasked rounds**: `towerView_law_eq` with `G` the `product_round`/`shrink`
rounds (`tabRounds`) of the padded claim weights and data, `L` the rows' `rowEqWeight` at their index bits and `cf` the
folded coefficient table; the chain hypotheses are discharged by `tabRounds_foldChain`. -/
theorem towerView_law_eq_tab {r n q N Q k fl r3 n3 q3 N3 Q3 k3 fl4 n4 q4 N4 Q4 : ℕ} (P : LaterPub F r n q N)
    {ι : Fin r → Fin k → Bool} (hι : Function.Injective ι) (e3 : Fin r3 × Fin n3 ≃ Cells n Q k fl)
    (P3 : LaterPub F r3 n3 q3 N3) {ι3 : Fin r3 → Fin k3 → Bool} (hι3 : Function.Injective ι3)
    (e4 : Fin n4 ≃ Cells n3 Q3 k3 fl4) (X4 : Fin N4 → F) (s4 : Fin q4 → Fin N4) (lam : F) (h2 : (2 : F) ≠ 0)
    (hq : q ≤ Q) (hX : Function.Injective P.X) (hz : ∀ j, P.X j ^ n - 1 ≠ 0) (hmn : 2 * k + 1 ≤ n) (hk : 1 ≤ k)
    (hL : P.L = fun j => rowEqWeight k P.rho (ι j)) (hcf : P.cf = tabFold k (embedRows ι P.w) P.rho)
    (hq3 : q3 ≤ Q3) (hX3 : Function.Injective P3.X) (hz3 : ∀ j, P3.X j ^ n3 - 1 ≠ 0) (hmn3 : 2 * k3 + 1 ≤ n3)
    (hk3 : 1 ≤ k3) (hL3 : P3.L = fun j => rowEqWeight k3 P3.rho (ι3 j))
    (hcf3 : P3.cf = tabFold k3 (embedRows ι3 P3.w) P3.rho)
    (hw3 : P3.w = fun i j => batWeight P (e3 (i, j)))
    (hq4 : q4 ≤ Q4) (hX4 : Function.Injective X4) (hz4 : ∀ j, X4 j ^ n4 - 1 ≠ 0)
    (D D' : Fin r → Fin n → F) (hD : rowClaim P.w D = rowClaim P.w D') :
    (PMF.uniformOfFintype _).map (towerView (Q4 := Q4) P (fun D => tabRounds k (embedRows ι P.w) (embedRows ι D) P.rho)
        e3 P3 (fun D => tabRounds k3 (embedRows ι3 P3.w) (embedRows ι3 D) P3.rho) e4 X4 s4 lam D)
      = (PMF.uniformOfFintype _).map (towerView (Q4 := Q4) P
        (fun D => tabRounds k (embedRows ι P.w) (embedRows ι D) P.rho)
        e3 P3 (fun D => tabRounds k3 (embedRows ι3 P3.w) (embedRows ι3 D) P3.rho) e4 X4 s4 lam D') :=
  towerView_law_eq P _ e3 P3 _ e4 X4 s4 lam h2 hq hX hz hmn hk
    (fun D => by rw [hL, hcf]; exact tabRounds_foldChain hk hι P.w P.rho D)
    hq3 hX3 hz3 hmn3 hk3 (fun D => by rw [hL3, hcf3]; exact tabRounds_foldChain hk3 hι3 P3.w P3.rho D)
    hw3 hq4 hX4 hz4 D D' hD

end Tower

/-! ## On three rungs with coset domains, and the installed instances -/

/-- The side conditions of the composed tower on its rungs W2 (`a`), W3 (`b`) and BASE (`c`): each rung's
`Rung.hidingOk`, at least one fold round on W2 and W3, and U's `2k + 1` words within the width (`commit_switch_with`
writes them into the U row's message). -/
def Rung.towerOk (a b c : Rung) : Bool :=
  a.hidingOk && b.hidingOk && c.hidingOk && 1 ≤ a.foldRounds && 1 ≤ b.foldRounds &&
    2 * a.foldRounds + 1 ≤ a.width && 2 * b.foldRounds + 1 ≤ b.width

/-- **The composed statement on three rungs**: over any field with `2 ≠ 0`, on the coset domains `h·⟨ω⟩` of the rungs
(`h ≠ 0`, `h^{2^code_log} ≠ 1`, `ω` of order `2^code_log`), for every layout of the carried cells, every fold point,
fold weights and BAT draws, every BASE `λ` and positions, and every honest unmasked rounds, the view from W2 down to
BASE has the same law for any two W2 data matrices with the same claimed value. -/
def TowerHides (F : Type) [Field F] [Fintype F] (a b c : Rung) : Prop :=
  ∀ (fl3 fl4 : ℕ) (P : LaterPub F a.rows a.width a.checks (2 ^ a.codeLog))
    (G : (Fin a.rows → Fin a.width → F) → ℕ → F × F × F)
    (e3 : Fin b.rows × Fin b.width ≃ Cells a.width a.pads a.foldRounds fl3)
    (P3 : LaterPub F b.rows b.width b.checks (2 ^ b.codeLog))
    (G3 : (Fin b.rows → Fin b.width → F) → ℕ → F × F × F)
    (e4 : Fin c.width ≃ Cells b.width b.pads b.foldRounds fl4)
    (s4 : Fin c.checks → Fin (2 ^ c.codeLog)) (lam h ω2 ω3 ω4 : F),
    (2 : F) ≠ 0 → h ≠ 0 → h ^ 2 ^ a.codeLog ≠ 1 → h ^ 2 ^ b.codeLog ≠ 1 → h ^ 2 ^ c.codeLog ≠ 1 →
    IsPrimitiveRoot ω2 (2 ^ a.codeLog) → IsPrimitiveRoot ω3 (2 ^ b.codeLog) → IsPrimitiveRoot ω4 (2 ^ c.codeLog) →
    P.X = (fun j : Fin (2 ^ a.codeLog) => h * ω2 ^ (j : ℕ)) → P3.X = (fun j : Fin (2 ^ b.codeLog) => h * ω3 ^ (j : ℕ)) →
    P3.w = (fun i j => batWeight P (e3 (i, j))) →
    (∀ D, FoldChain a.foldRounds P.rho (G D) (rowClaim P.w D) (∑ j, P.cf j * rowFold P.L D j)) →
    (∀ D, FoldChain b.foldRounds P3.rho (G3 D) (rowClaim P3.w D) (∑ j, P3.cf j * rowFold P3.L D j)) →
    ∀ D D' : Fin a.rows → Fin a.width → F, rowClaim P.w D = rowClaim P.w D' →
      (PMF.uniformOfFintype _).map
          (towerView (Q4 := c.pads) P G e3 P3 G3 e4 (fun j : Fin (2 ^ c.codeLog) => h * ω4 ^ (j : ℕ)) s4 lam D)
        = (PMF.uniformOfFintype _).map
          (towerView (Q4 := c.pads) P G e3 P3 G3 e4 (fun j : Fin (2 ^ c.codeLog) => h * ω4 ^ (j : ℕ)) s4 lam D')

theorem Rung.towerOk_iff (a b c : Rung) :
    Rung.towerOk a b c = true ↔ a.hidingOk = true ∧ b.hidingOk = true ∧ c.hidingOk = true ∧ 1 ≤ a.foldRounds ∧
      1 ≤ b.foldRounds ∧ 2 * a.foldRounds + 1 ≤ a.width ∧ 2 * b.foldRounds + 1 ≤ b.width := by
  simp [Rung.towerOk, and_assoc]

/-- The composed statement holds on any three rungs meeting the side conditions. -/
theorem towerHides_of_rungs {F : Type} [Field F] [Fintype F] (a b c : Rung) (hok : Rung.towerOk a b c = true) :
    TowerHides F a b c := by
  intro fl3 fl4 P G e3 P3 G3 e4 s4 lam h ω2 ω3 ω4 h2 hh0 hha hhb hhc hωa hωb hωc hPX hP3X hw3 hG hG3 D D' hD
  obtain ⟨ha, hb, hc, hka, hkb, hma, hmb⟩ := (Rung.towerOk_iff a b c).mp hok
  obtain ⟨hqa, -, -, hna⟩ := (Rung.hidingOk_iff a).mp ha
  obtain ⟨hqb, -, -, hnb⟩ := (Rung.hidingOk_iff b).mp hb
  obtain ⟨hqc, -, -, hnc⟩ := (Rung.hidingOk_iff c).mp hc
  have ca := coset_hyps hna h ω2 hh0 hha hωa
  have cb := coset_hyps hnb h ω3 hh0 hhb hωb
  have cc := coset_hyps hnc h ω4 hh0 hhc hωc
  exact towerView_law_eq P G e3 P3 G3 e4 _ s4 lam h2 hqa (hPX ▸ ca.1) (hPX ▸ ca.2) hma hka hG
    hqb (hP3X ▸ cb.1) (hP3X ▸ cb.2) hmb hkb hG3 hw3 hqc cc.1 cc.2 D D' hD

/-- The /2 block tower's W2, W3 and BASE meet the composed side conditions. -/
theorem blockTowerV2_towerOk : Rung.towerOk w2V2 w3V2 baseV2 = true := by decide

/-- J's W2, W3 and BASE meet the composed side conditions. -/
theorem jointTower_towerOk : Rung.towerOk ZK60.J.w2 ZK60.J.w3 ZK60.J.base = true := by decide

/-- **The /2 block tower, W2 down to BASE: a function of W2's claimed value only.** -/
theorem blockTowerV2_hides (F : Type) [Field F] [Fintype F] : TowerHides F w2V2 w3V2 baseV2 :=
  towerHides_of_rungs _ _ _ blockTowerV2_towerOk

/-- **J's tower, W2 down to BASE: a function of W2's claimed value only.** -/
theorem jointTower_hides (F : Type) [Field F] [Fintype F] : TowerHides F ZK60.J.w2 ZK60.J.w3 ZK60.J.base :=
  towerHides_of_rungs _ _ _ jointTower_towerOk

/-- The layouts exist at the /2 block tower's sizes (W3: 33 rows of 1024 cells hold `2^15 + 138 + 13 + 138` carried
words and 735 fill words; W4: 2048 cells hold `1024 + 120 + 13 + 120` and 771 fill words), so `TowerHides` is not
vacuous in its layouts. -/
theorem blockTowerV2_layouts :
    Nonempty (Fin w3V2.rows × Fin w3V2.width ≃ Cells w2V2.width w2V2.pads w2V2.foldRounds 735) ∧
      Nonempty (Fin baseV2.width ≃ Cells w3V2.width w3V2.pads w3V2.foldRounds 771) :=
  ⟨⟨Fintype.equivOfCardEq (by simp only [Cells, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; rfl)⟩, ⟨Fintype.equivOfCardEq (by simp only [Cells, Fintype.card_sum, Fintype.card_fin]; rfl)⟩⟩

/-- The layouts exist at J's sizes (W3: 17 rows of 1024 cells hold `2^14 + 120 + 13 + 120` carried words and 771 fill
words; W4: 2048 cells hold `1024 + 120 + 11 + 120` and 773 fill words). -/
theorem jointTower_layouts :
    Nonempty (Fin ZK60.J.w3.rows × Fin ZK60.J.w3.width ≃ Cells ZK60.J.w2.width ZK60.J.w2.pads ZK60.J.w2.foldRounds 771)
      ∧ Nonempty (Fin ZK60.J.base.width ≃ Cells ZK60.J.w3.width ZK60.J.w3.pads ZK60.J.w3.foldRounds 773) :=
  ⟨⟨Fintype.equivOfCardEq (by simp only [Cells, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; rfl)⟩, ⟨Fintype.equivOfCardEq (by simp only [Cells, Fintype.card_sum, Fintype.card_fin]; rfl)⟩⟩

/-- The source rows fit their index bits (`rows ≤ 2^foldRounds`), so injective `ι` exist on the /2 block tower's W2
and W3. -/
theorem blockTowerV2_rowBits :
    Nonempty (Fin w2V2.rows ↪ (Fin w2V2.foldRounds → Bool)) ∧ Nonempty (Fin w3V2.rows ↪ (Fin w3V2.foldRounds → Bool)) :=
  ⟨Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide), Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide)⟩

/-- And on J's W2 and W3. -/
theorem jointTower_rowBits :
    Nonempty (Fin ZK60.J.w2.rows ↪ (Fin ZK60.J.w2.foldRounds → Bool))
      ∧ Nonempty (Fin ZK60.J.w3.rows ↪ (Fin ZK60.J.w3.foldRounds → Bool)) :=
  ⟨Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide),
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide)⟩

/-! ## On rungs with coset domains: the whole tower, first rung included -/

/-- The numeric side conditions of a chain's shapes: per folded rung `q ≤ Q`, U's words within the width, a fold
round, and the width dividing the domain; at BASE `q ≤ Q` and the width dividing the domain. -/
def ShapesOk : List FoldShape → BaseShape → Prop
  | [], c => c.q ≤ c.Q ∧ c.n ∣ c.N
  | a :: l, c => (a.q ≤ a.Q ∧ 2 * a.k + 1 ≤ a.n ∧ 1 ≤ a.k ∧ a.n ∣ a.N) ∧ ShapesOk l c

namespace ChainAt

variable {F : Type} [Field F]

/-- **The domains are cosets** `h·⟨ω⟩` (`coset_powers`, `h = 7` at the code): at every rung and at BASE, `h^N ≠ 1` and
the domain is `j ↦ h·ω^j` for some `ω` of order exactly `N` (`two_adic_root(code_log)`). -/
def Coset (h : F) : {l : List FoldShape} → {c : BaseShape} → ChainAt F l c → Prop
  | [], c, .base b => h ^ c.N ≠ 1 ∧ ∃ ω : F, IsPrimitiveRoot ω c.N ∧ b.X = fun j : Fin c.N => h * ω ^ (j : ℕ)
  | a :: _, _, .cons r rest =>
    (h ^ a.N ≠ 1 ∧ ∃ ω : F, IsPrimitiveRoot ω a.N ∧ r.P.X = fun j : Fin a.N => h * ω ^ (j : ℕ)) ∧ rest.Coset h

/-- **The honest part of the premises**: every rung's unmasked rounds are an honest chain, and the next rung's claimed
weights are the next claim's through the layout. -/
def Honest : {l : List FoldShape} → {c : BaseShape} → ChainAt F l c → Prop
  | [], _, .base _ => True
  | a :: _, _, .cons r rest =>
    (∀ D, FoldChain a.k r.P.rho (r.G D) (rowClaim r.P.w D) (∑ j, r.P.cf j * rowFold r.P.L D j)) ∧
      rest.NextOk (fun i => batWeight r.P (r.e i)) ∧ rest.Honest

/-- **The premises from cosets**: numeric side conditions, coset domains (`coset_hyps`) and the honest part give `Ok`. -/
theorem ok_of_coset {h : F} (h0 : h ≠ 0) :
    ∀ {l : List FoldShape} {c : BaseShape} (p : ChainAt F l c), ShapesOk l c → p.Coset h → p.Honest → p.Ok
  | [], _, .base b, hs, hc, _ => by
    obtain ⟨hq, hn⟩ := hs
    obtain ⟨hh, ω, hω, hX⟩ := hc
    have ch := coset_hyps hn h ω h0 hh hω
    refine ⟨hq, ?_, ?_⟩
    · rw [hX]
      exact ch.1
    · rw [hX]
      exact ch.2
  | _ :: _, _, .cons r rest, hs, hc, hhon => by
    obtain ⟨⟨hq, hmn, hk, hn⟩, hs'⟩ := hs
    obtain ⟨⟨hh, ω, hω, hX⟩, hc'⟩ := hc
    obtain ⟨hG, hw, hhon'⟩ := hhon
    have ch := coset_hyps hn h ω h0 hh hω
    refine ⟨hq, ?_, ?_, hmn, hk, hG, hw, ok_of_coset h0 rest hs' hc' hhon'⟩
    · rw [hX]
      exact ch.1
    · rw [hX]
      exact ch.2

end ChainAt

/-- A folded rung's side conditions: `Rung.hidingOk` (`checks ≤ pads ≤ width`, the padded row fits the domain, the
width divides it), at least one fold round, and U's `2k + 1` words within the width. -/
def Rung.foldOk (a : Rung) : Bool := a.hidingOk && 1 ≤ a.foldRounds && 2 * a.foldRounds + 1 ≤ a.width

/-- **The whole tower's side conditions**: every folded rung (the first rung and the middle rungs) and BASE. -/
def TowerGeom.chainOk (g : TowerGeom) : Bool := g.folded.all Rung.foldOk && g.base.hidingOk

/-- The rungs' Boolean side conditions give the shapes' numeric ones. -/
theorem shapesOk_of_rungs (c : Rung) (hc : c.hidingOk = true) :
    ∀ l : List Rung, l.all Rung.foldOk = true → ShapesOk (l.map Rung.foldShape) c.baseShape
  | [], _ => by
    obtain ⟨hq, -, -, hn⟩ := (Rung.hidingOk_iff c).mp hc
    exact ⟨hq, hn⟩
  | a :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ha, hl⟩ := h
    simp only [Rung.foldOk, Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨⟨hh, hk⟩, hm⟩ := ha
    obtain ⟨hq, -, -, hn⟩ := (Rung.hidingOk_iff a).mp hh
    exact ⟨⟨hq, hm, hk, hn⟩, shapesOk_of_rungs c hc l hl⟩

/-- **The whole B6b tower hides** (first rung, middle rungs, BASE; D102 step 4): over a field with `2 ≠ 0`, at every
set of challenges and layouts on the rungs' coset domains `h·⟨ω⟩` (`h ≠ 0`) whose unmasked rounds are honest and whose
claimed weights are the next claims', the law of the tower's whole view depends on the first rung's source matrix
(the rows of A and H, or J's) only through its claimed value (the bind's batched claim). -/
def TowerGeom.Hides (F : Type) [Field F] [Fintype F] (g : TowerGeom) : Prop :=
  (2 : F) ≠ 0 → ∀ h : F, h ≠ 0 →
    ∀ p : ChainAt F (g.folded.map Rung.foldShape) g.base.baseShape, p.Coset h → p.Honest → LawHides p.view p.claim

/-- **A tower meeting its side conditions hides**, whatever its number of rungs. -/
theorem TowerGeom.hides_of_chainOk {F : Type} [Field F] [Fintype F] (g : TowerGeom) (hok : g.chainOk = true) :
    g.Hides F := by
  intro h2 h h0 p hc hhon
  simp only [TowerGeom.chainOk, Bool.and_eq_true] at hok
  exact p.lawHides h2 (p.ok_of_coset h0 (shapesOk_of_rungs g.base hok.2 g.folded hok.1) hc hhon)

/-- The /2 block tower's four rungs (first, W2, W3, BASE) meet the side conditions. -/
theorem blockTowerV2_chainOk : blockTowerV2.chainOk = true := by decide

/-- J's four rungs (source, W2, W3, BASE) meet the side conditions. -/
theorem jointTower_chainOk : ZK60.J.tower.chainOk = true := by decide

/-- **The /2 block tower hides, first rung included**: its whole view depends on A's and H's rows only through the
batched claimed value. -/
theorem blockTowerV2_hidesAll (F : Type) [Field F] [Fintype F] : blockTowerV2.Hides F :=
  blockTowerV2.hides_of_chainOk blockTowerV2_chainOk

/-- **J's tower hides, source rung included.** -/
theorem jointTower_hidesAll (F : Type) [Field F] [Fintype F] : ZK60.J.tower.Hides F :=
  ZK60.J.tower.hides_of_chainOk jointTower_chainOk

/-- The first rung's layout into W2 exists at the /2 block tower's sizes (33 rows of `2^15` cells hold the
`2^20 + 275 + 15 + 275` carried words and 32,203 fill words), and the union's 76 rows fit its 7 index bits. -/
theorem blockTowerV2_firstLayout :
    Nonempty (Fin w2V2.rows × Fin w2V2.width ≃ Cells firstRungV2.width firstRungV2.pads firstRungV2.foldRounds 32203)
      ∧ Nonempty (Fin firstRungV2.rows ↪ (Fin firstRungV2.foldRounds → Bool)) :=
  ⟨⟨Fintype.equivOfCardEq (by simp only [Cells, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; rfl)⟩,
    Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide)⟩

/-- J's source layout into W2 (33 rows of `2^14` cells hold `2^19 + 275 + 11 + 275` carried words and 15,823 fill
words), and its 28 rows fit 5 index bits. -/
theorem jointTower_firstLayout :
    Nonempty (Fin ZK60.J.w2.rows × Fin ZK60.J.w2.width
        ≃ Cells ZK60.J.sourceRung.width ZK60.J.sourceRung.pads ZK60.J.sourceRung.foldRounds 15823)
      ∧ Nonempty (Fin ZK60.J.sourceRung.rows ↪ (Fin ZK60.J.sourceRung.foldRounds → Bool)) :=
  ⟨⟨Fintype.equivOfCardEq (by simp only [Cells, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; rfl)⟩,
    Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide)⟩

/-! ## Witness: a one-rung chain over `ZMod 3` -/

section Witness

/-- `2 ≠ 0` in `ZMod 3`, through the naturals. -/
theorem zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod 3) = ((0 : ℕ) : ZMod 3) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  norm_num at h'

/-- The witness's rung: one row of width 3, one opened position on a one-point domain, one pad, one fold round. -/
abbrev wShape : FoldShape := ⟨1, 3, 1, 1, 1, 1⟩

/-- The witness's BASE: width 8 (the `3 + 1 + 3 + 1` carried cells, no fill), one position, one pad. -/
abbrev wBase : BaseShape := ⟨8, 1, 1, 1⟩

/-- The row's index bits. -/
def wIota : Fin 1 → Fin 1 → Bool := fun _ _ => false

/-- The transition's public data: the domain `{0}`, `ε = 1`, fold point `0`, the row weights and folded coefficient
of the Rust's own rounds (`rowEqWeight`, `tabFold`), claimed weights all `1`, BAT draws `σ = 1`, `a = u = 0`. -/
def wPub : LaterPub (ZMod 3) 1 3 1 1 where
  X := fun _ => 0
  s := fun _ => 0
  eps := 1
  rho := fun _ => 0
  L := fun j => rowEqWeight 1 (fun _ => 0) (wIota j)
  cf := tabFold 1 (embedRows wIota (fun _ _ => 1)) (fun _ => 0)
  w := fun _ _ => 1
  sig := 1
  al := fun _ => 0
  be := fun _ => 0

/-- The layout of the carried cells into BASE's row (any bijection: the counts agree). -/
noncomputable def wLayout : Fin 8 ≃ Cells 3 1 1 0 :=
  Fintype.equivOfCardEq (by simp only [Cells, Fintype.card_sum, Fintype.card_fin])

/-- **The witness chain**: the rung (the Rust's rounds `tabRounds`) in front of BASE, whose weights are the next
claim's through the layout. -/
noncomputable def chainWitness : ChainAt (ZMod 3) [wShape] wBase :=
  .cons ⟨0, wPub, fun D => tabRounds 1 (embedRows wIota wPub.w) (embedRows wIota D) wPub.rho, wLayout⟩
    (.base ⟨fun _ => 0, fun _ => 0, fun j => batWeight wPub (wLayout j), 1⟩)

/-- **The witness meets the premises.** -/
theorem chainWitness_ok : chainWitness.Ok := by
  have hι : Function.Injective wIota := Function.injective_of_subsingleton _
  have hz3 : ∀ _ : Fin 1, (0 : ZMod 3) ^ 3 - 1 ≠ 0 := fun _ => by simp
  have hz8 : ∀ _ : Fin 1, (0 : ZMod 3) ^ 8 - 1 ≠ 0 := fun _ => by simp
  exact ⟨le_rfl, Function.injective_of_subsingleton _, hz3, le_rfl, le_rfl,
    fun D => tabRounds_foldChain le_rfl hι wPub.w wPub.rho D, rfl, le_rfl, Function.injective_of_subsingleton _, hz8⟩

/-- Two different rows with the claimed value `1`. -/
def wRow0 : Fin 1 → Fin 3 → ZMod 3 := fun _ => ![1, 0, 0]

def wRow1 : Fin 1 → Fin 3 → ZMod 3 := fun _ => ![0, 1, 0]

theorem wRow_claim : rowClaim wPub.w wRow0 = rowClaim wPub.w wRow1 := by
  simp [rowClaim, wPub, wRow0, wRow1, Fin.sum_univ_three]

theorem wRow_ne : wRow0 ≠ wRow1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [wRow0, wRow1] at this

/-- **The theorem at the witness**: the one-rung tower's whole view has the same law at two different rows. -/
theorem chainWitness_law_eq :
    (PMF.uniformOfFintype chainWitness.Coins).map (chainWitness.view wRow0)
      = (PMF.uniformOfFintype chainWitness.Coins).map (chainWitness.view wRow1) :=
  chainWitness.law_eq zmod3_two_ne_zero chainWitness_ok wRow0 wRow1 wRow_claim

end Witness

/-! ## Witness of the whole-tower statement: a toy tower over `ZMod 97` with coset domains -/

section CosetWitness

theorem prime_97 : Nat.Prime 97 := by norm_num

local instance fact_prime_97 : Fact (Nat.Prime 97) := ⟨prime_97⟩

/-- A power in `ZMod 97` is `1` when it is `1` in the naturals mod 97 (no evaluation in the field). -/
theorem zmod97_pow_eq_one (a e : ℕ) (h : a ^ e % 97 = 1) : (a : ZMod 97) ^ e = 1 := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, h, Nat.cast_one]

/-- And it is not `1` when it is not `1` mod 97. -/
theorem zmod97_pow_ne_one (a e : ℕ) (h : a ^ e % 97 ≠ 1) : (a : ZMod 97) ^ e ≠ 1 := by
  intro h'
  have := congrArg ZMod.val h'
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at this
  exact h this

/-- A natural not divisible by 97 is nonzero in `ZMod 97`. -/
theorem zmod97_ne_zero (a : ℕ) (h : a % 97 ≠ 0) : (a : ZMod 97) ≠ 0 := by
  intro h'
  have := congrArg ZMod.val h'
  rw [ZMod.val_natCast, ZMod.val_zero] at this
  exact h this

/-- **The toy tower**: a source rung of one row of width 4 (one pad, one opened column, domain `2^3`, one fold round)
and BASE of width 16 (one pad, one opened column, domain `2^5`); no middle rung. -/
def toyTower : TowerGeom :=
  { sources := [1], first := ⟨4, 1, 1, 3, 1, 1⟩, mids := [], base := ⟨16, 1, 1, 5, 1, 0⟩, allowZero := true }

theorem toyTower_chainOk : toyTower.chainOk = true := by decide

/-- `64` has order 8 in `ZMod 97` (`64^4 ≡ −1`, `64^8 ≡ 1`). -/
theorem toy_prim8 : IsPrimitiveRoot (64 : ZMod 97) (2 ^ 3) := by
  have h1 : ¬ (64 : ZMod 97) ^ 2 ^ 2 = 1 := by
    have := zmod97_pow_ne_one 64 (2 ^ 2) (by norm_num)
    rwa [Nat.cast_ofNat] at this
  have h2 : (64 : ZMod 97) ^ 2 ^ (2 + 1) = 1 := by
    have := zmod97_pow_eq_one 64 (2 ^ (2 + 1)) (by norm_num)
    rwa [Nat.cast_ofNat] at this
  rw [← orderOf_eq_prime_pow h1 h2]
  exact IsPrimitiveRoot.orderOf _

/-- `28` has order 32 in `ZMod 97` (`28^16 ≡ −1`, `28^32 ≡ 1`). -/
theorem toy_prim32 : IsPrimitiveRoot (28 : ZMod 97) (2 ^ 5) := by
  have h1 : ¬ (28 : ZMod 97) ^ 2 ^ 4 = 1 := by
    have := zmod97_pow_ne_one 28 (2 ^ 4) (by norm_num)
    rwa [Nat.cast_ofNat] at this
  have h2 : (28 : ZMod 97) ^ 2 ^ (4 + 1) = 1 := by
    have := zmod97_pow_eq_one 28 (2 ^ (4 + 1)) (by norm_num)
    rwa [Nat.cast_ofNat] at this
  rw [← orderOf_eq_prime_pow h1 h2]
  exact IsPrimitiveRoot.orderOf _

/-- The coset offset `5` (a generator of `ZMod 97ˣ`): `5^8 ≢ 1`, `5^32 ≢ 1`. -/
theorem toy_h8 : (5 : ZMod 97) ^ 2 ^ 3 ≠ 1 := by
  have := zmod97_pow_ne_one 5 (2 ^ 3) (by norm_num)
  rwa [Nat.cast_ofNat] at this

theorem toy_h32 : (5 : ZMod 97) ^ 2 ^ 5 ≠ 1 := by
  have := zmod97_pow_ne_one 5 (2 ^ 5) (by norm_num)
  rwa [Nat.cast_ofNat] at this

theorem toy_two : (2 : ZMod 97) ≠ 0 := by
  have := zmod97_ne_zero 2 (by norm_num)
  rwa [Nat.cast_ofNat] at this

theorem toy_five : (5 : ZMod 97) ≠ 0 := by
  have := zmod97_ne_zero 5 (by norm_num)
  rwa [Nat.cast_ofNat] at this

/-- The source rung's public data: domain `5·64^j`, position `0`, `ε = 1`, fold point `0`, the Rust's row weights and
folded coefficient, claimed weights `1`, `σ = 1`, `a = u = 0`. -/
def toyPub : LaterPub (ZMod 97) 1 4 1 (2 ^ 3) where
  X := fun j => 5 * 64 ^ (j : ℕ)
  s := fun _ => ⟨0, by norm_num⟩
  eps := 1
  rho := fun _ => 0
  L := fun j => rowEqWeight 1 (fun _ => 0) (wIota j)
  cf := tabFold 1 (embedRows wIota (fun _ _ => 1)) (fun _ => 0)
  w := fun _ _ => 1
  sig := 1
  al := fun _ => 0
  be := fun _ => 0

/-- The layout of the source's carried cells (`4 + 1 + 3 + 1` and 7 fill words) into BASE's row of 16. -/
noncomputable def toyLayout : Fin 16 ≃ Cells 4 1 1 7 :=
  Fintype.equivOfCardEq (by simp only [Cells, Fintype.card_sum, Fintype.card_fin])

/-- **The toy tower at one set of challenges**: the source rung with the Rust's rounds, then BASE on the domain
`5·28^j` with the next claim's weights. -/
noncomputable def toyChain : ChainAt (ZMod 97) (toyTower.folded.map Rung.foldShape) toyTower.base.baseShape :=
  .cons ⟨7, toyPub, fun D => tabRounds 1 (embedRows wIota toyPub.w) (embedRows wIota D) toyPub.rho, toyLayout⟩
    (.base ⟨fun j => 5 * 28 ^ (j : ℕ), fun _ => ⟨0, Nat.two_pow_pos _⟩, fun j => batWeight toyPub (toyLayout j), 1⟩)

theorem toyChain_coset : toyChain.Coset (5 : ZMod 97) :=
  ⟨⟨toy_h8, 64, toy_prim8, rfl⟩, toy_h32, 28, toy_prim32, rfl⟩

theorem toyChain_honest : toyChain.Honest :=
  ⟨fun D => tabRounds_foldChain le_rfl (Function.injective_of_subsingleton wIota) toyPub.w toyPub.rho D, rfl,
    trivial⟩

/-- Two different source rows with the claimed value `1`. -/
def toyRow0 : Fin 1 → Fin 4 → ZMod 97 := fun _ => ![1, 0, 0, 0]

def toyRow1 : Fin 1 → Fin 4 → ZMod 97 := fun _ => ![0, 1, 0, 0]

theorem toyRow_claim : rowClaim toyPub.w toyRow0 = rowClaim toyPub.w toyRow1 := by
  simp [rowClaim, toyPub, toyRow0, toyRow1, Fin.sum_univ_four]

/-- **`TowerGeom.Hides` at the toy tower**: its whole view has the same law at two different source rows. -/
theorem toyTower_law_eq :
    (PMF.uniformOfFintype toyChain.Coins).map (toyChain.view toyRow0)
      = (PMF.uniformOfFintype toyChain.Coins).map (toyChain.view toyRow1) :=
  toyTower.hides_of_chainOk toyTower_chainOk toy_two 5 toy_five toyChain toyChain_coset toyChain_honest
    toyRow0 toyRow1 toyRow_claim

end CosetWitness

end ZK60.B6b
