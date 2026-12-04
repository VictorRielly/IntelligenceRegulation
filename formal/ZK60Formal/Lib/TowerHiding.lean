/-
D102 step 4 (`ZK60_D102_LEAN_COMPONENTS.md` §3.3 item 3, §4 row 4): **hiding of a tower of stages, stated once**.

A tower (the B6b row-fold tower, `B6bTowerChain.lean`) is a chain of stages. Each stage shows a view of its data under
its own fresh coins and hands CARRIED data to the stage below; the last stage only shows a view. Its zero-knowledge
argument is always the same two steps: one coin shift makes the stage's view equal for two data AND keeps the public
part (the claim) of what it carries; the stages below have a law that depends on the carried data only through that
public part. This file states the two steps once, for any types, so a tower of any length is a fold of them.

* `LawHides view pub`: under uniform coins, the law of the view depends on the data only through `pub`.
  `CoinShift.lawHides`: a coin shift (`Lib/CoinShift.lean`) gives it.
* `StageShift view pub carry npub`: a `CoinShift` that also keeps `npub` of the carried data (the form of
  `laterView_shift`, `B6bTowerHiding.lean`). `StageShift.toCoinShift` forgets the carry.
* **`LawHides.cons_of_shift`**, **`StageShift.cons`**: a stage followed by a stage whose law depends only on the
  carried public part: the joint law of the two views depends only on the first stage's public part (the generic
  `law_compose`).
* `LawHides.comap` (data read through a map: a layout of the carried cells), `LawHides.congr` (two equal public
  parts), `LawHides.comp_view` (post-processing), `StageShift.map_carry` (a carried map with its public part),
  **`LawHides.joint_law_eq`** (with other independent coins and a simulator: the form a receipt uses).
* **Non-vacuity** (`ZK60.Lib.TowerHiding.nonVacuity`): the two-stage pad tower on `ZMod 2` (stage: show `x + c`, carry
  `y − c`; base: show the carried value), whose pair view reveals exactly `x + y`; its premises hold and its laws agree
  for `(0, 1)` and `(1, 0)`. **Content**: `not_lawHides_identity` (a view that shows its data does not hide it) and
  `padTower_law_ne` (the pad tower's law at `(0, 0)` differs from its law at `(0, 1)`: the public-part hypothesis cannot
  be dropped).

Hiding here is an exact law equality: no error term. Generic in every type (D102 §6); everything in `Type`. Only
`propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.CoinShift
import ZK60Formal.HidingRefusal

set_option autoImplicit false

namespace ZK60.Lib

open ZK60.Hiding

/-- **A view hides its data up to a public part**: under uniform coins, the law of the view depends on the data only
through `pub`. -/
def LawHides {Data Coins V Pub : Type} [Fintype Coins] [Nonempty Coins] (view : Data → Coins → V)
    (pub : Data → Pub) : Prop :=
  ∀ d d', pub d = pub d' →
    (PMF.uniformOfFintype Coins).map (view d) = (PMF.uniformOfFintype Coins).map (view d')

/-- **A stage's coin shift that keeps the public part of what it carries**: for two data with the same public part,
one shift `Δ` of the stage's coins makes the stage's view equal and keeps `npub` of the carried data. -/
structure StageShift {Data Coins V Pub Next NPub : Type} [AddGroup Coins] (view : Data → Coins → V)
    (pub : Data → Pub) (carry : Data → Coins → Next) (npub : Next → NPub) : Prop where
  shift : ∀ d d', pub d = pub d' →
    ∃ Δ : Coins, ∀ c, view d c = view d' (c + Δ) ∧ npub (carry d c) = npub (carry d' (c + Δ))

/-- **A coin shift hides**: the law of its view depends only on the public part. -/
theorem CoinShift.lawHides {Data Coins V Pub : Type} [AddGroup Coins] [Fintype Coins] [Nonempty Coins]
    {view : Data → Coins → V} {pub : Data → Pub} (h : CoinShift view pub) : LawHides view pub :=
  fun _ _ hp => h.law_eq hp

namespace LawHides

variable {Data Coins V Pub : Type} [Fintype Coins] [Nonempty Coins] {view : Data → Coins → V} {pub : Data → Pub}

/-- **The data read through a map** (a layout of carried cells into the next stage's data). -/
theorem comap {Data' : Type} (h : LawHides view pub) (f : Data' → Data) :
    LawHides (fun d => view (f d)) (fun d => pub (f d)) :=
  fun d d' hp => h (f d) (f d') hp

/-- **Two equal public parts.** -/
theorem congr (h : LawHides view pub) {pub' : Data → Pub} (hp : ∀ d, pub d = pub' d) : LawHides view pub' :=
  fun d d' h' => h d d' (by rw [hp, hp, h'])

/-- **Post-processing a view keeps the hiding.** -/
theorem comp_view {W : Type} (h : LawHides view pub) (f : V → W) : LawHides (fun d c => f (view d c)) pub := by
  intro d d' hp
  have h1 := congrArg (PMF.map f) (h d d' hp)
  rw [PMF.map_comp, PMF.map_comp] at h1
  exact h1

/-- **The joint form, for composition with the rest of a proof**: other independent coins `ω`, the rest of the view
`Y ω`, the data `D ω`, and data `D'` a simulator computes from the rest of the view with the same public part. Then
`(Y, view (D ω))` and `(Y, view (D' (Y ω)))` have the same law. -/
theorem joint_law_eq (h : LawHides view pub) {Ω β : Type} [Fintype Ω] [Nonempty Ω] (Y : Ω → β) (D : Ω → Data)
    (D' : β → Data) (hp : ∀ ω, pub (D ω) = pub (D' (Y ω))) :
    (PMF.uniformOfFintype (Ω × Coins)).map (fun p => (Y p.1, view (D p.1) p.2))
      = (PMF.uniformOfFintype (Ω × Coins)).map (fun p => (Y p.1, view (D' (Y p.1)) p.2)) := by
  rw [uniform_prod_eq_bind, PMF.map_bind, PMF.map_bind]
  congr 1
  funext ω
  have h1 := congrArg (PMF.map (fun v => (Y ω, v))) (h (D ω) (D' (Y ω)) (hp ω))
  rw [PMF.map_comp, PMF.map_comp] at h1
  rw [PMF.map_comp, PMF.map_comp]
  exact h1

/-- **A stage followed by a hiding tail, at one coin shift**: if the tail's law depends on its data only through
`npub`, and one shift `Δ` of the stage's coins makes the stage's view equal for `d` and `d'` and keeps `npub` of the
carried data, then the joint law of the stage's view and the tail's view is the same for `d` and `d'`. -/
theorem cons_of_shift {Next NPub C W : Type} [AddGroup Coins] [Fintype C] [Nonempty C] {down : Next → C → W}
    {npub : Next → NPub} (hd : LawHides down npub) (view : Data → Coins → V) (carry : Data → Coins → Next)
    (d d' : Data) (Δ : Coins) (hv : ∀ a, view d a = view d' (a + Δ))
    (hc : ∀ a, npub (carry d a) = npub (carry d' (a + Δ))) :
    (PMF.uniformOfFintype (Coins × C)).map (fun p => (view d p.1, down (carry d p.1) p.2))
      = (PMF.uniformOfFintype (Coins × C)).map (fun p => (view d' p.1, down (carry d' p.1) p.2)) := by
  let K : Data → Coins → PMF (V × W) := fun E a =>
    ((PMF.uniformOfFintype C).map (down (carry E a))).map (fun w => (view E a, w))
  have hsplit : ∀ E, (PMF.uniformOfFintype (Coins × C)).map (fun p => (view E p.1, down (carry E p.1) p.2))
      = (PMF.uniformOfFintype Coins).bind (K E) := by
    intro E
    rw [uniform_prod_eq_bind, PMF.map_bind]
    congr 1
    funext a
    simp only [K]
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  have hstep : ∀ a, K d a = K d' (a + Δ) := by
    intro a
    simp only [K]
    rw [hd _ _ (hc a), hv a]
  rw [hsplit, hsplit, show K d = K d' ∘ (fun a => a + Δ) from funext hstep, ← PMF.bind_map, map_uniform_add_right]

end LawHides

namespace StageShift

variable {Data Coins V Pub Next NPub : Type} [AddGroup Coins] {view : Data → Coins → V} {pub : Data → Pub}
  {carry : Data → Coins → Next} {npub : Next → NPub}

/-- **Forget the carry**: a stage shift is a coin shift of its view. -/
theorem toCoinShift (h : StageShift view pub carry npub) : CoinShift view pub where
  shift d d' hp := by
    obtain ⟨Δ, hΔ⟩ := h.shift d d' hp
    exact ⟨Δ, fun c => (hΔ c).1⟩

/-- **The carried data read through a map**, with a public part that agrees with the old one. -/
theorem map_carry {Next' NPub' : Type} (h : StageShift view pub carry npub) (f : Next → Next') (npub' : Next' → NPub')
    (hf : ∀ x y, npub x = npub y → npub' (f x) = npub' (f y)) :
    StageShift view pub (fun d c => f (carry d c)) npub' where
  shift d d' hp := by
    obtain ⟨Δ, hΔ⟩ := h.shift d d' hp
    exact ⟨Δ, fun c => ⟨(hΔ c).1, hf _ _ (hΔ c).2⟩⟩

/-- **A stage followed by a hiding tail**: the joint view (the stage's coins, then the tail's) hides the data up to the
stage's public part. -/
theorem cons [Fintype Coins] [Nonempty Coins] {C W : Type} [Fintype C] [Nonempty C] {down : Next → C → W}
    (hs : StageShift view pub carry npub) (hd : LawHides down npub) :
    LawHides (fun d (p : Coins × C) => (view d p.1, down (carry d p.1) p.2)) pub := by
  intro d d' hp
  obtain ⟨Δ, hΔ⟩ := hs.shift d d' hp
  exact hd.cons_of_shift view carry d d' Δ (fun a => (hΔ a).1) (fun a => (hΔ a).2)

end StageShift

/-! ## Non-vacuity and content -/

namespace TowerHiding

/-- The pad stage on `G`: data `(x, y)`, coins `c`; it shows `x + c`. -/
def padView {G : Type} [AddCommGroup G] (d : G × G) (c : G) : G := d.1 + c

/-- It carries `y − c`. -/
def padCarry {G : Type} [AddCommGroup G] (d : G × G) (c : G) : G := d.2 - c

/-- Its public part: `x + y`. -/
def padPub {G : Type} [AddCommGroup G] (d : G × G) : G := d.1 + d.2

/-- The base shows the carried value (no coins). -/
def padBase {G : Type} (z : G) (_ : Unit) : G := z

/-- The two-stage pad tower's view: `(x + c, y − c)`. -/
def padTower {G : Type} [AddCommGroup G] (d : G × G) (p : G × Unit) : G × G :=
  (padView d p.1, padBase (padCarry d p.1) p.2)

/-- **The pad stage is a stage shift**: the shift `x − x'` moves the shown value and keeps the carried value's public
part (the carried value itself) when `x + y = x' + y'`. -/
theorem padStage_shift {G : Type} [AddCommGroup G] : StageShift (padView (G := G)) padPub padCarry id where
  shift d d' hp := ⟨d.1 - d'.1, fun c => by
    simp only [padView, padCarry, padPub, id_eq] at hp ⊢
    refine ⟨by abel, ?_⟩
    have : d.2 = d'.1 + d'.2 - d.1 := by rw [← hp]; abel
    rw [this]
    abel⟩

/-- **The base hides up to its whole data** (the base reveals it). -/
theorem padBase_lawHides {G : Type} : LawHides (padBase (G := G)) id :=
  fun z z' h => by rw [show z = z' from h]

/-- **The pad tower hides `(x, y)` up to `x + y`** (`StageShift.cons`). -/
theorem padTower_lawHides {G : Type} [AddCommGroup G] [Fintype G] : LawHides (padTower (G := G)) padPub :=
  padStage_shift.cons padBase_lawHides

/-- The support of a uniform law's image is the range. -/
theorem support_map_uniform {C V : Type} [Fintype C] [Nonempty C] (f : C → V) :
    ((PMF.uniformOfFintype C).map f).support = Set.range f := by
  rw [PMF.support_map, PMF.support_uniformOfFintype, Set.top_eq_univ, Set.image_univ]

/-- **Content: a view that shows its data does not hide it** (on `ZMod 2`, nothing public). -/
theorem not_lawHides_identity : ¬ LawHides (fun (d : ZMod 2) (_ : Unit) => d) (fun _ => ()) := by
  intro h
  have e := congrArg PMF.support (h 0 1 rfl)
  rw [support_map_uniform, support_map_uniform] at e
  have h0 : (0 : ZMod 2) ∈ Set.range (fun _ : Unit => (0 : ZMod 2)) := ⟨(), rfl⟩
  rw [e] at h0
  obtain ⟨_, h01⟩ := h0
  have h10 : (1 : ZMod 2) = 0 := h01
  exact one_ne_zero h10

/-- **Content: the public-part hypothesis cannot be dropped.** The pad tower's law at `(0, 0)` (public part `0`)
differs from its law at `(0, 1)` (public part `1`): the pair `(0, 0)` is in the first support only. -/
theorem padTower_law_ne :
    (PMF.uniformOfFintype (ZMod 2 × Unit)).map (padTower ((0, 0) : ZMod 2 × ZMod 2))
      ≠ (PMF.uniformOfFintype (ZMod 2 × Unit)).map (padTower ((0, 1) : ZMod 2 × ZMod 2)) := by
  intro h
  have e := congrArg PMF.support h
  rw [support_map_uniform, support_map_uniform] at e
  have h0 : ((0, 0) : ZMod 2 × ZMod 2) ∈ Set.range (padTower ((0, 0) : ZMod 2 × ZMod 2)) := ⟨(0, ()), by
    simp [padTower, padView, padBase, padCarry]⟩
  rw [e] at h0
  obtain ⟨⟨c, u⟩, hc⟩ := h0
  simp only [padTower, padView, padBase, padCarry, Prod.mk.injEq, zero_add] at hc
  obtain ⟨h1, h2⟩ := hc
  rw [h1, sub_zero] at h2
  exact one_ne_zero h2

/-- **Premises and honest acceptance of the tower composition**: at a pair of data `(d, d')` of `ZMod 2 × ZMod 2`, the
premises are the stage shift of the pad stage, the hiding of the base, and equal public parts; the honest acceptance is
the law equality of the composed two-stage view (`StageShift.cons`) at `d` and `d'`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)
  premises x := StageShift (padView (G := ZMod 2)) padPub padCarry id ∧ LawHides (padBase (G := ZMod 2)) id
    ∧ padPub x.1 = padPub x.2
  honestAccepts x := (PMF.uniformOfFintype (ZMod 2 × Unit)).map (padTower x.1)
    = (PMF.uniformOfFintype (ZMod 2 × Unit)).map (padTower x.2)

/-- The fixture `((0, 1), (1, 0))`: two different data with public part `1`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(((0, 1), (1, 0)) : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)),
    ⟨padStage_shift, padBase_lawHides, by simp [padPub]⟩,
    padTower_lawHides _ _ (by simp [padPub])⟩

end TowerHiding

end ZK60.Lib
