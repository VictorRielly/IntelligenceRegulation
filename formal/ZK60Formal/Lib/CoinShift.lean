/-
D102 step 1 (`ZK60_D102_LEAN_COMPONENTS.md` §3.1, §3.2): **the coin shift, stated once**.

Every zero-knowledge argument of the tree hides a view by translating the coins: for two data with the same public
part, some shift `Δ` of the coins turns one view into the other (`HidingRows.lean`, `HidingOpening.lean`,
`B6bRungHiding.lean`, `B6bTowerHiding.lean`, `HidingMOpening.lean`, `HidingSumcheckJoint.lean` each prove one). The
law equality then follows from the uniform law's invariance under translation. Here the pattern is one structure and
two theorems; step 2 re-derives the six law forms from it.

* `CoinShift view pub`: for `pub d = pub d'`, some `Δ` with `view d c = view d' (c + Δ)` for every `c`.
* **`CoinShift.law_eq`**: under uniform coins, the view's law depends only on the public part.
* **`CoinShift.joint_law_eq`**: the composition form: with other independent coins `ω`, the rest of the view `Y ω`,
  and data `D' (Y ω)` a simulator computes from it, `(Y, view (D ω))` and `(Y, view (D' (Y ω)))` have the same law.
* **`CoinShift.prod`** (`par`): two shifts on independent coins give a shift of the pair of views, the public part the
  pair of public parts (D102 §3.2, `CommitComponent.par`'s hiding).
* `CoinShift.comp_view`: post-processing a view keeps the shift.
* **Non-vacuity**: `coinShift_pad` (the one-time pad `d + c` with nothing public is a coin shift) and
  `not_coinShift_identity` (the view `d`, ignoring the coins, with nothing public, is NOT: the predicate has content).

Generic in every type (D102 §6): coins any finite additive group, no universe polymorphism, everything in `Type`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.HidingSumcheckJoint
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

/-- **The coin shift**: two data with the same public part give views that differ by a translation of the coins. -/
structure CoinShift {Data Coins V Pub : Type} [AddGroup Coins] (view : Data → Coins → V) (pub : Data → Pub) : Prop where
  shift : ∀ d d', pub d = pub d' → ∃ Δ : Coins, ∀ c, view d c = view d' (c + Δ)

namespace CoinShift

variable {Data Coins V Pub : Type} [AddGroup Coins] {view : Data → Coins → V} {pub : Data → Pub}

/-- **The law of the view depends only on the public part** (uniform coins). -/
theorem law_eq [Fintype Coins] [Nonempty Coins] (h : CoinShift view pub) {d d' : Data} (hp : pub d = pub d') :
    (PMF.uniformOfFintype Coins).map (view d) = (PMF.uniformOfFintype Coins).map (view d') := by
  obtain ⟨Δ, hΔ⟩ := h.shift d d' hp
  have hfun : view d = view d' ∘ (fun c => c + Δ) := funext hΔ
  rw [hfun, ← PMF.map_comp, ZK60.Hiding.map_uniform_add_right]

/-- **The joint form, for composition**: other independent coins `ω`, the rest of the view `Y ω`, the data `D ω`, and
data `D'` a simulator computes from the rest of the view, with the same public part. -/
theorem joint_law_eq [Fintype Coins] [Nonempty Coins] (h : CoinShift view pub) {Ω β : Type} [Fintype Ω]
    [Nonempty Ω] (Y : Ω → β) (D : Ω → Data) (D' : β → Data) (hp : ∀ ω, pub (D ω) = pub (D' (Y ω))) :
    (PMF.uniformOfFintype (Ω × Coins)).map (fun p => (Y p.1, view (D p.1) p.2))
      = (PMF.uniformOfFintype (Ω × Coins)).map (fun p => (Y p.1, view (D' (Y p.1)) p.2)) := by
  choose Δ hΔ using fun ω => h.shift (D ω) (D' (Y ω)) (hp ω)
  have hfun : (fun p : Ω × Coins => (Y p.1, view (D p.1) p.2))
      = (fun p : Ω × Coins => (Y p.1, view (D' (Y p.1)) p.2)) ∘ (fun p => (p.1, p.2 + Δ p.1)) := by
    funext p
    simp only [Function.comp_apply, hΔ]
  rw [hfun, ← PMF.map_comp, ZK60.Hiding.map_uniform_shift_snd]

/-- **Post-processing keeps the shift.** -/
theorem comp_view {W : Type} (h : CoinShift view pub) (f : V → W) : CoinShift (fun d c => f (view d c)) pub where
  shift d d' hp := by
    obtain ⟨Δ, hΔ⟩ := h.shift d d' hp
    exact ⟨Δ, fun c => by rw [hΔ]⟩

/-- **Two shifts on independent coins** (`par`): the pair of views over the pair of coins, the public part the pair of
public parts. -/
theorem prod {Coins₂ V₂ Pub₂ : Type} [AddGroup Coins₂] {view₂ : Data → Coins₂ → V₂} {pub₂ : Data → Pub₂}
    (h₁ : CoinShift view pub) (h₂ : CoinShift view₂ pub₂) :
    CoinShift (fun d (c : Coins × Coins₂) => (view d c.1, view₂ d c.2)) (fun d => (pub d, pub₂ d)) where
  shift d d' hp := by
    obtain ⟨Δ₁, h1⟩ := h₁.shift d d' (Prod.mk.inj hp).1
    obtain ⟨Δ₂, h2⟩ := h₂.shift d d' (Prod.mk.inj hp).2
    exact ⟨(Δ₁, Δ₂), fun c => by simp only [Prod.fst_add, Prod.snd_add, h1, h2]⟩

end CoinShift

/-! ## Non-vacuity -/

/-- **The one-time pad is a coin shift**: the view `d + c`, nothing public. -/
theorem coinShift_pad {G : Type} [AddCommGroup G] : CoinShift (fun (d c : G) => d + c) (fun _ => ()) where
  shift d d' _ := ⟨d - d', fun c => by abel⟩

/-- **The predicate has content**: a view that ignores the coins and shows the data, with nothing public, is not a
coin shift (on `ZMod 2`). -/
theorem not_coinShift_identity : ¬ CoinShift (fun (d _ : ZMod 2) => d) (fun _ => ()) := by
  intro h
  obtain ⟨Δ, hΔ⟩ := h.shift 0 1 rfl
  have h0 : (0 : ZMod 2) = 1 := hΔ 0
  exact absurd h0 (by decide)

/-- **The pad's law is the same for any two data** (`law_eq` at the witness): the conclusion holds of an actual
instance, not only under premises. -/
theorem pad_law_eq {G : Type} [AddCommGroup G] [Fintype G] (d d' : G) :
    (PMF.uniformOfFintype G).map (fun c => d + c) = (PMF.uniformOfFintype G).map (fun c => d' + c) :=
  coinShift_pad.law_eq (d := d) (d' := d') rfl


/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace CoinShift

/-- **Premises and honest acceptance of the coin shift**: the one-time pad on `ZMod 2` with nothing public is a coin
shift (premise); the law of its view is the same for the two data of the fixture (honest acceptance, `law_eq`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ZMod 2 × ZMod 2
  premises _ := CoinShift (fun (d c : ZMod 2) => d + c) (fun _ => ())
  honestAccepts x := (PMF.uniformOfFintype (ZMod 2)).map (fun c => x.1 + c)
    = (PMF.uniformOfFintype (ZMod 2)).map (fun c => x.2 + c)

/-- The fixture `(0, 1)` (`coinShift_pad`, `pad_law_eq`). -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0, 1), coinShift_pad, pad_law_eq 0 1⟩

end CoinShift

end ZK60.Lib
