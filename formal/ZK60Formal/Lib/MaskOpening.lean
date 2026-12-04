/-
D102 step 2 (`ZK60_D102_LEAN_COMPONENTS.md` §4), the sixth foundation adapter, second half: **`M`'s opening as a
component.**

`ExecOpeningFS.lean` proves `M`'s opening (`mask_verify_tagged`, with F12's fix: offset `1`) round-by-round sound on
digests with the code's derivations (`mask_rbrWide_code`): round 0, no message, `θ` (one `challenge_fp2` squeeze);
round 1, the message `q'`, the proximity weights `r` (`w1` squeezes); round 2, the message `prox`, the column indices
(`m2` squeezes, `challenge_indices`). Here:

* **`maskErr |F| k e w1 N Q dd p`** `= max(k/|F|·(1 + p/2^128)², (e + 1)/(|F| − 1)·(1 + p/2^128)^(2·w1),
  ((N − (e + 1))/N)^Q, ((e + dd)/N)^Q)` (D103): Schwartz–Zippel on the residual (`k` functionals), the affine
  proximity test, the two column tests.
* **`maskIOP`**: the three rounds as a component, its messages decoded by any `g` (the code's `decPoly`, or a small
  type in a fixture); the claim: `MGood` (the rows are close to the code and the decoded data's residual vanishes);
  the state `maskStCode`; the verifier: `M`'s checks at full length (`MFinal`: `MAccept` at the derived `θ`, `r`, `J`,
  with the degree bounds).
* **Witness** (`GF(16)`, `p = 4`, two columns, `K = 0`, `e = 0`, `m = 1`, `ω = 1`, one functional, zero rows and
  weights, the value `0`): the claim holds and the zero messages pass at any digests (`MaskOpening.nonVacuity`).
* **False-claim fixture** (the value `1`): the residual is `X ≠ 0` (`gfMaskF_false`); at a `θ` digest deriving `0`
  the zero messages pass (`gfMaskF_cheat`: `θ` is the residual's root); `mask_fs_sound_false` applies
  `IOPComponent.fs_sound`, and `mask_false_bound_lt_one` evaluates the bound below `1` (three rounds at `≤ 3/16`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.Opening
import ZK60Formal.ExecOpeningFS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open Finset Prob Code ZK60.Sound ZK60.Exec Polynomial

/-- **`M`'s per-round error** (D103). -/
noncomputable def maskErr (cardF k e w1 N Q dd p : ℕ) : ℝ≥0∞ :=
  max ((k : ℝ≥0∞) / cardF * (1 + (p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2)
    (max (((e + 1 : ℕ) : ℝ≥0∞) / (cardF - 1 : ℕ) * (1 + (p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ (2 * w1))
      (max ((((N - (e + 1) : ℕ) : ℝ≥0∞) / N) ^ Q) ((((e + dd : ℕ) : ℝ≥0∞) / N) ^ Q)))

section Component

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {σ κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ]
  {X Mm : Type} {h : ℕ}

/-- **`M`'s opening with the code's derivations**, messages decoded by `g`, at `maskErr`. -/
theorem mask_rbrWide_lib (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ F) (hh : h ≤ 64) (dom : Fin (2 ^ h) ↪ F)
    {ω : F} {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hω : IsPrimitiveRoot ω m) {e K dd : ℕ}
    (h3 : 3 * e < 2 ^ h - K) (hdd : K + (m - 1) ≤ dd) (hdq : 2 * m - 1 ≤ dd)
    (dat : X → MData F (Fin (2 ^ h)) σ κ k m) (d₀ : Dg) {w1 : ℕ} (eR : κ ≃ Fin w1) {m2 nQ : ℕ}
    (hnQ : nQ ≤ m2 * 4) (g : Mm → Option F[X]) :
    RbrWide 3 (mW3 1 w1 m2)
      (fun x τ => maskStCode p eF dom ω e K dat d₀ eR hnQ (id x) (τ.map (fun e' => (g e'.1, e'.2))))
      (maskErr (Fintype.card F) k e w1 (2 ^ h) nQ dd p) := by
  refine ((mask_rbrWide_code p eF hh dom hk hm hω (by rw [Fintype.card_fin]; exact h3) hdd hdq dat d₀ eR
    hnQ).comap id g).mono (le_of_eq ?_)
  rw [Fintype.card_fin, mul_one]
  rfl

/-- **`M`'s opening as a component**: `θ`, then `q'` and `r`, then `prox` and `J`; the claim `MGood`; the state
`maskStCode`; the verifier: `M`'s checks at full length; per-round error `maskErr`. -/
noncomputable def maskIOP (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ F) (hh : h ≤ 64) (dom : Fin (2 ^ h) ↪ F)
    {ω : F} {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hω : IsPrimitiveRoot ω m) {e K dd : ℕ}
    (h3 : 3 * e < 2 ^ h - K) (hdd : K + (m - 1) ≤ dd) (hdq : 2 * m - 1 ≤ dd)
    (dat : X → MData F (Fin (2 ^ h)) σ κ k m) (d₀ : Dg) {w1 : ℕ} (hw1 : 0 < w1) (eR : κ ≃ Fin w1) {m2 nQ : ℕ}
    (hm2 : 0 < m2) (hnQ : nQ ≤ m2 * 4) (g : Mm → Option F[X]) : IOPComponent X Mm Dg where
  rounds := 3
  width := mW3 1 w1 m2
  width_pos i := by
    unfold mW3
    split_ifs
    · exact Nat.one_pos
    · exact hw1
    · exact hm2
  hasMsg i := i != 0
  lang x := MGood dom ω 1 e K (dat x).wt (dat x).val (dat x).Ub (dat x).u (dat x).La (dat x).Lb
  state x τ := maskStCode p eF dom ω e K dat d₀ eR hnQ (id x) (τ.map (fun e' => (g e'.1, e'.2)))
  err _ := maskErr (Fintype.card F) k e w1 (2 ^ h) nQ dd p
  rbr := (mask_rbrWide_lib p eF hh dom hk hm hω h3 hdd hdq dat d₀ eR hnQ g).toT
  start _ hx := hx
  accepts x τ := maskStCode p eF dom ω e K dat d₀ eR hnQ (id x) (τ.map (fun e' => (g e'.1, e'.2)))
  final _ _ _ ha := ha

end Component

/-! ## The witness and the false-claim fixture over `GF(16)` -/

section Witness

/-- The data: one functional of value `v`, zero weights, zero rows, zero proximity mask, zero combinations. -/
noncomputable def zeroMData (v : GF16) : MData GF16 (Fin (2 ^ 1)) Unit Unit 1 1 := ⟨0, fun _ => v, 0, 0, 0, 0⟩

/-- **The witness `M` opening** with the value `v`: two columns, `K = e = 0`, `m = 1`, `ω = 1`, one row weight
squeeze, one index squeeze for four queries; messages `Unit`, decoded as the zero polynomial. -/
noncomputable def gfMask (v : GF16) : IOPComponent Unit Unit Dg :=
  maskIOP (Mm := Unit) 4 gf16Equiv (h := 1) (by norm_num) (dom2 GF16 two_le_card_GF16) (k := 1) (m := 1) Nat.one_pos
    Nat.one_pos IsPrimitiveRoot.one (e := 0) (K := 0) (dd := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => zeroMData v) (0, 0) (w1 := 1) Nat.one_pos (Fintype.equivOfCardEq (by simp)) (m2 := 1) (nQ := 4)
    Nat.one_pos (by norm_num) (fun _ => some 0)

/-- The residual of the data with value `v` (any decoding): `v·X`. -/
theorem zeroMData_res (v : GF16) (Rh : Unit → GF16[X]) :
    mResidual 1 (zeroMData v).val (mTrue (1 : GF16) (zeroMData v).wt (mDecA (zeroMData v).La Rh))
      (mOff 1 (1 : GF16) (mDecB (zeroMData v).Lb Rh)) = C v * X := by
  simp [mResidual, mTrue, mOff, mDecA, mDecB, zeroMData]

/-- **The true claim** (`v = 0`): the zero rows decode to the zero polynomials and the residual vanishes. -/
theorem gfMask_good : (gfMask 0).lang () :=
  ⟨univ, 0, 0, by simp, by simp, fun _ => by simp, fun _ _ => by simp [zeroMData], fun _ _ _ => by simp [zeroMData],
    by rw [zeroMData_res]; simp⟩

/-- **The false claim** (`v = 1`): the residual is `X ≠ 0` for every decoding. -/
theorem gfMaskF_false : ¬ (gfMask 1).lang () := by
  rintro ⟨S, uh, Rh, -, -, -, -, -, hres⟩
  have h := zeroMData_res 1 Rh
  rw [hres, map_one, one_mul] at h
  exact X_ne_zero h.symm

/-- **`M`'s checks pass with the zero messages** whenever `θ·v = 0`: the sum check `1·(0 + 0) = θ·v`, the column
checks `0 = 0`. -/
theorem gfMask_final (v θ : GF16) (hθ : θ * v = 0) (r : Unit → GF16) (J : Fin 4 → Fin (2 ^ 1)) :
    MFinal (dom2 GF16 two_le_card_GF16) (1 : GF16) 0 (zeroMData v) θ (some 0) r (some 0) J := by
  refine ⟨0, 0, rfl, rfl, by simp, by simp, ⟨?_, fun t => ?_⟩, fun t => ?_⟩
  · simp [mV, zeroMData, hθ]
  · simp [comb, zeroMData]
  · simp [comb, zeroMData]

/-- **The honest transcript is accepted** for the true claim, at any digests. -/
theorem gfMask_accepts (d0 d1 d2 : Dg) : (gfMask 0).accepts () [((), [d0]), ((), [d1]), ((), [d2])] :=
  gfMask_final 0 _ (mul_zero _) _ _

/-- **The cheat is accepted** for the false claim at a `θ` digest deriving `0`. -/
theorem gfMaskF_cheat (d0 d1 d2 : Dg) (h0 : fp2Field 4 (2 ^ 128) gf16Equiv d0 = 0) :
    (gfMask 1).accepts () [((), [d0]), ((), [d1]), ((), [d2])] :=
  gfMask_final 1 _ (by show fp2Field 4 (2 ^ 128) gf16Equiv d0 * 1 = 0; rw [h0, zero_mul]) _ _

theorem card_unit_le16 : Fintype.card Unit ≤ 256 := by simp

/-- The cheating prover: the false statement `()`, three (unit) messages. -/
noncomputable def maskCheatProver : OC (ZK60.Exec.QB 64) Dg (Unit × List Unit × Unit) := .ret ((), [(), (), ()], ())

/-- **`IOPComponent.fs_sound` applied to the false claim.** -/
theorem mask_fs_sound_false :
    prH (fun H => ¬ (gfMask 1).lang (maskCheatProver.run H).1
        ∧ (finCodec Unit Unit card_unit_le16 card_unit_le16).acceptsW (gfMask 1).rounds (gfMask 1).width
          (gfMask 1).width_pos (gfMask 1).hasMsg () (fun x τ (_ : Unit) => (gfMask 1).accepts x τ) bitChainDg H
          (maskCheatProver.run H).1 (maskCheatProver.run H).2.1 (maskCheatProver.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * maskErr (Fintype.card GF16) 1 0 1 (2 ^ 1) 4 1 4
        + ∑ i ∈ range (gfMask 1).rounds, (gfMask 1).err i
        + collBound (0 + ℓW (gfMask 1).rounds (gfMask 1).width + 1) Dg
        + collBound (0 + ℓW (gfMask 1).rounds (gfMask 1).width + 1 + 1) Dg :=
  (gfMask 1).fs_sound _ (by decide) bitChainDg () _ (fun _ _ => le_rfl) 0 maskCheatProver trivial

/-- `maskErr` at the fixture's parameters: at most `3/16`. -/
theorem maskErr16_le : maskErr (Fintype.card GF16) 1 0 1 (2 ^ 1) 4 1 4 ≤ ((3 : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) := by
  unfold maskErr
  rw [card_GF16]
  refine max_le ((frac_bias_le 1 16 (by norm_num) (by norm_num)).trans
    (natCast_div_le_div (by norm_num) (by norm_num) (by norm_num))) (max_le ((frac_bias_le (0 + 1) (16 - 1)
      (by norm_num) (by norm_num)).trans (natCast_div_le_div (by norm_num) (by norm_num) (by norm_num)))
    (max_le ?_ ?_))
  · rw [natCast_div_pow]
    exact natCast_div_le_div (by norm_num) (by norm_num) (by norm_num)
  · rw [natCast_div_pow]
    exact natCast_div_le_div (by norm_num) (by norm_num) (by norm_num)

/-- **The evaluated bound is below `1`**: three rounds at `≤ 3/16`. -/
theorem mask_false_bound_lt_one :
    ((0 : ℕ) : ℝ≥0∞) * maskErr (Fintype.card GF16) 1 0 1 (2 ^ 1) 4 1 4
        + ∑ i ∈ range (gfMask 1).rounds, (gfMask 1).err i
        + collBound (0 + ℓW (gfMask 1).rounds (gfMask 1).width + 1) Dg
        + collBound (0 + ℓW (gfMask 1).rounds (gfMask 1).width + 1 + 1) Dg < 1 :=
  fs_bound_lt_one (3 + 3 + 3) (by
    show ∑ _i ∈ range 3, maskErr (Fintype.card GF16) 1 0 1 (2 ^ 1) 4 1 4 ≤ _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_add, Nat.cast_add,
      ← ENNReal.div_add_div_same, ← ENNReal.div_add_div_same]
    exact add_le_add (add_le_add maskErr16_le maskErr16_le) maskErr16_le) (by norm_num) (by decide)

end Witness

/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace MaskOpening

/-- **Premises and honest acceptance of `M`'s opening**: the fixture is the three rounds' digests; the premise is the
true claim (`MGood` of the zero data with value `0`); honest acceptance: the verifier accepts the zero messages at
those digests. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dg × Dg × Dg
  premises _ := (gfMask 0).lang ()
  honestAccepts dd := (gfMask 0).accepts () [((), [dd.1]), ((), [dd.2.1]), ((), [dd.2.2])]

/-- The digests all `(0, 0)`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨((0, 0), (0, 0), (0, 0)), gfMask_good, gfMask_accepts _ _ _⟩

end MaskOpening

end ZK60.Lib
