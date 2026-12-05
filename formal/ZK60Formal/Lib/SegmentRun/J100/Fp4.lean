/-
J100 (the 100-bit variant of profile J), piece 1: **the challenge field `K4 = Fp2[V]/(V² − U)`, built and counted**.

The 100-bit variant draws the LogUp challenges and the tower's challenges from a field of `p⁴ ≈ 2^256` elements. This
file BUILDS that field (no field is assumed): `Fp2 = GF[U]/(U² − 7)` (the code's Fp2, the polynomial of
`RunShieldBlkInst.shdP_K`), then `K4 = Fp2[V]/(V² − U)` (equivalently `GF[X]/(X⁴ − 7)`, `V⁴ = 7`).

* `x2_sub_7_irred`, `K2`, `U2`, `hU2` (`U2² = 7`), `hK2` (`finrank GF K2 = 2`), `hbij2` (`(a, b) ↦ a + U·b` is a
  bijection `GF × GF → K2`), `card_K2` (`|K2| = p²`, through `Nat.card`).
* `neg_one_isSquare` (`p ≡ 1 mod 4`), **`u2_not_sq`**: `U` is not a square in `K2` (`(a + bU)² = U` forces
  `(a/b)² = −7`, so `7 = (i·a/b)²` with `i² = −1`, against `ExecField.seven_not_square`).
* `x2_sub_u2_irred`, `K4`, `V4`, `hV4` (`V4² = U2`), `hK4` (`finrank K2 K4 = 2`), `hbij4`, **`card_K4`**
  (`|K4| = p⁴`), **`ringChar_K4`** (`ringChar K4 = p`), the instances `Fintype`, `DecidableEq`, `Algebra GF K4`.
* **`e4`**: the coordinate equivalence `(Fin 2 → GF × GF) ≃ K4`, `v ↦ (v₀.1 + U·v₀.2) + V·(v₁.1 + U·v₁.2)`
  (`e4_apply`): how a K4 challenge is read from two `challenge_fp2` coordinate pairs (`Chal4`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the coordinates `((0, 0), (1, 0))` read as `V4`, whose square is `U2`,
and `|K4| = p⁴`; failure fixture `e4_one_sq_ne`: the coordinates `((1, 0), (0, 0))` read as `1`, whose square is not
`U2` (`u2_not_sq`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.ExecField
import ZK60Formal.HidingMOpening
import ZK60Formal.Goldilocks
import ZK60Formal.Lib.NonVacuity
import Mathlib.NumberTheory.LegendreSymbol.Basic

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.J100.Fp4

open Polynomial
open ZK60.Circuit (gP GF)

/-! ## 1. Fp2 -/

/-- `X² − 7` is irreducible over Goldilocks (`7` is a non-square). -/
theorem x2_sub_7_irred : Irreducible (X ^ 2 - C (7 : GF)) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two
    (fun b hb => ZK60.Exec.seven_not_square b (by rw [← hb]; ring))

instance fact_x2_sub_7 : Fact (Irreducible (X ^ 2 - C (7 : GF))) := ⟨x2_sub_7_irred⟩

/-- **Fp2**, `GF[U]/(U² − 7)`, as its own type (its instances below attach to this name only). -/
def K2 : Type := AdjoinRoot (X ^ 2 - C (7 : GF))

noncomputable instance : Field K2 := inferInstanceAs (Field (AdjoinRoot (X ^ 2 - C (7 : GF))))

noncomputable instance : Algebra GF K2 := inferInstanceAs (Algebra GF (AdjoinRoot (X ^ 2 - C (7 : GF))))

/-- The root `U`. -/
noncomputable def U2 : K2 := AdjoinRoot.root (X ^ 2 - C (7 : GF))

theorem hK2 : Module.finrank GF K2 = 2 := (ZK60.Hiding.adjoinRoot_finrank ZK60.Exec.seven_not_square).1

theorem hU2 : U2 ^ 2 = algebraMap GF K2 7 := (ZK60.Hiding.adjoinRoot_finrank ZK60.Exec.seven_not_square).2

/-- `(a, b) ↦ a + U·b` is a bijection `GF × GF → K2`. -/
theorem hbij2 : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U2) :=
  ZK60.Hiding.fp2_bijective hK2 hU2 ZK60.Exec.seven_not_square

/-- The coordinates of `K2`. -/
noncomputable def e2 : GF × GF ≃ K2 := Equiv.ofBijective _ hbij2

noncomputable instance : Fintype K2 := Fintype.ofEquiv (GF × GF) e2

noncomputable instance : DecidableEq K2 := Equiv.decidableEq e2.symm

/-- `|K2| = p²`, instance-free (`Nat.card`). -/
theorem natCard_K2 : Nat.card K2 = gP ^ 2 := by
  rw [← Nat.card_congr e2, Nat.card_prod, Nat.card_zmod, sq]

/-- **`|K2| = p²`.** -/
theorem card_K2 : Fintype.card K2 = gP ^ 2 := by
  rw [Fintype.card_eq_nat_card, natCard_K2]

/-! ## 2. `U` is not a square in Fp2 -/

/-- `−1` is a square mod `p` (`p ≡ 1 mod 4`). -/
theorem neg_one_isSquare : IsSquare (-1 : GF) :=
  ZMod.exists_sq_eq_neg_one_iff.mpr (by norm_num)

/-- `(a + U b)² = (a² + 7 b²) + U·(2ab)`. -/
theorem fp2_sq (a b : GF) :
    ZK60.Hiding.fp2 (F := GF) U2 (a, b) * ZK60.Hiding.fp2 (F := GF) U2 (a, b)
      = ZK60.Hiding.fp2 (F := GF) U2 (a * a + 7 * (b * b), 2 * (a * b)) := by
  have hU : U2 ^ 2 = 7 := by rw [hU2, map_ofNat]
  simp only [ZK60.Hiding.fp2, map_add, map_mul, map_ofNat]
  linear_combination (algebraMap GF K2 b) ^ 2 * hU

/-- **`U` is not a square in `K2`.** -/
theorem u2_not_sq : ∀ s : K2, s * s ≠ U2 := by
  intro s hs
  obtain ⟨⟨a, b⟩, rfl⟩ := hbij2.2 s
  have hU1 : U2 = ZK60.Hiding.fp2 (F := GF) U2 (0, 1) := by
    simp only [ZK60.Hiding.fp2, map_zero, map_one, zero_add, mul_one]
  have h1 : ZK60.Hiding.fp2 (F := GF) U2 (a * a + 7 * (b * b), 2 * (a * b)) = ZK60.Hiding.fp2 (F := GF) U2 (0, 1) := by
    rw [← fp2_sq, hs]
    exact hU1
  obtain ⟨h0, h2⟩ := Prod.mk.inj (hbij2.1 h1)
  have hb : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, mul_zero] at h2
    exact zero_ne_one h2
  obtain ⟨i, hi⟩ := neg_one_isSquare
  refine ZK60.Exec.seven_not_square (i * a / b) ?_
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hb hb)]
  linear_combination (-(a * a)) * hi - h0

/-! ## 3. Fp4 -/

/-- `V² − U` is irreducible over `K2`. -/
theorem x2_sub_u2_irred : Irreducible (X ^ 2 - C U2 : K2[X]) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun b hb => u2_not_sq b (by rw [← hb]; ring))

instance fact_x2_sub_u2 : Fact (Irreducible (X ^ 2 - C U2 : K2[X])) := ⟨x2_sub_u2_irred⟩

/-- **Fp4**, `K2[V]/(V² − U)`, as its own type. -/
def K4 : Type := AdjoinRoot (X ^ 2 - C U2 : K2[X])

noncomputable instance : Field K4 := inferInstanceAs (Field (AdjoinRoot (X ^ 2 - C U2 : K2[X])))

noncomputable instance : Algebra K2 K4 := inferInstanceAs (Algebra K2 (AdjoinRoot (X ^ 2 - C U2 : K2[X])))

noncomputable instance : Algebra GF K4 := inferInstanceAs (Algebra GF (AdjoinRoot (X ^ 2 - C U2 : K2[X])))

/-- The root `V`. -/
noncomputable def V4 : K4 := AdjoinRoot.root (X ^ 2 - C U2 : K2[X])

theorem hK4 : Module.finrank K2 K4 = 2 := (ZK60.Hiding.adjoinRoot_finrank u2_not_sq).1

theorem hV4 : V4 ^ 2 = algebraMap K2 K4 U2 := (ZK60.Hiding.adjoinRoot_finrank u2_not_sq).2

/-- `(c, d) ↦ c + V·d` is a bijection `K2 × K2 → K4`. -/
theorem hbij4 : Function.Bijective (ZK60.Hiding.fp2 (F := K2) V4) :=
  ZK60.Hiding.fp2_bijective hK4 hV4 u2_not_sq

/-- The `K2`-coordinates of `K4`. -/
noncomputable def eV : K2 × K2 ≃ K4 := Equiv.ofBijective _ hbij4

noncomputable instance : Fintype K4 := Fintype.ofEquiv (K2 × K2) eV

noncomputable instance : DecidableEq K4 := Equiv.decidableEq eV.symm

/-- `|K4| = p⁴`, instance-free (`Nat.card`). -/
theorem natCard_K4 : Nat.card K4 = gP ^ 4 := by
  rw [← Nat.card_congr eV, Nat.card_prod, natCard_K2, ← pow_add]

/-- **`|K4| = p⁴`.** -/
theorem card_K4 : Fintype.card K4 = gP ^ 4 := by
  rw [Fintype.card_eq_nat_card, natCard_K4]

/-- **`K4` has characteristic `p`.** -/
theorem charP_K4 : CharP K4 gP := charP_of_injective_algebraMap (algebraMap GF K4).injective gP

/-- **`ringChar K4 = p`** (the LogUp premise `N < ringChar K`). -/
theorem ringChar_K4 : ringChar K4 = gP := by
  have := charP_K4
  exact ringChar.eq K4 gP

/-! ## 4. The coordinates of a K4 challenge -/

/-- **The coordinate equivalence**: two `challenge_fp2` coordinate pairs `v₀, v₁` read as
`(v₀.1 + U·v₀.2) + V·(v₁.1 + U·v₁.2)`. -/
noncomputable def e4 : (Fin 2 → GF × GF) ≃ K4 :=
  (piFinTwoEquiv (fun _ => GF × GF)).trans ((Equiv.prodCongr e2 e2).trans eV)

theorem e4_apply (v : Fin 2 → GF × GF) :
    e4 v = ZK60.Hiding.fp2 (F := K2) V4 (ZK60.Hiding.fp2 (F := GF) U2 (v 0), ZK60.Hiding.fp2 (F := GF) U2 (v 1)) :=
  rfl

/-! ## 5. Non-vacuity -/

/-- The coordinates `((0, 0), (1, 0))` read as `V4`. -/
theorem e4_V : e4 ![((0 : GF), (0 : GF)), ((1 : GF), (0 : GF))] = V4 := by
  rw [e4_apply]
  simp [ZK60.Hiding.fp2]

/-- **Failure fixture**: the coordinates `((1, 0), (0, 0))` read as `1`, and `1·1 ≠ U2`. -/
theorem e4_one_sq_ne : e4 ![((1 : GF), (0 : GF)), ((0 : GF), (0 : GF))] = 1
    ∧ e4 ![((1 : GF), (0 : GF)), ((0 : GF), (0 : GF))] * e4 ![((1 : GF), (0 : GF)), ((0 : GF), (0 : GF))]
      ≠ algebraMap K2 K4 U2 := by
  have h1 : e4 ![((1 : GF), (0 : GF)), ((0 : GF), (0 : GF))] = 1 := by
    rw [e4_apply]
    simp [ZK60.Hiding.fp2]
  refine ⟨h1, ?_⟩
  rw [h1, mul_one, ← map_one (algebraMap K2 K4)]
  intro h
  exact u2_not_sq 1 (by rw [mul_one]; exact (algebraMap K2 K4).injective h)

/-- The component's non-vacuity (gate convention): at the coordinates `((0, 0), (1, 0))` the read element squares to
`U2` (it is `V4`), `|K4| = p⁴` and `ringChar K4 = p`; and the coordinates `((1, 0), (0, 0))` read as `1`, whose square
is not `U2`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 2 → GF × GF
  premises v := v = ![((0 : GF), (0 : GF)), ((1 : GF), (0 : GF))]
  honestAccepts v := e4 v ^ 2 = algebraMap K2 K4 U2 ∧ Fintype.card K4 = gP ^ 4 ∧ ringChar K4 = gP
    ∧ e4 ![((1 : GF), (0 : GF)), ((0 : GF), (0 : GF))] * e4 ![((1 : GF), (0 : GF)), ((0 : GF), (0 : GF))]
      ≠ algebraMap K2 K4 U2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_, card_K4, ringChar_K4, e4_one_sq_ne.2⟩
  rw [e4_V]
  exact hV4

end ZK60.Lib.SegmentRun.J100.Fp4
