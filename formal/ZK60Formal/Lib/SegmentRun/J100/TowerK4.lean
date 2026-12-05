/-
J100, piece 4: **the tower's rounds and LogUp's rounds at a K4 challenge field, with the two-squeeze derivations**:
the generic round-by-round theorems (`B6bFirstFS.rung_rbrWide`, `LaterBase.lbase_rbrWide`, `LookupW16FS.lkSt3_rbr`)
instantiated with `Chal4`'s derivations, so the per-round errors `Budget100` evaluates are the ones these theorems
give.

* `rungRdCode4`: the code reader of a rung with every field challenge read from two squeezes (`ε` and each fold point
  `chal4`, widths `2`; the positions `idxCode` as now; the BAT draws `chal4Rows (batOrder t)`, width `(1 + 2t)·2`);
  **`rung_rbrWide_code4`**: round-by-round sound with error
  `rungErr F ι B dg e t (b⁴) (b⁴) 1 (b^(4(1 + 2t)))`, `b = 1 + p/2^128` (`Budget100.rungErr4`'s form).
* `lbaseRdCode4`, **`lbase_rbrWide_code4`**: BASE with `λ` from two squeezes, error `lbaseErr F ι A e t (b⁴) 1`
  (`Budget100.baseErr4`'s form).
* **`lkSt3_rbr_K4`**: LogUp's three rounds over `Fp4.K4` escape on at most `N + 2M` challenges when `N < p`
  (`ringChar K4 = p`, `Fp4.ringChar_K4`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): over the field of sixteen elements (`p = 2`, any coordinate bijection),
the one-point code `enc = id`, radius `0`, the zero claim, `h = 0`, one position: `lbase_rbrWide_code4` with every
premise discharged, the honest run (zero rows, target `0`) alive after both rounds at every digest, the start state
doomed at target `1` (the bad event has a member), and the evaluated error `max(1/16·b⁴, 0) < 1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.J100.Chal4
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterBase
import ZK60Formal.LookupW16FS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.J100.TowerK4

open ZK60.Sound ZK60.Exec ZK60.B6b ZK60.Lib.SegmentRun.JTower ZK60.Lib.SegmentRun.J100.Chal4
open Code Prob
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. A rung and BASE with two-squeeze field challenges -/

section Code

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **A rung's reader at a K4 field**: `ε` and each fold point one `chal4` (two squeezes), the positions
`idxCode` (`m2` squeezes), the BAT draws `chal4Rows` in `batOrder` (`(1 + 2t)·2` squeezes). -/
def rungRdCode4 {ν Msg M : Type} (p : ℕ) (e4 : (Fin 2 → ZMod p × ZMod p) ≃ F) (h k t m2 : ℕ) (hnQ : t ≤ m2 * 4)
    (gM : M → F) (gR : M → Msg) (gY : M → ν → F) : RungRd F (Fin (2 ^ h)) ν Msg M Dg where
  k := k
  t := t
  wE := 2
  wR := 2
  wJ := m2
  wB := (1 + 2 * t) * 2
  d₀ := dg0
  gM := gM
  gR := gR
  gY := gY
  chE := chal4 p e4
  chR := chal4 p e4
  chJ := idxCode h hnQ
  chB := chal4Rows p e4 (batOrder t)

/-- **A rung with two-squeeze challenges is round-by-round sound**, error
`rungErr … (b⁴) (b⁴) 1 (b^(4(1 + 2t)))`. -/
theorem rung_rbrWide_code4 {μ ν R Msg M Sx : Type} [Fintype R] [Nonempty R] (p : ℕ) [NeZero p]
    (e4 : (Fin 2 → ZMod p × ZMod p) ≃ F) {h : ℕ} (hh : h ≤ 64) (k t m2 : ℕ) (hnQ : t ≤ m2 * 4) (gM : M → F)
    (gR : M → Msg) (gY : M → ν → F) (G : Sx → LaterRung F (Fin (2 ^ h)) μ ν R Msg)
    (dat : Sx → RungData F (Fin (2 ^ h)) R) {d B dg e : ℕ} (hOk : ∀ x, (G x).Ok d B) (hk : ∀ x, (G x).k = k)
    (hdeg : ∀ x, (G x).deg ≤ dg) (he : ∀ x, (G x).e = e) :
    RbrWide (k + 3) (rungRdCode4 p e4 h k t m2 hnQ gM gR gY).w
      (rungSt (rungRdCode4 p e4 h k t m2 hnQ gM gR gY) G dat)
      (rungErr F (Fin (2 ^ h)) B dg e t (fp2Bias p ^ 4) (fp2Bias p ^ 4) 1 (fp2Bias p ^ (4 * (1 + 2 * t)))) := by
  have : Nonempty F := ⟨e4 (fun _ => 0)⟩
  exact rung_rbrWide (rungRdCode4 p e4 h k t m2 hnQ gM gR gY) G dat hOk hk hdeg he _ _ _ _
    (chal4_prob_le p e4) (chal4_prob_le p e4) (idxCode_prob_le hh hnQ) (chal4Rows_prob_le p e4 (batOrder t))

variable {μ M Sx : Type}

/-- **BASE's reader at a K4 field**: `λ` one `chal4` (two squeezes), the positions `idxCode`. -/
def lbaseRdCode4 (p : ℕ) (e4 : (Fin 2 → ZMod p × ZMod p) ≃ F) (h t m2 : ℕ) (hnQ : t ≤ m2 * 4) (gMt : M → F)
    (gR : M → μ → F) : LBaseRd F (Fin (2 ^ h)) μ M Dg where
  t := t
  wL := 2
  wJ := m2
  d₀ := dg0
  gMt := gMt
  gR := gR
  chL := chal4 p e4
  chJ := idxCode h hnQ

/-- **BASE with two-squeeze challenges is round-by-round sound**, error `lbaseErr … (b⁴) 1`. -/
theorem lbase_rbrWide_code4 (p : ℕ) [NeZero p] (e4 : (Fin 2 → ZMod p × ZMod p) ≃ F) {h : ℕ} (hh : h ≤ 64)
    (t m2 : ℕ) (hnQ : t ≤ m2 * 4) (gMt : M → F) (gR : M → μ → F) (H : Sx → BaseRung F (Fin (2 ^ h)) μ)
    (dat : Sx → LBaseData F (Fin (2 ^ h))) {A d e : ℕ} (hA : 1 ≤ A) (hca : ∀ x, CAOn Unit (H x).code (H x).e A)
    (hinj : ∀ x, Function.Injective (H x).enc) (hd : ∀ x, MinDist (H x).code d) (h2 : ∀ x, 2 * (H x).e < d)
    (he : ∀ x, (H x).e = e) :
    RbrWide 2 (lbaseRdCode4 p e4 h t m2 hnQ gMt gR).wB (lbaseSt (lbaseRdCode4 p e4 h t m2 hnQ gMt gR) H dat)
      (lbaseErr F (Fin (2 ^ h)) A e t (fp2Bias p ^ 4) 1) := by
  have : Nonempty F := ⟨e4 (fun _ => 0)⟩
  exact lbase_rbrWide (lbaseRdCode4 p e4 h t m2 hnQ gMt gR) H dat hA hca hinj hd h2 he _ _
    (chal4_prob_le p e4) (idxCode_prob_le hh hnQ)

end Code

/-! ## 2. LogUp's rounds over `K4` -/

section LkK4

open ZK60.Lib.SegmentRun.J100.Fp4
open ZK60.Exec.Block (lkSt3 lkSt3_rbr)

/-- **LogUp's three rounds over `K4`**: at most `N + 2M` escaping challenges per round, when `N < p`. -/
theorem lkSt3_rbr_K4 {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ] (A : ι ⊕ (π ⊕ π) → Tup K4)
    (T : κ → Tup K4) (m : κ → K4) (hN : Fintype.card ι + 2 * Fintype.card π < gP) (τ : List (List UInt8 × K4))
    (mg : List UInt8) (hτ : τ.length < 3) (hns : ¬ lkSt3 A T m τ) :
    EscapesWithin (fun c => lkSt3 A T m (τ ++ [(mg, c)]))
      (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card) :=
  lkSt3_rbr A T m (by rw [ringChar_K4]; exact hN) τ mg hτ hns

end LkK4

/-! ## 3. Fixtures -/

section Fixture

/-- The fixture's field: the field of sixteen elements (`p = 2`, `K4`'s shape). -/
abbrev T4F : Type := GaloisField 2 4

/-- Its elements, listed (classically). -/
noncomputable instance t4Fintype : Fintype T4F := Fintype.ofFinite _

/-- Its equality, decided (classically). -/
noncomputable instance t4DecEq : DecidableEq T4F := Classical.decEq _

theorem t4_card : Fintype.card T4F = 16 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by norm_num)]
  norm_num

/-- The fixture's coordinate equivalence: any bijection `(Fin 2 → ZMod 2 × ZMod 2) ≃ T4F`. -/
noncomputable def t4E4 : (Fin 2 → ZMod 2 × ZMod 2) ≃ T4F :=
  Fintype.equivOfCardEq (by rw [t4_card]; rfl)

/-- The fixture's BASE: the one-point code `enc = id`, radius `0`, the zero claim. -/
noncomputable def t4H (_ : Unit) : BaseRung T4F (Fin (2 ^ 0)) (Fin (2 ^ 0)) := ⟨LinearMap.id, 0, 0⟩

/-- The fixture's data: zero rows, target `T`. -/
noncomputable def t4Dat (T : T4F) (_ : Unit) : LBaseData T4F (Fin (2 ^ 0)) := ⟨0, 0, T⟩

/-- The fixture's reader: the two-squeeze derivations at `p = 2`, `h = 0`, one position, one squeeze, zero
messages. -/
noncomputable def t4Rd : LBaseRd T4F (Fin (2 ^ 0)) (Fin (2 ^ 0)) Unit Dg :=
  lbaseRdCode4 2 t4E4 0 1 1 (by norm_num) (fun _ => 0) (fun _ => 0)

theorem t4_close_id {R : Type} (f : R → Fin (2 ^ 0) → T4F) :
    Close (LinearMap.range (LinearMap.id : (Fin (2 ^ 0) → T4F) →ₗ[T4F] (Fin (2 ^ 0) → T4F))) 0 f :=
  ⟨Finset.univ, by simp, fun a => ⟨f a, LinearMap.mem_range_self _ (f a), fun _ _ => rfl⟩⟩

theorem t4_minDist :
    MinDist (LinearMap.range (LinearMap.id : (Fin (2 ^ 0) → T4F) →ₗ[T4F] (Fin (2 ^ 0) → T4F))) 1 := by
  intro u _ hu
  have hj : ∃ j, u j ≠ 0 := by
    by_contra hno
    simp only [not_exists, not_not] at hno
    exact hu (funext hno)
  obtain ⟨j, hj⟩ := hj
  have : Nonempty {a : Fin (2 ^ 0) // u a ≠ 0} := ⟨⟨j, hj⟩⟩
  exact Nat.card_pos

/-- **Every premise of `lbase_rbrWide_code4` holds at the fixture.** -/
theorem t4_rbr (T : T4F) :
    RbrWide 2 t4Rd.wB (lbaseSt t4Rd t4H (t4Dat T)) (lbaseErr T4F (Fin (2 ^ 0)) 1 0 1 (fp2Bias 2 ^ 4) 1) :=
  lbase_rbrWide_code4 2 t4E4 (h := 0) (by norm_num) 1 1 (by norm_num) (fun _ => 0) (fun _ => 0) t4H
    (t4Dat T) (A := 1) (d := 1) (e := 0) le_rfl (fun _ _ _ hn => absurd (t4_close_id _) hn)
    (fun _ => Function.injective_id) (fun _ => t4_minDist) (fun _ => by show 2 * 0 < 1; omega) (fun _ => rfl)

/-- **The honest run is alive after both rounds**, at every digest. -/
theorem t4_honest (b₀ b₁ : List Dg) : lbaseSt t4Rd t4H (t4Dat 0) () [((), b₀), ((), b₁)] := by
  rw [lbaseSt_two]
  refine ⟨?_, fun q => ?_⟩
  · show (0 : (Fin (2 ^ 0) → T4F) →ₗ[T4F] T4F) _ = (0 : T4F) + _ * 0
    simp
  · show _ * (0 : Fin (2 ^ 0) → T4F) _ + (0 : Fin (2 ^ 0) → T4F) _ = (LinearMap.id : (Fin (2 ^ 0) → T4F) →ₗ[T4F] _) 0 _
    simp

/-- **The failure fixture**: with target `1` the start state is doomed (the bad event has a member). -/
theorem t4_doomed : ¬ lbaseSt t4Rd t4H (t4Dat 1) () [] := by
  rw [lbaseSt_nil]
  rintro ⟨-, h⟩
  simp [t4H, t4Dat] at h

/-- **The evaluated error at the fixture is below `1`** (`≤ 3/32`). -/
theorem t4_err_lt : lbaseErr T4F (Fin (2 ^ 0)) 1 0 1 (fp2Bias 2 ^ 4) 1 < 1 := by
  unfold lbaseErr
  refine max_lt ?_ ?_
  · rw [t4_card]
    have hb : fp2Bias 2 ^ 4 ≤ ((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) :=
      bias_pow_le_three_halves (by norm_num) (by norm_num)
    calc ((1 : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) * fp2Bias 2 ^ 4
        ≤ ((1 : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞)) := mul_le_mul' le_rfl hb
      _ = ((1 * 3 : ℕ) : ℝ≥0∞) / ((16 * 2 : ℕ) : ℝ≥0∞) := natCast_div_mul_div _ _ _ _
      _ < 1 := by
          rw [ENNReal.div_lt_iff (by norm_num) (by norm_num), one_mul]
          exact_mod_cast (show 1 * 3 < 16 * 2 by norm_num)
  · simp

/-- The component's non-vacuity (gate convention): at the fixture (the field of sixteen elements, the one-point code
`enc = id`, radius `0`, the zero claim; the two-squeeze derivations at `p = 2`, `h = 0`) BASE's round-by-round
soundness holds (`lbase_rbrWide_code4` with every premise discharged) at an error below `1`; the honest run is alive
after both rounds at every digest; with target `1` the start state is doomed. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := RbrWide 2 t4Rd.wB (lbaseSt t4Rd t4H (t4Dat 1)) (lbaseErr T4F (Fin (2 ^ 0)) 1 0 1 (fp2Bias 2 ^ 4) 1)
    ∧ lbaseErr T4F (Fin (2 ^ 0)) 1 0 1 (fp2Bias 2 ^ 4) 1 < 1
  honestAccepts _ := (∀ b₀ b₁ : List Dg, lbaseSt t4Rd t4H (t4Dat 0) () [((), b₀), ((), b₁)])
    ∧ ¬ lbaseSt t4Rd t4H (t4Dat 1) () []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨t4_rbr 1, t4_err_lt⟩, t4_honest, t4_doomed⟩

end Fixture

end ZK60.Lib.SegmentRun.J100.TowerK4
