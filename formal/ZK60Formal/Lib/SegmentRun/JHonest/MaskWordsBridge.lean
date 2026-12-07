/-
The mask-word bridge of item 3 (cursor clauses), and the model correction of FINDING 6 of the J8 lane record.

The `M` opening decodes a mask row pair as its VALUES on `G_512` (`Sound.mTrue`: `Σ_j w_j · Ah_s(ω^j)`), and the
honest table builder `HonestShield.mkMTable` interpolates the mask's coefficient vector `aCoeffs s` on `G_512`, so the
decoded message is the mask's coefficient vector (`mkMTable_mA_eval`; the code's `CfsMask.coeffs`, `zk.rs`). The
installed J slot data (`NativeWiring.algorithms` → `ConcreteSlots.slotData`) read the mask words, before the
correction, as the row polynomial's COEFFICIENTS `(pairK U M (2s) (2s+1)).coeff j`, not its values; the two readings
differ (negative control below). The deployed prover commits the values (`mask_commit` places the mask coefficients
as the message on `G_512` and inverse-transforms them), so `ConcreteSlots.committedMaskWords` now reads the row pair's
value at `ω^j` (`committedMaskWords_eq_evalMaskWords`).

* `evalMaskWords`: the reading the `M` opening decodes (the row pair's value at `ω^j`).
* `evalMaskWords_mkMTable`: at an honest table it is the legacy `mRowKOf` (the bridge, for the corrected reading).
* `maskPoly_evalMaskWords`: the mask polynomial on `evalMaskWords` is the legacy `Link.maskPoly (mRowKOf ..)` whenever
  the slot's words fit (`N·d + 2 ≤ 512`), so the legacy `mTrue_evalWeights_eq` / `mTrue_sumWeights_eq` transfer.
* `committedMaskWords_mkMTable`: the installed words are the legacy `mRowKOf` at an honest table.
* Negative control `coeffMaskWords_ne_mRowKOf`: at the all-ones mask the pre-correction coefficient reading of word `1`
  is `0` (a coefficient of the constant polynomial) while the decoded and installed word is `1`.

Non-vacuity: the installed words agree with `mRowKOf` at the all-ones table (witness); failure fixture: the
pre-correction coefficient reading disagrees there.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ConcreteSlots
import ZK60Formal.HonestShieldMTable

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.MaskWordsBridge

open Polynomial
open ZK60 ZK60.Exec ZK60.Sound ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.Circuit (GF)

/-! ## 1. The decoded mask words and the legacy bridge -/

/-- **The mask words the `M` opening decodes**: the row pair `2s, 2s+1` (as `re + U·im`) at `ω^j`. -/
noncomputable def evalMaskWords {K : Type} [Field K] [Algebra GF K] (U ω : K) (M : MTable) (s j : ℕ) : K :=
  (pairK U M (2 * s) (2 * s + 1)).eval (ω ^ j)

/-- The installed shield's `G_512` generator in `shdP_K`. -/
noncomputable def omegaK : shdP_K := algebraMap GF shdP_K (rootFp 9).toGF

/-- **The bridge at an honest table**: the decoded word is the legacy `mRowKOf` word. -/
theorem evalMaskWords_mkMTable (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF)
    (salts : ℕ → Dig) (s j : ℕ) (hs : s < S) (hj : j < 512) :
    evalMaskWords shdP_U omegaK (mkMTable S a bRe bIm uRe uIm salts) s j = mRowKOf S a s j := by
  have h := mkMTable_mA_eval S a bRe bIm uRe uIm salts ⟨s, hs⟩ ⟨j, hj⟩
  have hr : mRowKOf S a s j = (a ⟨s, hs⟩ ⟨j, hj⟩).toK shdP_U := by
    unfold mRowKOf
    exact dite_eq_left ⟨hs, hj⟩
  rw [hr, ← h]
  rfl

/-- Out of the table the legacy word is `0`. -/
theorem mRowKOf_out (S : ℕ) (a : Fin S → Fin 512 → Fp2) (s j : ℕ) (h : ¬ (s < S ∧ j < 512)) :
    mRowKOf S a s j = 0 := by
  unfold mRowKOf
  exact dite_eq_right h

private theorem idx_lt (N d : ℕ) (j : Fin N) (e : Fin d) (hW : N * d + 2 ≤ 512) :
    2 + (j : ℕ) * d + (e : ℕ) < 512 := by
  have h1 : (j : ℕ) * d + d ≤ N * d := by
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at this
    exact this
  have h2 : (e : ℕ) < d := e.isLt
  omega

/-- **The mask polynomial on the decoded words is the legacy one** whenever the slot's words fit in `G_512`. -/
theorem maskPoly_evalMaskWords (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF)
    (salts : ℕ → Dig) (s N d : ℕ) (hs : s < S) (hW : N * d + 2 ≤ 512) (x : Fin N → shdP_K) :
    Link.maskPoly (evalMaskWords shdP_U omegaK (mkMTable S a bRe bIm uRe uIm salts)) s N d x =
      Link.maskPoly (mRowKOf S a) s N d x := by
  unfold Link.maskPoly
  rw [evalMaskWords_mkMTable S a bRe bIm uRe uIm salts s 0 hs (by omega),
    evalMaskWords_mkMTable S a bRe bIm uRe uIm salts s 1 hs (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
  rw [evalMaskWords_mkMTable S a bRe bIm uRe uIm salts s _ hs (idx_lt N d j e hW)]

/-- The installed J words are the decoded reading. -/
theorem committedMaskWords_eq_evalMaskWords (M : MTable) (s j : ℕ) :
    ConcreteSlots.committedMaskWords shdP_U M s j = evalMaskWords shdP_U omegaK M s j := rfl

/-- **The installed words at an honest table** are the legacy `mRowKOf` words. -/
theorem committedMaskWords_mkMTable (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF)
    (salts : ℕ → Dig) (s j : ℕ) (hs : s < S) (hj : j < 512) :
    ConcreteSlots.committedMaskWords shdP_U (mkMTable S a bRe bIm uRe uIm salts) s j = mRowKOf S a s j := by
  rw [committedMaskWords_eq_evalMaskWords]
  exact evalMaskWords_mkMTable S a bRe bIm uRe uIm salts s j hs hj

/-! ## 2. Negative control: the pre-correction coefficient reading is not the decoded reading -/

/-- The all-ones one-mask table (zero blinding and proximity rows). -/
noncomputable def onesM : MTable :=
  mkMTable 1 (fun _ _ => Fp2.one) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => zeroDig)

private theorem one_c0 : Fp2.one.c0.toGF = 1 := by simp [Fp2.one, Fp.one, Fp.toGF]
private theorem one_c1 : Fp2.one.c1.toGF = 0 := by simp [Fp2.one, Fp.zero, Fp.toGF]

private theorem hω512 : IsPrimitiveRoot (rootFp 9).toGF 512 := rootFp_isPrimitiveRoot (k := 9) (by norm_num)

/-- The interpolant of a constant is the constant. -/
theorem mInterp_const (c : GF) : mInterp (m := 512) (rootFp 9).toGF (fun _ => c) = C c := by
  refine (Lagrange.eq_interpolate_of_eval_eq _ (mPts_injective hω512).injOn ?_ ?_).symm
  · refine lt_of_le_of_lt (degree_C_le) ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (by norm_num : (0 : ℕ) < 512)
  · intro i _
    rw [eval_C]

theorem onesM_row0 : onesM.row 0 = C 1 := by
  unfold onesM mkMTable
  dsimp only
  rw [dite_eq_left (by norm_num : 0 < 2 * 1), ite_eq_left (by norm_num : 0 % 2 = 0)]
  simp only [one_c0]
  exact mInterp_const 1

theorem onesM_row1 : onesM.row 1 = C 0 := by
  unfold onesM mkMTable
  dsimp only
  rw [dite_eq_left (by norm_num : 1 < 2 * 1), ite_eq_right (by norm_num : ¬ (1 % 2 = 0))]
  simp only [one_c1]
  exact mInterp_const 0

/-- **Negative control (FINDING 6)**: at the all-ones mask the pre-correction coefficient reading of word `1` is `0`
(the coefficient of `X` in the constant row), the decoded / legacy word is `1`. -/
theorem coeffMaskWords_ne_mRowKOf :
    (pairK shdP_U onesM (2 * 0) (2 * 0 + 1)).coeff 1 = 0 ∧ mRowKOf 1 (fun _ _ => Fp2.one) 0 1 = 1 ∧
      evalMaskWords shdP_U omegaK onesM 0 1 = 1 := by
  have hcm : (pairK shdP_U onesM (2 * 0) (2 * 0 + 1)).coeff 1 = 0 := by
    unfold pairK
    rw [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, onesM_row0, onesM_row1]
    simp [Polynomial.coeff_one]
  have hr : mRowKOf 1 (fun _ _ => Fp2.one) 0 1 = 1 := by
    unfold mRowKOf
    rw [dite_eq_left ⟨by norm_num, by norm_num⟩]
    exact Fp2.toK_one shdP_U
  refine ⟨hcm, hr, ?_⟩
  rw [← hr]
  exact evalMaskWords_mkMTable 1 _ _ _ _ _ _ 0 1 (by norm_num) (by norm_num)

/-! ## Non-vacuity -/

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := MTable
  premises M := M = onesM
  honestAccepts M := ConcreteSlots.committedMaskWords shdP_U M 0 1 = mRowKOf 1 (fun _ _ => Fp2.one) 0 1 ∧
    (pairK shdP_U M (2 * 0) (2 * 0 + 1)).coeff 1 ≠ mRowKOf 1 (fun _ _ => Fp2.one) 0 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨onesM, rfl, ?_, ?_⟩
  · exact committedMaskWords_mkMTable 1 _ _ _ _ _ _ 0 1 (by norm_num) (by norm_num)
  · obtain ⟨h0, h1, -⟩ := coeffMaskWords_ne_mRowKOf
    rw [h0, h1]
    exact zero_ne_one

end ZK60.Lib.SegmentRun.JHonest.MaskWordsBridge
