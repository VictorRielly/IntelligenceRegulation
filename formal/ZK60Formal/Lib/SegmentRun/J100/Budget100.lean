/-
J100, piece 3: **the 100-bit variant's budget at J's parameters, evaluated**: the constant term `C` of the run's
soundness bound at most `2^-101`, and the per-query coefficient at most `2^-100`, with LogUp's and the tower's
challenges in `Fp4.K4` (`|K4| = p⁴`, two squeezes each, bias `(1 + p/2^128)⁴`, `Chal4`) and the mask checks
`Q_M = 261`. Every term is a named Lean error expression at J's parameters; the windows this variant does not change
and that are not instantiated at J (slot sumchecks, define draws, IO, census, stage windows) are named symbolic terms
with a stated bound.

Terms (per block, `26` blocks, `ZK60.J.blocks`; the run's sum is `Budget97.jcTot`'s, every term named):
* `rungErr4 r` (`B6bFirstFS.rungErr` at `E = K4`, `B = N = 2^codeLog` (BCIKS20 with `N` bad values,
  `B6bTowerSound.Rung.rs_hyps`), degree `2`, radius `Rung.radius`, `checks` positions, biases `b⁴, b⁴, 1, b^(4(1+2t))`
  of `Chal4`), `baseErr4 r` (`LaterBase.lbaseErr` at `K4`, `A = N`), `bindErr4 wT` (`1/|K4|·b^(4wT)`, the bind);
* `epsF` (bind + `(kr + 3)·rungErr4 firstRungV2`, `JTowerSound.FirstFS` `errB + (kr+3)·errR`), `epsL` (W2, W3 with
  `k + 3` rounds, `LaterRung`; BASE two rounds, `LaterBase`), `epsM` (`3·maskEpsQ 34 23 261`, the three mask rounds,
  `JBlockM.jMEps`'s `3·maskEps`; `maskEpsQ` is `ExecOpeningFS.maskEps` with `Q` for `256`, `maskEpsQ_256`), `epsLk`
  (`3·(N + 2M)/|K4|·b⁴`, LogUp's three rounds, `LookupW16FS.lkSt3_rbr`'s count), `epsJtw` (J's joint tower, `JGeom`'s
  source rung, W2, W3, BASE), `jsoEpsIn 0`, `jsoEpsOut 0` (the stage openings, unchanged);
* `c100`: `jcTot` of these, the symbolic `εSc`, `εRel`, `εIO` per block, plus `εStg` (census and stage windows).

Results (unit `u120 n = n·2^-120`):
* per-unit bounds: `rungErr4` first rung `≤ 60`, W2 `≤ 47`, W3 `≤ 62`, BASE `≤ 50`; J's source `≤ 62`, W2 `≤ 1519`,
  W3 `≤ 3248`, BASE `≤ 2167`; `maskEpsQ 34 23 261 ≤ 3004`; `bindErr4 ≤ 1` (`wT ≤ 2^59`); `lkErr4 n ≤ 1` (`n ≤ 2^40`,
  so the lookup counts need not be instantiated); `jsoEpsIn 0 ≤ 66561`, `jsoEpsOut 0 ≤ 61441`;
* **`c100_le_eval`**: `C ≤ 450,610·2^-120 (= 2^-101.218) + (the symbolic rest)`;
* **`c100_le`**: `C ≤ 2^-101` when the symbolic rest is at most `2^-104`;
* **`coef100_le`**: the per-query coefficient (`coef100`: a block root's caps `Σ bkCap` (`WinF.sum_bkCap`) plus every
  tower window's per-round cap plus the stage openings' per-query coefficients `(4,259,841 + 3,932,161)/2^126`) is at
  most `203,757·2^-120 ≤ 2^-100` (`2^-102.36`) when the symbolic caps `ε_Sc + ε_IO + nR·ε_Rel` are at most `2^-104`;
* **`m256_gt`** (failure fixture): at the installed `Q_M = 256` the mask term alone, `78·maskEps 34 23`, exceeds
  `2^-101` (`Budget97.jcMask_lb`), so the change of `Q_M` is load-bearing.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `wT = wTJ = 1`, `n = 37,774,696` (the cost analysis's `N + 2M`) and
the symbolic terms at `0`, `C ≤ 2^-101`, the coefficient `≤ 2^-100`, and `m256_gt`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.J100.Fp4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Budget97
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndO
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterBase
import ZK60Formal.B6bTowerGeom
import ZK60Formal.JGeom
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.J100.Budget100

open ZK60.B6b (Rung firstRungV2 w2V2 w3V2 baseV2 rungErr fp2Bias bias_pow_le_three_halves)
open ZK60.Lib.SegmentRun.JTower (lbaseErr)
open ZK60.Lib.SegmentRun.J100.Fp4
open ZK60.Lib.SegmentRun.JRunSoundClosure.Budget97 (jcTot jcMask_lb)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinF (bkCap sum_bkCap)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI (jsoEpsIn jsoEpsIn_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndO (jsoEpsOut jsoEpsOut_eq)
open ZK60.Exec (u126 maskEps)
open ZK60.Sound (natCast_div_le_div natCast_div_mul_div natCast_div_pow inv_two_pow_eq)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. Units and numeric helpers -/

section Units

/-- **The unit**: `n·2^-120`. -/
noncomputable def u120 (n : ℕ) : ℝ≥0∞ := ((n : ℕ) : ℝ≥0∞) / ((2 ^ 120 : ℕ) : ℝ≥0∞)

theorem u120_add (a b : ℕ) : u120 a + u120 b = u120 (a + b) := by
  unfold u120
  rw [ENNReal.div_add_div_same, Nat.cast_add]

theorem natCast_mul_u120 (c a : ℕ) : (c : ℝ≥0∞) * u120 a = u120 (c * a) := by
  unfold u120
  rw [Nat.cast_mul, mul_div_assoc]

theorem u120_mono {a b : ℕ} (h : a ≤ b) : u120 a ≤ u120 b := by
  unfold u120
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr h) _

theorem frac_le_u120 {x y n : ℕ} (hy : y ≠ 0) (h : x * 2 ^ 120 ≤ n * y) : (x : ℝ≥0∞) / y ≤ u120 n :=
  natCast_div_le_div hy (by positivity) h

/-- `n·2^-120 ≤ 2^-k` from `n·2^k ≤ 2^120`. -/
theorem u120_le_inv {n k : ℕ} (h : n * 2 ^ k ≤ 1 * 2 ^ 120) : u120 n ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
  rw [inv_two_pow_eq]
  exact natCast_div_le_div (by positivity) (by positivity) h

/-- `2^-104 ≤ 65536·2^-120`. -/
theorem inv104_le : (2⁻¹ : ℝ≥0∞) ^ 104 ≤ u120 65536 := by
  rw [inv_two_pow_eq]
  exact natCast_div_le_div (by positivity) (by positivity) (by norm_num)

/-- A count over a field of `c` elements, times a bias of at most `3/2`. -/
theorem small_le_u120 {F : Type} [Fintype F] {c a n j : ℕ} (hF : Fintype.card F = c) (hc : c ≠ 0)
    (hj : j ≤ 2 ^ 61) (h : a * 3 * 2 ^ 120 ≤ n * (c * 2)) :
    (a : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ j ≤ u120 n := by
  rw [hF]
  calc (a : ℝ≥0∞) / (c : ℕ) * fp2Bias gP ^ j
      ≤ (a : ℝ≥0∞) / (c : ℕ) * (((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞)) :=
        mul_le_mul' le_rfl (bias_pow_le_three_halves (by norm_num) hj)
    _ = ((a * 3 : ℕ) : ℝ≥0∞) / ((c * 2 : ℕ) : ℝ≥0∞) := natCast_div_mul_div _ _ _ _
    _ ≤ u120 n := frac_le_u120 (Nat.mul_ne_zero hc two_ne_zero) h

/-- The same with a literal `1` numerator. -/
theorem one_le_u120 {F : Type} [Fintype F] {c n j : ℕ} (hF : Fintype.card F = c) (hc : c ≠ 0)
    (hj : j ≤ 2 ^ 61) (h : 1 * 3 * 2 ^ 120 ≤ n * (c * 2)) :
    (1 : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ j ≤ u120 n := by
  have h1 := small_le_u120 (a := 1) hF hc hj h
  rwa [Nat.cast_one] at h1

/-- A column term `((N − (e + 1))/N)^t`, `N = 2^cl`. -/
theorem miss_le_u120 {cl e t n : ℕ} (h : (2 ^ cl - (e + 1)) ^ t * 2 ^ 120 ≤ n * (2 ^ cl) ^ t) :
    (((Fintype.card (Fin (2 ^ cl)) - (e + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin (2 ^ cl))) ^ t ≤ u120 n := by
  rw [Fintype.card_fin, natCast_div_pow]
  exact frac_le_u120 (by positivity) h

end Units

/-! ## 2. The errors at `K4`, and their per-unit bounds -/

section Errors

/-- **A rung's per-round error at `K4`** (`rungErr` with `B = N = 2^codeLog`, the code's radius, `checks` positions,
and the two-squeeze biases of `Chal4`). -/
noncomputable def rungErr4 (r : Rung) : ℝ≥0∞ :=
  rungErr K4 (Fin (2 ^ r.codeLog)) (2 ^ r.codeLog) 2 r.radius r.checks (fp2Bias gP ^ 4) (fp2Bias gP ^ 4) 1
    (fp2Bias gP ^ (4 * (1 + 2 * r.checks)))

/-- **BASE's per-round error at `K4`** (`lbaseErr` with `A = N`). -/
noncomputable def baseErr4 (r : Rung) : ℝ≥0∞ :=
  lbaseErr K4 (Fin (2 ^ r.codeLog)) (2 ^ r.codeLog) r.radius r.checks (fp2Bias gP ^ 4) 1

/-- **The bind's per-round error at `K4`** (`wT` claims, one K4 challenge each). -/
noncomputable def bindErr4 (wT : ℕ) : ℝ≥0∞ := ((1 : ℕ) : ℝ≥0∞) / Fintype.card K4 * fp2Bias gP ^ (4 * wT)

/-- **LogUp's per-round error at `K4`** (`n = N + 2M` escaping challenges, `lkSt3_rbr`). -/
noncomputable def lkErr4 (n : ℕ) : ℝ≥0∞ := (n : ℝ≥0∞) / Fintype.card K4 * fp2Bias gP ^ 4

variable {K : Type} [Fintype K]

/-- **`M`'s per-round error with `Q` mask checks** (`ExecOpeningFS.maskEps` with `Q` in place of `256`). -/
noncomputable def maskEpsQ (k S Q : ℕ) : ℝ≥0∞ :=
  max ((k : ℝ≥0∞) / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2)
    (max (((1024 + 1 : ℕ) : ℝ≥0∞) / (Fintype.card K - 1 : ℕ)
        * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ (2 * (2 * S + 2)))
      (max ((((Fintype.card (Fin (2 ^ 12)) - (1024 + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin (2 ^ 12))) ^ Q)
        ((((1024 + 1534 : ℕ) : ℝ≥0∞) / Fintype.card (Fin (2 ^ 12))) ^ Q) * 1))

/-- **At `Q = 256` it is the installed `maskEps`.** -/
theorem maskEpsQ_256 {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (k S : ℕ) :
    maskEpsQ (K := K) k S 256 = maskEps (K := K) k S := rfl

/-- A rung's error at `K4` from its column bound (the field terms are far smaller). -/
theorem rungErr_K4_le {cl e t n : ℕ} (hcl : 2 ≤ 2 ^ cl) (ht : 4 * (1 + 2 * t) ≤ 2 ^ 61)
    (hmiss : (2 ^ cl - (e + 1)) ^ t * 2 ^ 120 ≤ n * (2 ^ cl) ^ t)
    (hfold : 2 ^ cl * 3 * 2 ^ 120 ≤ n * (gP ^ 4 * 2)) (h1 : 1 * 3 * 2 ^ 120 ≤ n * (gP ^ 4 * 2)) :
    rungErr K4 (Fin (2 ^ cl)) (2 ^ cl) 2 e t (fp2Bias gP ^ 4) (fp2Bias gP ^ 4) 1 (fp2Bias gP ^ (4 * (1 + 2 * t)))
      ≤ u120 n := by
  unfold rungErr
  rw [max_eq_left hcl, mul_one]
  exact max_le (small_le_u120 card_K4 (by norm_num) (by norm_num) h1)
    (max_le (small_le_u120 card_K4 (by norm_num) (by norm_num) hfold)
      (max_le (miss_le_u120 hmiss) (one_le_u120 card_K4 (by norm_num) ht h1)))

/-- BASE's error at `K4` from its column bound. -/
theorem lbaseErr_K4_le {cl e t n : ℕ} (hmiss : (2 ^ cl - (e + 1)) ^ t * 2 ^ 120 ≤ n * (2 ^ cl) ^ t)
    (hfold : 2 ^ cl * 3 * 2 ^ 120 ≤ n * (gP ^ 4 * 2)) :
    lbaseErr K4 (Fin (2 ^ cl)) (2 ^ cl) e t (fp2Bias gP ^ 4) 1 ≤ u120 n := by
  unfold lbaseErr
  rw [mul_one]
  exact max_le (small_le_u120 card_K4 (by norm_num) (by norm_num) hfold) (miss_le_u120 hmiss)

set_option exponentiation.threshold 300

theorem rungErr4_first : rungErr4 firstRungV2 ≤ u120 60 :=
  rungErr_K4_le (cl := 21) (e := 524150) (t := 275) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem rungErr4_w2V2 : rungErr4 w2V2 ≤ u120 47 :=
  rungErr_K4_le (cl := 18) (e := 114619) (t := 138) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem rungErr4_w3V2 : rungErr4 w3V2 ≤ u120 62 :=
  rungErr_K4_le (cl := 15) (e := 15812) (t := 120) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem baseErr4_baseV2 : baseErr4 baseV2 ≤ u120 50 :=
  lbaseErr_K4_le (cl := 16) (e := 31684) (t := 120) (by norm_num) (by norm_num)

theorem rungErr4_jSrc : rungErr4 ZK60.J.sourceRung ≤ u120 62 :=
  rungErr_K4_le (cl := 20) (e := 262006) (t := 275) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem rungErr4_jW2 : rungErr4 ZK60.J.w2 ≤ u120 1519 :=
  rungErr_K4_le (cl := 18) (e := 122820) (t := 120) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem rungErr4_jW3 : rungErr4 ZK60.J.w3 ≤ u120 3248 :=
  rungErr_K4_le (cl := 14) (e := 7620) (t := 120) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem baseErr4_jBase : baseErr4 ZK60.J.base ≤ u120 2167 :=
  lbaseErr_K4_le (cl := 15) (e := 15300) (t := 120) (by norm_num) (by norm_num)

theorem bindErr4_le {wT : ℕ} (hwT : wT ≤ 2 ^ 59) : bindErr4 wT ≤ u120 1 :=
  small_le_u120 card_K4 (by norm_num) (by omega) (by norm_num)

theorem lkErr4_le {n : ℕ} (hn : n ≤ 2 ^ 40) : lkErr4 n ≤ u120 1 :=
  small_le_u120 card_K4 (by norm_num) (by norm_num)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 3 hn)).trans (by norm_num))

/-- **`M` at `Q_M = 261`**: `maskEpsQ 34 23 261 ≤ 3004·2^-120` (`2^-108.45`), over `K2` (`|K2| = p²`). -/
theorem maskEpsQ261_le : maskEpsQ (K := K2) 34 23 261 ≤ u120 3004 := by
  unfold maskEpsQ
  refine max_le (small_le_u120 card_K2 (by norm_num) (by norm_num) (by norm_num)) (max_le ?_ ?_)
  · rw [card_K2]
    calc ((1024 + 1 : ℕ) : ℝ≥0∞) / ((gP ^ 2 - 1 : ℕ) : ℝ≥0∞) * fp2Bias gP ^ (2 * (2 * 23 + 2))
        ≤ ((1024 + 1 : ℕ) : ℝ≥0∞) / ((gP ^ 2 - 1 : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞)) :=
          mul_le_mul' le_rfl (bias_pow_le_three_halves (by norm_num) (by norm_num))
      _ = (((1024 + 1) * 3 : ℕ) : ℝ≥0∞) / (((gP ^ 2 - 1) * 2 : ℕ) : ℝ≥0∞) := natCast_div_mul_div _ _ _ _
      _ ≤ u120 3004 := frac_le_u120 (by norm_num) (by norm_num)
  · rw [mul_one]
    refine max_le (miss_le_u120 (cl := 12) (by norm_num)) ?_
    rw [Fintype.card_fin, natCast_div_pow]
    exact frac_le_u120 (by positivity) (by norm_num)

theorem jsoEpsIn_le : jsoEpsIn 0 ≤ u120 66561 := by
  rw [jsoEpsIn_eq]
  unfold u126
  exact frac_le_u120 (by positivity) (by norm_num)

theorem jsoEpsOut_le : jsoEpsOut 0 ≤ u120 61441 := by
  rw [jsoEpsOut_eq]
  unfold u126
  exact frac_le_u120 (by positivity) (by norm_num)

end Errors

/-! ## 3. The constant term `C` -/

section C

/-- **Block first rung**: the bind, then `kr + 3` rounds (`FirstFS`: `errB + (kr + 3)·errR`). -/
noncomputable def epsF (wT : ℕ) : ℝ≥0∞ :=
  bindErr4 wT + ((firstRungV2.foldRounds + 3 : ℕ) : ℝ≥0∞) * rungErr4 firstRungV2

/-- **Block later rungs**: W2 and W3 (`k + 3` rounds each, `LaterRung`), BASE (two rounds, `LaterBase`). -/
noncomputable def epsL : ℝ≥0∞ :=
  ((w2V2.foldRounds + 3 : ℕ) : ℝ≥0∞) * rungErr4 w2V2 + ((w3V2.foldRounds + 3 : ℕ) : ℝ≥0∞) * rungErr4 w3V2
    + ((2 : ℕ) : ℝ≥0∞) * baseErr4 baseV2

/-- **Block `M`**: three rounds at `Q_M = 261` (`jMEps`'s `3·maskEps`), over `K2`. -/
noncomputable def epsM : ℝ≥0∞ := ((3 : ℕ) : ℝ≥0∞) * maskEpsQ (K := K2) 34 23 261

/-- **Block LogUp**: three rounds (`β, γ, α`) at `K4`, `n = N + 2M`. -/
noncomputable def epsLk (n : ℕ) : ℝ≥0∞ := ((3 : ℕ) : ℝ≥0∞) * lkErr4 n

/-- **J's joint tower** (once): the bind, the source rung, W2, W3 (`k + 3` rounds each), BASE (two rounds). -/
noncomputable def epsJtw (wT : ℕ) : ℝ≥0∞ :=
  bindErr4 wT + ((ZK60.J.sourceRung.foldRounds + 3 : ℕ) : ℝ≥0∞) * rungErr4 ZK60.J.sourceRung
    + ((ZK60.J.w2.foldRounds + 3 : ℕ) : ℝ≥0∞) * rungErr4 ZK60.J.w2
    + ((ZK60.J.w3.foldRounds + 3 : ℕ) : ℝ≥0∞) * rungErr4 ZK60.J.w3 + ((2 : ℕ) : ℝ≥0∞) * baseErr4 ZK60.J.base

/-- **The constant term `C` of J100**: `Budget97.jcTot` of the terms above (block bind claims `wT`, J's `wTJ`,
LogUp count `n`), the stage openings at `q = 0`, the symbolic `εSc`, `εRel`, `εIO`, plus `εStg` (census and stage
windows). -/
noncomputable def c100 (wT wTJ n : ℕ) (εSc εRel εIO : ℕ → ℝ≥0∞) (εStg : ℝ≥0∞) : ℝ≥0∞ :=
  jcTot (epsJtw wTJ) (jsoEpsIn 0) (jsoEpsOut 0) (fun _ => epsF wT) (fun _ => epsL) (fun _ => epsM) εSc εRel
    (fun _ => epsLk n) εIO + εStg

theorem epsF_le {wT : ℕ} (hwT : wT ≤ 2 ^ 59) : epsF wT ≤ u120 601 := by
  unfold epsF
  calc bindErr4 wT + ((firstRungV2.foldRounds + 3 : ℕ) : ℝ≥0∞) * rungErr4 firstRungV2
      ≤ u120 1 + ((firstRungV2.foldRounds + 3 : ℕ) : ℝ≥0∞) * u120 60 := by
        gcongr
        · exact bindErr4_le hwT
        · exact rungErr4_first
    _ = u120 601 := by rw [natCast_mul_u120, u120_add]; rfl

theorem epsL_le : epsL ≤ u120 1081 := by
  unfold epsL
  calc ((w2V2.foldRounds + 3 : ℕ) : ℝ≥0∞) * rungErr4 w2V2 + ((w3V2.foldRounds + 3 : ℕ) : ℝ≥0∞) * rungErr4 w3V2
        + ((2 : ℕ) : ℝ≥0∞) * baseErr4 baseV2
      ≤ ((w2V2.foldRounds + 3 : ℕ) : ℝ≥0∞) * u120 47 + ((w3V2.foldRounds + 3 : ℕ) : ℝ≥0∞) * u120 62
        + ((2 : ℕ) : ℝ≥0∞) * u120 50 := by
        gcongr
        · exact rungErr4_w2V2
        · exact rungErr4_w3V2
        · exact baseErr4_baseV2
    _ = u120 1081 := by rw [natCast_mul_u120, natCast_mul_u120, natCast_mul_u120, u120_add, u120_add]; rfl

theorem epsM_le : epsM ≤ u120 9012 := by
  unfold epsM
  calc ((3 : ℕ) : ℝ≥0∞) * maskEpsQ (K := K2) 34 23 261 ≤ ((3 : ℕ) : ℝ≥0∞) * u120 3004 :=
        mul_le_mul' le_rfl maskEpsQ261_le
    _ = u120 9012 := by rw [natCast_mul_u120]

theorem epsLk_le {n : ℕ} (hn : n ≤ 2 ^ 40) : epsLk n ≤ u120 3 := by
  unfold epsLk
  calc ((3 : ℕ) : ℝ≥0∞) * lkErr4 n ≤ ((3 : ℕ) : ℝ≥0∞) * u120 1 := mul_le_mul' le_rfl (lkErr4_le hn)
    _ = u120 3 := by rw [natCast_mul_u120]

theorem epsJtw_le {wT : ℕ} (hwT : wT ≤ 2 ^ 59) : epsJtw wT ≤ u120 44486 := by
  unfold epsJtw
  calc bindErr4 wT + ((ZK60.J.sourceRung.foldRounds + 3 : ℕ) : ℝ≥0∞) * rungErr4 ZK60.J.sourceRung
        + ((ZK60.J.w2.foldRounds + 3 : ℕ) : ℝ≥0∞) * rungErr4 ZK60.J.w2
        + ((ZK60.J.w3.foldRounds + 3 : ℕ) : ℝ≥0∞) * rungErr4 ZK60.J.w3 + ((2 : ℕ) : ℝ≥0∞) * baseErr4 ZK60.J.base
      ≤ u120 1 + ((ZK60.J.sourceRung.foldRounds + 3 : ℕ) : ℝ≥0∞) * u120 62
        + ((ZK60.J.w2.foldRounds + 3 : ℕ) : ℝ≥0∞) * u120 1519
        + ((ZK60.J.w3.foldRounds + 3 : ℕ) : ℝ≥0∞) * u120 3248 + ((2 : ℕ) : ℝ≥0∞) * u120 2167 := by
        gcongr
        · exact bindErr4_le hwT
        · exact rungErr4_jSrc
        · exact rungErr4_jW2
        · exact rungErr4_jW3
        · exact baseErr4_jBase
    _ = u120 44486 := by
        rw [natCast_mul_u120, natCast_mul_u120, natCast_mul_u120, natCast_mul_u120, u120_add, u120_add, u120_add,
          u120_add]
        rfl

/-- `C` split: the evaluated part and the symbolic rest. -/
theorem c100_split (wT wTJ n : ℕ) (εSc εRel εIO : ℕ → ℝ≥0∞) (εStg : ℝ≥0∞) :
    c100 wT wTJ n εSc εRel εIO εStg
      = (epsJtw wTJ + jsoEpsIn 0 + jsoEpsOut 0 + (ZK60.J.blocks : ℝ≥0∞) * (epsF wT + epsL + epsM + epsLk n))
        + (∑ k ∈ Finset.range ZK60.J.blocks, (εSc k + εRel k) + ∑ k ∈ Finset.range ZK60.J.blocks, εIO k + εStg) := by
  unfold c100 jcTot
  rw [Finset.sum_congr rfl (fun k _ => show epsF wT + epsL + epsM + εSc k + εRel k + epsLk n
      = (epsF wT + epsL + epsM + epsLk n) + (εSc k + εRel k) by ring), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring

/-- **`C` evaluated**: `C ≤ 450,610·2^-120 (= 2^-101.218) + (the symbolic rest)`, for any bind claim counts up to
`2^59` and LogUp count `N + 2M ≤ 2^40`. -/
theorem c100_le_eval {wT wTJ n : ℕ} (hwT : wT ≤ 2 ^ 59) (hwTJ : wTJ ≤ 2 ^ 59) (hn : n ≤ 2 ^ 40)
    (εSc εRel εIO : ℕ → ℝ≥0∞) (εStg : ℝ≥0∞) :
    c100 wT wTJ n εSc εRel εIO εStg
      ≤ u120 450610
        + (∑ k ∈ Finset.range ZK60.J.blocks, (εSc k + εRel k) + ∑ k ∈ Finset.range ZK60.J.blocks, εIO k + εStg) := by
  rw [c100_split]
  refine add_le_add ?_ le_rfl
  calc epsJtw wTJ + jsoEpsIn 0 + jsoEpsOut 0 + (ZK60.J.blocks : ℝ≥0∞) * (epsF wT + epsL + epsM + epsLk n)
      ≤ u120 44486 + u120 66561 + u120 61441 + (ZK60.J.blocks : ℝ≥0∞) * (u120 601 + u120 1081 + u120 9012 + u120 3) := by
        gcongr
        · exact epsJtw_le hwTJ
        · exact jsoEpsIn_le
        · exact jsoEpsOut_le
        · exact epsF_le hwT
        · exact epsL_le
        · exact epsM_le
        · exact epsLk_le hn
    _ ≤ u120 450610 := by
        simp only [u120_add, natCast_mul_u120]
        exact u120_mono (by norm_num [ZK60.J.blocks])

/-- **J100's constant term is at most `2^-101`** when the symbolic rest (slot sumchecks, define draws, IO, census,
stage windows) is at most `2^-104`. -/
theorem c100_le {wT wTJ n : ℕ} (hwT : wT ≤ 2 ^ 59) (hwTJ : wTJ ≤ 2 ^ 59) (hn : n ≤ 2 ^ 40)
    {εSc εRel εIO : ℕ → ℝ≥0∞} {εStg : ℝ≥0∞}
    (hRest : ∑ k ∈ Finset.range ZK60.J.blocks, (εSc k + εRel k) + ∑ k ∈ Finset.range ZK60.J.blocks, εIO k + εStg
      ≤ (2⁻¹ : ℝ≥0∞) ^ 104) :
    c100 wT wTJ n εSc εRel εIO εStg ≤ (2⁻¹ : ℝ≥0∞) ^ 101 := by
  refine (c100_le_eval hwT hwTJ hn εSc εRel εIO εStg).trans ?_
  calc u120 450610
        + (∑ k ∈ Finset.range ZK60.J.blocks, (εSc k + εRel k) + ∑ k ∈ Finset.range ZK60.J.blocks, εIO k + εStg)
      ≤ u120 450610 + u120 65536 := add_le_add le_rfl (hRest.trans inv104_le)
    _ = u120 516146 := by rw [u120_add]
    _ ≤ (2⁻¹ : ℝ≥0∞) ^ 101 := u120_le_inv (by norm_num)

end C

/-! ## 4. The per-query coefficient -/

section Coef

/-- **The per-query coefficient of J100** (an upper bound on `RunFS.run_chain_sound`'s `εmax` for any root holding at
most one window of each kind, `WinF.hF_of_kinds`, plus the stage openings' per-query parts): a block root's caps
`Σ bkCap nR ε_M ε_Sc ε_Lk ε_IO ε_Rel` (`ε_M = maskEpsQ 34 23 261`, `ε_Lk = lkErr4 n`, the rest symbolic), every block
tower window's per-round cap (the first rung's `max(errB, errR)`, W2, W3, BASE), J's tower windows likewise, and
`jsoEpsIn`/`jsoEpsOut`'s `(4,259,841 + 3,932,161)/2^126` per query (`BndI.jsoEpsIn_eq`, `BndO.jsoEpsOut_eq`). -/
noncomputable def coef100 (wT wTJ n nR : ℕ) (cSc cIO cRel : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ j, bkCap nR (maskEpsQ (K := K2) 34 23 261) cSc (lkErr4 n) cIO cRel j
    + (max (bindErr4 wT) (rungErr4 firstRungV2) + rungErr4 w2V2 + rungErr4 w3V2 + baseErr4 baseV2)
    + (max (bindErr4 wTJ) (rungErr4 ZK60.J.sourceRung) + rungErr4 ZK60.J.w2 + rungErr4 ZK60.J.w3
      + baseErr4 ZK60.J.base)
    + ((4259841 + 3932161 : ℕ) : ℝ≥0∞) / ((2 ^ 126 : ℕ) : ℝ≥0∞)

/-- **The per-query coefficient is at most `203,757·2^-120 ≤ 2^-100`** when the symbolic caps `ε_Sc + ε_IO + nR·ε_Rel`
are at most `2^-104`. -/
theorem coef100_le {wT wTJ n nR : ℕ} (hwT : wT ≤ 2 ^ 59) (hwTJ : wTJ ≤ 2 ^ 59) (hn : n ≤ 2 ^ 40)
    {cSc cIO cRel : ℝ≥0∞} (hcap : cSc + cIO + (nR : ℝ≥0∞) * cRel ≤ (2⁻¹ : ℝ≥0∞) ^ 104) :
    coef100 wT wTJ n nR cSc cIO cRel ≤ (2⁻¹ : ℝ≥0∞) ^ 100 := by
  unfold coef100
  rw [sum_bkCap, show maskEpsQ (K := K2) 34 23 261 + cSc + lkErr4 n + cIO + (nR : ℝ≥0∞) * cRel
      = (maskEpsQ (K := K2) 34 23 261 + lkErr4 n) + (cSc + cIO + (nR : ℝ≥0∞) * cRel) by ring]
  have hb1 : max (bindErr4 wT) (rungErr4 firstRungV2) ≤ u120 60 :=
    max_le ((bindErr4_le hwT).trans (u120_mono (by norm_num))) rungErr4_first
  have hb2 : max (bindErr4 wTJ) (rungErr4 ZK60.J.sourceRung) ≤ u120 62 :=
    max_le ((bindErr4_le hwTJ).trans (u120_mono (by norm_num))) rungErr4_jSrc
  have hop : ((4259841 + 3932161 : ℕ) : ℝ≥0∞) / ((2 ^ 126 : ℕ) : ℝ≥0∞) ≤ u120 128001 :=
    frac_le_u120 (by positivity) (by norm_num)
  have hc' := hcap.trans inv104_le
  have hm := maskEpsQ261_le
  have hl := lkErr4_le hn
  have h2 := rungErr4_w2V2
  have h3 := rungErr4_w3V2
  have h4 := baseErr4_baseV2
  have h5 := rungErr4_jW2
  have h6 := rungErr4_jW3
  have h7 := baseErr4_jBase
  calc (maskEpsQ (K := K2) 34 23 261 + lkErr4 n) + (cSc + cIO + (nR : ℝ≥0∞) * cRel)
        + (max (bindErr4 wT) (rungErr4 firstRungV2) + rungErr4 w2V2 + rungErr4 w3V2 + baseErr4 baseV2)
        + (max (bindErr4 wTJ) (rungErr4 ZK60.J.sourceRung) + rungErr4 ZK60.J.w2 + rungErr4 ZK60.J.w3
          + baseErr4 ZK60.J.base)
        + ((4259841 + 3932161 : ℕ) : ℝ≥0∞) / ((2 ^ 126 : ℕ) : ℝ≥0∞)
      ≤ (u120 3004 + u120 1) + u120 65536 + (u120 60 + u120 47 + u120 62 + u120 50)
        + (u120 62 + u120 1519 + u120 3248 + u120 2167) + u120 128001 := by
        gcongr
    _ = u120 203757 := by simp only [u120_add]
    _ ≤ (2⁻¹ : ℝ≥0∞) ^ 100 := u120_le_inv (by norm_num)

end Coef

/-! ## 5. The failure fixture, and non-vacuity -/

section NonVac

/-- `2^-101 < 78·2^-107`. -/
theorem inv101_lt : (2⁻¹ : ℝ≥0∞) ^ 101 < ((26 * 3 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 107 := by
  have h : ((2 ^ 6 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 107 = (2⁻¹ : ℝ≥0∞) ^ 101 := by
    rw [show (107 : ℕ) = 6 + 101 from rfl, pow_add, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
  rw [← h, mul_comm, mul_comm ((26 * 3 : ℕ) : ℝ≥0∞)]
  exact ENNReal.mul_lt_mul_right (by simp) (by simp) (Nat.cast_lt.mpr (by norm_num))

/-- **Failure fixture**: at the installed `Q_M = 256` the mask term alone, `26·3·maskEps 34 23`, exceeds `2^-101`
(`Budget97.jcMask_lb`: `maskEps ≥ 2^-107`); so `C ≤ 2^-101` needs the change of `Q_M`. -/
theorem m256_gt : (2⁻¹ : ℝ≥0∞) ^ 101 < ((26 * 3 : ℕ) : ℝ≥0∞) * maskEpsQ (K := K2) 34 23 256 := by
  rw [maskEpsQ_256]
  exact lt_of_lt_of_le inv101_lt (mul_le_mul' le_rfl (jcMask_lb (K := K2) 34 23))

/-- The component's non-vacuity (gate convention): at `wT = wTJ = 1`, `n = 37,774,696` (the cost analysis's `N + 2M`
at J) and the symbolic terms at `0`, `C ≤ 2^-101` (`c100_le`) and the per-query coefficient is at most `2^-100`
(`coef100_le`); and at `Q_M = 256` the mask term alone exceeds `2^-101` (`m256_gt`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ × ℕ
  premises x := x = (1, 1, 37774696)
  honestAccepts x := c100 x.1 x.2.1 x.2.2 (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 ≤ (2⁻¹ : ℝ≥0∞) ^ 101
    ∧ coef100 x.1 x.2.1 x.2.2 0 0 0 0 ≤ (2⁻¹ : ℝ≥0∞) ^ 100
    ∧ (2⁻¹ : ℝ≥0∞) ^ 101 < ((26 * 3 : ℕ) : ℝ≥0∞) * maskEpsQ (K := K2) 34 23 256

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(1, 1, 37774696), rfl, ?_, ?_, m256_gt⟩
  · exact c100_le (by norm_num) (by norm_num) (by norm_num) (by simp)
  · exact coef100_le (by norm_num) (by norm_num) (by norm_num) (by simp)

end NonVac

end ZK60.Lib.SegmentRun.J100.Budget100
