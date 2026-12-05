/-
D102 step 7, lane J7 closure (coordinator ruling on FINDING 15, items (2) and (4)): **the constant term of
`FinJ4F.jrun_JH4F` evaluated at J's numbers, against D105's floor `2^-95`**, in units of `uJ = 2^-128`.

* the per-step caps at J (`capB`, `capS`, `capN`; `εJ w = capN w · uJ`): first rung `2^21 + 1` (its fold line
  `2^21/|K|`), later rungs `2^18 + 1` (W2's fold line, the largest of W2, W3, BASE), bind `2` (`errB ≈ 1/|K|`), `M`
  `3245831` (`maskEps 34 23`, its proximity term `(3071/4096)^256`), `Sc` `6` (`scEps 5`), `Rel` `401` (`5·scEps 80`),
  `Lk` `37774697` (`(|ι| + 2|π| + 2M)/|K|` at J's lookup sizes), `IO` `2` (`scEps 1`); census `0`, IN-C LogUp
  `2^19 + 1`, IN-C slots and define `9`, OUT-C LogUp `2^16 + 1`, OUT-C slots and define `25` (`WinStJ`'s caps);
* the per-window budgets on the replay listing (`budB`, `budS`, `budN`): rounds times the round's own error (first
  rung `10` rounds, later rungs `9 + 9 + 2`, `M` and `Lk` `3` each, the bind and LogUp stage windows as counted), and
  an allowance of `2^20` (`2^-108`) for each window whose round count is not yet instantiated at J (`Sc`, `Rel`, `IO`,
  the two stage slot-and-define windows; the estimates are below `2^13`); the side events (`sideN`): IN-C's and OUT-C's
  openings (`jsoEpsIn 0`, `jsoEpsOut 0`) and the run's joint tower (`19648470`);
* the evaluation: `sumRBn_capN` (`41545287`), `sumTn_capN` (`61341748`), `sum_budN` (`3902934374`), all by
  `decide +kernel` on closed data; `sumRB_le`, `sumT_eq` (the casts); **`emaxJ_le`** (`max (sumRB εJ) (sumT εJ) ≤
  2^-100`: the per-query term fits `q·2^-100`); `collJ_le`;
* **`constJ_le`**: `56·max (sumRB εJ) (sumT εJ) + Bv + collBound n + collBound (n + 1) + Sx ≤ 2^-95` for
  `Bv ≤ Σ_w budN w · uJ`, `n + 1 ≤ 2^64`, `Sx ≤ sideN · uJ`; the total is `7390488742 · 2^-128 ≈ 2^-95.217` against
  `2^33 · 2^-128` (86.0% of the floor);
* **`rhsJ_le`**: `FinJ4F.jrun_JH4F`'s right-hand side at `ε := εJ` is at most `qa·2^-100 + 2^-95` (D105's form);
  **`hBR_J`**: `RepJ.hBR_repJ` with the per-window budgets.

No premise carries a conclusion: `Bv`'s budget is the replay listing's per-window charge (`RepJ.hBR_repJ`, the
window lanes' round counts), `Sx`'s the side events' probabilities (closure B's `CBOpen` and the joint tower's).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the premises are met at `Bv := Σ budN · uJ`, `n := 0`, `Sx := sideN · uJ`
(`fxConst_ok`); failure fixture `fxConstJ_fail`: with the replay budget doubled the count exceeds `2^33`, so the
comparison is load-bearing (the margin is finite).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBForest
import ZK60Formal.FSComposeBlock
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.J (blocks)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins vTotF ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (onT rtJ sgJ sumRB sumT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ cW hBR_repJ)
open scoped ENNReal
open Finset

/-! ## 1. J's numbers -/

/-- The unit `2^-128`. -/
noncomputable def uJ : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ 128

/-- **A block window's per-step cap at J**, in units of `2^-128`. -/
def capB : JBW8 → ℕ
  | .first => 2 ^ 21 + 1
  | .bind => 2
  | .later => 2 ^ 18 + 1
  | .m => 3245831
  | .sc => 6
  | .rel => 401
  | .lk => 37774697
  | .io => 2

/-- **A stage window's per-step cap at J**, in units of `2^-128`. -/
def capS : JStW4 → ℕ
  | .census => 0
  | .inLk => 2 ^ 19 + 1
  | .inSd => 9
  | .outLk => 2 ^ 16 + 1
  | .outSd => 25

def capN : JWin5 → ℕ
  | .inl s => capS s
  | .inr (_, j) => capB j

/-- **J's per-step caps** (`ε` of `jrun_JH4F`). -/
noncomputable def εJ (w : JWin5) : ℝ≥0∞ := (capN w : ℝ≥0∞) * uJ

/-- **A block window's budget on the replay listing at J**, in units of `2^-128`. -/
def budB : JBW8 → ℕ
  | .first => 10 * (2 ^ 21 + 1)
  | .bind => 2
  | .later => 9 * (2 ^ 18 + 1) + 9 * (2 ^ 15 + 1) + 2 * (2 ^ 16 + 1)
  | .m => 3 * 3245831
  | .sc => 2 ^ 20
  | .rel => 2 ^ 20
  | .lk => 3 * 37774697
  | .io => 2 ^ 20

/-- **A stage window's budget on the replay listing at J**, in units of `2^-128`. -/
def budS : JStW4 → ℕ
  | .census => 0
  | .inLk => 3 * (2 ^ 19 + 1)
  | .inSd => 2 ^ 20
  | .outLk => 3 * (2 ^ 16 + 1)
  | .outSd => 2 ^ 20

def budN : JWin5 → ℕ
  | .inl s => budS s
  | .inr (_, j) => budB j

/-- **The side events' budget at J**: IN-C's opening `4259841/2^126`, OUT-C's `3932161/2^126`, the joint tower. -/
def sideN : ℕ := 17039364 + 15728644 + 19648470

/-! ## 2. The sums, in units -/

/-- `sumRB` over natural caps. -/
def sumRBn (n : JWin5 → ℕ) : ℕ :=
  ∑ w ∈ univ.filter (fun w => rtJ true false w = true ∧ sgJ w = none), n w
    + univ.sup (fun a => ∑ w ∈ univ.filter (fun w => rtJ true false w = true ∧ sgJ w = some a), n w)

/-- `sumT` over natural caps. -/
def sumTn (n : JWin5 → ℕ) : ℕ :=
  ∑ k, ∑ j, if onT j then n (.inr (k, j)) else 0

theorem sumRBn_capN : sumRBn capN = 41545287 := by decide +kernel

theorem sumTn_capN : sumTn capN = 61341748 := by decide +kernel

theorem sum_budN : ∑ w, budN w = 3902934374 := by decide +kernel

theorem sumRB_le (n : JWin5 → ℕ) : sumRB (fun w => (n w : ℝ≥0∞) * uJ) ≤ (sumRBn n : ℝ≥0∞) * uJ := by
  unfold sumRB sumRBn
  rw [Nat.cast_add, add_mul, Nat.cast_sum, Finset.sum_mul]
  refine add_le_add (le_refl _) (Finset.sup_le (fun a ha => ?_))
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  exact mul_le_mul_left (Nat.cast_le.mpr (Finset.le_sup (f := fun a =>
    ∑ w ∈ univ.filter (fun w => rtJ true false w = true ∧ sgJ w = some a), n w) ha)) _

theorem sumT_eq (n : JWin5 → ℕ) : sumT (fun w => (n w : ℝ≥0∞) * uJ) = (sumTn n : ℝ≥0∞) * uJ := by
  unfold sumT sumTn
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

/-- `2^33 · 2^-128 = 2^-95`. -/
theorem u33 : ((2 ^ 33 : ℕ) : ℝ≥0∞) * uJ = (2⁻¹ : ℝ≥0∞) ^ 95 := by
  unfold uJ
  rw [show (128 : ℕ) = 33 + 95 from rfl, pow_add, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

/-- `2^28 · 2^-128 = 2^-100`. -/
theorem u28 : ((2 ^ 28 : ℕ) : ℝ≥0∞) * uJ = (2⁻¹ : ℝ≥0∞) ^ 100 := by
  unfold uJ
  rw [show (128 : ℕ) = 28 + 100 from rfl, pow_add, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

/-- **The per-step maximum at J**: `max (sumRB εJ) (sumT εJ) ≤ 61341748 · 2^-128`. -/
theorem emaxJ_units : max (sumRB εJ) (sumT εJ) ≤ ((61341748 : ℕ) : ℝ≥0∞) * uJ := by
  have h1 := sumRB_le capN
  have h2 := sumT_eq capN
  rw [sumRBn_capN] at h1
  rw [sumTn_capN] at h2
  refine max_le (h1.trans (mul_le_mul_left (Nat.cast_le.mpr (by norm_num)) _)) (le_of_eq h2)

/-- **The per-query term fits**: `max (sumRB εJ) (sumT εJ) ≤ 2^-100`. -/
theorem emaxJ_le : max (sumRB εJ) (sumT εJ) ≤ (2⁻¹ : ℝ≥0∞) ^ 100 := by
  rw [← u28]
  exact emaxJ_units.trans (mul_le_mul_left (Nat.cast_le.mpr (by norm_num)) _)

/-- A collision term at most `2^64` queries is at most `2^-128`. -/
theorem collJ_le {n : ℕ} (hn : n ≤ 2 ^ 64) : collBound n Dig ≤ ((1 : ℕ) : ℝ≥0∞) * uJ := by
  have hD : Fintype.card Dig = 2 ^ 256 := by
    rw [card_dig]
    simp
  unfold collBound uJ
  rw [hD, inv_two_pow_eq, Nat.cast_one, one_mul, ← @Nat.cast_one ℝ≥0∞]
  refine natCast_div_le_div (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero) ?_
  have h1 : n * (n - 1) / 2 ≤ 2 ^ 64 * 2 ^ 64 :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul hn ((Nat.sub_le _ 1).trans hn))
  calc n * (n - 1) / 2 * 2 ^ 128 ≤ 2 ^ 64 * 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ h1
    _ = 1 * 2 ^ 256 := by norm_num

/-- The replay budget in units. -/
theorem budJ_eq : ∑ w, (budN w : ℝ≥0∞) * uJ = ((3902934374 : ℕ) : ℝ≥0∞) * uJ := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_budN]

/-! ## 3. The constant term at J -/

/-- **THE CONSTANT TERM AT J IS BELOW D105's FLOOR**: `56·εmax + Bv + collBound n + collBound (n + 1) + Sx ≤ 2^-95`
for the replay budget `Bv ≤ Σ_w budN w · 2^-128`, `n + 1 ≤ 2^64` queries and side events `Sx ≤ sideN · 2^-128`
(total `7390488742 · 2^-128 ≈ 2^-95.217`). -/
theorem constJ_le (Bv : ℝ≥0∞) (hBv : Bv ≤ ∑ w, (budN w : ℝ≥0∞) * uJ) (n : ℕ) (hn : n + 1 ≤ 2 ^ 64)
    (Sx : ℝ≥0∞) (hSx : Sx ≤ (sideN : ℝ≥0∞) * uJ) :
    ((56 : ℕ) : ℝ≥0∞) * max (sumRB εJ) (sumT εJ) + Bv + collBound n Dig + collBound (n + 1) Dig + Sx
      ≤ (2⁻¹ : ℝ≥0∞) ^ 95 := by
  rw [budJ_eq] at hBv
  have hc1 := collJ_le ((Nat.le_succ n).trans hn)
  have hc2 := collJ_le hn
  calc ((56 : ℕ) : ℝ≥0∞) * max (sumRB εJ) (sumT εJ) + Bv + collBound n Dig + collBound (n + 1) Dig + Sx
      ≤ ((56 : ℕ) : ℝ≥0∞) * (((61341748 : ℕ) : ℝ≥0∞) * uJ) + ((3902934374 : ℕ) : ℝ≥0∞) * uJ
          + ((1 : ℕ) : ℝ≥0∞) * uJ + ((1 : ℕ) : ℝ≥0∞) * uJ + (sideN : ℝ≥0∞) * uJ :=
        add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_right emaxJ_units _) hBv) hc1) hc2) hSx
    _ = ((56 * 61341748 + 3902934374 + 1 + 1 + sideN : ℕ) : ℝ≥0∞) * uJ := by
        push_cast
        ring
    _ ≤ ((2 ^ 33 : ℕ) : ℝ≥0∞) * uJ := mul_le_mul_left (Nat.cast_le.mpr (by norm_num [sideN])) _
    _ = (2⁻¹ : ℝ≥0∞) ^ 95 := u33

/-- **`jrun_JH4F`'s RIGHT-HAND SIDE AT J IN D105's FORM**: at `ε := εJ` it is at most `qa·2^-100 + 2^-95`, for
`qa + bV + nV + 1 ≤ 2^64`, the replay budget and the side events as in `constJ_le`. -/
theorem rhsJ_le (qa bV nV : ℕ) (hq : qa + bV + nV + 1 ≤ 2 ^ 64) (Bv : ℝ≥0∞)
    (hBv : Bv ≤ ∑ w, (budN w : ℝ≥0∞) * uJ) (Sx : ℝ≥0∞) (hSx : Sx ≤ (sideN : ℝ≥0∞) * uJ) :
    (qa : ℝ≥0∞) * max (sumRB εJ) (sumT εJ) + ((56 : ℕ) : ℝ≥0∞) * max (sumRB εJ) (sumT εJ) + Bv
        + collBound (qa + bV + nV) Dig + collBound (qa + bV + nV + 1) Dig + Sx
      ≤ (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  have hc := constJ_le Bv hBv (qa + bV + nV) hq Sx hSx
  calc (qa : ℝ≥0∞) * max (sumRB εJ) (sumT εJ) + ((56 : ℕ) : ℝ≥0∞) * max (sumRB εJ) (sumT εJ) + Bv
        + collBound (qa + bV + nV) Dig + collBound (qa + bV + nV + 1) Dig + Sx
      = (qa : ℝ≥0∞) * max (sumRB εJ) (sumT εJ) + (((56 : ℕ) : ℝ≥0∞) * max (sumRB εJ) (sumT εJ) + Bv
        + collBound (qa + bV + nV) Dig + collBound (qa + bV + nV + 1) Dig + Sx) := by ring
    _ ≤ (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 :=
        add_le_add (mul_le_mul_right emaxJ_le _) hc

/-- **`Bv` at `repJ` from the per-window budgets** (`RepJ.hBR_repJ` at J's windows): a run-chain budget `bR w` and
tower-chain budgets `bT w k` whose sum is window `w`'s budget give `Bv := Σ_w budN w · 2^-128`. -/
theorem hBR_J {ι It Q D α : Type} (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins JWin5 ι It Q D α) (H : Q → D)
    (cR cT cA cP : ι) (hR : List It) (hT hA hP : ℕ → List It) (nb : ℕ)
    (hA0 : ∀ w, Wd.root w ≠ cA) (hP0 : ∀ w, Wd.root w ≠ cP) (bR : JWin5 → ℝ≥0∞) (bT : JWin5 → ℕ → ℝ≥0∞)
    (hRw : ∀ w, cW C S Wd H w (cR, hR) ≤ bR w) (hTw : ∀ w k, k < nb → cW C S Wd H w (cT, hT k) ≤ bT w k)
    (hsplit : ∀ w, bR w + ∑ k ∈ Finset.range nb, bT w k ≤ (budN w : ℝ≥0∞) * uJ) :
    vTotF C S Wd H [] (repJ cR cT cA cP hR hT hA hP nb) ≤ ∑ w, (budN w : ℝ≥0∞) * uJ :=
  (hBR_repJ C S Wd H cR cT cA cP hR hT hA hP nb hA0 hP0 bR bT hRw hTw).trans
    (Finset.sum_le_sum (fun w _ => hsplit w))

/-! ## Non-vacuity -/

/-- **Witness**: the premises of `constJ_le` are met (the replay budget, no queries, the side budget). -/
theorem fxConst_ok :
    ((56 : ℕ) : ℝ≥0∞) * max (sumRB εJ) (sumT εJ) + ∑ w, (budN w : ℝ≥0∞) * uJ + collBound 0 Dig
        + collBound (0 + 1) Dig + (sideN : ℝ≥0∞) * uJ ≤ (2⁻¹ : ℝ≥0∞) ^ 95 :=
  constJ_le _ (le_refl _) 0 (by norm_num) _ (le_refl _)

/-- **Failure fixture**: with the replay budget doubled the count exceeds `2^33` (the margin is finite). -/
theorem fxConstJ_fail : ¬ (56 * 61341748 + 2 * 3902934374 + 1 + 1 + sideN ≤ 2 ^ 33) := by
  norm_num [sideN]

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ :=
    (((56 : ℕ) : ℝ≥0∞) * max (sumRB εJ) (sumT εJ) + ∑ w, (budN w : ℝ≥0∞) * uJ + collBound 0 Dig
        + collBound (0 + 1) Dig + (sideN : ℝ≥0∞) * uJ ≤ (2⁻¹ : ℝ≥0∞) ^ 95)
      ∧ ¬ (56 * 61341748 + 2 * 3902934374 + 1 + 1 + sideN ≤ 2 ^ 33)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fxConst_ok, fxConstJ_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ
