/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the replay charges (`hRw`), part 1: **a window's charge on any
listed chain is at most its skeleton's round potential `Σ_k n_k·ε_k`** (`CountW16Chain.vSumFrom_chargeC_nil_le`).

Every window of J's family charges `csE` of a skeleton (the run-root block kinds `M`, `Lk`, `Sc`: one skeleton; `Rel`,
`IO`, IN-C's and OUT-C's slot-and-define windows: a finite sum of skeletons; the tower kinds: one skeleton), so:

* `potSk sk := Σ_{k ∈ sk} n_k·ε_k` (the skeleton's rounds, each at its own error);
* `vSumFrom_sum_le`: a chain's charge under a finite sum of per-step charges is at most the sum of the charges;
* **`cW_le_pot`**: `RepJ.cW … w p ≤ potSk sk` when the window's error is `csE Wr sk εmax toT` (any root, any listed
  chain `p`, any oracle);
* **`cW_le_potU`**: `cW … w p ≤ Σ_{i<n} potSk (sk i)` when the window's error is `Σ_{i<n} csE Wr (sk i) εmax toT`.

So the bundle's `hRw` holds at `bR w := potSk (skeleton of w)`, and `hRbud` is the numeric comparison of each
skeleton's round potential with `ConstJ.budN w` (the windows' round lists).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `potSk` of a one-entry skeleton of `3` rounds at error `ε` is `3·ε`
(`fxPot`); failure fixture `fxPot_fail`: at `ε = 1` it is not below `2` (the round count enters). No new probability
bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCs
import ZK60Formal.CountW16Chain
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.ChgPotJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (cW vSumFrom_mono)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs (csE)
open scoped ENNReal

/-- **A skeleton's round potential**: `Σ_k n_k·ε_k`. -/
noncomputable def potSk (sk : List CSk) : ℝ≥0∞ := (sk.map (fun k => (k.R.n : ℝ≥0∞) * k.ε)).sum

section Gen

variable {W ι It Q D α : Type} [Fintype W] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **A chain's charge under a finite sum of charges** is at most the sum of the chains' charges. -/
theorem vSumFrom_sum_le (E : ChainEnc It Q D) (n : ℕ) (f : ℕ → List (It × D) → It → ℝ≥0∞) (H : Q → D) :
    ∀ (τ : List (It × D)) (its : List It),
      E.vSumFrom (fun τ it => ∑ i ∈ Finset.range n, f i τ it) H τ its
        ≤ ∑ i ∈ Finset.range n, E.vSumFrom (f i) H τ its
  | τ, [] => by simp [ChainEnc.vSumFrom]
  | τ, it :: its => by
    simp only [ChainEnc.vSumFrom]
    rw [Finset.sum_add_distrib]
    exact add_le_add le_rfl (vSumFrom_sum_le E n f H _ its)

/-- **A window's charge on a listed chain is at most its skeleton's round potential.** -/
theorem cW_le_pot (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D) (w : W)
    (p : ι × List It) (Wr : UInt64 → ℕ) (sk : List CSk) (εmax : ℝ≥0∞) (toT : It → TItem)
    (he : ∀ τ it, Wd.e w τ it = csE Wr sk εmax toT τ it) :
    cW C S Wd H w p ≤ potSk sk := by
  unfold cW
  refine le_trans (vSumFrom_mono (C.toEnc p.1) _
    (fun τ it => chargeC Wr sk εmax (τ.map (toTE toT)) (toT it)) H (fun τ it => ?_) [] _)
    (vSumFrom_chargeC_nil_le (C.toEnc p.1) toT Wr sk εmax H _)
  split_ifs
  · rw [he]
    exact le_rfl
  · exact zero_le

/-- **A union window's charge** is at most the sum of its skeletons' round potentials. -/
theorem cW_le_potU (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D) (w : W)
    (p : ι × List It) (Wr : UInt64 → ℕ) (n : ℕ) (sk : ℕ → List CSk) (εmax : ℝ≥0∞) (toT : It → TItem)
    (he : ∀ τ it, Wd.e w τ it = ∑ i ∈ Finset.range n, csE Wr (sk i) εmax toT τ it) :
    cW C S Wd H w p ≤ ∑ i ∈ Finset.range n, potSk (sk i) := by
  unfold cW
  refine le_trans (vSumFrom_mono (C.toEnc p.1) _
    (fun τ it => ∑ i ∈ Finset.range n, chargeC Wr (sk i) εmax (τ.map (toTE toT)) (toT it)) H
    (fun τ it => ?_) [] _) ?_
  · split_ifs
    · rw [he]
      exact le_rfl
    · exact zero_le
  · refine le_trans (vSumFrom_sum_le (C.toEnc p.1) n
      (fun i τ it => chargeC Wr (sk i) εmax (τ.map (toTE toT)) (toT it)) H [] _) ?_
    exact Finset.sum_le_sum (fun i _ => vSumFrom_chargeC_nil_le (C.toEnc p.1) toT Wr (sk i) εmax H _)

end Gen

/-! ## Non-vacuity -/

section NonVac

/-- A three-round skeleton entry's potential. -/
theorem fxPot (R : Rounds) (hR : R.n = 3) (a : ℕ) (ε : ℝ≥0∞) : potSk [⟨a, R, ε⟩] = 3 * ε := by
  simp [potSk, hR]

/-- **Failure fixture**: three rounds at error `1` are not below `2`. -/
theorem fxPot_fail : ¬ ((3 : ℝ≥0∞) * 1 ≤ 2) := by norm_num

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ (R : Rounds), R.n = 3 → ∀ (a : ℕ) (ε : ℝ≥0∞), potSk [⟨a, R, ε⟩] = 3 * ε
  honestAccepts _ := ¬ ((3 : ℝ≥0∞) * 1 ≤ 2)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fun R hR a ε => fxPot R hR a ε, fxPot_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.ChgPotJ
