/-
D102 step 7, J7 closure B (item 3, the forest data's generic parts): **disjointness with an unbounded last segment,
the listing of one chain per window, and the verifier's charge `Bv`**.

* **`hdis_of_ranges_top`** (the coordinator's note on `CBForest.hdis_of_ranges`): segments whose item ranges are `[lo a, hi a)`,
  except one TOP segment `t` with range `[lo t, ∞)` (OUT-C, the run's last segment) whose start is at or above every
  other segment's end, never hold together;
* `chsW` (the listing: one chain per window, `(Wd.root w, Wd.heads w o)`), **`chsW_hwin`** (`hwin` holds by
  construction: every window's heads are a listed chain), **`chsW_hℓ`** / **`chsW_fLen`** (`hℓ` and `hnV` from a
  per-window bound on the heads' items: `ℓ := max`, `nV := Σ_w (n w + 1)`);
* **`vSumFrom_le`**, **`vTotF_le`**: the verifier's total charge along ANY listing is at most `fLen · εmax` when every
  traced step is charged at most `εmax` (`hF`); so `hB` holds at `Bv := (nR + nV) · εmax` with `nR` a bound on the
  replay listing's `fLen` (`bv_le`).

Choice for `hwin` (session-5 plan): ONE CHAIN PER WINDOW. `hwin` is then immediate and needs no prefix lemma between
the windows' own parses; the cost is `nV = Σ_w (n w + 1)` (213 windows) in the collision terms `collBound (qa + bV + nV)`
(negligible at 256-bit digests) and `Bv = (nR + nV)·εmax`, which stays below the adversary's `qa·εmax` term whenever
`nR + nV ≤ qa`. The alternative (one run chain with every window's heads a prefix) charges `Bv` once per listed step but
needs the parse-prefix lemma for every kind's heads; it can replace this later without changing any cover.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the top premise met at a block segment `[0, 5)` and a top segment
`[5, ∞)` (`fx_top_ok`: no length is in both); failure fixture `fx_top_fail`: without the top-start premise, a block
segment `[0, 5)` and a top segment `[3, ∞)` both hold at length `4`. No new probability bound (`vTotF_le` bounds the
verifier's deterministic charge).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBForest
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2

open ZK60.Sound
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins eF eR vTotF fLen ChainEncF)
open scoped ENNReal
open Finset

/-! ## 1. Disjointness with an unbounded top segment -/

section Top

/-- **Disjointness from ranges with an unbounded TOP segment `t`**: every other segment's range lies in `[lo a, hi a)`,
the top segment's in `[lo t, ∞)`, non-top segments are separated, and the top segment starts at or after every other
segment's end. -/
theorem hdis_of_ranges_top {W ι It Q D α Sg : Type} (Wd : Wins W ι It Q D α) (sg : W → Option Sg) (c : ι)
    (t : Sg) (lo hi : Sg → ℕ)
    (hrg : ∀ w a its, Wd.root w = c → sg w = some a → Wd.inW w its → lo a ≤ its.length ∧
      (a ≠ t → its.length < hi a))
    (hsep : ∀ a b, a ≠ t → b ≠ t → a ≠ b → hi a ≤ lo b ∨ hi b ≤ lo a)
    (htop : ∀ a, a ≠ t → hi a ≤ lo t) (its : List It) :
    ∀ w w' a b, Wd.root w = c → Wd.root w' = c → sg w = some a → sg w' = some b → Wd.inW w its →
      Wd.inW w' its → a = b := by
  intro w w' a b hr hr' ha hb hi hi'
  by_contra hne
  have h1 := hrg w a its hr ha hi
  have h2 := hrg w' b its hr' hb hi'
  by_cases hat : a = t
  · subst hat
    have hbt : b ≠ a := fun h => hne h.symm
    have := h2.2 hbt
    have := htop b hbt
    omega
  · by_cases hbt : b = t
    · subst hbt
      have := h1.2 hat
      have := htop a hat
      omega
    · have := h1.2 hat
      have := h2.2 hbt
      rcases hsep a b hat hbt hne with h | h <;> omega

end Top

/-! ## 2. One chain per window -/

section Chs

variable {W ι It Q D α : Type} [Fintype W]

/-- **The listing: one chain per window** (`(Wd.root w, Wd.heads w o)` for every window `w`). -/
noncomputable def chsW (Wd : Wins W ι It Q D α) (o : α) : List (ι × List It) :=
  (univ : Finset W).toList.map (fun w => (Wd.root w, Wd.heads w o))

/-- **`hwin` holds for the per-window listing.** -/
theorem chsW_hwin (Wd : Wins W ι It Q D α) : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chsW Wd o ∧ Wd.heads w o <+: hd :=
  fun w o => ⟨Wd.heads w o, List.mem_map.mpr ⟨w, mem_toList.mpr (mem_univ w), rfl⟩, List.prefix_refl _⟩

/-- **`hℓ` for the per-window listing** from a per-window bound on the heads' items. -/
theorem chsW_hℓ (Wd : Wins W ι It Q D α) (S : Steps It) (n : W → ℕ) (ℓ : ℕ) (hn : ∀ w, n w ≤ ℓ)
    (hh : ∀ w o, ((Wd.heads w o).flatMap S.items).length ≤ n w) :
    ∀ o, ∀ q ∈ chsW Wd o, (q.2.flatMap S.items).length ≤ ℓ := by
  intro o q hq
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hq
  exact (hh w o).trans (hn w)

/-- **`hnV` for the per-window listing**: `fLen ≤ Σ_w (n w + 1)`. -/
theorem chsW_fLen (Wd : Wins W ι It Q D α) (S : Steps It) (n : W → ℕ)
    (hh : ∀ w o, ((Wd.heads w o).flatMap S.items).length ≤ n w) (o : α) :
    fLen S (chsW Wd o) ≤ ∑ w, (n w + 1) := by
  unfold fLen chsW
  rw [List.map_map]
  have h : ∀ l : List W, ((l.map ((fun p : ι × List It => (p.2.flatMap S.items).length + 1)
      ∘ (fun w => (Wd.root w, Wd.heads w o)))).sum) ≤ (l.map (fun w => n w + 1)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp]
      have := hh a o
      omega
  refine (h _).trans (le_of_eq ?_)
  exact Finset.sum_map_toList _ _

end Chs

/-! ## 3. The verifier's charge -/

section Bv

variable {W ι It Q D α : Type} [Fintype W]

/-- **A chain's charge is at most its length times the per-step cap.** -/
theorem vSumFrom_le (C : ChainEnc It Q D) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞)
    (he : ∀ τ it, e τ it ≤ εmax) (H : Q → D) :
    ∀ (its : List It) (τ : List (It × D)), C.vSumFrom e H τ its ≤ (its.length : ℝ≥0∞) * εmax
  | [], _ => by simp [ChainEnc.vSumFrom]
  | it :: its, τ => by
    rw [ChainEnc.vSumFrom, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm ((its.length : ℝ≥0∞) * εmax)]
    exact add_le_add (he τ it) (vSumFrom_le C e εmax he H its _)

/-- The charge of a listed chain's step is at most the traced step's error. -/
theorem eR_le (S : Steps It) (Wd : Wins W ι It Q D α) (prev : List (ι × List It)) (c : ι) (τ : List (It × D))
    (it : It) : eR S Wd prev c τ it ≤ eF Wd c τ it := by
  unfold eR
  split_ifs
  · exact zero_le
  · exact le_rfl

/-- **THE VERIFIER'S TOTAL CHARGE ALONG ANY LISTING IS AT MOST `fLen · εmax`** when every traced step is charged at
most `εmax` (`RunFS`'s `hF`). -/
theorem vTotF_le (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D) (εmax : ℝ≥0∞)
    (hF : ∀ c τ it, eF Wd c τ it ≤ εmax) :
    ∀ (l prev : List (ι × List It)), vTotF C S Wd H prev l ≤ (fLen S l : ℝ≥0∞) * εmax
  | [], _ => by simp [vTotF]
  | p :: rest, prev => by
    rw [vTotF]
    have h1 := vSumFrom_le (C.toEnc p.1) (eR S Wd prev p.1) εmax
      (fun τ it => (eR_le S Wd prev p.1 τ it).trans (hF p.1 τ it)) H (p.2.flatMap S.items) []
    have h2 := vTotF_le C S Wd H εmax hF rest (prev ++ [p])
    have hl : fLen S (p :: rest) = ((p.2.flatMap S.items).length + 1) + fLen S rest := by
      simp [fLen]
    rw [hl]
    push_cast
    calc _ ≤ ((p.2.flatMap S.items).length : ℝ≥0∞) * εmax + (fLen S rest : ℝ≥0∞) * εmax := add_le_add h1 h2
      _ ≤ (((p.2.flatMap S.items).length : ℝ≥0∞) + 1 + (fLen S rest : ℝ≥0∞)) * εmax := by
        rw [add_mul, add_mul]
        exact add_le_add (le_add_of_le_left le_rfl) le_rfl

/-- **`hB` at `Bv := (nR + nV)·εmax`**: the replay listing with `fLen ≤ nR` followed by a listing with `fLen ≤ nV`. -/
theorem bv_le (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D) (εmax : ℝ≥0∞)
    (hF : ∀ c τ it, eF Wd c τ it ≤ εmax) (l1 l2 : List (ι × List It)) (nR nV : ℕ) (h1 : fLen S l1 ≤ nR)
    (h2 : fLen S l2 ≤ nV) : vTotF C S Wd H [] (l1 ++ l2) ≤ ((nR + nV : ℕ) : ℝ≥0∞) * εmax := by
  refine (vTotF_le C S Wd H εmax hF (l1 ++ l2) []).trans ?_
  have : fLen S (l1 ++ l2) = fLen S l1 + fLen S l2 := by simp [fLen, List.map_append, List.sum_append]
  rw [this]
  have hle : ((fLen S l1 + fLen S l2 : ℕ) : ℝ≥0∞) ≤ ((nR + nV : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.add_le_add h1 h2
  gcongr

end Bv

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture for the top premise**: a block segment `[0, 5)` and a top segment starting at `3` both hold at
length `4`, so `htop` (`hi a ≤ lo t`) is needed. -/
theorem fx_top_fail : (0 ≤ 4 ∧ 4 < 5) ∧ 3 ≤ 4 ∧ ¬ (5 ≤ 3) := by decide

/-- The top premise met: `[0, 5)` and `[5, ∞)` are disjoint at every length. -/
theorem fx_top_ok (n : ℕ) : ¬ ((0 ≤ n ∧ n < 5) ∧ 5 ≤ n) := by omega

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ n : ℕ, ¬ ((0 ≤ n ∧ n < 5) ∧ 5 ≤ n)
  honestAccepts _ := (0 ≤ 4 ∧ 4 < 5) ∧ 3 ≤ 4 ∧ ¬ (5 ≤ 3)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fx_top_ok, fx_top_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2
