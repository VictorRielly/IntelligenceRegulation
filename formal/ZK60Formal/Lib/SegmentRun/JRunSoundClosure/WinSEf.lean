/-
D108, the S bundle's shared window system (one owner, the J7 instance lane), piece 2: **the tower root's per-item
errors `eFst`, `eLat` and the bundle's `heFst`, `heLat`.**

`BundleSG.J7DataTQS` charges the tower chain `c_T` (one fresh chain per block, all on the root `cT`) through two
functions `eFst`, `eLat` that dominate, item by item, every block's `.first` (resp. `.later`) window error. Here:

* **`eFstS Wd := CBSegL.eTBlock Wd .first`**, **`eLatS Wd := CBSegL.eTBlock Wd .later`** (the supremum over the 26
  blocks of the window's error where the reading is inside it, `0` elsewhere: the tower half of `CBSegL.eSupJ`);
* **`heFst_S`**, **`heLat_S`**: the bundle's `heFst` / `heLat`, for every window family `Wd` (no premise);
* `eSupJ_cT`: on `cT ≠ cR` the combined `CBSegL.eSupJ` is `eFstS + eLatS` (the form `CBSegL.hBRL_J_CT` charges).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a fixture family whose every `.first` window holds every reading with
error `1/2`, `eFstS` is `1/2` (`fx_first`), not `0`; failure control `fx_off`: when no window holds the reading the
supremum is `0` (the window guard is read). No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBSegL
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinSEf

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5 JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (eTBlock eSupJ)
open scoped ENNReal

section Err

variable {ι It Q D α : Type}

/-- **`eFst`**: every block's `.first` window error, where the reading is inside it. -/
noncomputable def eFstS (Wd : Wins JWin5 ι It Q D α) : List (It × D) → It → ℝ≥0∞ := eTBlock Wd .first

/-- **`eLat`**: every block's `.later` window error, where the reading is inside it. -/
noncomputable def eLatS (Wd : Wins JWin5 ι It Q D α) : List (It × D) → It → ℝ≥0∞ := eTBlock Wd .later

variable (Wd : Wins JWin5 ι It Q D α)

open Classical in
/-- **`heFst`**. -/
theorem heFst_S : ∀ (k : Fin ZK60.J.blocks) τ it,
    (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFstS Wd τ it :=
  fun k τ it => Finset.le_sup (f := fun k : Fin ZK60.J.blocks =>
    if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) (Finset.mem_univ k)

open Classical in
/-- **`heLat`**. -/
theorem heLat_S : ∀ (k : Fin ZK60.J.blocks) τ it,
    (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLatS Wd τ it :=
  fun k τ it => Finset.le_sup (f := fun k : Fin ZK60.J.blocks =>
    if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) (Finset.mem_univ k)

/-- On the tower root the combined supremum is `eFstS + eLatS`. -/
theorem eSupJ_cT [DecidableEq ι] (cR cT : ι) (hRT : cR ≠ cT) (τ : List (It × D)) (it : It) :
    eSupJ Wd cR cT cT τ it = eFstS Wd τ it + eLatS Wd τ it := by
  unfold eSupJ
  rw [ite_cond_eq_false _ _ (eq_false (Ne.symm hRT)), ite_cond_eq_true _ _ (eq_true rfl)]
  rfl

end Err

/-! ## Non-vacuity -/

section NonVac

/-- A fixture family: every window holds every reading, with error `1/2`. -/
noncomputable def fxWd (h : Bool) : Wins JWin5 Unit Unit Unit Unit Unit where
  root _ := ()
  inW _ _ := h = true
  St _ _ _ := False
  s _ := 0
  heads _ _ := []
  e _ _ _ := (2⁻¹ : ℝ≥0∞)

open Classical in
/-- **Witness**: `eFstS` of the fixture is `1/2`. -/
theorem fx_first : eFstS (fxWd true) [] () = 2⁻¹ := by
  apply le_antisymm
  · unfold eFstS eTBlock
    refine Finset.sup_le fun k _ => ?_
    split_ifs
    · exact le_rfl
    · exact zero_le
  · refine le_trans (le_of_eq ?_) (heFst_S (fxWd true) ⟨0, by decide⟩ [] ())
    split_ifs with h
    · rfl
    · exact absurd rfl h

open Classical in
/-- **Failure control**: when no window holds the reading, the supremum is `0`. -/
theorem fx_off : eFstS (fxWd false) [] () = 0 := by
  unfold eFstS eTBlock
  refine le_antisymm (Finset.sup_le fun k _ => ?_) zero_le
  split_ifs with h
  · exact absurd h Bool.false_ne_true
  · exact le_rfl

/-- The component's non-vacuity (gate convention): `fx_first`; failure control `fx_off`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := eFstS (fxWd false) [] () = 0
  honestAccepts _ := eFstS (fxWd true) [] () = 2⁻¹

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fx_off, fx_first⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinSEf
