/-
Route (b1), D110, the all-inputs lift (ruling on finding b1-inadm, option (a)), step 1: **a receipt model shifted by
two front points** (`shift2`).

Given `M : FSModelD Q D X C Out` and two front points `padA x c`, `padB x c` (read neither the values nor the oracle),
`shift2 M padA padB` has the same `k` and `dep`; its point `0` is `padA x c`, its point `1` is `padB x c`, and its
point `i + 2` is `M`'s point `i` at the values `sh2 v` (`v` read from index `2` on, the last two entries `default`).
Its output, visibility and visible-point map are `M`'s at `sh2 v`. So:

* **`shift2_vis_zero`, `shift2_vis_one`**: points `0` and `1` are never visible, at any values;
* **`shift2_chain`**: the shifted model's honest chain, read from index `2` on, is `M`'s honest chain on every index
  `j` with `j + 2 < k` (causality, induction on `j`);
* **`shift2_prove`**: the shifted model's honest prover equals `M`'s whenever `M`'s output reads only the values below
  `k - 2` (`OutLow M`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a three-point model whose output reads value `r`; at `r = 0` (premise
`r + 2 < 3`) the two provers agree at a concrete oracle; failure control (`nonVacuity_discriminates`): at `r = 2`
(output reading a dropped value) they differ.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1DepFS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSShift2

open ZK60.ZKW16
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.B1DepFS (FSModelD)

section Shift

variable {Q D X C Out : Type} [Inhabited D]

/-- The values read from index `2` on; the last two entries are `default`. -/
def sh2 {k : ℕ} (v : Fin k → D) : Fin k → D := fun j =>
  if h : j.val + 2 < k then v ⟨j.val + 2, h⟩ else default

theorem sh2_of_lt {k : ℕ} (v : Fin k → D) (j : Fin k) (h : j.val + 2 < k) : sh2 v j = v ⟨j.val + 2, h⟩ := by
  unfold sh2; rw [dite_eq_left h]

/-- The shifted points: `padA`, `padB`, then `M`'s points at `sh2 v`. -/
def ptsS (M : FSModelD Q D X C Out) (padA padB : X → C → Q) (x : X) (c : C) (H : Q → D)
    (v : Fin M.k → D) (i : Fin M.k) : Q :=
  if i.val = 0 then padA x c
  else if i.val = 1 then padB x c
  else M.pts x c H (sh2 v) ⟨i.val - 2, by have := i.isLt; omega⟩

theorem ptsS_ge (M : FSModelD Q D X C Out) (padA padB : X → C → Q) (x : X) (c : C) (H : Q → D)
    (v : Fin M.k → D) (i : Fin M.k) (hi : 2 ≤ i.val) :
    ptsS M padA padB x c H v i = M.pts x c H (sh2 v) ⟨i.val - 2, by have := i.isLt; omega⟩ := by
  unfold ptsS
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem ptsS_causal (M : FSModelD Q D X C Out) (padA padB : X → C → Q) (x : X) (c : C) (H : Q → D) :
    Causal (ptsS M padA padB x c H) := by
  intro v v' i hvv
  by_cases h0 : i.val = 0
  · unfold ptsS; rw [ite_eq_left h0, ite_eq_left h0]
  by_cases h1 : i.val = 1
  · unfold ptsS; rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1]
  rw [ptsS_ge M padA padB x c H v i (by omega), ptsS_ge M padA padB x c H v' i (by omega)]
  refine M.causal x c H (sh2 v) (sh2 v') _ (fun j hj => ?_)
  have hj' : j.val < i.val - 2 := hj
  unfold sh2
  by_cases hk : j.val + 2 < M.k
  · rw [dite_eq_left hk, dite_eq_left hk]
    exact hvv ⟨j.val + 2, hk⟩ (show j.val + 2 < i.val by omega)
  · rw [dite_eq_right hk, dite_eq_right hk]

/-- **The model shifted by two front points.** -/
def shift2 (M : FSModelD Q D X C Out) (padA padB : X → C → Q) : FSModelD Q D X C Out where
  k := M.k
  dep := M.dep
  pts := ptsS M padA padB
  out x c v := M.out x c (sh2 v)
  vis v i := 2 ≤ i.val ∧ M.vis (sh2 v) ⟨i.val - 2, by have := i.isLt; omega⟩
  vp o H v i := M.vp o H (sh2 v) ⟨i.val - 2, by have := i.isLt; omega⟩
  causal x c H := ptsS_causal M padA padB x c H
  dep_sep := M.dep_sep
  sep x c H H' v h := by
    funext i
    by_cases h0 : i.val = 0
    · unfold ptsS; rw [ite_eq_left h0, ite_eq_left h0]
    by_cases h1 : i.val = 1
    · unfold ptsS; rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1]
    rw [ptsS_ge M padA padB x c H v i (by omega), ptsS_ge M padA padB x c H' v i (by omega),
      M.sep x c H H' (sh2 v) h]
  vis_pts x c H v i h := by
    show ptsS M padA padB x c H v i = _
    rw [ptsS_ge M padA padB x c H v i h.1]
    exact M.vis_pts x c H (sh2 v) _ h.2

theorem shift2_vis_zero (M : FSModelD Q D X C Out) (padA padB : X → C → Q) (v : Fin M.k → D)
    (i : Fin (shift2 M padA padB).k) (hi : i.val = 0) : ¬ (shift2 M padA padB).vis v i := by
  intro h; have := h.1; omega

theorem shift2_vis_one (M : FSModelD Q D X C Out) (padA padB : X → C → Q) (v : Fin M.k → D)
    (i : Fin (shift2 M padA padB).k) (hi : i.val = 1) : ¬ (shift2 M padA padB).vis v i := by
  intro h; have := h.1; omega

theorem shift2_pts_zero (M : FSModelD Q D X C Out) (padA padB : X → C → Q) (x : X) (c : C) (H : Q → D)
    (v : Fin M.k → D) (i : Fin M.k) (hi : i.val = 0) : (shift2 M padA padB).pts x c H v i = padA x c := by
  show ptsS M padA padB x c H v i = _
  unfold ptsS; rw [ite_eq_left hi]

theorem shift2_pts_one (M : FSModelD Q D X C Out) (padA padB : X → C → Q) (x : X) (c : C) (H : Q → D)
    (v : Fin M.k → D) (i : Fin M.k) (hi : i.val = 1) : (shift2 M padA padB).pts x c H v i = padB x c := by
  show ptsS M padA padB x c H v i = _
  unfold ptsS; rw [ite_eq_right (by omega), ite_eq_left hi]

/-- **The shifted honest chain, read from index `2` on, is `M`'s** on every index `j` with `j + 2 < k`. -/
theorem shift2_chain (M : FSModelD Q D X C Out) (padA padB : X → C → Q) (x : X) (c : C) (H : Q → D) :
    ∀ j : Fin M.k, j.val + 2 < M.k →
      sh2 (chainVals (ptsS M padA padB x c H) H) j = chainVals (M.pts x c H) H j := by
  have key : ∀ n (j : Fin M.k), j.val < n → j.val + 2 < M.k →
      sh2 (chainVals (ptsS M padA padB x c H) H) j = chainVals (M.pts x c H) H j := by
    intro n
    induction n with
    | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
    | succ n ih =>
      intro j hj hk
      rw [sh2_of_lt _ j hk, chainVals_fix (ptsS_causal M padA padB x c H) H,
        chainVals_fix (M.causal x c H) H j,
        ptsS_ge M padA padB x c H _ ⟨j.val + 2, hk⟩ (by dsimp only; omega)]
      have hidx : (⟨j.val + 2 - 2, by omega⟩ : Fin M.k) = j := Fin.ext (by dsimp only; omega)
      rw [hidx]
      congr 1
      exact M.causal x c H _ _ j (fun j' hj' => ih j' (by have : j'.val < j.val := hj'; omega)
        (by have : j'.val < j.val := hj'; omega))
  exact fun j hk => key (j.val + 1) j (Nat.lt_succ_self _) hk

/-- `M`'s output reads only the values below `k - 2`. -/
def OutLow (M : FSModelD Q D X C Out) : Prop :=
  ∀ x c (v v' : Fin M.k → D), (∀ j : Fin M.k, j.val + 2 < M.k → v j = v' j) → M.out x c v = M.out x c v'

/-- **The shifted honest prover is `M`'s** when `M`'s output reads only the values below `k - 2`. -/
theorem shift2_prove [DecidableEq Q] (M : FSModelD Q D X C Out) (padA padB : X → C → Q) (hM : OutLow M)
    (H : Q → D) (x : X) (c : C) : (shift2 M padA padB).prove H x c = M.prove H x c := by
  show M.out x c (sh2 (chainVals (ptsS M padA padB x c H) H)) = M.out x c (chainVals (M.pts x c H) H)
  exact hM x c _ _ (shift2_chain M padA padB x c H)

end Shift

/-! ## Non-vacuity -/

section NonVac

/-- A three-point model on `Q = ℕ`, `D = Bool`: point `i` is `i`, the output reads value `r`. -/
def fxM (r : Fin 3) : FSModelD ℕ Bool Unit Unit Bool where
  k := 3
  dep _ _ _ := ∅
  pts _ _ _ _ i := i.val
  out _ _ v := v r
  vis _ _ := False
  vp _ _ _ i := i.val
  causal _ _ _ _ _ _ _ := rfl
  dep_sep _ _ _ _ _ := rfl
  sep _ _ _ _ _ _ := rfl
  vis_pts _ _ _ _ _ h := h.elim

/-- The oracle answering `true` at `0` and `2` only. -/
def fxH (n : ℕ) : Bool := n == 0 || n == 2

/-- Premise: the output reads a kept value (`r + 2 < 3`); honest: the shifted and original provers agree. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 3
  premises r := r.val + 2 < 3
  honestAccepts r := (shift2 (fxM r) (fun _ _ => 10) (fun _ _ => 11)).prove fxH () () = (fxM r).prove fxH () ()

/-- At `r = 0` the two provers agree at `fxH`. -/
theorem fx_agree :
    (shift2 (fxM 0) (fun _ _ => 10) (fun _ _ => 11)).prove fxH () () = (fxM 0).prove fxH () () := by decide

/-- At `r = 2` they differ. -/
theorem fx_differ :
    (shift2 (fxM 2) (fun _ _ => 10) (fun _ _ => 11)).prove fxH () () ≠ (fxM 2).prove fxH () () := by decide

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : Fin 3), show (0 : ℕ) + 2 < 3 by decide, fx_agree⟩

/-- Failure control: an output reading a dropped value (`r = 2`) breaks the agreement. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts (2 : Fin 3) := fx_differ

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.ZkSShift2
