/-
D102 step 7, J7 closure B (the coordinator's 12:48:33Z ruling on FINDING 15, with the bind-window correction): **every
block's bind window is bounded to its block's segment on the run root**, so the run root's cap sum carries no
`26·ε_bind` term (the FINDING 9 (b2) allowance is withdrawn).

The bind window sits on the run ROOT `c_R` (not on `c_T`). Its range was `csIn sEnt` (unbounded above), so at a step
in a later block's region all 26 bind windows were charged. Here:

* the family-wide upper bound on ranges: `bndW Wd ub` (window `w`'s range intersected with `|its| < e` when
  `ub w = some e`), `bndW_inW`, `bndW_lt`, **`evWin_bndW`** (the window event does not read ranges, `Iff.rfl`, so
  every gated cover ports unchanged), **`winOK_bndW`** (`CBWd.WinOK` survives the bound when the window's heads carry
  fewer than `e` items: the coverage on the bounded range from the heads bound `hh`), `rg_bndW` (the bounded range fact
  for `CBFor2.hdis_of_ranges_top`);
* the generic per-root segmented sum: `sumSg rt sg ε c` (the unsegmented caps on root `c` plus the largest segment's),
  **`eF_sumSg`** (`CBForest.eF_seg_le` with the roots given by a fixed assignment);
* at J: **`sgJB`** (block `k`'s run-root kinds, the bind window INCLUDED, in segment `inl k`; OUT-C's two windows in
  `inr ()`; unsegmented: the census and IN-C's two windows; the tower kinds on `c_T`, unsegmented),
  **`sumSg_cR_le`** (the run root: `census + inLk + inSd + max (bind + M + Sc + Rel + Lk + IO, outLk + outSd)`, no
  factor `26` on any term), `sumSg_cT_le` (the tower root: `CBForest.sumT`, i.e. `26·(first + later)`, see the
  coordination entry on the block marker), `sumSg_other` (`0` on any other root), **`hF_JS`** (`RunFS`'s `hF` at
  `max (sumSg .. cR) (sumSg .. cT)` from disjointness on the run root alone).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a one-window fixture with bound `2` the bounded range holds at a
one-item prefix (`fxBnd_in`); failure fixture `fxBnd_out`: it fails at a two-item prefix where the unbounded range
holds, so the bound is load-bearing. At unit caps the run root's segmented sum is at most `3 + 6 = 9`
(`fx_sumSg_cR`), against `CBForest.sumRB`'s `3 + 26 + 5 = 34` with the bind windows unsegmented. No new probability
bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBPfx
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBForest
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBFor2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg

open ZK60 ZK60.Sound
open ZK60.J (blocks)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins eF ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ onT capJ sumT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open scoped ENNReal
open Finset

/-! ## 1. Upper bounds on ranges, family-wide -/

section Bnd

variable {W ι It Q D α : Type}

/-- **Window ranges bounded above**: window `w`'s range intersected with `|its| < e` when `ub w = some e`. -/
def bndW (Wd : Wins W ι It Q D α) (ub : W → Option ℕ) : Wins W ι It Q D α :=
  { Wd with inW := fun w its => Wd.inW w its ∧ ∀ e, ub w = some e → its.length < e }

theorem bndW_inW (Wd : Wins W ι It Q D α) (ub : W → Option ℕ) (w : W) (its : List It)
    (h : (bndW Wd ub).inW w its) : Wd.inW w its :=
  h.1

theorem bndW_lt (Wd : Wins W ι It Q D α) (ub : W → Option ℕ) (w : W) (its : List It) (e : ℕ)
    (h : (bndW Wd ub).inW w its) (hu : ub w = some e) : its.length < e :=
  h.2 e hu

/-- **The window event does not read ranges.** -/
theorem evWin_bndW (C : ChainEncF ι It Q D) (Stp : Steps It) (Wd : Wins W ι It Q D α) (ub : W → Option ℕ)
    (A : OC Q D α) (chs : α → List (ι × List It)) (v : W) (G : Q → D) :
    evWin C Stp (bndW Wd ub) A chs v G ↔ evWin C Stp Wd A chs v G :=
  Iff.rfl

/-- **`WinOK` survives the bound** when the window's heads carry fewer than `e` items. -/
theorem winOK_bndW [Fintype D] [Nonempty D] (C : ChainEncF ι It Q D) (Stp : Steps It) (Wd : Wins W ι It Q D α)
    (ub : W → Option ℕ) (w : W) (εw : ℝ≥0∞) (nw : ℕ) (hok : WinOK C Stp Wd εw nw w)
    (hub : ∀ e, ub w = some e → nw < e) : WinOK C Stp (bndW Wd ub) εw nw w where
  round := fun P τ it hin hbd hns => hok.round P τ it hin.1 hbd hns
  stab := fun H P P' τ qs hc hin hq hpre hans => hok.stab H P P' τ qs hc hin.1 hq hpre hans
  cov := fun o pre it post h hs => by
    refine ⟨hok.cov o pre it post h hs, fun e he => lt_of_le_of_lt ?_ (hub e he)⟩
    refine le_trans ?_ (hok.hh o)
    have h' : Wd.heads w o = pre ++ it :: post := h
    rw [h', List.flatMap_append, List.length_append]
    exact Nat.le_add_right _ _
  e := hok.e
  hh := hok.hh

/-- **The bounded range fact**: a lower bound from the unbounded range and the upper bound `e`. -/
theorem rg_bndW (Wd : Wins W ι It Q D α) (ub : W → Option ℕ) (w : W) (lo e : ℕ) (hu : ub w = some e)
    (hlo : ∀ its, Wd.inW w its → lo ≤ its.length) (its : List It) (h : (bndW Wd ub).inW w its) :
    lo ≤ its.length ∧ its.length < e :=
  ⟨hlo its h.1, h.2 e hu⟩

end Bnd

/-! ## 2. The per-root segmented sum -/

section Sum

variable {W ι It Q D α Sg : Type} [Fintype W] [Fintype Sg] [DecidableEq ι] [DecidableEq Sg]

/-- **The segmented cap sum on root `c`**: the unsegmented caps plus the largest segment's caps. -/
noncomputable def sumSg (rt : W → ι) (sg : W → Option Sg) (ε : W → ℝ≥0∞) (c : ι) : ℝ≥0∞ :=
  ∑ w ∈ univ.filter (fun w => rt w = c ∧ sg w = none), ε w
    + univ.sup (fun a => ∑ w ∈ univ.filter (fun w => rt w = c ∧ sg w = some a), ε w)

/-- **`eF` under a fixed root assignment and disjoint segments.** -/
theorem eF_sumSg (Wd : Wins W ι It Q D α) (rt : W → ι) (hroot : ∀ w, Wd.root w = rt w) (ε : W → ℝ≥0∞)
    (he : ∀ w τ it, Wd.e w τ it ≤ ε w) (sg : W → Option Sg) (c : ι) (τ : List (It × D)) (it : It)
    (hdis : ∀ w w' a b, Wd.root w = c → Wd.root w' = c → sg w = some a → sg w' = some b →
      Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b) :
    eF Wd c τ it ≤ sumSg rt sg ε c := by
  refine le_trans (CBForest.eF_seg_le Wd ε he sg c τ it hdis) (le_of_eq ?_)
  unfold sumSg
  congr 1
  · exact sum_congr (filter_congr (fun w _ => by rw [hroot])) (fun _ _ => rfl)
  · exact congrArg (univ.sup ·) (funext fun a => sum_congr (filter_congr (fun w _ => by rw [hroot]))
      (fun _ _ => rfl))

end Sum

/-! ## 3. J's segments with the bind windows in their blocks' segments -/

section J

/-- **J's run-root segments with the bind bounded**: block `k`'s run-root kinds (bind, `M`, slots, relation, LogUp,
IO) in `inl k`, OUT-C's two windows in `inr ()`; unsegmented: the census, IN-C's two windows, the tower kinds. -/
def sgJB : JWin5 → Option (Fin blocks ⊕ Unit)
  | .inl .outLk => some (.inr ())
  | .inl .outSd => some (.inr ())
  | .inl _ => none
  | .inr (k, j) => if onT j then none else some (.inl k)

theorem univ_JStW4 : (univ : Finset JStW4) = {.census, .inLk, .inSd, .outLk, .outSd} := by decide

/-- A block's run-root kinds' caps (the bind INCLUDED). -/
theorem sum_run_kinds_cap (cap : JBW8 → ℝ≥0∞) :
    (∑ j, if onT j then 0 else cap j) = cap .bind + cap .m + cap .sc + cap .rel + cap .lk + cap .io :=
  CBForest.sum_run_kinds cap

variable {ι : Type} [DecidableEq ι] (cR cT : ι) (hRT : cR ≠ cT) (εS : JStW4 → ℝ≥0∞) (cap : JBW8 → ℝ≥0∞)
include hRT

/-- The run root's unsegmented caps: the census and IN-C's two windows. -/
theorem sumSg_cR_none : ∑ w ∈ univ.filter (fun w => rtJ cR cT w = cR ∧ sgJB w = none), capJ εS cap w
    = εS .census + εS .inLk + εS .inSd := by
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h2 : ∀ k : Fin blocks, (∑ j : JBW8, if rtJ cR cT (.inr (k, j)) = cR ∧ sgJB (.inr (k, j)) = none
      then capJ εS cap (.inr (k, j)) else 0) = 0 := by
    intro k
    refine sum_eq_zero (fun j _ => ?_)
    cases h : onT j <;> simp [rtJ, sgJB, h, Ne.symm hRT]
  rw [sum_congr rfl (fun k _ => h2 k), sum_const_zero, add_zero, univ_JStW4]
  simp [rtJ, sgJB, capJ, add_assoc]

/-- Block `k`'s segment on the run root: its run-root kinds' caps. -/
theorem sumSg_cR_blk (k : Fin blocks) :
    ∑ w ∈ univ.filter (fun w => rtJ cR cT w = cR ∧ sgJB w = some (.inl k)), capJ εS cap w
      = cap .bind + cap .m + cap .sc + cap .rel + cap .lk + cap .io := by
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : (∑ s : JStW4, if rtJ cR cT (.inl s) = cR ∧ sgJB (.inl s) = some (.inl k)
      then capJ εS cap (.inl s) else 0) = 0 := by
    refine sum_eq_zero (fun s _ => ?_)
    cases s <;> simp [rtJ, sgJB]
  rw [h1, zero_add, ← sum_run_kinds_cap cap]
  rw [sum_eq_single k]
  · refine sum_congr rfl (fun j _ => ?_)
    cases h : onT j <;> simp [rtJ, sgJB, capJ, h, Ne.symm hRT]
  · intro k' _ hk'
    refine sum_eq_zero (fun j _ => ?_)
    cases h : onT j <;> simp [rtJ, sgJB, h, Ne.symm hRT, hk']
  · intro h
    exact absurd (mem_univ k) h

/-- OUT-C's segment on the run root: its two windows' caps. -/
theorem sumSg_cR_out :
    ∑ w ∈ univ.filter (fun w => rtJ cR cT w = cR ∧ sgJB w = some (.inr ())), capJ εS cap w
      = εS .outLk + εS .outSd := by
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h2 : ∀ k : Fin blocks, (∑ j : JBW8, if rtJ cR cT (.inr (k, j)) = cR ∧ sgJB (.inr (k, j)) = some (.inr ())
      then capJ εS cap (.inr (k, j)) else 0) = 0 := by
    intro k
    refine sum_eq_zero (fun j _ => ?_)
    cases h : onT j <;> simp [rtJ, sgJB, h, Ne.symm hRT]
  rw [sum_congr rfl (fun k _ => h2 k), sum_const_zero, add_zero, univ_JStW4]
  simp [rtJ, sgJB, capJ]

/-- **THE RUN ROOT'S SUM WITH THE BIND BOUNDED**: no factor `26` on any term. -/
theorem sumSg_cR_le : sumSg (rtJ cR cT) sgJB (capJ εS cap) cR
    ≤ εS .census + εS .inLk + εS .inSd
      + max (cap .bind + cap .m + cap .sc + cap .rel + cap .lk + cap .io) (εS .outLk + εS .outSd) := by
  unfold sumSg
  rw [sumSg_cR_none cR cT hRT εS cap]
  refine add_le_add le_rfl (Finset.sup_le (fun a _ => ?_))
  rcases a with k | u
  · rw [sumSg_cR_blk cR cT hRT εS cap k]
    exact le_max_left _ _
  · cases u
    rw [sumSg_cR_out cR cT hRT εS cap]
    exact le_max_right _ _

/-- The tower root's sum: every block's first and later windows (`CBForest.sumT`). -/
theorem sumSg_cT_le (ε : JWin5 → ℝ≥0∞) : sumSg (rtJ cR cT) sgJB ε cT ≤ sumT ε := by
  unfold sumSg sumT
  have hs : ∀ a, ∑ w ∈ univ.filter (fun w => rtJ cR cT w = cT ∧ sgJB w = some a), ε w = 0 := by
    intro a
    refine sum_eq_zero (fun w hw => ?_)
    have hw' := (mem_filter.mp hw).2
    exfalso
    rcases w with s | ⟨k, j⟩
    · exact hRT (by simpa [rtJ] using hw'.1)
    · cases h : onT j <;> simp [rtJ, sgJB, h, hRT] at hw'
  rw [show (univ.sup fun a => ∑ w ∈ univ.filter (fun w => rtJ cR cT w = cT ∧ sgJB w = some a), ε w) = 0 from
    le_antisymm (Finset.sup_le (fun a _ => le_of_eq (hs a))) zero_le, add_zero]
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [sum_eq_zero (fun s _ => by simp [rtJ, hRT]), zero_add]
  refine le_of_eq (sum_congr rfl (fun k _ => sum_congr rfl (fun j _ => ?_)))
  cases h : onT j <;> simp [rtJ, sgJB, h]

/-- Any other root carries no window. -/
theorem sumSg_other (ε : JWin5 → ℝ≥0∞) (c : ι) (hR : c ≠ cR) (hT : c ≠ cT) : sumSg (rtJ cR cT) sgJB ε c = 0 := by
  unfold sumSg
  have h0 : ∀ (P : JWin5 → Prop) [DecidablePred P],
      ∑ w ∈ univ.filter (fun w => rtJ cR cT w = c ∧ P w), ε w = 0 := by
    intro P _
    refine sum_eq_zero (fun w hw => ?_)
    exfalso
    have hw' := (mem_filter.mp hw).2.1
    rcases w with s | ⟨k, j⟩
    · exact hR (by simpa [rtJ] using hw'.symm)
    · cases h : onT j <;> simp [rtJ, h] at hw' <;> [exact hR hw'.symm; exact hT hw'.symm]
  rw [h0, zero_add]
  exact le_antisymm (Finset.sup_le (fun a _ => le_of_eq (h0 _))) zero_le

omit hRT in
/-- **`hF` OVER J'S WINDOWS WITH THE BIND BOUNDED**: for a window family on `rtJ cR cT` with errors capped by `ε`
whose run-root segments (`sgJB`) never hold together, every traced step is charged at most
`max (sumSg .. cR) (sumSg .. cT)`. -/
theorem hF_JS {It Q D α : Type} (hRT : cR ≠ cT) (Wd : Wins JWin5 ι It Q D α)
    (hroot : ∀ w, Wd.root w = rtJ cR cT w) (ε : JWin5 → ℝ≥0∞) (he : ∀ w τ it, Wd.e w τ it ≤ ε w)
    (hdis : ∀ (τ : List (It × D)) w w' a b, Wd.root w = cR → Wd.root w' = cR → sgJB w = some a →
      sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b) :
    ∀ c τ it, eF Wd c τ it
      ≤ max (sumSg (rtJ cR cT) sgJB ε cR) (sumSg (rtJ cR cT) sgJB ε cT) := by
  intro c τ it
  by_cases hR : c = cR
  · subst hR
    exact le_trans (eF_sumSg Wd _ hroot ε he sgJB c τ it (hdis τ)) (le_max_left _ _)
  · have hd : ∀ w w' a b, Wd.root w = c → Wd.root w' = c → sgJB w = some a → sgJB w' = some b →
        Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b := by
      intro w w' a b hr _ ha _ _ _
      exfalso
      rw [hroot] at hr
      rcases w with s | ⟨k, j⟩
      · exact hR (by simpa [rtJ] using hr.symm)
      · cases h : onT j <;> simp [rtJ, sgJB, h] at hr ha
        exact hR hr.symm
    refine le_trans (eF_sumSg Wd _ hroot ε he sgJB c τ it hd) ?_
    by_cases hT : c = cT
    · subst hT
      exact le_max_right _ _
    · rw [sumSg_other cR cT hRT ε c hR hT]
      exact zero_le

end J

/-! ## Non-vacuity -/

section NonVac

/-- One window on one root, range `True`, cap `1`, no heads. -/
def fxWd : Wins Unit Unit Unit Unit Unit Unit where
  root _ := ()
  inW _ _ := True
  St _ _ _ := True
  s _ := 0
  heads _ _ := []
  e _ _ _ := 1

/-- **The bounded range holds at a one-item prefix** (bound `2`). -/
theorem fxBnd_in : (bndW fxWd (fun _ => some 2)).inW () [()] :=
  ⟨trivial, fun e he => by cases he; decide⟩

/-- **Failure fixture**: at a two-item prefix the bounded range fails where the unbounded one holds. -/
theorem fxBnd_out : ¬ (bndW fxWd (fun _ => some 2)).inW () [(), ()] ∧ fxWd.inW () [(), ()] :=
  ⟨fun h => absurd (h.2 2 rfl) (by decide), trivial⟩

/-- **At unit caps the run root's segmented sum is at most `9`** (`3` unsegmented, the block segment `6`). -/
theorem fx_sumSg_cR : sumSg (rtJ true false) sgJB CBForest.fxCap true ≤ 9 := by
  refine le_trans (sumSg_cR_le true false (by decide) (fun _ => 1) (fun _ => 1)) (le_of_eq ?_)
  norm_num

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (bndW fxWd (fun _ => some 2)).inW () [()]
  honestAccepts _ := ¬ (bndW fxWd (fun _ => some 2)).inW () [(), ()] ∧ fxWd.inW () [(), ()]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxBnd_in, fxBnd_out⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg
