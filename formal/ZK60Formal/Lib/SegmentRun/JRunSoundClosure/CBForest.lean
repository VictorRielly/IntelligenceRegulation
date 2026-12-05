/-
D102 step 7, J7 closure B, item 4 (the coordinator's 10:50:00Z confirmation of option (a) on the shared tower root
`c_T`): **`RunFS`'s per-root sum `hF` over J's 213 windows by a counting lemma, no new premise**.

FINDING 8 (a) puts the stage windows and every block's run-chain windows (bind, `M`, slots, relation, LogUp, IO) on
the ONE run root `c_R`; every block's first- and later-rung windows sit on the ONE tower root `c_T` (the item-4
finding). `RunFS.eF` sums the errors of every window on a step's root whose range holds; with caps:

* `onT` (the tower kinds), **`rtJ cR cT`** (J's root assignment on `CBBind.JWin5`), `sumR` / `sumT` (the run root's
  and the tower root's cap sums);
* **`root_sum_le`**: on every root the windows' caps sum to at most `max (sumR ε) (sumT ε)` (`cR ≠ cT`);
* **`hF_J`**: `RunFS` / `WinRun`'s `hF` at `εmax := max (sumR ε) (sumT ε)` for every window family whose roots are
  `rtJ cR cT` and whose errors are capped by `ε` (`WinF.hF_of_root`);
* `capJ` (caps by kind: stage caps, block caps the same for every block), `univ_JBW8`, **`sumR_capJ`**
  (`= Σ_stage + 26·(cap bind + cap M + cap Sc + cap Rel + cap Lk + cap IO)`), **`sumT_capJ`**
  (`= 26·(cap first + cap later)`): the counting at J (both roots carry every block's windows: the factor `26` on
  `c_T` of the item-4 finding (a) and, as reported in FINDING 9, on the run root's block kinds);
* ruling (b) on FINDING 9 (11:05:30Z): **`eF_seg_le`** (generic: windows on a root in SEGMENTS whose ranges never hold
  together for different segments, plus unsegmented windows: a step is charged at most the unsegmented caps plus the
  LARGEST segment's), `hdis_of_ranges` (disjointness from item intervals `[lo a, hi a)`, e.g. `CBBRB.bRB_range`),
  `sgJ` (J's run-root segments: block `k`'s `M`, slots, relation, LogUp, IO; OUT-C's two windows; unsegmented: the
  census, IN-C's windows, the bind windows (option (b2)) and the rungs), `sumRB`, **`hF_JB`** (`hF` at
  `max (sumRB ε) (sumT ε)`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at unit caps the run root's sum is `5 + 26·6 = 161` and the tower
root's `26·2 = 52`, and `root_sum_le` holds on both roots (`fxR_le`); failure fixture `fx_merged`: if the two roots
coincide (`cR = cT`, the premise dropped) the one root carries all `213` unit caps, more than `max 161 52`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBBind
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinF

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest

open ZK60.J (blocks)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins eF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinF (hF_of_root)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open scoped ENNReal
open Finset

/-! ## 1. The root assignment and the per-root sums -/

section Roots

/-- **The tower kinds**: the first and later rungs (on `c_T`); every other kind is a run-chain kind. -/
def onT : JBW8 → Bool
  | .first => true
  | .later => true
  | _ => false

/-- **J's root assignment**: stage windows and run-chain kinds on the run root `cR`, the rungs on the tower root
`cT`. -/
def rtJ {ι : Type} (cR cT : ι) : JWin5 → ι
  | .inl _ => cR
  | .inr p => if onT p.2 then cT else cR

/-- **The run root's cap sum.** -/
noncomputable def sumR (ε : JWin5 → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ s, ε (.inl s) + ∑ k, ∑ j, if onT j then 0 else ε (.inr (k, j))

/-- **The tower root's cap sum.** -/
noncomputable def sumT (ε : JWin5 → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ k, ∑ j, if onT j then ε (.inr (k, j)) else 0

/-- **On every root the windows' caps sum to at most `max (sumR ε) (sumT ε)`.** -/
theorem root_sum_le {ι : Type} [DecidableEq ι] (cR cT : ι) (hRT : cR ≠ cT) (ε : JWin5 → ℝ≥0∞) (c : ι) :
    ∑ w ∈ univ.filter (fun w => rtJ cR cT w = c), ε w ≤ max (sumR ε) (sumT ε) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  by_cases hR : cR = c
  · subst hR
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    unfold sumR
    congr 1
    · exact sum_congr rfl (fun s _ => by simp [rtJ])
    · refine sum_congr rfl (fun k _ => sum_congr rfl (fun j _ => ?_))
      cases h : onT j <;> simp [rtJ, h, Ne.symm hRT]
  · by_cases hT : cT = c
    · subst hT
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      unfold sumT
      rw [sum_eq_zero (fun s _ => by simp [rtJ, hR]), zero_add]
      refine sum_congr rfl (fun k _ => sum_congr rfl (fun j _ => ?_))
      cases h : onT j <;> simp [rtJ, h, hR]
    · refine le_trans (le_of_eq ?_) zero_le
      rw [sum_eq_zero (fun s _ => by simp [rtJ, hR]), zero_add]
      exact sum_eq_zero (fun k _ => sum_eq_zero (fun j _ => by cases h : onT j <;> simp [rtJ, h, hR, hT]))

/-- **`hF` OVER J'S WINDOWS**: for a window family on `rtJ cR cT` with errors capped by `ε`, every traced step is
charged at most `max (sumR ε) (sumT ε)`. -/
theorem hF_J {ι It Q D α : Type} [DecidableEq ι] (Wd : Wins JWin5 ι It Q D α) (cR cT : ι) (hRT : cR ≠ cT)
    (hroot : ∀ w, Wd.root w = rtJ cR cT w) (ε : JWin5 → ℝ≥0∞) (he : ∀ w τ it, Wd.e w τ it ≤ ε w) :
    ∀ c τ it, eF Wd c τ it ≤ max (sumR ε) (sumT ε) := by
  refine hF_of_root Wd ε he _ (fun c => ?_)
  have e : univ.filter (fun w => Wd.root w = c) = univ.filter (fun w => rtJ cR cT w = c) := by
    ext w
    simp [hroot]
  rw [e]
  exact root_sum_le cR cT hRT ε c

end Roots

/-! ## 2. The counting at J -/

section Count

/-- **J's caps by kind**: stage caps `εS`, block caps `cap` (the same for every block). -/
def capJ (εS : JStW4 → ℝ≥0∞) (cap : JBW8 → ℝ≥0∞) : JWin5 → ℝ≥0∞
  | .inl s => εS s
  | .inr p => cap p.2

theorem univ_JBW8 : (univ : Finset JBW8) = {.first, .bind, .later, .m, .sc, .rel, .lk, .io} := by decide

theorem sum_run_kinds (cap : JBW8 → ℝ≥0∞) :
    (∑ j, if onT j then 0 else cap j) = cap .bind + cap .m + cap .sc + cap .rel + cap .lk + cap .io := by
  rw [univ_JBW8]
  simp [onT]
  ring

theorem sum_tower_kinds (cap : JBW8 → ℝ≥0∞) :
    (∑ j, if onT j then cap j else 0) = cap .first + cap .later := by
  rw [univ_JBW8]
  simp [onT]

/-- **The run root's sum at J**: the stage caps and `26` copies of a block's run-chain caps. -/
theorem sumR_capJ (εS : JStW4 → ℝ≥0∞) (cap : JBW8 → ℝ≥0∞) :
    sumR (capJ εS cap) = ∑ s, εS s
      + (blocks : ℝ≥0∞) * (cap .bind + cap .m + cap .sc + cap .rel + cap .lk + cap .io) := by
  unfold sumR
  have h : ∀ k : Fin blocks, (∑ j, if onT j then 0 else capJ εS cap (.inr (k, j)))
      = cap .bind + cap .m + cap .sc + cap .rel + cap .lk + cap .io := fun k => sum_run_kinds cap
  rw [sum_congr rfl (fun k _ => h k), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

/-- **The tower root's sum at J**: `26` copies of a block's first- and later-rung caps (the item-4 finding's
factor). -/
theorem sumT_capJ (εS : JStW4 → ℝ≥0∞) (cap : JBW8 → ℝ≥0∞) :
    sumT (capJ εS cap) = (blocks : ℝ≥0∞) * (cap .first + cap .later) := by
  unfold sumT
  have h : ∀ k : Fin blocks, (∑ j, if onT j then capJ εS cap (.inr (k, j)) else 0) = cap .first + cap .later :=
    fun k => sum_tower_kinds cap
  rw [sum_congr rfl (fun k _ => h k), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Count

/-! ## 3. Disjoint segments on the run root (the coordinator's 11:05:30Z ruling (b) on FINDING 9) -/

section Seg

/-- **`eF` on a root with disjoint segments**: windows with a segment (`sg w = some a`) whose ranges never hold
together for different segments, and windows without one (`none`, counted in full): a traced step on `c` is charged
at most the unsegmented caps plus the largest segment's caps. -/
theorem eF_seg_le {W ι It Q D α Sg : Type} [Fintype W] [Fintype Sg] [DecidableEq ι] [DecidableEq Sg]
    (Wd : Wins W ι It Q D α) (ε : W → ℝ≥0∞) (he : ∀ w τ it, Wd.e w τ it ≤ ε w) (sg : W → Option Sg) (c : ι)
    (τ : List (It × D)) (it : It)
    (hdis : ∀ w w' a b, Wd.root w = c → Wd.root w' = c → sg w = some a → sg w' = some b →
      Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b) :
    eF Wd c τ it ≤ ∑ w ∈ univ.filter (fun w => Wd.root w = c ∧ sg w = none), ε w
      + univ.sup (fun a => ∑ w ∈ univ.filter (fun w => Wd.root w = c ∧ sg w = some a), ε w) := by
  classical
  unfold eF
  rw [← sum_filter_add_sum_filter_not univ (fun w => sg w = none)]
  refine add_le_add ?_ ?_
  · rw [sum_filter, sum_filter]
    refine sum_le_sum (fun w _ => ?_)
    by_cases h1 : sg w = none
    · by_cases h2 : Wd.root w = c ∧ Wd.inW w (τ.map Prod.fst)
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h2.1, h1⟩]
        exact he _ _ _
      · rw [ite_eq_left h1, ite_eq_right h2]
        exact zero_le
    · rw [ite_eq_right h1]
      exact zero_le
  · by_cases hex : ∃ w, Wd.root w = c ∧ Wd.inW w (τ.map Prod.fst) ∧ sg w ≠ none
    · obtain ⟨w0, hr0, hi0, hs0⟩ := hex
      obtain ⟨a0, ha0⟩ := Option.ne_none_iff_exists'.mp hs0
      refine le_trans ?_ (le_sup (f := fun a => ∑ w ∈ univ.filter (fun w => Wd.root w = c ∧ sg w = some a), ε w)
        (mem_univ a0))
      rw [sum_filter, sum_filter]
      refine sum_le_sum (fun w _ => ?_)
      by_cases h1 : sg w = none
      · rw [ite_eq_right (not_not.mpr h1)]
        exact zero_le
      · rw [ite_eq_left h1]
        by_cases h2 : Wd.root w = c ∧ Wd.inW w (τ.map Prod.fst)
        · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h1
          have hab := hdis w w0 a a0 h2.1 hr0 ha ha0 h2.2 hi0
          rw [ite_eq_left h2, ite_eq_left ⟨h2.1, ha.trans (congrArg some hab)⟩]
          exact he _ _ _
        · rw [ite_eq_right h2]
          exact zero_le
    · refine le_trans (le_of_eq (sum_eq_zero (fun w hw => ?_))) zero_le
      have h1 := (mem_filter.mp hw).2
      exact ite_eq_right (fun h2 => hex ⟨w, h2.1, h2.2, h1⟩)

/-- **Disjointness from ranges**: if every segmented window's range lies in its segment's item interval
`[lo a, hi a)` and different segments' intervals are disjoint, segments never hold together. -/
theorem hdis_of_ranges {W ι It Q D α Sg : Type} (Wd : Wins W ι It Q D α) (sg : W → Option Sg) (c : ι)
    (lo hi : Sg → ℕ) (hrg : ∀ w a its, Wd.root w = c → sg w = some a → Wd.inW w its → lo a ≤ its.length ∧
      its.length < hi a)
    (hsep : ∀ a b, a ≠ b → hi a ≤ lo b ∨ hi b ≤ lo a) (its : List It) :
    ∀ w w' a b, Wd.root w = c → Wd.root w' = c → sg w = some a → sg w' = some b → Wd.inW w its →
      Wd.inW w' its → a = b := by
  intro w w' a b hr hr' ha hb hi hi'
  by_contra hne
  have h1 := hrg w a its hr ha hi
  have h2 := hrg w' b its hr' hb hi'
  rcases hsep a b hne with h | h <;> omega

/-- **J's run-root segments** (ruling (b)): block `k`'s run-chain kinds `M`, slots, relation, LogUp, IO (segment
`inl k`), OUT-C's two windows (segment `inr ()`); unsegmented: the census, IN-C's windows, every block's bind window
(`26·ε_bind`, the ruling's option (b2)) and the tower kinds (on `c_T`). -/
def sgJ : JWin5 → Option (Fin blocks ⊕ Unit)
  | .inl .outLk => some (.inr ())
  | .inl .outSd => some (.inr ())
  | .inl _ => none
  | .inr (k, .m) => some (.inl k)
  | .inr (k, .sc) => some (.inl k)
  | .inr (k, .rel) => some (.inl k)
  | .inr (k, .lk) => some (.inl k)
  | .inr (k, .io) => some (.inl k)
  | .inr _ => none

/-- **The run root's bound under ruling (b)**: the unsegmented caps on `cR` plus the largest segment's. -/
noncomputable def sumRB (ε : JWin5 → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ w ∈ univ.filter (fun w => rtJ true false w = true ∧ sgJ w = none), ε w
    + univ.sup (fun a => ∑ w ∈ univ.filter (fun w => rtJ true false w = true ∧ sgJ w = some a), ε w)

/-- **`hF` OVER J'S WINDOWS UNDER RULING (b)**: for a window family on `rtJ cR cT` with errors capped by `ε` whose
run-root segments never hold together (`hdis`, e.g. from `hdis_of_ranges` and the bounded ranges), every traced step
is charged at most `max (sumRB ε) (sumT ε)`. -/
theorem hF_JB {ι It Q D α : Type} [DecidableEq ι] (Wd : Wins JWin5 ι It Q D α) (cR cT : ι) (hRT : cR ≠ cT)
    (hroot : ∀ w, Wd.root w = rtJ cR cT w) (ε : JWin5 → ℝ≥0∞) (he : ∀ w τ it, Wd.e w τ it ≤ ε w)
    (hdis : ∀ (τ : List (It × D)) w w' a b, Wd.root w = cR → Wd.root w' = cR → sgJ w = some a →
      sgJ w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b) :
    ∀ c τ it, eF Wd c τ it ≤ max (sumRB ε) (sumT ε) := by
  intro c τ it
  have hrt : ∀ w, (rtJ cR cT w = cR) ↔ (rtJ true false w = true) := by
    intro w
    rcases w with s | ⟨k, j⟩
    · simp [rtJ]
    · cases h : onT j <;> simp [rtJ, h, Ne.symm hRT]
  by_cases hR : c = cR
  · subst hR
    refine le_trans (eF_seg_le Wd ε he sgJ c τ it (hdis τ)) (le_trans (le_of_eq ?_) (le_max_left _ _))
    unfold sumRB
    congr 1
    · refine sum_congr ?_ (fun _ _ => rfl)
      ext w
      simp only [mem_filter, mem_univ, true_and, hroot, hrt]
    · refine congrArg (univ.sup ·) (funext fun a => sum_congr ?_ (fun _ _ => rfl))
      ext w
      simp only [mem_filter, mem_univ, true_and, hroot, hrt]
  · refine le_trans (WinF.eF_le_root Wd ε he c τ it) ?_
    have e : univ.filter (fun w => Wd.root w = c) = univ.filter (fun w => rtJ cR cT w = c) := by
      ext w
      simp [hroot]
    rw [e]
    by_cases hT : c = cT
    · subst hT
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
      unfold sumT
      rw [sum_eq_zero (fun s _ => by simp [rtJ, Ne.symm hR]), zero_add]
      refine sum_congr rfl (fun k _ => sum_congr rfl (fun j _ => ?_))
      cases h : onT j <;> simp [rtJ, h, Ne.symm hR]
    · refine le_trans (le_of_eq (sum_eq_zero (fun w hw => ?_))) zero_le
      exfalso
      have hw' := (mem_filter.mp hw).2
      rcases w with s | ⟨k, j⟩
      · exact hR (by simpa [rtJ] using hw'.symm)
      · cases h : onT j <;> simp [rtJ, h] at hw' <;> [exact hR hw'.symm; exact hT hw'.symm]

end Seg

/-! ## Non-vacuity -/

section NonVac

/-- Unit caps. -/
def fxCap : JWin5 → ℝ≥0∞ := capJ (fun _ => 1) (fun _ => 1)

theorem fx_stage : (∑ _s : JStW4, (1 : ℝ≥0∞)) = 5 := by
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  rfl

theorem fx_sumR : sumR fxCap = 161 := by
  unfold fxCap
  rw [sumR_capJ, fx_stage]
  norm_num [blocks]

theorem fx_sumT : sumT fxCap = 52 := by
  unfold fxCap
  rw [sumT_capJ]
  norm_num [blocks]

theorem fx_max : max (sumR fxCap) (sumT fxCap) = 161 := by
  rw [fx_sumR, fx_sumT]
  exact max_eq_left (by norm_num)

/-- **`root_sum_le` on both roots** at unit caps (`true` the run root, `false` the tower root). -/
theorem fxR_le (c : Bool) : ∑ w ∈ univ.filter (fun w => rtJ true false w = c), fxCap w ≤ 161 := by
  rw [← fx_max]
  exact root_sum_le true false (by decide) fxCap c

/-- **Failure fixture**: with ONE root for both (`cR = cT`) that root carries all `213` unit caps. -/
theorem fx_merged : ∑ w ∈ univ.filter (fun w => rtJ () () w = ()), fxCap w = 213 := by
  have e : univ.filter (fun w : JWin5 => rtJ () () w = ()) = univ := by
    ext w
    simp
  rw [e]
  have h1 : ∀ w ∈ (univ : Finset JWin5), fxCap w = 1 := by
    intro w _
    rcases w with s | ⟨k, j⟩ <;> rfl
  rw [sum_congr rfl h1, sum_const, card_univ, CBBind.jwin5_card, nsmul_eq_mul, mul_one]
  rfl

/-- The component's non-vacuity (gate convention): at unit caps on two distinct roots each root's sum is at most
`max 161 52 = 161`; on one merged root the sum is `213 > 161`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises c := ∑ w ∈ univ.filter (fun w => rtJ true false w = c), fxCap w ≤ max (sumR fxCap) (sumT fxCap)
  honestAccepts _ := ¬ (∑ w ∈ univ.filter (fun w => rtJ () () w = ()), fxCap w ≤ max (sumR fxCap) (sumT fxCap))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(true : Bool), root_sum_le true false (by decide) fxCap true,
    show ¬ (∑ w ∈ univ.filter (fun w => rtJ () () w = ()), fxCap w ≤ max (sumR fxCap) (sumT fxCap)) by
      rw [fx_merged, fx_max]; norm_num⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest
