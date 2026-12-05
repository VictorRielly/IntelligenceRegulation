/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W6: **a window's event read under one width
rule on a prefix carries to another width rule on any extension, once the readers are complete** (the event transfer
of Finding 2's option (1): the Sc / define-draw / LogUp events are proved on a `W1` chain of `opItems`; the forest
reads block `k`'s whole chain, with `M`'s wide steps after the slots, under `pr.W`).

The two rules agree on the prefix `τ₁` (`WinAg.WAgree`); the extension `τ₂` may disagree (e.g. `M`'s row coefficients
at `cM + 1`). A reader that has read all its rounds by the end of `τ₁` is frozen (`foldl_cRdStep_frozen`), so `τ₂`
does not change it under either rule:

* **`cRd_agree_frozen`**: complete at `τ₁` under `W'` and agreement on `τ₁` give the same reading of `τ₁ ++ τ₂` under
  `W` and `W'`;
* **`cRd_complete_of_absorb`**: a reading that survives one more absorb whose label is no round's label is complete
  (the way to get completeness from an aliveness statement that allows trailing operations, as `slot_alive` does);
* **`rdAlive_ext`**: alive under `W'` at `τ₁`, complete, window inside `τ₁`: alive under `W` at `τ₁ ++ τ₂`;
* **`allSt_ext`**: the same for a schedule (every sub-protocol's window inside `τ₁`, every reader complete);
* **`everSt_ext`**: a sub-protocol doomed at its window under `W'` (`WinCs.csW_end`'s premise, its window inside
  `τ₁`), agreement on `τ₁`, and every sub-protocol alive under `W` at `τ₁ ++ τ₂`: escaped under `W` at `τ₁ ++ τ₂`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `WinCs.c1` (window at `1`, one round of one squeeze, alive iff its
digest is `0`) under `fzW` (width `2` at counter `5`, else `1`) against `WinCs.w1`; prefix `fzT1 = [(squeeze 0, 0),
(squeeze 1, 0)]`, extension `fzT2 = [(squeeze 5, 0)]`, on which `fzW` and `w1` DISAGREE: agreement on `fzT1`
(`fz_agree`), `c1` complete and alive there (`fz_complete`, `fz_alive`), so `everSt fzW [c1] (fzT1 ++ fzT2)` (`fz_ever`,
by `allSt_ext` and `everSt_ext`). Failure fixture (completeness is needed): at the INCOMPLETE prefix `[(squeeze 0, 0)]`
the same extension is read alive under `w1` (`fz_fail_w1`) and dead under `fzW` (`fz_fail_W`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinAg
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCs

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinFz

open ZK60.Sound
open ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open scoped ENNReal

/-! ## 1. Frozen readers -/

section Frozen

variable {D : Type}

/-- **A complete reading is the same under two rules that agree before it completes.** -/
theorem cRd_agree_frozen (R : Rounds) (W W' : UInt64 → ℕ) (τ₁ τ₂ : List (TItem × D)) (h : WAgree W W' τ₁)
    {ptr : List (List UInt8 × List D)} {pm : Option (List UInt8)} {ds : List D}
    (hc : cRd R W' τ₁ = some (ptr, pm, ds)) (hn : R.n ≤ ptr.length) :
    cRd R W (τ₁ ++ τ₂) = cRd R W' (τ₁ ++ τ₂) := by
  have hc' : cRd R W τ₁ = some (ptr, pm, ds) := (cRd_agree R W W' τ₁ h).trans hc
  unfold cRd at hc hc' ⊢
  rw [List.foldl_append, List.foldl_append, hc, hc', foldl_cRdStep_frozen R W hn, foldl_cRdStep_frozen R W' hn]

/-- **A reading that survives an absorb under no round's label is complete.** -/
theorem cRd_complete_of_absorb (R : Rounds) (W : UInt64 → ℕ) (τ : List (TItem × D)) (l x : List UInt8) (d : D)
    (hl : ∀ i, l ≠ R.lab i) (h : cRd R W (τ ++ [(.absorb l x, d)]) ≠ none) :
    ∃ ptr pm ds, cRd R W τ = some (ptr, pm, ds) ∧ R.n ≤ ptr.length := by
  unfold cRd at h ⊢
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
  rcases hst : τ.foldl (cRdStep R W) (some ([], none, [])) with _ | ⟨ptr, pm, ds⟩
  · rw [hst] at h
    exact absurd rfl h
  · refine ⟨ptr, pm, ds, rfl, ?_⟩
    rw [hst] at h
    by_contra hlt
    apply h
    simp only [cRdStep, hlt, ↓reduceIte]
    rcases pm with _ | m <;> rcases ds with _ | ⟨e, ds⟩
    · simp only
      rw [ite_eq_right (fun hh => hl _ hh.2)]
    · rfl
    · rfl
    · rfl

/-- **Alive at a prefix with a complete reader, alive at every extension under an agreeing rule.** -/
theorem rdAlive_ext (W W' : UInt64 → ℕ) (c : CSub D) (τ₁ τ₂ : List (TItem × D)) (h : WAgree W W' τ₁)
    (ha : c.a ≤ τ₁.length)
    (hcomp : ∃ ptr pm ds, cRd c.R W' (τ₁.drop c.a) = some (ptr, pm, ds) ∧ c.R.n ≤ ptr.length)
    (hal : rdAlive W' c τ₁) : rdAlive W c (τ₁ ++ τ₂) := by
  obtain ⟨ptr, pm, ds, hc, hn⟩ := hcomp
  have htk : (τ₁ ++ τ₂).take c.a = τ₁.take c.a := List.take_append_of_le_length ha
  have hdr : (τ₁ ++ τ₂).drop c.a = τ₁.drop c.a ++ τ₂ := List.drop_append_of_le_length ha
  obtain ⟨h1, h2⟩ := hal
  refine ⟨?_, ?_⟩
  · rw [htk, tRem_agree W W' _ (h.take c.a)]
    exact h1
  · rw [htk, hdr, cRd_agree_frozen c.R W W' _ τ₂ (h.drop c.a) hc hn]
    have hfz : cRd c.R W' (τ₁.drop c.a ++ τ₂) = cRd c.R W' (τ₁.drop c.a) := by
      unfold cRd at hc ⊢
      rw [List.foldl_append, hc, foldl_cRdStep_frozen c.R W' hn]
    rw [hfz]
    exact h2

/-- **A schedule alive at a prefix with every reader complete is alive at every extension under an agreeing rule.** -/
theorem allSt_ext (W W' : UInt64 → ℕ) (cs : List (CSub D)) (τ₁ τ₂ : List (TItem × D)) (h : WAgree W W' τ₁)
    (hc : ∀ (k : ℕ) (c : CSub D), cs[k]? = some c → c.a ≤ τ₁.length
      ∧ (∃ ptr pm ds, cRd c.R W' (τ₁.drop c.a) = some (ptr, pm, ds) ∧ c.R.n ≤ ptr.length) ∧ rdAlive W' c τ₁) :
    allSt W cs (τ₁ ++ τ₂) := by
  intro k c hk
  obtain ⟨ha, hcomp, hal⟩ := hc k c hk
  exact Or.inr (Or.inl (rdAlive_ext W W' c τ₁ τ₂ h ha hcomp hal))

/-- **The escape carries over**: doomed at its window under `W'` inside the prefix, agreement on the prefix, alive
under `W` at the extension: escaped under `W` at the extension. -/
theorem everSt_ext [Fintype D] [Nonempty D] [DecidableEq D] (W W' : UInt64 → ℕ) (cs : List (CSub D)) (τ₁ τ₂ : List (TItem × D)) (h : WAgree W W' τ₁)
    (hdoom : ∃ (k : ℕ) (c : CSub D), cs[k]? = some c ∧ c.a ≤ τ₁.length ∧ tRem W' (τ₁.take c.a) = some 0
      ∧ ¬ c.St (τ₁.take c.a) [] ∧ ¬ c.rel (τ₁.take c.a))
    (hall : allSt W cs (τ₁ ++ τ₂)) : everSt W cs (τ₁ ++ τ₂) := by
  obtain ⟨k, c, hk, ha, ht, hst, hrel⟩ := hdoom
  have htk : (τ₁ ++ τ₂).take c.a = τ₁.take c.a := List.take_append_of_le_length ha
  refine WinCs.csW_end W cs (τ₁ ++ τ₂) ⟨k, c, hk, ?_, ?_, ?_, ?_⟩ hall
  · rw [List.length_append]
    omega
  · rw [htk, tRem_agree W W' _ (h.take c.a)]
    exact ht
  · rw [htk]
    exact hst
  · rw [htk]
    exact hrel

end Frozen

/-! ## 2. Fixtures -/

section Fix

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs (w1 wcR1 c1)

/-- Width `2` at counter `5`, else `1`. -/
def fzW : UInt64 → ℕ := fun k => if k = 5 then 2 else 1

/-- The prefix: `c1`'s window entry, then its round. -/
def fzT1 : List (TItem × Fin 64) := [(.squeeze 0, 0), (.squeeze 1, 0)]

/-- The extension, read differently by `fzW` and `w1`. -/
def fzT2 : List (TItem × Fin 64) := [(.squeeze 5, 0)]

theorem fz_agree : WAgree fzW w1 fzT1 := by
  intro e he k hk
  simp only [fzT1, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl <;> cases hk <;> rfl

theorem fz_cRd : cRd wcR1 w1 (fzT1.drop c1.a) = some ([([], [0])], none, []) := rfl

theorem fz_complete : ∃ ptr pm ds, cRd c1.R w1 (fzT1.drop c1.a) = some (ptr, pm, ds) ∧ c1.R.n ≤ ptr.length :=
  ⟨_, _, _, fz_cRd, le_rfl⟩

theorem fz_alive : rdAlive w1 c1 fzT1 := by
  refine ⟨rfl, ?_⟩
  change liftC _ (cRd wcR1 w1 (fzT1.drop c1.a))
  rw [fz_cRd]
  exact ⟨[], rfl⟩

/-- **The escape at the extension under `fzW`**. -/
theorem fz_ever : everSt fzW [c1] (fzT1 ++ fzT2) := by
  have hall : allSt fzW [c1] (fzT1 ++ fzT2) := by
    refine allSt_ext fzW w1 [c1] fzT1 fzT2 fz_agree (fun k c hk => ?_)
    have hk0 : k = 0 := by
      rcases k with _ | k
      · rfl
      · simp at hk
    subst hk0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    exact ⟨by decide, fz_complete, fz_alive⟩
  refine everSt_ext fzW w1 [c1] fzT1 fzT2 fz_agree ⟨0, c1, rfl, by decide, rfl, ?_, fun h => h⟩ hall
  rintro ⟨m, hm⟩
  cases hm

theorem fz_fail_cW : cRd wcR1 fzW [(.squeeze 5, (0 : Fin 64))] = none := rfl

theorem fz_fail_cw1 : cRd wcR1 w1 [(.squeeze 5, (0 : Fin 64))] = some ([([], [0])], none, []) := rfl

/-- **Failure fixture**: at the incomplete prefix `[(squeeze 0, 0)]`, the extension is read alive under `w1`. -/
theorem fz_fail_w1 : rdAlive w1 c1 ([(.squeeze 0, 0)] ++ fzT2) := by
  refine ⟨rfl, ?_⟩
  change liftC _ (cRd wcR1 w1 [(.squeeze 5, (0 : Fin 64))])
  rw [fz_fail_cw1]
  exact ⟨[], rfl⟩

/-- **Failure fixture**: and dead under `fzW` (its first squeeze must start a step of width `1`). -/
theorem fz_fail_W : ¬ rdAlive fzW c1 ([(.squeeze 0, 0)] ++ fzT2) := by
  rintro ⟨-, h⟩
  change liftC _ (cRd wcR1 fzW [(.squeeze 5, (0 : Fin 64))]) at h
  rw [fz_fail_cW] at h
  exact h

/-- The component's non-vacuity (gate convention): agreement on `fzT1` with `c1` complete and alive there gives the
escape under `fzW` at `fzT1 ++ fzT2`; at the incomplete prefix the readings under the two rules differ. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (TItem × Fin 64)
  premises τ := WAgree fzW w1 τ ∧ rdAlive w1 c1 τ
  honestAccepts τ := everSt fzW [c1] (τ ++ fzT2)
    ∧ rdAlive w1 c1 ([(.squeeze 0, 0)] ++ fzT2) ∧ ¬ rdAlive fzW c1 ([(.squeeze 0, 0)] ++ fzT2)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fzT1, ⟨fz_agree, fz_alive⟩, fz_ever, fz_fail_w1, fz_fail_W⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinFz
