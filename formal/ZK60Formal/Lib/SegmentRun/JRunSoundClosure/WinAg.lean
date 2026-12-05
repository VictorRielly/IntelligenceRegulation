/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W5: **two width rules that agree at a chain's
squeezes read it the same way** (the "agreement" branch of Finding 2's option (1)), and **where J's `M` step rule
differs from single squeezes** (Finding 2's extent).

Every reading of the code's chain (`ExecComposeFS`, `CountW16Chain`) uses a width rule `W : UInt64 → ℕ` ONLY at a
squeeze's counter: the step parse `tRem` (`tRemStep W (some 0) (.squeeze k) = some (W k - 1)`), the scheduled reader
`cRd` (a round's first squeeze must start a step of the round's width, `W k = R.w i`), and through them `rdAlive`,
`subSt`, `allSt`, `everSt`, `Charged`, `chargeC`. So:

* `WAgree W W' τ` (`W k = W' k` at every squeeze counter `k` of `τ`), `WAgree.take`, `WAgree.drop`;
* **`tRem_agree`**, **`cRd_agree`**, `rdAlive_agree`, `subSt_agree`, `allSt_agree`, **`everSt_agree`**,
  `Charged_agree`, **`chargeC_agree`**: under `WAgree` each reading is the same at `W` and `W'` (the charge also needs
  agreement at the step head's counter).

**Finding 2's extent** (J's `M` step rule `JMProf.W = wRuns cM [1, 2S + 2, 64]`):
* **`prW_ne_one`**: `pr.W k ≠ 1` only at the TWO counters `cM + 1` (`2S + 2`, `M`'s row coefficients) and
  `cM + 2S + 3` (`64`, `M`'s indices); every other counter, in particular every counter below `M`'s window counter
  `cM` (the header, J's sixteen root operations, the slots: the sumcheck rounds, the define draws, LogUp's challenges)
  and inside `M`'s runs, has width `1`;
* **`prW_agree_W1`**: on a chain whose squeeze counters avoid those two, `pr.W` and `W1` (every squeeze its own step,
  the rule of the Sc, define-draw and LogUp chain lemmas) agree; `prW_agree_W1_lt`: in particular below `cM`.
So on a block root no define draw is a group of several squeezes under `pr.W` (J's step parse `vSJ` takes the slots as
single steps), and Finding 2's option (1) needs only the agreement branch there, not the coarsening or a vector
Schwartz–Zippel round.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the fixture profile `BridgeH.BlkM.ncPr` (`S = 0`, `0 < cM`), the
chain `agT = [(squeeze 0, 0)]` (`Fin 2` digests) meets `WAgree ncPr.W W1` (`ag_on`, by `prW_agree_W1_lt`) and both
parses are whole (`ag_tRem`, by `tRem_agree`); failure fixture: at counter `agK = cM + 1` the widths differ
(`ncPr.W agK = 2`, `ag_fail_W`) and so do the parses of `[(squeeze agK, 0)]` (`ag_fail_tRem`: `some 1` against `some 0`):
the agreement premise is needed.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.CountW16Chain
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg

open ZK60.Sound
open ZK60.Exec
open ZK60.J.Blk
open scoped ENNReal

/-! ## 1. Agreement of two width rules on a chain -/

section Agree

variable {D : Type}

/-- **Two width rules agree at every squeeze counter of `τ`**. -/
def WAgree (W W' : UInt64 → ℕ) (τ : List (TItem × D)) : Prop :=
  ∀ e ∈ τ, ∀ k, e.1 = .squeeze k → W k = W' k

theorem WAgree.take {W W' : UInt64 → ℕ} {τ : List (TItem × D)} (h : WAgree W W' τ) (j : ℕ) :
    WAgree W W' (τ.take j) :=
  fun e he => h e (List.mem_of_mem_take he)

theorem WAgree.drop {W W' : UInt64 → ℕ} {τ : List (TItem × D)} (h : WAgree W W' τ) (j : ℕ) :
    WAgree W W' (τ.drop j) :=
  fun e he => h e (List.mem_of_mem_drop he)

theorem tRemStep_agree (W W' : UInt64 → ℕ) (o : Option ℕ) (it : TItem) (h : ∀ k, it = .squeeze k → W k = W' k) :
    tRemStep W o it = tRemStep W' o it := by
  rcases o with _ | _ | r
  · rw [tRemStep_none, tRemStep_none]
  · cases it with
    | absorb l x => rfl
    | squeeze k => rw [tRemStep_zero_sq, tRemStep_zero_sq, h k rfl]
  · cases it with
    | absorb l x => rfl
    | squeeze k => rfl

theorem foldl_agree {S : Type} (f g : S → TItem × D → S) :
    ∀ (τ : List (TItem × D)) (s : S), (∀ e ∈ τ, ∀ s, f s e = g s e) → τ.foldl f s = τ.foldl g s
  | [], _, _ => rfl
  | e :: τ, s, h => by
    rw [List.foldl_cons, List.foldl_cons, h e List.mem_cons_self s]
    exact foldl_agree f g τ _ (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- **The step parse agrees.** -/
theorem tRem_agree (W W' : UInt64 → ℕ) (τ : List (TItem × D)) (h : WAgree W W' τ) : tRem W τ = tRem W' τ :=
  foldl_agree _ _ τ _ (fun e he o => tRemStep_agree W W' o e.1 (h e he))

theorem cRdStep_agree (R : Rounds) (W W' : UInt64 → ℕ) (st : CRS D) (e : TItem × D)
    (h : ∀ k, e.1 = .squeeze k → W k = W' k) : cRdStep R W st e = cRdStep R W' st e := by
  rcases st with _ | ⟨τ, pm, ds⟩
  · rfl
  · rcases e with ⟨it, dg⟩
    cases it with
    | absorb l x => rfl
    | squeeze k =>
      have hk : W k = W' k := h k rfl
      simp only [cRdStep, hk]

/-- **The scheduled reader agrees.** -/
theorem cRd_agree (R : Rounds) (W W' : UInt64 → ℕ) (τ : List (TItem × D)) (h : WAgree W W' τ) :
    cRd R W τ = cRd R W' τ :=
  foldl_agree _ _ τ _ (fun e he st => cRdStep_agree R W W' st e (h e he))

theorem rdAlive_agree (W W' : UInt64 → ℕ) (c : CSub D) (τ : List (TItem × D)) (h : WAgree W W' τ) :
    rdAlive W c τ ↔ rdAlive W' c τ := by
  unfold rdAlive
  rw [tRem_agree W W' _ (h.take c.a), cRd_agree c.R W W' _ (h.drop c.a)]

theorem subSt_agree (W W' : UInt64 → ℕ) (c : CSub D) (τ : List (TItem × D)) (h : WAgree W W' τ) :
    subSt W c τ ↔ subSt W' c τ := by
  unfold subSt
  rw [rdAlive_agree W W' c τ h]

theorem allSt_agree (W W' : UInt64 → ℕ) (cs : List (CSub D)) (τ : List (TItem × D)) (h : WAgree W W' τ) :
    allSt W cs τ ↔ allSt W' cs τ := by
  unfold allSt
  exact forall_congr' (fun k => forall_congr' (fun c => imp_congr_right (fun _ => subSt_agree W W' c τ h)))

/-- **The window state ("doomed at some step's end, alive now") agrees.** -/
theorem everSt_agree (W W' : UInt64 → ℕ) (cs : List (CSub D)) (τ : List (TItem × D)) (h : WAgree W W' τ) :
    everSt W cs τ ↔ everSt W' cs τ := by
  unfold everSt
  rw [allSt_agree W W' cs τ h]
  refine and_congr Iff.rfl (exists_congr (fun j => and_congr Iff.rfl ?_))
  rw [tRem_agree W W' _ (h.take j), allSt_agree W W' cs _ (h.take j)]

theorem Charged_agree (W W' : UInt64 → ℕ) (k : CSk) (τ : List (TItem × D)) (hd : TItem) (h : WAgree W W' τ)
    (hh : ∀ kk, hd = .squeeze kk → W kk = W' kk) : Charged W k τ hd ↔ Charged W' k τ hd := by
  unfold Charged
  rw [tRem_agree W W' τ h, cRd_agree k.R W W' _ (h.drop k.a)]
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr (fun ptr => exists_congr (fun pm =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (exists_congr (fun kk => ?_))))))))
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (hh kk h1).symm.trans h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (hh kk h1).trans h2⟩

/-- **The per-step charge agrees** (agreement on the chain and at the step head's counter). -/
theorem chargeC_agree (W W' : UInt64 → ℕ) (sk : List CSk) (εmax : ℝ≥0∞) (τ : List (TItem × D)) (hd : TItem)
    (h : WAgree W W' τ) (hh : ∀ kk, hd = .squeeze kk → W kk = W' kk) :
    chargeC W sk εmax τ hd = chargeC W' sk εmax τ hd := by
  classical
  unfold chargeC
  congr 1
  refine congrArg List.sum (List.map_congr_left (fun k _ => ?_))
  by_cases hc : Charged W k τ hd
  · rw [ite_eq_left hc, ite_eq_left ((Charged_agree W W' k τ hd h hh).mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ((Charged_agree W W' k τ hd h hh).mpr h'))]

end Agree

/-! ## 2. Where J's `M` step rule differs from single squeezes -/

section Extent

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **`pr.W` is `1` except at `cM + 1` and `cM + 2S + 3`.** -/
theorem prW_ne_one (k : UInt64) (hk : pr.W k ≠ 1) :
    k.toNat = pr.cM + 1 ∨ k.toNat = pr.cM + 2 * pr.S + 3 := by
  unfold JMProf.W JMProf.ns at hk
  simp only [Link.wRuns] at hk
  split_ifs at hk with h1 h2 h3
  · exact absurd rfl hk
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
  · exact absurd rfl hk

/-- **`pr.W` and `W1` agree on a chain whose squeeze counters avoid `cM + 1` and `cM + 2S + 3`.** -/
theorem prW_agree_W1 {D : Type} (τ : List (TItem × D))
    (h : ∀ e ∈ τ, ∀ k, e.1 = .squeeze k → k.toNat ≠ pr.cM + 1 ∧ k.toNat ≠ pr.cM + 2 * pr.S + 3) :
    WAgree pr.W W1 τ := by
  intro e he k hk
  by_contra hne
  rcases prW_ne_one pr k hne with h1 | h1
  · exact (h e he k hk).1 h1
  · exact (h e he k hk).2 h1

/-- **Below `M`'s window counter `cM`** (the header, J's root operations, the slots) `pr.W` and `W1` agree. -/
theorem prW_agree_W1_lt {D : Type} (τ : List (TItem × D))
    (h : ∀ e ∈ τ, ∀ k, e.1 = .squeeze k → k.toNat < pr.cM) : WAgree pr.W W1 τ :=
  prW_agree_W1 pr τ (fun e he k hk => by have := h e he k hk; omega)

end Extent

/-! ## 3. Fixtures -/

section Fix

open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM (ncPr)

theorem ncPr_cM : 0 < ncPr.cM := by
  unfold JMProf.cM
  omega

/-- One squeeze at counter `0`. -/
def agT : List (TItem × Fin 2) := [(.squeeze 0, 0)]

theorem ag_on : WAgree ncPr.W W1 agT :=
  prW_agree_W1_lt ncPr agT (fun e he k hk => by
    rw [agT, List.mem_singleton] at he
    subst he
    cases hk
    exact ncPr_cM)

theorem ag_tRem : tRem ncPr.W agT = some 0 ∧ tRem W1 agT = some 0 :=
  ⟨(tRem_agree ncPr.W W1 agT ag_on).trans (tRem_W1 agT), tRem_W1 agT⟩

/-- The counter `cM + 1` (`M`'s row coefficients). -/
def agK : UInt64 := UInt64.ofNat (ncPr.cM + 1)

/-- **Failure fixture**: at `cM + 1` the widths differ (`2S + 2 = 2` against `1`). -/
theorem ag_fail_W : ncPr.W agK = 2 :=
  ncPr.W_r1 _ rfl

/-- **Failure fixture**: and so do the parses of one squeeze at counter `4`. -/
theorem ag_fail_tRem : tRem ncPr.W ([(.squeeze agK, 0)] : List (TItem × Fin 2)) = some 1
    ∧ tRem W1 ([(.squeeze agK, 0)] : List (TItem × Fin 2)) = some 0 := by
  refine ⟨?_, tRem_W1 _⟩
  show tRemStep ncPr.W (some 0) (.squeeze agK) = some 1
  rw [tRemStep_zero_sq, ag_fail_W]

/-- The component's non-vacuity (gate convention): the chain `agT` meets the agreement premise at `ncPr`, and both
parses are whole; at counter `cM + 1` (outside the premise) the parses differ. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (TItem × Fin 2)
  premises τ := WAgree ncPr.W W1 τ
  honestAccepts τ := tRem ncPr.W τ = some 0 ∧ tRem W1 τ = some 0
    ∧ tRem ncPr.W ([(.squeeze agK, 0)] : List (TItem × Fin 2)) ≠ tRem W1 ([(.squeeze agK, 0)] : List (TItem × Fin 2))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨agT, ag_on, ag_tRem.1, ag_tRem.2, by rw [ag_fail_tRem.1, ag_fail_tRem.2]; decide⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
