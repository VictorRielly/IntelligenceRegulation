/-
Profile J v2 (D109), the S bundle's item 8: **the bundle's side-event family `Xw` at S and its field `hSide`**.

* **`xSS xI xO`**: the stage windows' side events: IN-C's slots/define window `xI` (at S `SWInCS.XinSdS`), OUT-C's
  slots/define window `xO` (at S `SWOutLS.XoutSdS`); the two LogUp windows and the census have none (`SWInCL.hcInLk_S`,
  `SWOutLS.hcOutLk_S` need no side event).
* **`XwS xI xO xF xL := SWSide.xwJ (xSS xI xO) (SWSide.xbJ xF xL)`**: per block `k`, the first rung's side event `xF k`
  (the first-rung cover's) and the later rungs' `xL k` (at S J7b's `CenSrcSJ.XwLS` at block `k`); every other block
  window none.
* **`sum_xSS_le`**: the stage part off the census is at most `Pr[xI] + Pr[xO]`.
* **`hSide_S`**: `Σ_{w ≠ census} Pr[XwS w] ≤ Pr[xI] + Pr[xO] + Σ_k (Pr[xF k] + Pr[xL k])`;
  **`hSide_S_le`**: with `Pr[xI] ≤ εI`, `Pr[xO] ≤ εO`, `Pr[xF k] ≤ εF`, `Pr[xL k] ≤ εL` and
  `εI + εO + blocks·(εF + εL) ≤ c`, the sum is at most `c`; **`hSide_S_SG`**: the field `hSide` of
  `BundleSG.J7DataTQS` (allowance `sideN·uJ + εS`).

Named premises: the four per-event bounds and the comparison `hc` (the reduction lane's terms: `εI` from the IN-C opening
bound `SWTruS.xinSdS_bound` at `OpnIS` (C), `εO` from OUT-C's (C), `εL` from `CenSrcSJ.xwLS_bound`); none carries a
conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `LaterJointJ`'s fixture event (`Pr = 1/4`) as `xI` and empty other
events, the field-form sum is at most `Pr[fxJEvent] < 1`, the event has positive probability; failure control: at
allowance `0` the conclusion is false.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWSide
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWXw

open scoped ENNReal BigOperators
open ZK60
open ZK60.J (blocks)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSide (xwJ xbJ hSide_xwJ sum_xbJ_le prH_falseS)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (fxJEvent fxJEvent_pos fxJEvent_lt_one)

section Fam

variable {Q D : Type}

/-- **The stage windows' side events at S**: IN-C's and OUT-C's slots/define windows only. -/
def xSS (xI xO : (Q → D) → Prop) : JStW4 → (Q → D) → Prop
  | .inSd => xI
  | .outSd => xO
  | _ => fun _ => False

/-- **The bundle's side-event family at S.** -/
def XwS (xI xO : (Q → D) → Prop) (xF xL : Fin blocks → (Q → D) → Prop) : JWin5 → (Q → D) → Prop :=
  xwJ (xSS xI xO) (xbJ xF xL)

theorem XwS_inSd (xI xO : (Q → D) → Prop) (xF xL : Fin blocks → (Q → D) → Prop) :
    XwS xI xO xF xL (.inl .inSd) = xI := rfl

theorem XwS_outSd (xI xO : (Q → D) → Prop) (xF xL : Fin blocks → (Q → D) → Prop) :
    XwS xI xO xF xL (.inl .outSd) = xO := rfl

theorem XwS_later (xI xO : (Q → D) → Prop) (xF xL : Fin blocks → (Q → D) → Prop) (k : Fin blocks) :
    XwS xI xO xF xL (.inr (k, .later)) = xL k := rfl

theorem XwS_first (xI xO : (Q → D) → Prop) (xF xL : Fin blocks → (Q → D) → Prop) (k : Fin blocks) :
    XwS xI xO xF xL (.inr (k, .first)) = xF k := rfl

end Fam

section Sum

variable {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]

/-- **The stage part off the census is at most `Pr[xI] + Pr[xO]`.** -/
theorem sum_xSS_le (xI xO : (Q → D) → Prop) :
    (Finset.univ.erase JStW4.census).sum (fun s => prH (xSS xI xO s)) ≤ prH xI + prH xO := by
  have hs : ∀ s : JStW4, prH (xSS xI xO s)
      ≤ (if s = .inSd then prH xI else 0) + (if s = .outSd then prH xO else 0) := by
    intro s
    cases s <;> simp [xSS, prH_falseS]
  refine (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)).trans ?_
  refine (Finset.sum_le_sum (fun s _ => hs s)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- **`hSide` AT S, the sum**: at most the two stage side events plus, per block, the two rung side events. -/
theorem hSide_S (xI xO : (Q → D) → Prop) (xF xL : Fin blocks → (Q → D) → Prop) :
    (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (XwS xI xO xF xL w))
      ≤ prH xI + prH xO + ∑ k, (prH (xF k) + prH (xL k)) :=
  hSide_xwJ (xSS xI xO) (xbJ xF xL) _ _ _ (sum_xSS_le xI xO) (sum_xbJ_le xF xL) le_rfl

/-- **`hSide` AT S from per-event bounds** at any allowance `c`. -/
theorem hSide_S_le (xI xO : (Q → D) → Prop) (xF xL : Fin blocks → (Q → D) → Prop) (εI εO εF εL c : ℝ≥0∞)
    (hI : prH xI ≤ εI) (hO : prH xO ≤ εO) (hF : ∀ k, prH (xF k) ≤ εF) (hL : ∀ k, prH (xL k) ≤ εL)
    (hc : εI + εO + (blocks : ℝ≥0∞) * (εF + εL) ≤ c) :
    (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (XwS xI xO xF xL w)) ≤ c := by
  refine (hSide_S xI xO xF xL).trans (le_trans ?_ hc)
  have hB : ∑ k : Fin blocks, (prH (xF k) + prH (xL k)) ≤ (blocks : ℝ≥0∞) * (εF + εL) := by
    refine (Finset.sum_le_sum (fun k _ => add_le_add (hF k) (hL k))).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact add_le_add (add_le_add hI hO) hB

/-- **THE FIELD `hSide` OF `BundleSG.J7DataTQS` AT S** (allowance `sideN·uJ + εS`). -/
theorem hSide_S_SG (xI xO : (Q → D) → Prop) (xF xL : Fin blocks → (Q → D) → Prop) (εI εO εF εL εS : ℝ≥0∞)
    (hI : prH xI ≤ εI) (hO : prH xO ≤ εO) (hF : ∀ k, prH (xF k) ≤ εF) (hL : ∀ k, prH (xL k) ≤ εL)
    (hc : εI + εO + (blocks : ℝ≥0∞) * (εF + εL) ≤ (sideN : ℝ≥0∞) * uJ + εS) :
    (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (XwS xI xO xF xL w)) ≤ (sideN : ℝ≥0∞) * uJ + εS :=
  hSide_S_le xI xO xF xL εI εO εF εL _ hI hO hF hL hc

end Sum

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's later-rung events: none. -/
def fxXwNone : Fin blocks → (Unit → Fin 4) → Prop := fun _ _ => False

theorem fx_sideS : (Finset.univ.erase (.inl .census : JWin5)).sum
    (fun w => prH (XwS fxJEvent (fun _ => False) fxXwNone fxXwNone w)) ≤ prH fxJEvent :=
  hSide_S_le fxJEvent (fun _ => False) fxXwNone fxXwNone (prH fxJEvent) 0 0 0 _ le_rfl (le_of_eq prH_falseS)
    (fun _ => le_of_eq prH_falseS) (fun _ => le_of_eq prH_falseS) (by simp)

/-- **Failure control**: at allowance `0` the field form fails at the fixture. -/
theorem fx_sideS_zero_fail : ¬ ((Finset.univ.erase (.inl .census : JWin5)).sum
    (fun w => prH (XwS fxJEvent (fun _ => False) fxXwNone fxXwNone w)) ≤ 0) := by
  intro h
  have hmem : (.inl .inSd : JWin5) ∈ Finset.univ.erase (.inl .census : JWin5) := by
    simp [Finset.mem_erase]
  have hle : prH (XwS fxJEvent (fun _ => False) fxXwNone fxXwNone (.inl .inSd)) ≤ 0 :=
    (Finset.single_le_sum (f := fun w => prH (XwS fxJEvent (fun _ => False) fxXwNone fxXwNone w))
      (fun _ _ => zero_le) hmem).trans h
  exact absurd (lt_of_lt_of_le fxJEvent_pos hle) (lt_irrefl _)

/-- Premises: the field-form sum at the fixture is at most `c < 1`. Honest: the IN-C side event has positive
probability, and at allowance `0` the field form fails. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℝ≥0∞
  premises c := (Finset.univ.erase (.inl .census : JWin5)).sum
      (fun w => prH (XwS fxJEvent (fun _ => False) fxXwNone fxXwNone w)) ≤ c ∧ c < 1
  honestAccepts _ := (0 : ℝ≥0∞) < prH (XwS fxJEvent (fun _ => False) fxXwNone fxXwNone (.inl .inSd))
    ∧ ¬ ((Finset.univ.erase (.inl .census : JWin5)).sum
      (fun w => prH (XwS fxJEvent (fun _ => False) fxXwNone fxXwNone w)) ≤ 0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨prH fxJEvent, ⟨fx_sideS, fxJEvent_lt_one⟩, fxJEvent_pos, fx_sideS_zero_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWXw
