/-
Profile J v2 (D109), the S bundle's item 5 (side events): **the bundle's side-event family `Xw` and its field `hSide`,
assembled from per-kind side events, at ANY allowance.**

`BundleLG.J7DataTQG`'s `Xw : JWin5 → (QB L → Dig) → Prop` collects every cover's side event (`hcInLk` … `hcIO` each
conclude `evWin … w G ∨ Xw w G`); its field `hSide` bounds their sum off the census window by `sideN·uJ`.

* **`xwJ xS xB`**: the family from the five stage windows' events `xS` and the per-block events `xB k j`;
  **`xbJ xF xL`**: per-block events nonempty only at the first and later rungs (the other block kinds `False`).
* **`sum_xwJ_le`**: the sum off the census window is at most the stage part off the census plus the block part.
* **`sum_xbJ_le`**: the block part of `xbJ` is at most `Σ_k (Pr[xF k] + Pr[xL k])`.
* **`hSide_xwJ`** (any allowance `c`) and **`hSide_xwJ_J`** (`c := sideN·uJ`, the field `hSide` exactly as typed): from
  bounds `a` on the stage part and `b` on the block part with `a + b ≤ c`.

The allowance is a parameter on purpose: FINDING J7c-1 (the coordination log) shows that the covers' natural side events
(guess and collision in `FirstCtAsm.XwF`, `LaterSide.XwL`, IN-C's opening `CBOpen.CbInX`) are bounded only by terms
that grow with the prover's query count, so `sideN·uJ` alone cannot bound them for every `q < 2^100`; `hSide_xwJ` serves
any ruled allowance unchanged.

Named premises: the per-part bounds `hS`, `hB` and the comparison `hc`; none carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `LaterJointJ`'s fixture event `fxJEvent` (`Pr = 1/4`) as IN-C's
slots-and-define side event, the field-form sum is at most `Pr[fxJEvent] < 1`, and the event has a member (`0 <
Pr`). Failure control `fx_side_zero_fail`: at allowance `0` the conclusion is false, so the comparison `hc` is
load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterJointJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWSide

open scoped ENNReal BigOperators
open ZK60
open ZK60.J (blocks)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (prH_le_oneA)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (fxJEvent fxJEvent_pos fxJEvent_lt_one)

/-! ## 1. The family -/

section Fam

variable {Q D : Type}

/-- **The bundle's side-event family** from the stage windows' events `xS` and the per-block events `xB k j`. -/
def xwJ (xS : JStW4 → (Q → D) → Prop) (xB : Fin blocks → JBW8 → (Q → D) → Prop) : JWin5 → (Q → D) → Prop
  | .inl s => xS s
  | .inr (k, j) => xB k j

/-- **Per-block side events at the two rung windows only** (first rung `xF k`, later rungs `xL k`; every other block
kind has none). -/
def xbJ (xF xL : Fin blocks → (Q → D) → Prop) : Fin blocks → JBW8 → (Q → D) → Prop
  | k, .first => xF k
  | k, .later => xL k
  | _, _ => fun _ => False

theorem xwJ_inl (xS : JStW4 → (Q → D) → Prop) (xB : Fin blocks → JBW8 → (Q → D) → Prop) (s : JStW4) :
    xwJ xS xB (.inl s) = xS s := rfl

theorem xwJ_inr (xS : JStW4 → (Q → D) → Prop) (xB : Fin blocks → JBW8 → (Q → D) → Prop) (k : Fin blocks)
    (j : JBW8) : xwJ xS xB (.inr (k, j)) = xB k j := rfl

end Fam

/-! ## 2. The sums -/

section Sum

variable {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]

/-- The empty event has probability `0`. -/
theorem prH_falseS : prH (fun _ : Q → D => False) = 0 := by
  unfold prH
  simp

/-- **The sum off the census window splits into the stage part off the census and the block part.** -/
theorem sum_xwJ_le (xS : JStW4 → (Q → D) → Prop) (xB : Fin blocks → JBW8 → (Q → D) → Prop) :
    (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (xwJ xS xB w))
      ≤ (Finset.univ.erase JStW4.census).sum (fun s => prH (xS s)) + ∑ k, ∑ j, prH (xB k j) := by
  set f : JWin5 → ℝ≥0∞ := fun w => prH (xwJ xS xB w) with hf
  have hx : f (.inl .census) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (prH_le_oneA _)
  have h1 := Finset.sum_erase_add (Finset.univ : Finset JWin5) f (Finset.mem_univ (.inl .census))
  have h2 := Finset.sum_erase_add (Finset.univ : Finset JStW4) (fun s => f (.inl s)) (Finset.mem_univ .census)
  have h3 : ∑ w : JWin5, f w = ∑ s : JStW4, f (.inl s) + ∑ p : Fin blocks × JBW8, f (.inr p) :=
    Fintype.sum_sum_type f
  have h4 : ∑ p : Fin blocks × JBW8, f (.inr p) = ∑ k, ∑ j, prH (xB k j) := by
    rw [Fintype.sum_prod_type]
    rfl
  refine (ENNReal.add_le_add_iff_right hx).mp ?_
  rw [h1, h3, ← h2, h4]
  refine le_of_eq ?_
  show _ = (Finset.univ.erase JStW4.census).sum (fun s => prH (xS s)) + ∑ k, ∑ j, prH (xB k j) + f (.inl .census)
  rw [add_right_comm]
  rfl

/-- **The block part of `xbJ`**: at most `Σ_k (Pr[xF k] + Pr[xL k])`. -/
theorem sum_xbJ_le (xF xL : Fin blocks → (Q → D) → Prop) :
    ∑ k, ∑ j, prH (xbJ xF xL k j) ≤ ∑ k, (prH (xF k) + prH (xL k)) := by
  refine Finset.sum_le_sum (fun k _ => ?_)
  have hj : ∀ j : JBW8, prH (xbJ xF xL k j)
      ≤ (if j = .first then prH (xF k) else 0) + (if j = .later then prH (xL k) else 0) := by
    intro j
    cases j <;> simp [xbJ, prH_falseS]
  refine (Finset.sum_le_sum (fun j _ => hj j)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- **THE FIELD `hSide` AT ANY ALLOWANCE**: bounds `a` on the stage part (off the census) and `b` on the block part
with `a + b ≤ c` give the field's sum `≤ c`. -/
theorem hSide_xwJ (xS : JStW4 → (Q → D) → Prop) (xB : Fin blocks → JBW8 → (Q → D) → Prop) (a b c : ℝ≥0∞)
    (hS : (Finset.univ.erase JStW4.census).sum (fun s => prH (xS s)) ≤ a)
    (hB : ∑ k, ∑ j, prH (xB k j) ≤ b) (hc : a + b ≤ c) :
    (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (xwJ xS xB w)) ≤ c :=
  (sum_xwJ_le xS xB).trans ((add_le_add hS hB).trans hc)

/-- **THE FIELD `hSide` EXACTLY AS `BundleLG.J7DataTQG` TYPES IT** (allowance `sideN·uJ`). -/
theorem hSide_xwJ_J (xS : JStW4 → (Q → D) → Prop) (xB : Fin blocks → JBW8 → (Q → D) → Prop) (a b : ℝ≥0∞)
    (hS : (Finset.univ.erase JStW4.census).sum (fun s => prH (xS s)) ≤ a)
    (hB : ∑ k, ∑ j, prH (xB k j) ≤ b) (hc : a + b ≤ (sideN : ℝ≥0∞) * uJ) :
    (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (xwJ xS xB w)) ≤ (sideN : ℝ≥0∞) * uJ :=
  hSide_xwJ xS xB a b _ hS hB hc

end Sum

/-! ## 3. Non-vacuity -/

section NonVac

/-- The fixture's stage events: `fxJEvent` at IN-C's slots-and-define window, none elsewhere. -/
def fxSdS : JStW4 → (Unit → Fin 4) → Prop
  | .inSd => fxJEvent
  | _ => fun _ => False

/-- The fixture's block events: none. -/
def fxBdS : Fin blocks → JBW8 → (Unit → Fin 4) → Prop := fun _ _ _ => False

theorem fx_stage_le : (Finset.univ.erase JStW4.census).sum (fun s => prH (fxSdS s)) ≤ prH fxJEvent := by
  have hs : ∀ s : JStW4, prH (fxSdS s) ≤ if s = .inSd then prH fxJEvent else 0 := by
    intro s
    cases s <;> simp [fxSdS, prH_falseS]
  refine (Finset.sum_le_sum (fun s _ => hs s)).trans (le_of_eq ?_)
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_erase]

theorem fx_block_le : ∑ k, ∑ j, prH (fxBdS k j) ≤ 0 :=
  le_of_eq (Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => prH_falseS)))

/-- **The field form at the fixture**: the sum off the census is at most `Pr[fxJEvent]`. -/
theorem fx_side : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (xwJ fxSdS fxBdS w)) ≤ prH fxJEvent :=
  hSide_xwJ fxSdS fxBdS _ 0 _ fx_stage_le fx_block_le (by rw [add_zero])

/-- **Failure control**: at allowance `0` the field form fails at the fixture (IN-C's slots-and-define event has
positive probability), so the comparison `hc` is load-bearing. -/
theorem fx_side_zero_fail :
    ¬ ((Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (xwJ fxSdS fxBdS w)) ≤ 0) := by
  intro h
  have hmem : (.inl .inSd : JWin5) ∈ Finset.univ.erase (.inl .census : JWin5) := by
    simp [Finset.mem_erase]
  have hle : prH (xwJ fxSdS fxBdS (.inl .inSd)) ≤ 0 :=
    (Finset.single_le_sum (f := fun w => prH (xwJ fxSdS fxBdS w)) (fun _ _ => zero_le) hmem).trans h
  exact absurd (lt_of_lt_of_le fxJEvent_pos hle) (lt_irrefl _)

/-- The component's non-vacuity (gate convention): at the fixture, the field-form sum is at most `Pr[fxJEvent]`,
which is below `1`; the IN-C slots-and-define side event has positive probability; and at allowance `0` the field
form fails. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℝ≥0∞
  premises c := (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (xwJ fxSdS fxBdS w)) ≤ c ∧ c < 1
  honestAccepts _ := (0 : ℝ≥0∞) < prH (xwJ fxSdS fxBdS (.inl .inSd))
    ∧ ¬ ((Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (xwJ fxSdS fxBdS w)) ≤ 0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨prH fxJEvent, ⟨fx_side, fxJEvent_lt_one⟩, fxJEvent_pos, fx_side_zero_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWSide
