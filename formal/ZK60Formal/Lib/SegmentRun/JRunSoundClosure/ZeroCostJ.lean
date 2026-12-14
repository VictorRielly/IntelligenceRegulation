/-
Profile J (`w16b6j-dev-v1`), the extraction term's zero-padding event (finding 14, J-native route), step 3a: **its cost
model and the margins** (arithmetic only; the probability bound itself is the next step).

By `ZeroCovJ.jzInSCover` the event lands in IN-C's slots + define window `EvStSDJ`, its LogUp window `EvStLkJ`, or
IN-C's opening failure. Charged with one single-window instance of `RunFS.run_chain_sound` per window and the opening
term of `StageOpen.BndIH` (`u126 q 4,259,841`), in units of `2^-128`, from the J7 lane's constants (`ConstJ`):

* per query: `jzCostA = capS .inSd + capS .inLk = 9 + (2^19 + 1) = 524,298` (each window's per-step cap, `εmax`);
* constant in the `(q + 1)` form: `jzCostB = budS .inSd + 15·capS .inLk + 4·4,259,841 = 25,952,275` (the slots + define
  window's verifier charge `2^20`, the LogUp window's 15-round potential (finding 16), the opening term);
* plus the instances' hash-collision terms (`collBound`, in the collision weight `k`).

* **`jzCostA_eq`**, **`jzCostB_eq`**: the two numbers;
* **`margins_J16_zero`**: with the far case (`b_far = 2,621,444`) and the zero event (`a = jzCostA`, `b += jzCostB`) at the J7
  lane's corrected constant (`rC = 7,034,763,766`, `rQ = 43,425,172`), `FoldGenJ.foldGenX`'s margins hold for collision
  weight up to `k = 195,912,267`; **`margins_J16_zero_over`**: one more unit fails. So the zero event FITS (no
  FOR VICTOR on the numbers), subject to the slots + define window's verifier charge being at most `budS .inSd = 2^20`
  (the J7 lane's open `ndS` fact, finding 16).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the margins hold at these numbers; failure fixture: one more unit of
collision weight breaks the per-query margin.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FoldGenJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.ZeroCostJ

open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capS budS)

/-- **The zero event's per-query weight**: the two IN-C windows' per-step caps. -/
def jzCostA : ℕ := capS .inSd + capS .inLk

/-- **The zero event's constant weight** (`(q + 1)` form): the slots + define window's verifier charge, the LogUp
window's 15-round potential, the opening term `4·4,259,841`. -/
def jzCostB : ℕ := budS .inSd + 15 * capS .inLk + 4 * 4259841

theorem jzCostA_eq : jzCostA = 524298 := by
  unfold jzCostA
  rw [show capS .inSd = 9 from rfl, show capS .inLk = 2 ^ 19 + 1 from rfl]
  norm_num

theorem jzCostB_eq : jzCostB = 25952275 := by
  unfold jzCostB
  rw [show budS .inSd = 2 ^ 20 from rfl, show capS .inLk = 2 ^ 19 + 1 from rfl]
  norm_num

/-- **THE MARGINS WITH THE ZERO EVENT**: far case plus zero event at the J7 lane's corrected constant; the collision
weight may be up to `k = 195,912,267`. -/
theorem margins_J16_zero :
    43425172 + (jzCostA + (2621444 + jzCostB) + 195912267) ≤ 2 ^ 28 ∧ 7034763766 + (2621444 + jzCostB) ≤ 2 ^ 33 := by
  rw [jzCostA_eq, jzCostB_eq]
  norm_num

/-- **Failure fixture**: one more unit of collision weight breaks the per-query margin. -/
theorem margins_J16_zero_over : ¬ (43425172 + (jzCostA + (2621444 + jzCostB) + 195912268) ≤ 2 ^ 28) := by
  rw [jzCostA_eq, jzCostB_eq]
  norm_num

/-- The margins hold at the zero event's numbers; failure fixture: one more unit of collision weight fails. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ (43425172 + (jzCostA + (2621444 + jzCostB) + 195912268) ≤ 2 ^ 28)
  honestAccepts _ := 43425172 + (jzCostA + (2621444 + jzCostB) + 195912267) ≤ 2 ^ 28 ∧ 7034763766 + (2621444 + jzCostB) ≤ 2 ^ 33

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), margins_J16_zero_over, margins_J16_zero⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.ZeroCostJ
