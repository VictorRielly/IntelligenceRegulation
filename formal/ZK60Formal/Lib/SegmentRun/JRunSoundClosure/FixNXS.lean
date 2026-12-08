/-
Profile J v2 (D109), D105's own-query route (3), step (b') (the reduction lane's FINDING 28a): **the fixed part with the
position tag's off-chain peeks counted**.

At S the stage provers decode by queries; the position tag `posOC` asks two run-key squeeze peeks per decode, which are
no items of the run's chain (`KeyDecS.posOC_log_length`). They are the only off-chain link queries after the adversary
(`RepTwI.sInRepTS_hoff`: `nX = 2` at IN-C; OUT-C: `2 + 26·2 + 2 = 56`, the twin through the blocks still to be built).
Each off-chain query costs the three opening kinds' `εmax` together: `opB` `2^-126`, `M` `2^-106`, `opA` `2^-110`, i.e.
`4 + 2^22 + 2^18 = 4,456,452` units of `2^-128` (`fixNX_perQ`).

* **`fixNX_eq`**: `oOS_fix`'s own-query fixed part plus `(2 + 56)·4,456,452` is `7,455,144,046` units;
* **`fixNX_le`**: it is at most `2^33` (about `2^-95.20`); `fixNX_room`: `1,134,790,546` units remain.

No probability bound; arithmetic on the gated constants (`OpenCSJ.ocsBase`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the count fits at `nX = 58`; failure fixture `fixNX_fail`: at
`nX = 313` (all peeks of a run of `313` decodes) the fixed part exceeds `2^33`, so the peek count is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpenCSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FixNXS

open ZK60.Lib.SegmentRun.JRunSoundClosure.OpenCSJ (ocsBase)

/-- One off-chain query costs the three opening kinds' `εmax`: `2^2 + 2^22 + 2^18` units. -/
theorem fixNX_perQ : 2 ^ 2 + 2 ^ 22 + 2 ^ 18 = 4456452 := by norm_num

/-- **The fixed part with the peeks counted.** -/
theorem fixNX_eq : ocsBase + 2 * 12845060 + 614 * 40 + 32 * (1241905 + 1) + (2 + 56) * 4456452 = 7455144046 := by
  unfold ocsBase; norm_num

/-- **Within `2^33` units.** -/
theorem fixNX_le : ocsBase + 2 * 12845060 + 614 * 40 + 32 * (1241905 + 1) + (2 + 56) * 4456452 ≤ 2 ^ 33 := by
  unfold ocsBase; norm_num

theorem fixNX_room : 2 ^ 33 - (ocsBase + 2 * 12845060 + 614 * 40 + 32 * (1241905 + 1) + (2 + 56) * 4456452)
    = 1134790546 := by
  unfold ocsBase; norm_num

/-- **Failure fixture**: at `313` off-chain queries the fixed part is over `2^33`. -/
theorem fixNX_fail : ¬ (ocsBase + 2 * 12845060 + 614 * 40 + 32 * (1241905 + 1) + 313 * 4456452 ≤ 2 ^ 33) := by
  unfold ocsBase; norm_num

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 2 + 56
  honestAccepts n := ocsBase + 2 * 12845060 + 614 * 40 + 32 * (1241905 + 1) + n * 4456452 ≤ 2 ^ 33
    ∧ ¬ (ocsBase + 2 * 12845060 + 614 * 40 + 32 * (1241905 + 1) + 313 * 4456452 ≤ 2 ^ 33)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 + 56 : ℕ), rfl, fixNX_le, fixNX_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.FixNXS
