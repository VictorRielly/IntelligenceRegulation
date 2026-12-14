/-
Profile J v2 (D109), D105's own-query route (3), step (c): **the fixed part restated at the S twins' query bounds**.

`FixNXS.fixNX_le` charged the collision terms at the replay sizes of the v1 stage provers: IN-C at `613` (`614·40`),
OUT-C at the opening offset `1,241,905` (`32·(1,241,905 + 1)`). At S the stage provers decode by queries, and the
probability steps (`BndTwS.bndInS`, `BndOutS.bndOutS`) charge the collisions at the twins' query bounds:
IN-C `BndTwS.qRIS = 14,695` (`14,696·40`), OUT-C `BndOutS.qROS = 1,353,577` (`32·(1,353,577 + 1)`).

* **`fixNX2_eq`**: `ocsBase + 2·12,845,060 + 14,696·40 + 32·1,353,578 + (2 + 56)·4,456,452 = 7,459,280,830` units of
  `2^-128` (`+563,280` for IN-C, `+3,573,504` for OUT-C against `FixNXS.fixNX_eq`);
* **`fixNX2_le`**: within `2^33` (about `2^-95.20`); `fixNX2_room`: `1,130,653,762` units remain;
* `fixNX2_qRIS`, `fixNX2_qROS`: the two sizes are the twins' bounds (`qRIS` at S's IN-C part, `qROS`).

No probability bound; arithmetic on the gated constants.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the count fits at the twins' sizes; failure fixture `fixNX2_fail`: with an
OUT-C replay larger by `35,462,205` queries the fixed part exceeds `2^33`, so the OUT-C size is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FixNXS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BndOutS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FixNXS2

open ZK60.Lib.SegmentRun.JRunSoundClosure.OpenCSJ (ocsBase)

/-- **The fixed part at the twins' sizes.** -/
theorem fixNX2_eq : ocsBase + 2 * 12845060 + (14695 + 1) * 40 + 32 * (1353577 + 1) + (2 + 56) * 4456452
    = 7459280830 := by
  unfold ocsBase; norm_num

/-- **Within `2^33` units** (about `2^-95.20`). -/
theorem fixNX2_le : ocsBase + 2 * 12845060 + (14695 + 1) * 40 + 32 * (1353577 + 1) + (2 + 56) * 4456452 ≤ 2 ^ 33 := by
  unfold ocsBase; norm_num

theorem fixNX2_room : 2 ^ 33 - (ocsBase + 2 * 12845060 + (14695 + 1) * 40 + 32 * (1353577 + 1) + (2 + 56) * 4456452)
    = 1130653762 := by
  unfold ocsBase; norm_num

/-- The increase against `FixNXS.fixNX_eq`: IN-C's `563,280` and OUT-C's `3,573,504` units. -/
theorem fixNX2_delta : 7459280830 = 7455144046 + 563280 + 3573504 := by norm_num

/-- IN-C's size is S's IN-C twin's bound. -/
theorem fixNX2_qRIS {Hdr PB Θ : Type} {R : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0}
    (cfg : ZK60.Lib.SegmentRun.JPrivacy.DeployedV2.JDeployedConfigS Hdr PB Θ R) :
    ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS.qRIS cfg = 14695 := by
  have h : (ZK60.J.Run.jIncPart (ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ.pDS cfg)).len = 602 :=
    ZK60.Lib.SegmentRun.JRunSoundClosure.InNdSJ.jIncLen_S ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.lrV2
      cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow
  unfold ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS.qRIS
  rw [h]

/-- OUT-C's size is S's OUT-C twin's bound. -/
theorem fixNX2_qROS : ZK60.Lib.SegmentRun.JRunSoundClosure.BndOutS.qROS = 1353577 := rfl

/-- **Failure fixture**: an OUT-C replay larger by `35,462,205` queries (`32` units each) is over `2^33`. -/
theorem fixNX2_fail :
    ¬ (ocsBase + 2 * 12845060 + (14695 + 1) * 40 + 32 * (1353577 + 35462205 + 1) + (2 + 56) * 4456452 ≤ 2 ^ 33) := by
  unfold ocsBase; norm_num

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 1353577
  honestAccepts n := ocsBase + 2 * 12845060 + (14695 + 1) * 40 + 32 * (n + 1) + (2 + 56) * 4456452 ≤ 2 ^ 33
    ∧ ¬ (ocsBase + 2 * 12845060 + (14695 + 1) * 40 + 32 * (n + 35462205 + 1) + (2 + 56) * 4456452 ≤ 2 ^ 33)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1353577 : ℕ), rfl, fixNX2_le, fixNX2_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.FixNXS2
