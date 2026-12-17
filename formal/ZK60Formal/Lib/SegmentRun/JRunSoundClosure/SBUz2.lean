/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-hd1, part 3: **the one census guard on the recording census
replay** (`SBUz.XcZ`'s twin on `SBRb2.RbC2`'s log), paid once in the census slot as before.

* **`XcZ2 au tags C nL P2 kJ J A qa rt G`**: `PredWR' qa rt` on `A.bind (RbC2 ..)`'s log, or a collision in it;
* **`xcZ2_prob_le`**: `Pr[XcZ2] ≤ (qa + bV)(3qa + 1)/2^256 + collBound (qa + bV)` at a leaf computation's
  authenticator, `bV = qPre + (1200 + (7500 + chainB lo.bd J.later))` (`SBRb2.RbC2_bounded`);
* the guard is monotone along the census replay's prefix: `freshHit_mono`, `noCollL_prefix`, **`not_xcZ_of_not_xcZ2`**
  (outside `XcZ2`, outside `SBUz.XcZ (preOf P2)`) and **`predWR_census2`** (`PredWR` on `A.bind (preOf P2)`'s log
  gives `PredWR'` on `A.bind (RbC2 ..)`'s);
* at S's leaf, `bV ≤ 2^26` (`SBRb2.bV2_room`), so `SBUz.cenZ_units` applies at `qp := bV` and the guard's term stays
  in the census slot's `qa·uJ`: the constant is unchanged.

No premise carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBUz`'s (a collision has a member, its bound at two queries is below
`1`; control: the empty log has no collision).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRb2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBUz
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBUz2

open ZK60 ZK60.Sound ZK60.Exec ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPw (PredWR' predWR'_prob_le_256 predWR'_prefix bindRbC_prefix
  freshHit_prefix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PredWR (PredWR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb (RbC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (PreOut2 preOf RbC2 RbC2_bounded bindRbC2_prefix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBUz (XcZ noColl_prob)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (OqF AuContract)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (chainB)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)

section Guard

variable {L : ℕ} {σ : Type}

/-- **THE ONE CENSUS GUARD ON THE RECORDING CENSUS REPLAY.** -/
def XcZ2 (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ)
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (kJ : Dig) (J : JointGeo)
    (A : OC (QB L) Dig (σ × List (List UInt8))) (qa : ℕ) (rt : List (QB L × Dig) → Option Dig)
    (G : QB L → Dig) : Prop :=
  PredWR' qa rt ((A.bind (RbC2 au tags C nL P2 kJ J)).runLog G).2
    ∨ ¬ NoCollL ((A.bind (RbC2 au tags C nL P2 kJ J)).runLog G).2

/-- **ITS PROBABILITY** at a leaf computation's authenticator. -/
theorem xcZ2_prob_le {lr : LeafRule} (lo : LeafOC lr L) {oq : OqF L} (ac : AuContract (auLeaf lo.oc) lr oq)
    (tags : Role → MTag) (C : JointCfg) (nL : ℕ) (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2))
    (kJ : Dig) (J : JointGeo) (A : OC (QB L) Dig (σ × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa)
    (qPre : ℕ) (hPre : ∀ b, (P2 b).Bounded qPre) (rt : List (QB L × Dig) → Option Dig) :
    prH (XcZ2 (auLeaf lo.oc) tags C nL P2 kJ J A qa rt)
      ≤ (((qa + (qPre + (1200 + (7500 + chainB lo.bd J.later)))) * (3 * qa + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256
        + collBound (qa + (qPre + (1200 + (7500 + chainB lo.bd J.later)))) Dig := by
  have hB : (A.bind (RbC2 (auLeaf lo.oc) tags C nL P2 kJ J)).Bounded
      (qa + (qPre + (1200 + (7500 + chainB lo.bd J.later)))) :=
    OC.Bounded.bind hA (RbC2_bounded lo ac tags C nL P2 kJ J qPre hPre)
  refine le_trans (jprH_or _ _) (add_le_add ?_ ?_)
  · exact predWR'_prob_le_256 (A.bind (RbC2 (auLeaf lo.oc) tags C nL P2 kJ J)) qa _ hB rt
  · exact noColl_prob (A.bind (RbC2 (auLeaf lo.oc) tags C nL P2 kJ J)) _ hB

/-- `PredWR'` is monotone along log prefixes. -/
theorem predWR'_mono (qa : ℕ) (rt : List (QB L × Dig) → Option Dig) {Lg Lg' : List (QB L × Dig)}
    (h : PredWR' qa rt Lg) (hp : Lg <+: Lg') : PredWR' qa rt Lg' :=
  freshHit_prefix _ h hp

/-- No collision in a log: none in its prefix. -/
theorem noCollL_prefix {Lg Lg' : List (QB L × Dig)} (h : NoCollL Lg') (hp : Lg <+: Lg') : NoCollL Lg :=
  fun a ha b hb hab => h a (hp.subset ha) b (hp.subset hb) hab

/-- **Outside the recording guard, outside the census guard** (on `preOf P2`). -/
theorem not_xcZ_of_not_xcZ2 (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ)
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (kJ : Dig) (J : JointGeo)
    (A : OC (QB L) Dig (σ × List (List UInt8))) (qa : ℕ) (rt : List (QB L × Dig) → Option Dig) (G : QB L → Dig)
    (h : ¬ XcZ2 au tags C nL P2 kJ J A qa rt G) : ¬ XcZ (preOf P2) kJ J A qa rt G := by
  have hp := bindRbC2_prefix au tags C nL P2 kJ J A G
  intro hx
  refine h ?_
  rcases hx with hx | hx
  · exact Or.inl (predWR'_mono qa rt hx hp)
  · exact Or.inr (fun hn => hx (noCollL_prefix hn hp))

/-- **The first-rung prediction event lands in the recording guard.** -/
theorem predWR_census2 (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ)
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (kJ : Dig) (J : JointGeo)
    (A : OC (QB L) Dig (σ × List (List UInt8))) (G : QB L → Dig) (qa : ℕ) (rt : List (QB L × Dig) → Option Dig)
    (h : PredWR qa rt ((A.bind (preOf P2)).runLog G).2) :
    PredWR' qa rt ((A.bind (RbC2 au tags C nL P2 kJ J)).runLog G).2 :=
  predWR'_mono qa rt (predWR'_prefix qa rt h (bindRbC_prefix A (preOf P2) kJ J G))
    (bindRbC2_prefix au tags C nL P2 kJ J A G)

end Guard

/-! ## Non-vacuity -/

/-- `SBUz`'s non-vacuity. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.SBUz.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JRunSoundClosure.SBUz.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBUz2
