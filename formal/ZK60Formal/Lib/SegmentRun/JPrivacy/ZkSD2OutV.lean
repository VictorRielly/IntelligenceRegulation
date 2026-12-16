/-
Route (b1), D110, piece [D], `D2`: J's OUT-C slot parameters (rule `lrV2`) in a one-sided generic normal form, for the
OUT-C input half (segment `27`).

`OutcV.bp` reads only the verifier's public data, geometry, dimensions and the two opening-check fields
(`maskVerify`, `pcsVerify`); the boundary fields (`bd`, `stageIndex`, `bVerify`) do not enter it. So two `OutcV`s with
equal public data, geometry and dimensions have the same slot parameters up to `withV` (`outcV_bp_withV`, proved by
destructuring the records: no concrete record is unfolded and no definitional check is made between two OUT-C
configurations' `bp`, a kernel hazard). J's OUT-C verifier has the legacy `shdVo`'s public data, geometry and dimensions
at the instance's verdict (`outcVR_*_nf`, `outcV_*_nf`, one-sided), so its slot parameters are `withV` of the legacy
ones (`jOut_bp_withV`), whose slot polynomials agree (`ZkSD2InC.slotPolynomial_withV`).

* **`outcV_bp_withV`** (generic);
* `jOutV_eq`, `outcVR_pub_nf`, `outcVR_geo_nf`, `outcVR_blk_nf`, `outcV_pub_nf`, `outcV_geo_nf`, `outcV_blk_nf`;
* **`jOut_bp_withV`**: J's OUT-C slot parameters are `withV (shdVo ..).bp ..` at the instance's verdict;
* `jOut_bLogN`: J's OUT-C slot log is `14`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): OUT-C has `8` slots in the segment schedule; failure control
(`nonVacuity_discriminates`): IN-C's count `4` differs.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2InC

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutV

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J
open ZK60.HonestClassify ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 shdP_outcVR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2InC (withV)

/-! ## 1. The generic bridge -/

/-- **Two OUT-C verifiers with the same public data, geometry and dimensions have the same slot parameters up to the
two opening-check fields** (generic: no concrete record is unfolded). -/
theorem outcV_bp_withV (V₁ V₂ : OutcV) (hp : V₁.pub = V₂.pub) (hg : V₁.geo = V₂.geo) (hb : V₁.blk = V₂.blk) :
    V₁.bp = withV V₂.bp V₁.maskVerify V₁.pcsVerify := by
  obtain ⟨p1, g1, b1, d1, s1, m1, pc1, bv1⟩ := V₁
  obtain ⟨p2, g2, b2, d2, s2, m2, pc2, bv2⟩ := V₂
  dsimp only at hp hg hb
  subst hp hg hb
  rfl

/-! ## 2. One-sided normal forms of J's OUT-C verifier -/

section Bridge

theorem jOutV_eq (lr : LeafRule) (P : ShieldInstance) :
    (shieldConfigR lr P).output =
      shdP_outcVR lr P.stageTag P.statement P.weightsDigest P.outRow P.verdict := rfl

variable (lr : LeafRule) (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow v : ℕ)

theorem outcVR_pub_nf : (shdP_outcVR lr tag Rp wDigest bOutRow v).pub = rcVerdict (shdP_outcPub Rp wDigest) v := by
  unfold shdP_outcVR LeafRuleExec.outcVAtR
  dsimp only
  rfl

theorem outcVR_geo_nf : (shdP_outcVR lr tag Rp wDigest bOutRow v).geo = shdP_outcGeo bOutRow := by
  unfold shdP_outcVR LeafRuleExec.outcVAtR
  dsimp only
  rfl

theorem outcVR_blk_nf : (shdP_outcVR lr tag Rp wDigest bOutRow v).blk = shdP_stgDim := by
  unfold shdP_outcVR LeafRuleExec.outcVAtR
  dsimp only
  rfl

theorem outcV_pub_nf : (shdVo tag Rp wDigest bOutRow v).pub = rcVerdict (shdP_outcPub Rp wDigest) v := rfl

theorem outcV_geo_nf : (shdVo tag Rp wDigest bOutRow v).geo = shdP_outcGeo bOutRow := rfl

theorem outcV_blk_nf : (shdVo tag Rp wDigest bOutRow v).blk = shdP_stgDim := rfl

/-- **J's OUT-C slot parameters in normal form**: the legacy `shdVo`'s at the instance's verdict, with the two
opening-check fields replaced. -/
theorem jOut_bp_withV (P : ShieldInstance) :
    (shieldConfigR lrV2 P).output.bp =
      withV (shdVo P.stageTag P.statement P.weightsDigest P.outRow P.verdict).bp
        (shieldConfigR lrV2 P).output.maskVerify (shieldConfigR lrV2 P).output.pcsVerify :=
  outcV_bp_withV _ _
    ((congrArg OutcV.pub (jOutV_eq lrV2 P)).trans ((outcVR_pub_nf ..).trans (outcV_pub_nf ..).symm))
    ((congrArg OutcV.geo (jOutV_eq lrV2 P)).trans ((outcVR_geo_nf ..).trans (outcV_geo_nf ..).symm))
    ((congrArg OutcV.blk (jOutV_eq lrV2 P)).trans ((outcVR_blk_nf ..).trans (outcV_blk_nf ..).symm))

/-- J's OUT-C slot log is `14`. -/
theorem jOut_bLogN (P : ShieldInstance) : (shieldConfigR lrV2 P).output.geo.bLogN = 14 := by
  rw [jOutV_eq, outcVR_geo_nf]
  rfl

end Bridge

/-! ## 3. Non-vacuity -/

/-- Premise: the segment is `27`. Honest: it has `8` slots. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 28
  premises s := s.val = 27
  honestAccepts s := shdSegNS s = 8

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨27, by decide⟩, rfl, by show shdSegNS ⟨27, by decide⟩ = 8; decide⟩

/-- **Failure control**: segment `0` (IN-C) has `4` slots, not `8`. -/
theorem nonVacuity_discriminates : shdSegNS ⟨0, by decide⟩ ≠ 8 := by
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutV
