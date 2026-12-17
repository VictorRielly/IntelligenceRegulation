/-
Route (b1), D110, piece [D], `D2`: J's rule-`lr` block slot parameters are the legacy ones up to the two
opening-check fields (the block counterpart of `ZkSD2InC.jIn_premises`, for the block input halves).

`jPkR lr .. k = jNoLeg (shdU1_Pk0R lr .. k)` and `shdU1_Pk0R` is the legacy `shdU1_Pk0` with `covParamsW16` replaced by
its twin `covParamsW16R = { covParamsW16 .. with maskVerify := .., pcsVerify := .. }`. Each equation below is proved
on ONE side's definition (or generically over the option values `shdU1_Pk0` matches on); no definitional check
compares a legacy record with a rule-`lr` one.

* `jNoLeg_withV`: `jNoLeg` commutes with `ZkSD2InC.withV` (generic `rfl`).
* `covParamsW16R_withV`: the twin IS `withV (covParamsW16 ..) (maskFieldR lr tag 23) (pcsFieldR lr tag covRowsW16)`.
* `shdU1_Pk0R_withV`: branch by branch over the layer / block options and the calibration test.
* **`jPkR_withV`**: `jPkR lr .. k = withV (jNoLeg (shdU1_Pk0 .. k)) ..`; so every slot fact read through `define`,
  `draws`, `slotD`, `slotN`, `slotPolyK`, `slotPolynomial` (the `ZkSD2InC.*_withV` lemmas) transfers from the legacy
  block parameters to J's.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the opening-field replacement keeps the draws of the one-slot fixture;
failure control (`nonVacuity_discriminates`): the one-draw fixture has a nonzero draw count.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2InC

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkV

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule jPkR shdU1_Pk0R covParamsW16R maskFieldR pcsFieldR)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2InC (withV)

/-- `jNoLeg` commutes with the opening-field replacement. -/
theorem jNoLeg_withV (B : BlockParams)
    (mv : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (pv : (HIn → Dig) → Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr) :
    ZK60.J.Run.jNoLeg (withV B mv pv) = withV (ZK60.J.Run.jNoLeg B) mv pv := rfl

variable (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
  (co : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)

/-- The block twin is the legacy block parameters with the two opening-check fields replaced. -/
theorem covParamsW16R_withV (Ly : ShieldLayer) (Pb : ZK60.Block.BlockPublic (shieldShape Ly)) :
    covParamsW16R lr tag ioIn ioOut co Ly Pb =
      withV (ZK60.Exec.Block.Join.W16U1.Cover.covParamsW16 tag ioIn ioOut co Ly Pb) (maskFieldR lr tag 23)
        (pcsFieldR lr tag ZK60.Exec.Block.Join.W16U1.Cover.covRowsW16) := by
  unfold covParamsW16R withV
  rfl

/-- **`shdU1_Pk0R` is `shdU1_Pk0` up to the two opening-check fields**, in every branch. -/
theorem shdU1_Pk0R_withV (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    shdU1_Pk0R lr tag ioIn ioOut co Rp k =
      withV (shdU1_Pk0 tag ioIn ioOut co Rp k) (maskFieldR lr tag 23)
        (pcsFieldR lr tag ZK60.Exec.Block.Join.W16U1.Cover.covRowsW16) := by
  unfold shdU1_Pk0R shdU1_Pk0
  generalize shieldExportU1[min k 25]? = oL
  generalize Rp.blks[min k 25]? = oB
  rcases oL with _ | Ly <;> rcases oB with _ | b
  · exact covParamsW16R_withV lr tag ioIn ioOut co _ _
  · exact covParamsW16R_withV lr tag ioIn ioOut co _ _
  · exact covParamsW16R_withV lr tag ioIn ioOut co _ _
  · dsimp only
    by_cases hcal : b.cal = shieldCal Ly
    · rw [dite_eq_left hcal, dite_eq_left hcal]
      exact covParamsW16R_withV lr tag ioIn ioOut co _ _
    · rw [dite_eq_right hcal, dite_eq_right hcal]
      exact covParamsW16R_withV lr tag ioIn ioOut co _ _

/-- **J's block slot parameters are the legacy ones up to the two opening-check fields.** -/
theorem jPkR_withV (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    jPkR lr tag ioIn ioOut co Rp k =
      withV (ZK60.J.Run.jNoLeg (shdU1_Pk0 tag ioIn ioOut co Rp k)) (maskFieldR lr tag 23)
        (pcsFieldR lr tag ZK60.Exec.Block.Join.W16U1.Cover.covRowsW16) := by
  unfold jPkR
  rw [shdU1_Pk0R_withV]
  rfl

/-! ## Non-vacuity -/

/-- Premise: the slot index is `0`. Honest: the opening-field replacement keeps the one-slot fixture's draw count
(`0`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ULift ℕ
  premises n := n.down = 0
  honestAccepts n :=
    (ZK60.J.Run.jNoLeg (withV ZkSD2Acc.nvSlotP (fun _ _ _ _ _ => .error "") (fun _ _ _ _ _ _ => .error ""))).draws
      n.down = ZkSD2Acc.nvSlotP.draws n.down

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨0⟩, rfl, rfl⟩

/-- **Failure control**: the one-draw fixture's replaced parameters have a nonzero draw count. -/
theorem nonVacuity_discriminates :
    (withV ZkSD2Def.nvDefP (fun _ _ _ _ _ => .error "") (fun _ _ _ _ _ _ => .error "")).draws 0 ≠ 0 := by
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkV
