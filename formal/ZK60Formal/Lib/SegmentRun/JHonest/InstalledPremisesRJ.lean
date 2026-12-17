/-
Order b1 (c) of the J8 lane record (FINDING 12 ruling (a)), the installed inputs: **the public `Dim` facts, the slot
data law and the block `M` opener law at the leaf-rule producer, and the attached joint tower read at the leaf rule.**

The twins of `InstalledPremises.incDims` / `outcDims` (at `LeafRuleExec.shdP_incVR` / `shdP_outcVR`, whose `pub`, `blk`
and `ed` fields are the v1 records': `incVAtR` / `outcVAtR` change only the opening-check fields), of
`InstalledPremises.algorithms_slotCanon` / `algorithms_blockMask` (at `LeafRuleRun.algorithmsR lr`, whose slot data
are `ConcreteSlots.slotData` as at v1 and whose block `M` opener is `maskFromR lr`), and of
`WireVerify.jointTower_verifyWire` (at `LeafRuleRun.jointTowerR lr`, through the reduction lane's
`CenVerSJ.jointTowerR_verifyDecoded`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `InstalledPremises`' one-row table meets the DATA premise `TableOk`;
failure control: its ragged twin does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlockFramePropsRJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenVerSJ
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledPremises

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.InstalledPremisesRJ

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (Role SiteJ JointCfg)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk DimOf)
open ZK60.Lib.SegmentRun.JHonest.SlotCanonLaw (DataCanon)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule shdP_incVR shdP_outcVR jointVerifyXR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR jointTowerR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

variable (lr : LeafRule)

/-! ## 1. Public `Dim` facts -/

theorem incDimsR (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ) :
    DimOf (shdP_incVR lr tag Rp embDigest embFold bInRow).pub.lt (shdP_incVR lr tag Rp embDigest embFold bInRow).blk ∧
      DimOf (shdP_incVR lr tag Rp embDigest embFold bInRow).pub.epLogN
        (shdP_incVR lr tag Rp embDigest embFold bInRow).ed ∧
      (shdP_incVR lr tag Rp embDigest embFold bInRow).blk.encCols ≤ 2 ^ 64 ∧
      (shdP_incVR lr tag Rp embDigest embFold bInRow).ed.encCols ≤ 2 ^ 64 :=
  InstalledPremises.incDims tag Rp embDigest embFold bInRow

theorem outcDimsR (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (wDigest : Dig)
    (bOutRow v : ℕ) :
    DimOf (shdP_outcVR lr tag Rp wDigest bOutRow v).pub.lt (shdP_outcVR lr tag Rp wDigest bOutRow v).blk ∧
      (shdP_outcVR lr tag Rp wDigest bOutRow v).blk.encCols ≤ 2 ^ 64 :=
  InstalledPremises.outcDims tag Rp wDigest bOutRow v

/-! ## 2. The slot data and the block `M` opener of the leaf-rule producer -/

section Algorithms

variable (C : NativeWiring.NativeConfig) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

theorem algorithmsR_slotCanon (s : NativeWiring.NativeSample) :
    (∀ ch ix x, DataCanon ((algorithmsR lr C U hbij).inSlot s ch ix x)) ∧
      (∀ ix x, DataCanon ((algorithmsR lr C U hbij).outSlot s ix x)) ∧
      ∀ k ix x, DataCanon ((algorithmsR lr C U hbij).blockSlot s k ix x) :=
  ⟨fun _ _ _ => SlotCanonLaw.slotData_canon U hbij _ _ _ _ _ _,
    fun _ _ => SlotCanonLaw.slotData_canon U hbij _ _ _ _ _ _,
    fun _ _ _ => SlotCanonLaw.slotData_canon U hbij _ _ _ _ _ _⟩

theorem algorithmsR_blockMask (s : NativeWiring.NativeSample) (k : Fin blocks) :
    ∀ root fs t m, ((algorithmsR lr C U hbij).blockOpen s k).mask root fs t = .ok m → MaskCanon m :=
  BlockFramePropsRJ.maskFromR_canon lr C.H C.stageTag U hbij 23 (s.middle k).mask

end Algorithms

/-! ## 3. The attached joint tower at the leaf rule -/

/-- A parsed OUT-C attachment's joint tower at rule `lr` is `jointVerifyXR lr` on its bytes (twin of
`WireVerify.jointTower_verifyWire`). -/
theorem jointTowerR_verifyWire (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg)
    (g : StageGeom) (expand : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (binding startTag : Dig) (bytes : List UInt8) (seg : StageSeg)
    (proof : OutWire.DecodedOutAttachment) (endTag : Dig) (t : Tr) (root : Dig) (claims : List SiteJ)
    (h : OutWire.decodeJointOut g C.geo expand binding startTag bytes = .ok (seg, proof, endTag)) :
    ZK60.B6b.jointVerify (jointTowerR lr H tags C) root claims proof t =
      jointVerifyXR lr H tags C t root claims proof.bytes := by
  obtain ⟨_, _, _, hd⟩ := OutWire.decodeJointOut_spec g C.geo expand binding startTag bytes seg proof endTag h
  exact ZK60.Lib.SegmentRun.JRunSoundClosure.CenVerSJ.jointTowerR_verifyDecoded lr H tags C t root claims proof hd

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a table; premise: it is `InstalledPremises`' one-row table; conclusion: it meets `TableOk`,
and (failure control) the ragged table with an empty column does not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ZK60.HonestOpen.Table
  premises T := T = InstalledPremises.jwTable
  honestAccepts T := TableOk T ∧ ¬ TableOk InstalledPremises.jwRagged

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨InstalledPremises.jwTable, rfl, InstalledPremises.jwTable_ok, fun h => by
    have := h.2 0
    simp [InstalledPremises.jwRagged] at this⟩

end ZK60.Lib.SegmentRun.JHonest.InstalledPremisesRJ
