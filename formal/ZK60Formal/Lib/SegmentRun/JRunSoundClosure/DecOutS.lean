/-
Profile J v2 (D109), the reduction lane: **S's OUT-C decoder by queries**, the open parameter `decOut` of
`SBHBr.vOCS` (the coordinator's assignment of 2026-12-07, FINDING 27 ruling).

The privacy lane's gated `QLVDec.decodeOutOC` reads OUT-C's joint endpoint (`OutWire.decodeJointOut`) through the
leaf computation's group reader; at S's leaf computation `lrV2OC` (one salted query per leaf) and S's OUT-C geometry
`DecIO.gOut` with the instance's mask tag it is S's run verifier's `decodeOut` (`LeafRuleRun`'s field at `lrV2`),
by queries.

* **`decOutS`** (S's OUT-C decoder of a statement), **`decOutS_run`** (its run is `decodeJointOut` read with
  `expandOutR lrV2` at the instance's mask tag and `gOut`: the S run verifier's field);
* **`decOutS_bounded`**: at most `11,008` queries (`QLVDec.decodeOutOC_bounded` at `lrV2OC.bd = 1`, its group budget
  `QLVDec.outGrpB` being `QCntS.outBR`; `QCntS.outNdS_eq`);
* **`vOCS_decOutS_bounded`**: S's recording pass with this decoder asks at most `qPreS = 1,353,577 ≤ 2^25` queries
  (`QCntS.vOCS_bounded`), so census group 1's pass budget no longer takes the decoder as an argument.

No premise carries a conclusion. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a concrete stage geometry with S's
OUT-C mask geometry the privacy lane's group budgets sum to `11,008` (`outGrp_S`); failure control: at the two-query
leaf they sum to `11,776 > 11,008`, so the leaf computation is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.QCntS
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLVDec
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFix
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandOutR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.QLVDec (decodeOutOC decodeOutOC_run decodeOutOC_bounded outGrpB opsB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QCntS (outBR outNdS_eq outNdS_two qPreS qPreS_le vOCS_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (gOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)

section AtS

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **S's OUT-C decoder of a statement, by queries**: `decodeOutOC` at S's leaf computation `lrV2OC`, the instance's
mask tag, S's OUT-C geometry `gOut` and the deployed joint geometry. -/
noncomputable def decOutS (s : ClsStmt Hdr) (bytes : List UInt8) (binding start : Dig) :
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) :=
  decodeOutOC (lrV2OC (L := Lq)) (cfg.pubAt s).maskTag (gOut (cfg.pubAt s)) OutWire.shield3bOutJointGeo bytes
    binding start

/-- **Its run is S's run verifier's `decodeOut`**: `decodeJointOut` read with `expandOutR lrV2` at the instance's mask
tag and OUT-C geometry. -/
theorem decOutS_run (G : QB Lq → Dig) (s : ClsStmt Hdr) (bytes : List UInt8) (binding start : Dig) :
    (decOutS Lq cfg s bytes binding start).run G
      = (OutWire.decodeJointOut (gOut (cfg.pubAt s)) OutWire.shield3bOutJointGeo
          (expandOutR lrV2 (liftH G) (cfg.pubAt s).maskTag (gOut (cfg.pubAt s))) binding start bytes).toOption :=
  decodeOutOC_run (lrV2OC (L := Lq)) G _ _ _ bytes binding start

/-- The privacy lane's group budget is the reduction lane's. -/
theorem outGrpB_eq (bd : ℕ) (g : StageGeom) (i : ℕ) : outGrpB bd g i = outBR bd g i := by
  unfold outGrpB outBR
  cases RetainedFrontier.outColumns g i <;> rfl

/-- **S's OUT-C decoder asks at most `11,008` queries.** -/
theorem decOutS_bounded (s : ClsStmt Hdr) (bytes : List UInt8) (binding start : Dig) :
    (decOutS Lq cfg s bytes binding start).Bounded 11008 := by
  refine (decodeOutOC_bounded (lrV2OC (L := Lq)) _ _ _ bytes binding start).mono (le_of_eq ?_)
  have hbd : (lrV2OC (L := Lq)).bd = 1 := rfl
  rw [← outNdS_eq cfg s, hbd]
  have h3 : ∀ b : ℕ → ℕ, opsB b 0 3 = ∑ j ∈ Finset.range 3, b j := fun b => by
    simp only [opsB, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.reduceAdd]
    ring
  rw [h3, Nat.add_zero]
  exact Finset.sum_congr rfl (fun j _ => outGrpB_eq 1 _ j)

/-- **S's recording pass with S's OUT-C decoder asks at most `qPreS = 1,353,577 ≤ 2^25` queries.** -/
theorem vOCS_decOutS_bounded (sJ : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
    (b : ClsStmt Hdr × JFrames) :
    (vOCS Lq cfg sJ (decOutS Lq cfg) d0 o0 b).Bounded qPreS ∧ qPreS ≤ 2 ^ 25 :=
  ⟨vOCS_bounded cfg Lq sJ (decOutS Lq cfg) d0 o0 b (fun r x y => decOutS_bounded Lq cfg b.1 r x y), qPreS_le⟩

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- **The privacy lane's OUT-C group budgets at S's mask geometry** (`shdP_stgDim`, `256` checks, path `12`): `11,008`
at the one-query leaf, `11,776` at the two-query leaf. -/
theorem outGrp_S (g : StageGeom) (h1 : g.g.blk = shdP_stgDim) (h2 : g.g.maskChecks = 256) (h3 : g.g.maskPath = 12) :
    ∑ j ∈ Finset.range 3, outGrpB 1 g j = 11008 ∧ ∑ j ∈ Finset.range 3, outGrpB 2 g j = 11776 := by
  simp only [outGrpB_eq]
  constructor
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, outBR, RetainedFrontier.outColumns, h1, h2, h3,
      shdP_stgDim]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, outBR, RetainedFrontier.outColumns, h1, h2, h3,
      shdP_stgDim]

/-- A concrete stage geometry with S's OUT-C mask geometry. -/
def fxSG : StageGeom where
  magic := []
  g := { SBFix.fxGeom with blk := shdP_stgDim, maskChecks := 256, maskPath := 12 }
  hasB := false
  closes := []
  total := 0
  index := 0

/-- Premises: a stage geometry with S's OUT-C mask geometry. Honest: the privacy lane's budgets there are `11,008` at
the one-query leaf; failure control: `11,776` at the two-query leaf (the leaf computation is load-bearing). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := StageGeom
  premises g := g.g.blk = shdP_stgDim ∧ g.g.maskChecks = 256 ∧ g.g.maskPath = 12
  honestAccepts g := ∑ j ∈ Finset.range 3, outGrpB 1 g j = 11008
    ∧ 11008 < ∑ j ∈ Finset.range 3, outGrpB 2 g j

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨fxSG, ⟨rfl, rfl, rfl⟩, ?_⟩
  obtain ⟨h1, h2⟩ := outGrp_S fxSG rfl rfl rfl
  exact ⟨h1, by rw [h2]; norm_num⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS
