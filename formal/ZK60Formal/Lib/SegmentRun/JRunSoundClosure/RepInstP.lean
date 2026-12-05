/-
D102 step 7, J7 closure, item 4 continued: **the installed record's block computation premise with the geometry
LINKED to `jPk`** (`RepInstG.jDecRef_pub` feeds `RepInstG.jcInst_blkRepHG`).

`RepInstG.jDecRef_pub` gives the installed decoder's refinement at the PUBLIC INSTANCE's block geometry
`(V.blocksAt k).P.geom`; `RepInstG.jcInst_blkRepHG` needs it at `jPk`'s geometry. This file:
* `JGeomJ V tag ioIn ioOut checkOpening Rp` (premise on the public instance only: block `k`'s parameters' geometry is
  `jPk`'s, every `k`), **`shieldPublic_geomJ`** (it HOLDS at the installed public instance `shieldPublic P R`, with
  `jPk`'s arguments read off the shield instance `P`, by definition);
* **`jDecRef_pubJ`** (the installed decoder meets `JDecRef` at `jPk`'s geometry under `JGeomJ`);
* **`jcInst_blkRepPub`** (`JcBlkRepH` for the installed run steps `runStepsPub (liftH G) V`, the stage digests
  `V.blockDigest`, under `JGeomJ` alone: `hRs` is `RunPub.runStepsPub_absorbStage`), **`jcInst_blkRepShield`** (at
  `shieldPublic P R`: no premise).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `JGeomJ` holds at `shieldPublic P R` for every shield instance and run
data (`shieldPublic_geomJ`); failure fixture `fxGeom_fail`: a public instance whose block parameters' geometry differs
from `jPk`'s at block `0` violates `JGeomJ` (so it is a real condition on `V`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepInstG

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstP

open ZK60
open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Hdr4
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstG
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockWire (blockTowerCap maskColumns retainedMaskExtent)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance PublicRunData shieldPublic Layout)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub runStepsPub_absorbStage)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP)
open ZK60.Circuit (gP GF)

/-! ## 1. The geometry link -/

section Geom

variable {PB : Type}

/-- **The public instance's block geometry is `jPk`'s** (every block; a premise on the public instance only). -/
def JGeomJ (V : PublicInstance PB) (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) : Prop :=
  ∀ k, (V.blocksAt k).P.geom = (jPk tag ioIn ioOut checkOpening Rp k).geom

/-- **`JGeomJ` HOLDS at the installed public instance** `shieldPublic P R`, `jPk` read at the shield instance's stage
tag, IO sizes, opening check and statement (by definition: `blocksAt k` is the tower backend's block verifier at
`jPk … k`). -/
theorem shieldPublic_geomJ (P : NativeWiring.ShieldInstance) (R : PublicRunData PB) :
    JGeomJ (shieldPublic P R) P.stageTag P.ioIn P.ioOut P.checkOpening P.statement :=
  fun _ => rfl

/-- **The installed decoder meets `JDecRef` at `jPk`'s geometry** under `JGeomJ` (the extent limits and the expansion
read block `k` of the public instance, as in `RepInstG.jDecRef_pub`). -/
theorem jDecRef_pubJ {L : ℕ} (V : PublicInstance PB) (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (hV : JGeomJ V tag ioIn ioOut checkOpening Rp) :
    JDecRef (L := L) (fun G => runStepsPub (liftH G) V) (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom)
      (fun k => jLimit (V.blocksAt k).P.geom blocks (k + 1) (V.blocksAt k).revision2 blockTowerCap)
      (fun k => retainedMaskExtent (V.blocksAt k).P.geom)
      (fun G k => RetainedFrontier.expand (liftH G) V.maskTag (maskColumns (V.blocksAt k).P.geom)) blockTowerCap := by
  have hg : (fun k => (V.blocksAt k).P.geom) = fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom := funext hV
  intro G j raw b p r h
  have h1 := jDecRef_pub (L := L) V G j raw b p r h
  rw [hg] at h1
  exact h1

end Geom

/-! ## 2. The block computation premise at the installed record -/

section Inst

variable {L : ℕ} {PB FP : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first0 : BlockSrc → FirstBlock FP)

/-- **`JcBlkRepH` for the installed run steps** (`runStepsPub (liftH G) V`, stage digests `V.blockDigest`) at J's
installed instance, under `JGeomJ` alone. -/
theorem jcInst_blkRepPub (V : PublicInstance PB) (hV : JGeomJ V tag ioIn ioOut checkOpening Rp)
    (F : FirstOC L BlockSrc FP) (d0 : BlockSrc × List Fp2 × List Fp2) :
    JcBlkRepH (fun G => runStepsPub (liftH G) V)
      (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags (jCfgV2 kOpen nttLog)
      F.fH (fun _ => 23) V.blockDigest
      (jcBlkOC (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) (fun _ => 23) V.blockDigest
        (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
        (jcSrcOC (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
          (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) d0)
        (jcTermOCH tags (jCfgV2 kOpen nttLog) F (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))) :=
  jcInst_blkRepHG tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F _ _ _ blockTowerCap
    (fun G => runStepsPub (liftH G) V) (jDecRef_pubJ V tag ioIn ioOut checkOpening Rp hV) V.blockDigest
    (fun G => runStepsPub_absorbStage (liftH G) V) d0

/-- **`JcBlkRepH` at the installed public instance `shieldPublic P R`** (no premise). -/
theorem jcInst_blkRepShield (P : NativeWiring.ShieldInstance) (R : PublicRunData PB)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : BlockSrc → FirstBlock FP) (F : FirstOC L BlockSrc FP)
    (d0 : BlockSrc × List Fp2 × List Fp2) :
    JcBlkRepH (fun G => runStepsPub (liftH G) (shieldPublic P R))
      (jInstJ P.stageTag P.ioIn P.ioOut P.checkOpening P.statement srcEval tags kOpen nttLog first0) tags
      (jCfgV2 kOpen nttLog) F.fH (fun _ => 23) (shieldPublic P R).blockDigest
      (jcBlkOC (jInstJ P.stageTag P.ioIn P.ioOut P.checkOpening P.statement srcEval tags kOpen nttLog first0)
        (fun _ => 23) (shieldPublic P R).blockDigest
        (jcNBJ P.stageTag P.ioIn P.ioOut P.checkOpening P.statement srcEval tags kOpen nttLog first0)
        (jcSrcOC (jInstJ P.stageTag P.ioIn P.ioOut P.checkOpening P.statement srcEval tags kOpen nttLog first0)
          (jcNBJ P.stageTag P.ioIn P.ioOut P.checkOpening P.statement srcEval tags kOpen nttLog first0) d0)
        (jcTermOCH tags (jCfgV2 kOpen nttLog) F
          (jcNBJ P.stageTag P.ioIn P.ioOut P.checkOpening P.statement srcEval tags kOpen nttLog first0))) :=
  jcInst_blkRepPub P.stageTag P.ioIn P.ioOut P.checkOpening P.statement srcEval tags kOpen nttLog first0
    (shieldPublic P R) (shieldPublic_geomJ P R) F d0

end Inst

/-! ## Non-vacuity -/

section NonVac

variable {PB : Type}

/-- The fixture's public instance: `V` with block parameters' geometry carrying one legacy A group. -/
def fxBump (V : PublicInstance PB) : PublicInstance PB :=
  { V with blocksAt := fun k => { V.blocksAt k with
      P := { (V.blocksAt k).P with geom := { (V.blocksAt k).P.geom with aGroups := 1 } } } }

/-- **Failure fixture**: `fxBump V` violates `JGeomJ` at block `0` for every instance arguments (`jPk` has no legacy
A group), so `JGeomJ` is a real condition on the public instance. -/
theorem fxBump_fail (V : PublicInstance PB) (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) :
    ¬ JGeomJ (fxBump V) tag ioIn ioOut checkOpening Rp := by
  intro h
  have h0 : (1 : ℕ) = 0 := congrArg (fun g => g.aGroups) (h 0)
  exact absurd h0 one_ne_zero

/-- The component's non-vacuity (gate convention): `JGeomJ` HOLDS at the installed public instance `shieldPublic P R`
for every shield instance and run data, and (failure fixture) fails at `fxBump V` for every public instance. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (∀ (P : NativeWiring.ShieldInstance) (R : PublicRunData Unit),
      JGeomJ (shieldPublic P R) P.stageTag P.ioIn P.ioOut P.checkOpening P.statement)
    ∧ ∀ (V : PublicInstance Unit) (tag : MTag) (ioIn ioOut : ℕ)
      (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
      (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0),
      ¬ JGeomJ (fxBump V) tag ioIn ioOut checkOpening Rp

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fun P R => shieldPublic_geomJ P R, fun V tag ioIn ioOut checkOpening Rp =>
    fxBump_fail V tag ioIn ioOut checkOpening Rp⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstP
