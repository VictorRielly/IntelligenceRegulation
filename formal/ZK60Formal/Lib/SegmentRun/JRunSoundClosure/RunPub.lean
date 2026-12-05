/-
D102 step 7, lane J7 closure, session 18, option (A) piece 4 (Neon 2026-12-05T06:45:00Z): **the installed receipt
verifier's run components, named publicly.**

`JHonest/WireVerify.verifyReceipt` (public) is `ZK60.J.accept` at FOUR private components (`runSteps`, `stageSteps`,
`wireBlockTower`, `wireJointTower`). A statement about J's real verifier must name them. This file opens them
(`open private … from` the defining module; no change to `WireVerify.lean`) and gives each a public name that is
DEFINITIONALLY the private one:

* `runStepsPub`, `stageStepsPub`, `wireBlockTowerPub`, `wireJointTowerPub`;
* `verifyReceipt_pub`: `verifyReceipt H V frames = accept V.entry (runStepsPub H V) (jBlockSteps H V.blocksAt)
  (stageStepsPub H V) (wireBlockTowerPub H V) (wireJointTowerPub H V) blocks frames` (`rfl`: the same term);
* the record's field equations (`rfl`): `runStepsPub_state` (`Tr.state`), `_pos` (`posTag H`), `_decodeIn`
  (`InWire.decodeInstalledJInBytes H V.maskTag (InWire.jInStageGeom V.input) V.tokenRoot`), `_bindRoot`
  (`jBindRootC H V.stmtDigest`), `_absorbStage` (`jStageAbsC H V.blockDigest`), `_decodeFrame` (the guarded
  `BlockWire.decodeInstalledJBlock`), `_decodeOut` (`OutWire.decodeJointOut … (RetainedFrontier.expandOut H
  V.maskTag g) …`), `_evalClaims`, and the oracle-free flags.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every hash and instance the public record's tower and wire flags are
set and its keyed test reads the transcript's key (the zero transcript with key `none` is not keyed).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.WireVerify
import Batteries.Tactic.OpenPrivate
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (jCoreOf)
open ZK60.B6b.TowerExec (BlockSrc SiteJ)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance verifyReceipt)
open private runSteps stageSteps wireBlockTower wireJointTower from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify

variable {PublicBlock : Type}

/-- **The installed run record** (`WireVerify.runSteps`), public. -/
def runStepsPub (H : HIn → Dig) (V : PublicInstance PublicBlock) : RunSteps (Layout PublicBlock) :=
  runSteps H V

/-- **The installed stage record** (`WireVerify.stageSteps`), public. -/
def stageStepsPub (H : HIn → Dig) (V : PublicInstance PublicBlock) : StageSteps (Layout PublicBlock) :=
  stageSteps H V

/-- **The installed block tower** (`WireVerify.wireBlockTower`), public. -/
def wireBlockTowerPub (H : HIn → Dig) (V : PublicInstance PublicBlock) :
    ZK60.B6b.BlockTowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig (BlockSrc × List Fp2 × List Fp2)
      (List UInt8) :=
  wireBlockTower H V

/-- **The installed joint tower** (`WireVerify.wireJointTower`), public. -/
def wireJointTowerPub (H : HIn → Dig) (V : PublicInstance PublicBlock) :
    ZK60.B6b.TowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig (List SiteJ) OutWire.DecodedOutAttachment :=
  wireJointTower H V

/-- **The public receipt verifier IS J's `accept` at the public components** (the same term). -/
theorem verifyReceipt_pub (H : HIn → Dig) (V : PublicInstance PublicBlock) (frames : List (List UInt8)) :
    verifyReceipt H V frames = ZK60.J.accept V.entry (runStepsPub H V) (jBlockSteps H V.blocksAt)
      (stageStepsPub H V) (wireBlockTowerPub H V) (wireJointTowerPub H V) blocks frames := rfl

section Fields

variable (H : HIn → Dig) (V : PublicInstance PublicBlock)

theorem runStepsPub_state : (runStepsPub H V).state = Tr.state := rfl

theorem runStepsPub_pos : (runStepsPub H V).pos = posTag H := rfl

theorem runStepsPub_decodeIn : (runStepsPub H V).decodeIn
    = InWire.decodeInstalledJInBytes H V.maskTag (InWire.jInStageGeom V.input) V.tokenRoot := rfl

theorem runStepsPub_bindRoot : (runStepsPub H V).bindRoot = jBindRootC H V.stmtDigest := rfl

theorem runStepsPub_absorbStage : (runStepsPub H V).absorbStage = jStageAbsC H V.blockDigest := rfl

theorem runStepsPub_decodeFrame : (runStepsPub H V).decodeFrame = (fun k bytes binding start => do
    guard (V.layoutOk k)
    if hk : k < blocks then
      let p := V.blocksAt k
      let (dec, ending) ← (BlockWire.decodeInstalledJBlock H V.maskTag p.P.geom p.revision2 ⟨k, hk⟩ binding start
        bytes).toOption
      some ((jCoreOf dec, some dec.tower), ending)
    else none) := rfl

theorem runStepsPub_decodeOut : (runStepsPub H V).decodeOut = fun bytes binding start =>
    (OutWire.decodeJointOut (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk)
      OutWire.shield3bOutJointGeo
      (RetainedFrontier.expandOut H V.maskTag (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk))
      binding start bytes).toOption := rfl

theorem runStepsPub_evalClaims : (runStepsPub H V).evalClaims = WideExec.projectWide := rfl

theorem runStepsPub_load : (runStepsPub H V).load = V.load := rfl

theorem runStepsPub_passed : (runStepsPub H V).passed = V.passed := rfl

theorem runStepsPub_stageOk : (runStepsPub H V).stageOk = V.stageOk := rfl

theorem runStepsPub_layoutOk : (runStepsPub H V).layoutOk = V.layoutOk := rfl

theorem runStepsPub_boundary : (runStepsPub H V).boundary0 = V.inputLayoutOk
    ∧ (runStepsPub H V).boundaryL = V.outputLayoutOk := ⟨rfl, rfl⟩

theorem runStepsPub_flags : (runStepsPub H V).towerOk = true ∧ (runStepsPub H V).wireOk = true
    ∧ (runStepsPub H V).keyed = fun t => t.key.isSome := ⟨rfl, rfl, rfl⟩

end Fields

/-! ## Non-vacuity -/

/-- The zero transcript, unkeyed. -/
def trU : Tr := ⟨zeroDig, 0, none⟩

/-- The component's non-vacuity (gate convention): at every hash and instance the public record's tower and wire
flags are set, and it does NOT call the unkeyed zero transcript keyed. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := ∀ (H : HIn → Dig) (V : PublicInstance Unit),
    (runStepsPub H V).towerOk = true ∧ (runStepsPub H V).wireOk = true ∧ (runStepsPub H V).keyed trU = false

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub
