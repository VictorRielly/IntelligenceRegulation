/-
Item 4 of the J8 lane record, the pins: `CursorAsmJ.cursorJG3_dSample`'s two public premises come from
`SealedFreshS.JConfigPins` through `SealedFreshS.shieldInstanceOk_S` (`hEmbFold`, `hV` of the deployed instance), so the
cursor premise `hCur` of `SealedFreshGC.jDeployed_complete_G3` is discharged.

* **`cursorJG3_pins`**: `HonestCursorJG3` at the deployed sample from `JConfigPins cfg`.
* **`jDeployed_complete_G4`**: `jDeployed_complete_G3` with `hCur` discharged. Premises: public facts (`hRValid`,
  `JConfigPins`, `BasePadsOk`, `BlockPadsOk`), the run shape, `TowerClaimsJ` (open, item 3) and squeeze freshness
  (the privacy lane's). v1's protocol (FINDING 10: the S statement is item 5).

Non-vacuity: `cursorJG3_pins` lifts the fixture of `CursorAsmJ` (slot `21` holds one `inp` table); failure control:
slot `20` holds none.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.CursorAsmJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2048

namespace ZK60.Lib.SegmentRun.JHonest.CursorPinsJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Sealed
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal
open ZK60.Lib.SegmentRun.JHonest.SealedCoverGC
open ZK60.Lib.SegmentRun.JHonest.SealedFreshS
open ZK60.Lib.SegmentRun.JHonest.SealedFactsS (TowerClaimsJ towerFactsJ_of)
open ZK60.Lib.SegmentRun.JHonest.CollFireJ (siteExtractorC siteExtractorC_bound_le)
open ZK60.Lib.SegmentRun.JHonest.HonestDetOkGC
open ZK60.Lib.SegmentRun.JHonest.CursorJGC
open ZK60.Lib.SegmentRun.JHonest.BlockCommitJ (BlockPadsOk)
open ZK60.Lib.SegmentRun.JHonest.HonestDetOkB
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK
open ZK60.Lib.SegmentRun.JHonest.HonestTowerFacts
open ZK60.Lib.SegmentRun.JHonest.HonestSampleData
open ZK60.Lib.SegmentRun.JHonest.CursorJ
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace (EntryFlags)
open ZK60.Exec.Block.DefW16 (rawProg cfgShieldU1)
open ZK60.Lib.SegmentRun.JHonest.SealedFreshGC

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)

/-- **`HonestCursorJG3` at the deployed sample from the configuration pins.** -/
theorem cursorJG3_pins (hPins : JConfigPins cfg) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (t0 : Tr) :
    HonestCursorJG3 (dInst Lq hL20 cfg tok v G cs) t0 (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) :=
  let hSI := shieldInstanceOk_S Lq hL20 R hR hWeights hIn hOut cfg rJ tJ rB tB hPins tok v G cs
  CursorAsmJ.cursorJG3_dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs t0 hSI.hEmbFold hSI.hV

/-- **Completeness of the deployed (v1) protocol with the cursor clauses discharged.** -/
theorem jDeployed_complete_G4 (hRValid : R.Valid) (hPins : JConfigPins cfg) (hPads : BasePadsOk dBase)
    (hBP : BlockPadsOk dBase)
    (hTC : ∀ tok v (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
      TowerClaimsJ (dInst Lq hL20 cfg tok v G cs) (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs))
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs))
    (hFresh : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSqueezeFreshSC Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
        (fun _ _ _ _ _ => False)) :
    Complete (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget :=
  jDeployed_complete_G3 Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid hPins hPads hBP
    (fun tok v hv G cs => cursorJG3_pins Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hPins tok v hv G cs _)
    hTC hFresh

end Final

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: slot `21` of the raw block program holds one `inp` table (the selected input lane the
cursor facts record). Failure control: slot `20` holds none. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises i := i = 21
  honestAccepts i := cmCountS .inp ((rawProg (cfgShieldU1 0 0)).getD i SlotS.empty).tabs = 1 ∧
    cmCountS .inp ((rawProg (cfgShieldU1 0 0)).getD 20 SlotS.empty).tabs = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(21 : ℕ), rfl, by decide +kernel, by decide +kernel⟩

end ZK60.Lib.SegmentRun.JHonest.CursorPinsJ
