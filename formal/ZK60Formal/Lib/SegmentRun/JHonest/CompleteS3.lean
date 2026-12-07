/-
The deployed completeness theorem with the temporary tower input discharged (`jDeployed_complete_S3`).

`SealedFactsS.jDeployed_complete_S2` took `TowerOkJK` as its one temporary input. The tower lane proves it outright
(`TowerBlockTower.towerOkJK_holds`, no premise), so the theorem below has the same conclusion
(`Complete ... εcTarget`, refusal `≤ 2^-40`) without that premise. The remaining premises are the public facts
(`hRValid`, `JConfigPins`, `BasePadsOk`, `BlockPadsOk`), the run shape of `R`, the cursor clauses `HonestCursorJ`,
the tower claim facts `TowerClaimsJ` and squeeze freshness.

Non-vacuity: `TowerOkJK` holds at every instance, transcript and sample.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SealedFactsS
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBlockTower

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2048

namespace ZK60.Lib.SegmentRun.JHonest.CompleteS3

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal
open ZK60.Lib.SegmentRun.JHonest.HonestSampleData
open ZK60.Lib.SegmentRun.JHonest.CursorJ
open ZK60.Lib.SegmentRun.JHonest.SealedFreshS
open ZK60.Lib.SegmentRun.JHonest.SealedFactsS
open ZK60.Lib.SegmentRun.JHonest.BlockCommitJ
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig jDeployedShieldProtocol)

section Deployed

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **Completeness of the deployed protocol** (`Complete ... εcTarget`, refusal `≤ 2^-40`), with the tower input
discharged (`TowerBlockTower.towerOkJK_holds`). -/
theorem jDeployed_complete_S3 (hRValid : R.Valid) (hPins : JConfigPins cfg) (hPads : BasePadsOk dBase)
    (hBP : BlockPadsOk dBase)
    (hCur : ∀ tok v (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
      HonestCursorJ (dInst Lq hL20 cfg tok v G cs) (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs))
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs))
    (hTC : ∀ tok v (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
      TowerClaimsJ (dInst Lq hL20 cfg tok v G cs) (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs))
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs))
    (hFresh : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSqueezeFreshS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
        (fun _ _ _ _ _ => False)) :
    Complete (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget :=
  jDeployed_complete_S2 Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid hPins hPads hBP hCur
    (fun _ _ _ _ _ => TowerBlockTower.towerOkJK_holds _ _ _) hTC hFresh

end Deployed

/-! ## Non-vacuity -/

/-- Non-vacuity: the module's statement, plus the OUT-C slot schedule `(m, k, d)` as the concrete fixture
(every scheduled slot has degree `≥ 1`); failure control: past the schedule the degree is `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ × ℕ)
  premises L := L =
    [(12, 1, 2), (12, 1, 4), (1, 1, 3), (12, 1, 2), (12, 1, 4), (12, 1, 5), (12, 1, 3), (12, 1, 2)]
  honestAccepts L := (∀ (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample), TowerOkJK P t0 s) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨TowerBlockTower.towerOkJK_holds, ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.CompleteS3
