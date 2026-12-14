/-
The tower witness facts at the deployed sample with the sampler facts derived (item 2 of the J8 lane record), and the
deployed completeness assembly on the remaining claim facts.

`HonestTowerFacts.TowerFactsJ` has five fields. At the deployed sample three follow from the sampler and public facts:
* `jointCoins`, `blkCoins`: `SampledCoinsJ.dSample_jointTowerCoins`, `dSample_blkTowerCoins` (no premise);
* `blkCommit`: `BlockCommitJ.blkCommit_of` (public premise `BlockPadsOk dBase`: the block source pads are base draws).
What remains is `TowerClaimsJ`: the joint census claims and the block source claims are true on the committed data and
well formed, at the producer's reachable points (items 2 (a) / (b), still open; they follow from the slot loop's claim
construction, item 3).

* `towerFactsJ_of`: `TowerClaimsJ` + `BlockPadsOk dBase` give `TowerFactsJ` at the deployed sample.
* **`jDeployed_complete_S2`**: `SealedFreshS.jDeployed_complete_S` with `TowerFactsJ` replaced by `BlockPadsOk dBase`
  and `TowerClaimsJ`.

Non-vacuity: `TowerClaimsJ` projects from `TowerFactsJ` (`claims_of_facts`), so it is inhabited wherever the facts are;
the sampler parts have their witnesses and fixtures in `SampledCoinsJ` / `BlockCommitJ`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SealedFreshS
import ZK60Formal.Lib.SegmentRun.JHonest.BlockCommitJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2048

namespace ZK60.Lib.SegmentRun.JHonest.SealedFactsS

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK
open ZK60.Lib.SegmentRun.JHonest.HonestTowerFacts
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal
open ZK60.Lib.SegmentRun.JHonest.HonestSampleData
open ZK60.Lib.SegmentRun.JHonest.CursorJ
open ZK60.Lib.SegmentRun.JHonest.SealedFreshS
open ZK60.Lib.SegmentRun.JHonest.SampledCoinsJ
open ZK60.Lib.SegmentRun.JHonest.BlockCommitJ
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig jDeployedShieldProtocol)

/-- **The remaining tower witness facts**: `TowerFactsJ`'s claim fields (true and well-formed joint census and block
source claims at the producer's reachable points). -/
structure TowerClaimsJ (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop where
  jointClaims : ∀ (trIn : Tr) (pairs : LivePairs) (census : Census),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs .outC →
    pairs.next = census.length → CensusInv census →
    let vo := outInstanceV P
    let head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) trIn
    let bga := OutcV.bga head.draws
    let cur0 := OwnedSchedule.slotStart head pairs census
    ∀ slots cur1,
      OwnedSchedule.proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
        s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, cur1) →
      ∀ (src : ProverTower.Committed),
        TowerBackend.jointCommit P.H P.towerTags P.jointKey 21 s.joint (s.prepared.filled s.unusedJoint) =
          some src →
      let sites := List.map WideExec.projectSite cur1.census
      SitesWellFormed (jointCfgJ P) sites ∧
        TowerClaimsTrue (jointCfgJ P).geo.src src.source.data 0 (sites.map fun c => (c.terms, c.value))
  blkClaims : ∀ (k : Fin blocks) (trIn : Tr) (pairs : LivePairs) (census : Census),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs (.block k) →
    pairs.next = census.length → CensusInv census →
    let v := (cfgAlgs P).middle k
    let ro := (cfgAlgs P).blockRoots s k
    let skim := InstalledCover28.blockCore ro.a ro.a ro.m
    let trAbs := jStageAbsC P.H P.blockDigest k.val trIn
    let bga := (jBga P.H v skim trAbs).1
    let core := InstalledCover28.blockCore ro.a (ro.h bga) ro.m
    let cur0 : OwnedSchedule.SlotCursor :=
      { recs := [], acc := {}, emitted := [], tr := jHdr P.H v core trAbs, pairs := pairs, census := census }
    ∀ slots cur1,
      OwnedSchedule.proveLoop P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) ((cfgAlgs P).blockSlot s k)
        s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 23 0 cur0 = .ok (slots, cur1) →
      let csA := cur1.acc.claims.a
      let csH := cur1.acc.claims.h ++ [v.P.logupSumClaim]
      ∀ src va vh, OwnedBlock.openingInput v.srcEval csA csH = .ok (src, va, vh) →
      ∀ (ca ch : ProverTower.Committed), blockSourceA P s k = some ca → blockSourceH P s k bga = some ch →
      TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data) 0 src.a ∧
        TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data)
          (blockGeoJ P).a.rows src.h ∧
        BlockClaimsWellFormed (blockGeoJ P) src va vh

/-- `TowerClaimsJ` is the claim part of `TowerFactsJ`. -/
theorem claims_of_facts (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (h : TowerFactsJ P t0 s) : TowerClaimsJ P t0 s :=
  ⟨h.jointClaims, h.blkClaims⟩

section Deployed

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **`TowerFactsJ` at the deployed sample** from the claim facts and the public block-pad fact; the coin shapes and
the block commitments are the sampler's. -/
theorem towerFactsJ_of (hBP : BlockPadsOk dBase) (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (t0 : Tr)
    (hTC : TowerClaimsJ (dInst Lq hL20 cfg tok v G cs) t0
      (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)) :
    TowerFactsJ (dInst Lq hL20 cfg tok v G cs) t0 (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) :=
  ⟨dSample_jointTowerCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs,
    fun k => dSample_blkTowerCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs k,
    hTC.jointClaims, blkCommit_of Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hBP G cs t0, hTC.blkClaims⟩

/-- **Completeness of the deployed protocol** (`Complete ... εcTarget`, refusal `≤ 2^-40`) from public facts
(`hRValid`, `JConfigPins cfg`, `BasePadsOk dBase`, `BlockPadsOk dBase`), the witness relation's run shape (`hR`,
`hWeights`, `hIn`, `hOut`), and, at every admissible input, oracle and coin: the cursor clauses `HonestCursorJ`, the
temporary tower input `TowerOkJK`, the tower claim facts `TowerClaimsJ` and squeeze freshness. -/
theorem jDeployed_complete_S2 (hRValid : R.Valid) (hPins : JConfigPins cfg) (hPads : BasePadsOk dBase)
    (hBP : BlockPadsOk dBase)
    (hCur : ∀ tok v (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
      HonestCursorJ (dInst Lq hL20 cfg tok v G cs) (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs))
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs))
    (hTow : ∀ tok v (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
      TowerOkJK (dInst Lq hL20 cfg tok v G cs) (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs))
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs))
    (hTC : ∀ tok v (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
      TowerClaimsJ (dInst Lq hL20 cfg tok v G cs) (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs))
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs))
    (hFresh : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSqueezeFreshS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
        (fun _ _ _ _ _ => False)) :
    Complete (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget :=
  jDeployed_complete_S Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid hPins hPads hCur hTow
    (fun tok v hv G cs => towerFactsJ_of Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hBP tok v hv G cs _
      (hTC tok v hv G cs)) hFresh

end Deployed

/-! ## Non-vacuity -/

/-- Non-vacuity: the module's statement, plus the block slot schedule `(m, k, d)` as the concrete fixture
(every scheduled slot has degree `≥ 1`); failure control: past the schedule the degree is `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ × ℕ)
  premises L := L =
    [(19, 1, 4), (19, 1, 4), (7, 1, 3), (14, 1, 4), (19, 1, 3), (12, 1, 2), (12, 1, 2), (12, 1, 2), (10, 2, 3),
    (10, 2, 3), (12, 1, 2), (12, 1, 2), (12, 1, 2), (14, 1, 2), (19, 1, 5), (19, 1, 4), (17, 1, 4), (19, 1, 4),
    (21, 1, 5), (14, 1, 3), (14, 1, 2), (19, 1, 2), (19, 1, 2)]
  honestAccepts L := (∀ (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample),
      TowerFactsJ P t0 s → TowerClaimsJ P t0 s) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨claims_of_facts, ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.SealedFactsS
