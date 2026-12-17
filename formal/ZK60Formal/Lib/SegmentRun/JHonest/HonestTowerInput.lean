/-
The one temporary input of the J8 completeness assembly: the installed B6b tower provers succeed at the producer's
reachable inputs (`TowerOkJ`, taken as `hTowerOk`).

This is the only premise of the J8 assembly that carries a conclusion. It is a temporary interface, to be discharged by
the tower-completeness lane (`JHonest/Tower*.lean`): the B6b tower's honest success on true claims (block tower and
OUT-C joint tower) and the verifier half (`firstBlockReplay` / `firstJoint`, `laterChain` on the honest rungs).

* `BlkTowerOk`: at every reachable block state (the prefix of `InstalledCover28Base.HonestSampleDetOk.hBlkDet`), after
  the block's honest slot loop returns and `OwnedBlock.openingInput` reads its claims, the installed block tower opener
  returns bytes and the installed block verifier's compact step (`towerStep`) accepts them. This is exactly the tower
  conjunct of `hBlkDet`, the form `BlockEncodeHonest.blk_encode_ok` consumes (`hTw`).
* `JointTowerOk`: at every reachable OUT-C state (the prefix of `hOutDet`), after the OUT-C slot loop returns, the
  installed joint tower prover succeeds on the source the producer committed (`jointCommit` of the sealed filled
  planes) and the projected census. This is the form `OutEncodeHonest.attach_iff_produce` reduces the attachment to.
  Unlike `hOutDet`, the source is not universally quantified.

Non-vacuity: the installed block tower prover succeeds on the miniature A/H source
(`ProverBlockTower.miniatureBlock_roundTrip`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Base

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.HonestTowerInput

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv

/-- **Block tower success at reachable states** (temporary input, tower lane). -/
def BlkTowerOk (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop :=
  ∀ (k : Fin blocks) (trIn : Tr) (pairs : LivePairs) (census : Census),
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
      ∀ afterMask, ∃ tb et,
        ((cfgAlgs P).blockOpen s k).tower bga core.aRoot core.hRoot src va vh afterMask = .ok tb ∧
        towerStep P.H v core.aRoot core.hRoot csA csH tb afterMask = some et

/-- **OUT-C joint tower success at reachable states** (temporary input, tower lane). -/
def JointTowerOk (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop :=
  ∀ (trIn : Tr) (pairs : LivePairs) (census : Census),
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
      ∀ ending, ∃ out,
        ProverTower.produceJointTower P.H P.towerTags (InstalledProducer.attachmentCfg P.jointKey 21) src
          (List.map WideExec.projectSite cur1.census) ending s.joint.switch = some out

/-- **`hTowerOk`**: the one temporary input of the J8 assembly. Discharged by the tower-completeness lane. -/
structure TowerOkJ (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop where
  blk : BlkTowerOk P t0 s
  joint : JointTowerOk P t0 s

/-! ## Non-vacuity: the installed block tower prover succeeds on a miniature source -/

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises keyed := keyed = true
  honestAccepts keyed := (ProverBlockTower.miniatureBlockRead keyed).isSome = true

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(true : Bool), rfl, ?_⟩
  show (ProverBlockTower.miniatureBlockRead true).isSome = true
  rw [ProverBlockTower.miniatureBlock_roundTrip.1]
  rfl

end ZK60.Lib.SegmentRun.JHonest.HonestTowerInput
