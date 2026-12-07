/-
The witness facts (a)-(c) the corrected tower input `HonestTowerInputK.TowerOkJK` takes, stated at the producer's
reachable points (`TowerFactsJ`), and keyedness of the transcripts the covers hand to it.

`TowerFactsJ` names, as facts about the witness relation and the sampler, what the tower provers need:
* `jointCoins`, `blkCoins` (c): the joint and block tower coins have the installed shapes (sampler facts, as
  `CommitTotal.JointCoinsOk`);
* `jointClaims` (a)+(b): at every reachable OUT-C point, after the slot loop, the projected census is well formed and
  true on the committed joint source's data;
* `blkCommit`: at every reachable block point both block sources commit (sampler data and pad shapes);
* `blkClaims` (a)+(b): at every reachable block point, after the slot loop and `openingInput`, the source claims are
  true on the committed A/H union and well formed.
No field mentions a proof object, a verifier's acceptance or a tower prover's output.

Keyedness (proved): `jStageAbsC_key` (the run-stage absorbs keep the key).

Non-vacuity: `HonestTowerInputK.nonVacuity` (true and false toy claims, coin shapes at J's geometries).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.HonestTowerInputK

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.HonestTowerFacts

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK

/-- **The tower witness facts at `(P, t0, s)`**: (a) true claims, (b) well-formed claims, (c) shaped coins, and the
block sources' commitment, at the producer's reachable points. -/
structure TowerFactsJ (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop where
  jointCoins : TowerCoinsOk (jointCfgJ P).geo.src (jointCfgJ P).geo.later s.joint.switch
  blkCoins : ∀ k : Fin blocks,
    TowerCoinsOk (ProverBlockTower.unionShape (blockGeoJ P)) (ZK60.J.Blk.jCfgV2 P.blockKey 21).later
      (s.middle k).tower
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
  blkCommit : ∀ (k : Fin blocks) (trIn : Tr),
    trIn.key = t0.key →
    let v := (cfgAlgs P).middle k
    let ro := (cfgAlgs P).blockRoots s k
    let skim := InstalledCover28.blockCore ro.a ro.a ro.m
    let trAbs := jStageAbsC P.H P.blockDigest k.val trIn
    let bga := (jBga P.H v skim trAbs).1
    ∃ ca ch, blockSourceA P s k = some ca ∧ blockSourceH P s k bga = some ch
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

/-- The run-stage absorbs keep the transcript key. -/
theorem jStageAbsC_key (H : HIn → Dig) (bdig : ℕ → Dig) (k : ℕ) (t : Tr) :
    (jStageAbsC H bdig k t).key = t.key := rfl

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
      TowerFactsJ P t0 s → TowerCoinsOk (jointCfgJ P).geo.src (jointCfgJ P).geo.later s.joint.switch) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨(fun _ _ _ h => h.jointCoins), ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.HonestTowerFacts
