/-
Tower completeness at any Merkle leaf rule, part 17: J8's tower input `TowerOkJK` with the leaf generic, discharged.

`HonestTowerInputK.TowerOkJK P t0 s` (J8's temporary input `hTowerOk`) states, at the installed producer
(`InstalledCover28Base.cfgAlgs P = NativeWiring.algorithms (NativeWiring.shieldConfig P) ..`), that the block tower
opener returns bytes that `towerStep` accepts and that the joint tower prover returns, on true well-formed claims,
shaped coins and keyed transcripts. Profile J v2 (D109) changes only the Merkle leaf; the privacy lane's
leaf-generic producer is `LeafRuleRun.algorithmsR lr (LeafRuleRun.shieldConfigR lr P) ..` (the producer of
`DeployedV2.jDeployedShieldProtocolS` at `lrV2`). This file restates the input there:

* `cfgAlgsR lr P`, `blockSourceAR`, `blockSourceHR`: the leaf-generic installed producer and its block sources;
* `BlkTowerOkKR`, `JointTowerOkKR`, **`TowerOkJKR lr P t0 s`**: `BlkTowerOkK`, `JointTowerOkK`, `TowerOkJK` with
  `cfgAlgs`, `towerStep`, `jointCommit`, `produceJointTower` and the block sources replaced by their leaf-generic twins;
  the claim, well-formedness and coin predicates (a)-(c) are J8's own (they read no commitment or leaf);
* `blkTowerOkK_holdsR`, `jointTowerOkK_holdsR`, **`towerOkJK_holdsR : ∀ lr P t0 s, TowerOkJKR lr P t0 s`**: tower
  completeness at any leaf rule and any tags (`P.towerTags`), with no premise;
* **`towerOkJK_holds_v2`**, `towerOkJK_holds_v2_pinned`: the instance at `lrV2` (leaf `H(tag.leaf; salt ‖ column
  bytes)`), in particular at the pinned v2 keys of `DeployedV2.jDeployedShieldProtocolS`.

Perfect completeness: no probability term; neither the prover's success nor the verifier's acceptance is a premise.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBlockTowerR
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRun
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Keys

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerOkR

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.B6b.TowerExec (Shp LaterGeo JointCfg FirstGeo TermJ SiteJ BlockSrc dot canon claimTerms)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV1 lrV2 towerStepR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (commitRowsWithR commitRowsR commitSourceR commitAR commitHR
  produceBlockTowerR produceJointTowerR blockOpenersR jointCommitR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR shieldConfigR nwCommitAR nwCommitHR)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (TowerClaimsTrue SitesWellFormed BlockClaimsWellFormed
  TowerCoinsOk jointCfgJ blockGeoJ)

/-! ## 1. The leaf-generic installed producer -/

/-- The leaf-generic installed producer at `P` (`cfgAlgs` with the leaf rule `lr`). -/
noncomputable def cfgAlgsR (lr : LeafRule) (P : NativeWiring.ShieldInstance) :=
  algorithmsR lr (shieldConfigR lr P) shdP_U shdP_hbij

/-- Block `k`'s committed A source at rule `lr`. -/
noncomputable def blockSourceAR (lr : LeafRule) (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (k : Fin blocks) :
    Option ProverTower.Committed :=
  nwCommitAR lr (shieldConfigR lr P) (s.middle k)

/-- Block `k`'s committed H source at the draws `bga`, at rule `lr`. -/
noncomputable def blockSourceHR (lr : LeafRule) (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (k : Fin blocks)
    (bga : Fp2 × Fp2 × Fp2) : Option ProverTower.Committed :=
  nwCommitHR lr (shieldConfigR lr P) (s.middle k) bga

/-! ## 2. The input, at a generic leaf rule -/

/-- **`BlkTowerOkK` at rule `lr`**: at every reachable block state of the leaf-generic producer, after the slot loop
returns and `openingInput` reads its claims, for every keyed `afterMask`: if both sources commit, the claims are true
on their union and well formed, and the block's tower coins are shaped, then the leaf-generic block tower opener
returns bytes and `towerStepR lr` accepts them. -/
def BlkTowerOkKR (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop :=
  ∀ (k : Fin blocks) (trIn : Tr) (pairs : LivePairs) (census : Census),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs (.block k) →
    pairs.next = census.length → CensusInv census →
    let v := (cfgAlgsR lr P).middle k
    let ro := (cfgAlgsR lr P).blockRoots s k
    let skim := InstalledCover28.blockCore ro.a ro.a ro.m
    let trAbs := jStageAbsC P.H P.blockDigest k.val trIn
    let bga := (jBga P.H v skim trAbs).1
    let core := InstalledCover28.blockCore ro.a (ro.h bga) ro.m
    let cur0 : OwnedSchedule.SlotCursor :=
      { recs := [], acc := {}, emitted := [], tr := jHdr P.H v core trAbs, pairs := pairs, census := census }
    ∀ slots cur1,
      OwnedSchedule.proveLoop P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) ((cfgAlgsR lr P).blockSlot s k)
        s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 23 0 cur0 = .ok (slots, cur1) →
      let csA := cur1.acc.claims.a
      let csH := cur1.acc.claims.h ++ [v.P.logupSumClaim]
      ∀ src va vh, OwnedBlock.openingInput v.srcEval csA csH = .ok (src, va, vh) →
      ∀ (ca ch : ProverTower.Committed), blockSourceAR lr P s k = some ca → blockSourceHR lr P s k bga = some ch →
      TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data) 0 src.a →
      TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data)
        (blockGeoJ P).a.rows src.h →
      BlockClaimsWellFormed (blockGeoJ P) src va vh →
      TowerCoinsOk (ProverBlockTower.unionShape (blockGeoJ P)) (ZK60.J.Blk.jCfgV2 P.blockKey 21).later
        (s.middle k).tower →
      ∀ afterMask, afterMask.key.isSome = true → ∃ tb et,
        ((cfgAlgsR lr P).blockOpen s k).tower bga core.aRoot core.hRoot src va vh afterMask = .ok tb ∧
        towerStepR lr P.H v core.aRoot core.hRoot csA csH tb afterMask = some et

/-- **`JointTowerOkK` at rule `lr`**: at every reachable OUT-C state of the leaf-generic producer, after the OUT-C slot
loop returns, for the source `jointCommitR lr` makes from the sealed filled planes and every keyed `ending`: if the
projected census is well formed and true on the committed data and the joint tower coins are shaped, the leaf-generic
joint tower prover succeeds. -/
def JointTowerOkKR (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) :
    Prop :=
  ∀ (trIn : Tr) (pairs : LivePairs) (census : Census),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs .outC →
    pairs.next = census.length → CensusInv census →
    let vo := (cfgAlgsR lr P).output
    let head := jOutcSlotHead P.H vo ((cfgAlgsR lr P).outRoots s) trIn
    let bga := OutcV.bga head.draws
    let cur0 := OwnedSchedule.slotStart head pairs census
    ∀ slots cur1,
      OwnedSchedule.proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgsR lr P).outSlot s)
        s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, cur1) →
      ∀ (src : ProverTower.Committed),
        jointCommitR lr P.H P.towerTags P.jointKey 21 s.joint (s.prepared.filled s.unusedJoint) = some src →
      let sites := List.map WideExec.projectSite cur1.census
      SitesWellFormed (jointCfgJ P) sites →
      TowerClaimsTrue (jointCfgJ P).geo.src src.source.data 0 (sites.map fun c => (c.terms, c.value)) →
      TowerCoinsOk (jointCfgJ P).geo.src (jointCfgJ P).geo.later s.joint.switch →
      ∀ ending, ending.key.isSome = true → ∃ out,
        produceJointTowerR lr P.H P.towerTags (jointCfgJ P) src sites ending s.joint.switch = some out

/-- **`TowerOkJK` at rule `lr`**: J8's tower input for the leaf-generic producer. -/
structure TowerOkJKR (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) :
    Prop where
  blk : BlkTowerOkKR lr P t0 s
  joint : JointTowerOkKR lr P t0 s

/-! ## 3. The block clause -/

open ZK60.Lib.SegmentRun.JHonest.TowerLater (SwitchCoinsOk)
open ZK60.Lib.SegmentRun.JHonest.TowerJointTower (switchCoins_of_J8 baseCoins_of_J8 jointGeoOkJ_installed)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockTower (blockGeoOkJ_installed limAJ limHJ openingInput_ok)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockTowerR (produceBlockTower_completeR)
open ZK60.Lib.SegmentRun.JHonest.TowerJointTowerR (produceJointTower_completeR)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape)

theorem commitA_rowsR (lr : LeafRule) (P : NativeWiring.ShieldInstance) (ms : NativeWiring.NativeBlockSample)
    (ca : ProverTower.Committed) (h : nwCommitAR lr (shieldConfigR lr P) ms = some ca) :
    ∃ sa, commitRowsWithR lr P.H P.towerTags (blockGeoJ P).a (blockGeoJ P).a.maskWords ca.source sa = some ca.oracle := by
  unfold nwCommitAR at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨data, -, h⟩ := h
  unfold commitAR commitSourceR commitRowsR at h
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, ho⟩

theorem commitH_rowsR (lr : LeafRule) (P : NativeWiring.ShieldInstance) (ms : NativeWiring.NativeBlockSample)
    (bga : Fp2 × Fp2 × Fp2) (ch : ProverTower.Committed) (h : nwCommitHR lr (shieldConfigR lr P) ms bga = some ch) :
    ∃ sh, commitRowsWithR lr P.H P.towerTags (blockGeoJ P).h (blockGeoJ P).uWords ch.source sh = some ch.oracle := by
  unfold nwCommitHR at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨data, -, h⟩ := h
  unfold commitHR at h
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, ho⟩

/-- **The block clause holds at every leaf rule**, instance, start transcript and sample. -/
theorem blkTowerOkK_holdsR (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) : BlkTowerOkKR lr P t0 s := by
  intro k trIn pairs census _ _ _ _ _ v ro skim trAbs bga core cur0 slots cur1 _ csA csH src va vh hin ca ch hA hH
    TA TH W hC afterMask hk
  have hA' : nwCommitAR lr (shieldConfigR lr P) (s.middle k) = some ca := hA
  have hH' : nwCommitHR lr (shieldConfigR lr P) (s.middle k) bga = some ch := hH
  obtain ⟨sa, hca⟩ := commitA_rowsR lr P _ ca hA'
  obtain ⟨sh, hch⟩ := commitH_rowsR lr P _ bga ch hH'
  obtain ⟨hs, bal, hsplit, hbal, hev, hva, hvh⟩ := openingInput_ok _ _ _ _ _ _ hin
  have hWva : src.a.map Prod.snd = va := W.2.2.2.1
  have hWvh : src.h.map Prod.snd = vh := W.2.2.2.2.1
  subst hWva hWvh
  obtain ⟨c1, c2, c3, cb⟩ := hC
  have GO := blockGeoOkJ_installed P.blockKey
  have c1' : SwitchCoinsOk ⟨unionShape (blockGeoJ P), (blockGeoJ P).w2⟩ (s.middle k).tower.firstSwitch :=
    switchCoins_of_J8 _ _ _ _ rfl c1
  have c2' : SwitchCoinsOk ⟨laterV2.w2, laterV2.w3⟩ (s.middle k).tower.secondSwitch :=
    switchCoins_of_J8 _ _ _ _ rfl c2
  have c3' : SwitchCoinsOk ⟨laterV2.w3, laterV2.w4⟩ (s.middle k).tower.thirdSwitch :=
    switchCoins_of_J8 _ _ _ _ rfl c3
  obtain ⟨bytes, e, hprod, hver⟩ := produceBlockTower_completeR lr P.H P.towerTags (blockGeoJ P) laterV2 P.blockKey
    21 limAJ limHJ GO ca ch sa sh hca hch src W TA TH (s.middle k).tower c1' c2' c3' (baseCoins_of_J8 _ _ cb)
    afterMask hk
  have hra : core.aRoot = ca.oracle.root := by
    show ((nwCommitAR lr (shieldConfigR lr P) (s.middle k)).map (fun r => r.oracle.root)).getD P.blockKey = _
    rw [hA']
    rfl
  have hrh : core.hRoot = ch.oracle.root := by
    show ((nwCommitHR lr (shieldConfigR lr P) (s.middle k) bga).map (fun r => r.oracle.root)).getD P.blockKey = _
    rw [hH']
    rfl
  refine ⟨bytes, e, ?_, ?_⟩
  · show (blockOpenersR lr P.H P.towerTags P.blockKey 21 (fun bga => do
        let ca ← nwCommitAR lr (shieldConfigR lr P) (s.middle k)
        let ch ← nwCommitHR lr (shieldConfigR lr P) (s.middle k) bga
        some ⟨ca, ch⟩) _ (s.middle k).tower).tower bga core.aRoot core.hRoot src (src.a.map Prod.snd)
        (src.h.map Prod.snd) afterMask = .ok bytes
    unfold blockOpenersR
    simp only [hA', hH', Option.bind_eq_bind, Option.bind_some, hra, hrh, ne_eq, not_true_eq_false, or_self,
      if_false, Bind.bind, Except.bind, Pure.pure, Except.pure]
    have hprod' : produceBlockTowerR lr P.H P.towerTags (TowerBackend.blockFirstGeometry P.blockKey 21)
        (jCfgV2 P.blockKey 21) ca ch src afterMask (s.middle k).tower = some (bytes, e) := hprod
    rw [hprod']
  · rw [hra, hrh]
    unfold towerStepR
    simp only [Option.bind_eq_bind, hsplit, Option.bind_some, hbal, guard, if_true, Option.pure_def]
    show (v.srcEval csA hs bal).bind _ = _
    rw [hev]
    simp only [Option.bind_some]
    rw [← hva, ← hvh]
    exact hver

/-! ## 4. The joint clause -/

/-- **The joint clause holds at every leaf rule**, instance, start transcript and sample. -/
theorem jointTowerOkK_holdsR (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) : JointTowerOkKR lr P t0 s := by
  intro trIn pairs census _ _ _ _ _ vo head bga cur0 slots cur1 _ src hsrc sites hW hT hC ending hk
  have hsrc' : commitSourceR lr P.H P.towerTags (jointCfgJ P).geo.src
      ⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase, s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩
      s.joint.sourceSalt = some src := hsrc
  unfold commitSourceR at hsrc'
  obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp hsrc'
  have hc : commitRowsR lr P.H P.towerTags (jointCfgJ P).geo.src src.source s.joint.sourceSalt = some src.oracle := by
    rw [← hoe]
    exact ho
  obtain ⟨c1, c2, c3, cb⟩ := hC
  have G := jointGeoOkJ_installed P.jointKey
  have hw2 : (jointCfgJ P).geo.later.w2.role = .w2 := rfl
  have hw3 : (jointCfgJ P).geo.later.w3.role = .w3 := rfl
  have hw4 : (jointCfgJ P).geo.later.w4.role = .w4 := rfl
  have c1' : SwitchCoinsOk ⟨(jointCfgJ P).geo.src, (jointCfgJ P).geo.later.w2⟩ s.joint.switch.firstSwitch :=
    switchCoins_of_J8 _ _ _ _ (by rw [hw2, if_neg (by decide)]) c1
  have c2' : SwitchCoinsOk ⟨(jointCfgJ P).geo.later.w2, (jointCfgJ P).geo.later.w3⟩ s.joint.switch.secondSwitch :=
    switchCoins_of_J8 _ _ _ _ (by rw [hw3, if_neg (by decide)]) c2
  have c3' : SwitchCoinsOk ⟨(jointCfgJ P).geo.later.w3, (jointCfgJ P).geo.later.w4⟩ s.joint.switch.thirdSwitch :=
    switchCoins_of_J8 _ _ _ _ (by rw [hw4, if_pos rfl]) c3
  exact produceJointTower_completeR lr P.H P.towerTags (jointCfgJ P) G src s.joint.sourceSalt hc sites hW hT
    s.joint.switch c1' c2' c3' (baseCoins_of_J8 _ _ cb) ending hk

/-! ## 5. Tower completeness at any leaf rule, and at J v2 -/

/-- **Tower completeness at any Merkle leaf rule and any tags**: J8's tower input holds for the leaf-generic
producer at every rule `lr`, shield instance (its `towerTags` arbitrary), start transcript and sample. -/
theorem towerOkJK_holdsR (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) :
    TowerOkJKR lr P t0 s :=
  ⟨blkTowerOkK_holdsR lr P t0 s, jointTowerOkK_holdsR lr P t0 s⟩

/-- **Tower completeness at J v2 (D109)**: the instance at `lrV2`, the single salted leaf query. -/
theorem towerOkJK_holds_v2 (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) :
    TowerOkJKR lrV2 P t0 s :=
  towerOkJK_holdsR lrV2 P t0 s

/-- **At the pinned v2 keys** (`DeployedV2Keys.JV2KeysPinned`, the configuration of
`DeployedV2.jDeployedShieldProtocolS`): the same instance; the tags enter only through `P.towerTags`, on which the
statement above is universal. -/
theorem towerOkJK_holds_v2_pinned (P : NativeWiring.ShieldInstance) (key : Option Dig)
    (_hk : ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys.JV2KeysPinned P key) (t0 : Tr)
    (s : NativeWiring.NativeSample) : TowerOkJKR lrV2 P t0 s :=
  towerOkJK_holdsR lrV2 P t0 s

/-! ## 6. Non-vacuity: the coin and claim premises have instances at J, and a v2 commitment exists -/

/-- Non-vacuity at the zero key: coin instances for both towers, a TRUE toy claim, and the failure control that the
wrong toy claim value is not TRUE. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dig
  premises key := key = List.Vector.replicate 32 0
  honestAccepts key :=
    (∃ c, TowerCoinsOk (unionShape (TowerBackend.blockFirstGeometry key 21)) (ZK60.J.Blk.jCfgV2 key 21).later c) ∧
    (∃ c, TowerCoinsOk (InstalledProducer.attachmentCfg key 21).geo.src
      (InstalledProducer.attachmentCfg key 21).geo.later c) ∧
    TowerClaimsTrue HonestTowerInputK.toyShp HonestTowerInputK.toyData 0 (HonestTowerInputK.toyClaims Fp2.one) ∧
    ¬ TowerClaimsTrue HonestTowerInputK.toyShp HonestTowerInputK.toyData 0 (HonestTowerInputK.toyClaims Fp2.zero)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, HonestTowerInputK.towerCoinsOk_block_exists _,
    HonestTowerInputK.towerCoinsOk_joint_exists _, HonestTowerInputK.towerClaimsTrue_toy,
    HonestTowerInputK.towerClaimsTrue_toy_wrong⟩

end ZK60.Lib.SegmentRun.JHonest.TowerOkR
