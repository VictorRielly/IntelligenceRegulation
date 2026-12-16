/-
Route (b1), D110: Profile J v2 whole-run exposure specification (`jB1ExpSpec : JB1SpecJ (jB1FM ...) x H`).

Discharges all obligations of `B1SliceCore.jB1SpecJ_of_sliceSpecJ` on `B1FSModel.jB1FM`:
1. `SampleDataEq` and `dSampleStatic_setLeaf_dataEq`: modifying a single leaf salt via `jCoinsSetLeaf`
   leaves every non-salt witness, table row/column, tower switch/base coin, and slot assignment unchanged.
2. Salt-invariant stage propagation + leaf-`ptAt` / unopened-leaf `.res` invariance (`jRunFixedProg_leaf_indep`,
   `jRunFixedProg_outOf_unopened`): changing leaf `id` leaves all run states/challenges/data unchanged,
   preserves every leaf query at `id' ≠ id`, and preserves `PProg.outOf` whenever `id` is unopened.
3. Refusal coordinate dependency (`jRunFixedProg_refusal`), accepting hidden-leaf characterization
   (`jVisOnAccept_hid_leaf`), and `jRefDep` disjointness (`jRunSchedJ_node_ref`, `jRunSchedJ_tr_ref`).
4. Master builder `jB1ExpSpec : JB1SpecJ (jB1FM ...) x H` through an opaque-`prog` wrapper
   (`jB1SpecJ_of_modelD_of_slice`) so neither `DepInD` nor `PtLE` ever unfolds `jRunFixedProg`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1FSModel

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1ExpSpec

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.ZKHonest ZK60.ZKW16
open ZK60.Circuit (GF)
open ZK60.HonestShield hiding posTagKeyed_res trChallengeFp2Keyed_res trChallengeFp2VecKeyed_res
  trSqueezeVecKeyed_res trAbsorbVecsFixed_res scProveFixedProg_ptLen slotProveFixedProg_ptLen
  trAbsorbVecsFixed_ptLen zkBMaskFixedProg_ptLen openingAuditFixedProg_ptLen
open ZK60.HonestShieldU1 (IncRandU1 blkU1TAData blkU1THData blkU1TM)
open ZK60.HonestOpen (Table MTable mTab mCol pGroups qPoly pPoly ofOCol)
open ZK60.B6b.TowerExec
open ZK60.J (blocks sites segments)
open ZK60.J.Blk (laterV2 shpAV2)
open ZK60.J.Run (labJStmt labJRoot)
open ZK60.ProtocolClassify (StgSame ClsStmt ClsHdrW abLabShape shdP_K shdP_U shdP_hbij shdP_cin)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Cursor Frame)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData SwitchCoins physicalRows encodeCoeffRow
  switchPack)
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState maskCubeSum)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed BaseCoins TowerCoins encodeSuffix encodeJointTower)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape)
open ZK60.Lib.SegmentRun.JHonest.OpeningBackends (StageTables)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeConfig NativeSample NativeBlockSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor slotStart)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape jZKShape_counts)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
  (JFullSaltedCoins JTreeId JLeafId jTreeDepth jLeafSalt jCoinsSetLeaf jFullSaltedSaltLens)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jIncCoinsToRand jBlkL2ToRand jOutcCoinsToRand jTeCoinsToEpx)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS jInstallSourcePads)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV2StageTag jV2TowerTags jV1OpeningTranscript)
open ZK60.Lib.SegmentRun.JPrivacy.B1DepFS (FSModelD)
open ZK60.Lib.SegmentRun.JPrivacy.B1HidJoint (JB1SpecJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix hiding nonVacuitySpec nonVacuity sliceSpecJ_congrSched
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn
  (ptLen_of_sliceSpecJ jHdrFixedProg_ptLen jBlkChainFixedProg_ptLen_resIndepH
   jOutcFixedProg_ptLen_resIndepH blockTowerFixedProg_ptLen_resIndepH
   shieldConfigR_inc_stgSame shieldConfigR_blk_stgSame shieldConfigR_outc_stgSame)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageShape hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1WireDet hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerDet hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageDet hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1FSModel hiding nonVacuitySpec nonVacuity

open private ptAt_andThen_of_lt jHdrFixedProg_res_eq from ZK60Formal.Lib.SegmentRun.JPrivacy.B1FSModel
open private stateAfter from ZK60Formal.Lib.SegmentRun.JHonest.Bookends
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower
open private readBlock readTable from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring
open private commitTableFixedProg_ptLen jBindOpsFixedProg_ptLen jIncBindProg_ptLen
  jIncAMHeadProg_ptLen jIncSlotsProg_ptLen jBlkCommitAMProg_ptLen jBlkDrawHProg_ptLen
  jBlkBodyProg_ptLen jOutcHeadProg_ptLen jOutcSlotsProg_ptLen
  from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep
open private jntPrepTuple jntMakeB2 from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt

/-! ## 1. Salt-Agnostic Sample, Oracle, and Run-State Data Equality -/

section DataEq

def TableDataEq (t₁ t₂ : Table) : Prop :=
  t₁.rows = t₂.rows ∧ t₁.cols = t₂.cols

def MTableDataEq (m₁ m₂ : MTable) : Prop :=
  m₁.row = m₂.row

def SwitchCoinsDataEq (c₁ c₂ : SwitchCoins) : Prop :=
  c₁.unusedWords = c₂.unusedWords ∧ c₁.freshPads = c₂.freshPads ∧ c₁.freshU = c₂.freshU

def BaseCoinsDataEq (c₁ c₂ : BaseCoins) : Prop :=
  c₁.message = c₂.message ∧ c₁.pads = c₂.pads

def TowerCoinsDataEq (c₁ c₂ : TowerCoins) : Prop :=
  SwitchCoinsDataEq c₁.firstSwitch c₂.firstSwitch ∧
  SwitchCoinsDataEq c₁.secondSwitch c₂.secondSwitch ∧
  SwitchCoinsDataEq c₁.thirdSwitch c₂.thirdSwitch ∧
  BaseCoinsDataEq c₁.base c₂.base

def StageTablesDataEq (st₁ st₂ : StageTables) : Prop :=
  TableDataEq st₁.a st₂.a ∧ MTableDataEq st₁.m st₂.m ∧ ∀ ch, TableDataEq (st₁.h ch) (st₂.h ch)

def BlkSampleDataEq (b₁ b₂ : NativeBlockSample) : Prop :=
  b₁.a = b₂.a ∧ b₁.h = b₂.h ∧ b₁.aPads = b₂.aPads ∧ b₁.hPads = b₂.hPads ∧
  b₁.firstU = b₂.firstU ∧ MTableDataEq b₁.mask b₂.mask ∧ TowerCoinsDataEq b₁.tower b₂.tower

def SampleDataEq (s₁ s₂ : NativeSample) : Prop :=
  s₁.prepared = s₂.prepared ∧
  s₁.unusedJoint = s₂.unusedJoint ∧
  s₁.joint.sourcePads = s₂.joint.sourcePads ∧
  s₁.joint.sourceU = s₂.joint.sourceU ∧
  TowerCoinsDataEq s₁.joint.switch s₂.joint.switch ∧
  TableDataEq s₁.token s₂.token ∧
  StageTablesDataEq s₁.input s₂.input ∧
  StageTablesDataEq s₁.output s₂.output ∧
  ∀ k, BlkSampleDataEq (s₁.middle k) (s₂.middle k)

def OracleDataEq (o₁ o₂ : OracleData) : Prop :=
  o₁.shape = o₂.shape ∧ o₁.root = o₂.root ∧ o₁.rows = o₂.rows ∧ o₁.tree = o₂.tree

def CommittedDataEq (c₁ c₂ : Committed) : Prop :=
  c₁.source = c₂.source ∧ OracleDataEq c₁.oracle c₂.oracle

def RunStateDataEq (st₁ st₂ : WireRun.RunState Committed) : Prop :=
  st₁.cursor = st₂.cursor ∧
  st₁.binding = st₂.binding ∧
  st₁.root = st₂.root ∧
  st₁.transcript = st₂.transcript ∧
  st₁.owner.pairs = st₂.owner.pairs ∧
  st₁.joint = st₂.joint ∧
  st₁.owner.sourceSeal.root = st₂.owner.sourceSeal.root ∧
  st₁.owner.sourceSeal.prepared = st₂.owner.sourceSeal.prepared ∧
  st₁.owner.sourceSeal.filler = st₂.owner.sourceSeal.filler ∧
  CommittedDataEq st₁.owner.sourceSeal.source st₂.owner.sourceSeal.source

private theorem runStateShapeEq_withTr {st₁ st₂ : WireRun.RunState Committed}
    (h : RunStateShapeEq st₁ st₂) {t₁ t₂ : Tr} (ht : t₁ = t₂) :
    RunStateShapeEq { st₁ with transcript := t₁ } { st₂ with transcript := t₂ } :=
  ⟨h.cursor, by rw [ht], by rw [ht], h.rootIsSome, h.rootEqSeal, h.nextPair, h.census, h.pairs, h.msgLen, h.pairLen⟩

private theorem runStateDataEq_withTr {st₁ st₂ : WireRun.RunState Committed}
    (h : RunStateDataEq st₁ st₂) {t₁ t₂ : Tr} (ht : t₁ = t₂) :
    RunStateDataEq { st₁ with transcript := t₁ } { st₂ with transcript := t₂ } :=
  ⟨h.1, h.2.1, h.2.2.1, ht, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

private theorem mkStartState_eq {s₁ s₂ : NativeSample} (hData : SampleDataEq s₁ s₂)
    (t0 : Tr) {od₁ od₂ : OracleData} (hod : OracleDataEq od₁ od₂) :
    RunStateDataEq (mkStartState s₁ t0 od₁) (mkStartState s₂ t0 od₂) ∧
    RunStateShapeEq (mkStartState s₁ t0 od₁) (mkStartState s₂ t0 od₂) := by
  have hSrcRows :
      (⟨(s₁.prepared.filled s₁.unusedJoint).map Fp2.fromBase, s₁.joint.sourcePads.map Fp2.fromBase, s₁.joint.sourceU⟩ : SourceRows) =
      ⟨(s₂.prepared.filled s₂.unusedJoint).map Fp2.fromBase, s₂.joint.sourcePads.map Fp2.fromBase, s₂.joint.sourceU⟩ := by
    rw [hData.1, hData.2.1, hData.2.2.1, hData.2.2.2.1]
  refine ⟨⟨rfl, rfl, rfl, rfl, by unfold mkStartState Bookends.freshJState; dsimp only; rw [hData.1],
      rfl, hod.2.1, hData.1, hData.2.1, ⟨hSrcRows, hod⟩⟩,
    ⟨rfl, rfl, rfl, rfl, by simp [mkStartState, Bookends.freshJState], rfl, .nil,
      ⟨rfl, by unfold mkStartState Bookends.freshJState; dsimp only; rw [hData.1]⟩,
      by unfold mkStartState Bookends.freshJState; dsimp only; rw [hData.1],
      by unfold mkStartState Bookends.freshJState; dsimp only; rw [hData.1]⟩⟩

private theorem stateAfter_dataEq {st₁ st₂ : WireRun.RunState Committed} (h : RunStateDataEq st₁ st₂)
    (cur : Cursor) (pairs : LivePairs) (census : J.Census) (tr : Tr) :
    RunStateDataEq (stateAfter st₁ cur pairs census tr) (stateAfter st₂ cur pairs census tr) := by
  unfold stateAfter
  refine ⟨rfl, h.2.1, h.2.2.1, rfl, rfl, rfl, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

private theorem mTab_dataEq (S : ℕ) (pt : ℕ → Fp) {m₁ m₂ : MTable} (h : MTableDataEq m₁ m₂) :
    TableDataEq (mTab S pt m₁) (mTab S pt m₂) := by
  refine ⟨rfl, funext fun j => ?_⟩
  unfold mTab mCol; dsimp only; rw [h]

private theorem committedMaskWords_congr {K : Type} [Field K] [Algebra GF K] (U : K)
    {m₁ m₂ : MTable} (h : MTableDataEq m₁ m₂) :
    ConcreteSlots.committedMaskWords U m₁ = ConcreteSlots.committedMaskWords U m₂ := by
  funext s
  unfold ConcreteSlots.committedMaskWords ZK60.HonestOpen.pairK
  rw [h]

private theorem slotData_congr {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (P : BlockParams) {assign₁ assign₂ : Hist → Block.Cm → Block.ZClaim → K} (ha : assign₁ = assign₂)
    (select : ℕ → Option J.Lane) {plane₁ plane₂ : J.Lane → List Fp} (hp : plane₁ = plane₂)
    {m₁ m₂ : MTable} (h : MTableDataEq m₁ m₂) :
    ConcreteSlots.slotData U hbij P assign₁ select plane₁ m₁ =
      ConcreteSlots.slotData U hbij P assign₂ select plane₂ m₂ := by
  subst ha hp
  funext pair
  unfold ConcreteSlots.slotData
  rw [committedMaskWords_congr U h]

private theorem readTable_congr {K : Type} [Field K] [Algebra GF K] (U : K)
    (logN : ℕ) {t₁ t₂ : Table} (h : TableDataEq t₁ t₂) (z : Block.ZClaim) :
    readTable U logN t₁ z = readTable U logN t₂ z := by
  unfold readTable; rw [h.1]

private theorem algorithmsR_inSlot_eq (C : NativeConfig) {s₁ s₂ : NativeSample} (h : SampleDataEq s₁ s₂) :
    (algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₁ =
      (algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s₂ := by
  funext ch ix
  unfold algorithmsR; dsimp only
  refine slotData_congr shdP_U shdP_hbij _ ?_ _ (by rw [h.1]) h.2.2.2.2.2.2.1.2.1
  funext _ c z
  cases c with
  | a => exact readTable_congr shdP_U _ h.2.2.2.2.2.2.1.1 z
  | h => exact readTable_congr shdP_U _ (h.2.2.2.2.2.2.1.2.2 ch) z
  | inp => exact readTable_congr shdP_U _ h.2.2.2.2.2.1 z
  | out => rfl

private theorem algorithmsR_blockSlot_eq (C : NativeConfig) (k : Fin blocks)
    {s₁ s₂ : NativeSample} (h : SampleDataEq s₁ s₂) :
    (algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₁ k =
      (algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₂ k := by
  funext _
  unfold algorithmsR; dsimp only
  have hb := h.2.2.2.2.2.2.2.2 k
  refine slotData_congr shdP_U shdP_hbij _ ?_ _ (by rw [h.1]) hb.2.2.2.2.2.1
  funext hist c z; unfold readBlock; rw [hb.1, hb.2.1]

private theorem algorithmsR_outSlot_eq (C : NativeConfig) {s₁ s₂ : NativeSample} (h : SampleDataEq s₁ s₂) :
    (algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s₁ =
      (algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s₂ := by
  funext _
  unfold algorithmsR; dsimp only
  refine slotData_congr shdP_U shdP_hbij _ ?_ _ (by rw [h.1]) h.2.2.2.2.2.2.2.1.2.1
  funext hist c z
  cases c with
  | a => exact readTable_congr shdP_U _ h.2.2.2.2.2.2.2.1.1 z
  | h => exact readTable_congr shdP_U _ (h.2.2.2.2.2.2.2.1.2.2 [hist.gamma, hist.alpha]) z
  | inp => rfl
  | out => rfl

private theorem jCoinsSetLeaf_nonSalt {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) (id : JLeafId) (e : Dig) :
    let cs' := jCoinsSetLeaf cs id e
    cs'.1.1.1.1.1 = cs.1.1.1.1.1 ∧
    cs'.1.1.1.2.1.1 = cs.1.1.1.2.1.1 ∧
    cs'.1.1.1.2.2.1 = cs.1.1.1.2.2.1 ∧
    cs'.1.1.2 = cs.1.1.2 ∧
    ∀ s : Fin 28, (cs'.1.2 s).1 = (cs.1.2 s).1 := by
  rcases id with ⟨t, p⟩
  rcases t with ep | tw
  · cases ep with
    | te => exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
    | inA => exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
    | inH => exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
    | outA => exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
    | outH => exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
    | segM s0 =>
      refine ⟨rfl, rfl, rfl, rfl, fun s => ?_⟩
      dsimp only [jCoinsSetLeaf]
      by_cases hs : s = s0
      · rw [ite_eq_left hs]
      · rw [ite_eq_right hs]
  · exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mkMTable_dataEq (S : ℕ) {a₁ a₂ : Fin S → Fin 512 → Fp2}
    {bR₁ bR₂ bI₁ bI₂ uR₁ uR₂ uI₁ uI₂ : Fin 1024 → GF}
    (ha : a₁ = a₂) (hbR : bR₁ = bR₂) (hbI : bI₁ = bI₂) (huR : uR₁ = uR₂) (huI : uI₁ = uI₂)
    (s₁ s₂ : ℕ → Dig) :
    MTableDataEq (mkMTable S a₁ bR₁ bI₁ uR₁ uI₁ s₁) (mkMTable S a₂ bR₂ bI₂ uR₂ uI₂ s₂) := by
  subst ha hbR hbI huR huI; rfl

private theorem packSegMA_of_fst (s : Fin 28) {c₁ c₂ : SegL2Coins GF shdP_K (shdP_L2Spec s)}
    (h : c₁.1 = c₂.1) :
    packSegMA s c₁ = packSegMA s c₂ := by
  funext t j; unfold packSegMA; rw [h]

private theorem epxMsg_congr {r₁ r₂ : ProtocolClassify.EpxSalt 6} (hm : r₁.msgs = r₂.msgs)
    (v : shieldS0.Tok → ℕ) (i : Fin 6) :
    ProtocolClassify.epxMsg 6 1 ProtocolClassify.shdP_epPlace ProtocolClassify.shdP_epPos v r₁ i =
      ProtocolClassify.epxMsg 6 1 ProtocolClassify.shdP_epPlace ProtocolClassify.shdP_epPos v r₂ i := by
  unfold ProtocolClassify.epxMsg
  by_cases h : ∃ k, ProtocolClassify.shdP_epPlace k = i
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, hm]

private theorem shdP_epTable_dataEq (Hdr : Type) (tag : MTag) (v : shieldS0.Tok → ℕ)
    {r₁ r₂ : ProtocolClassify.EpxSalt 6} (hm : r₁.msgs = r₂.msgs) (hp : r₁.pads = r₂.pads) :
    TableDataEq (@shdP_epTable Hdr tag v r₁) (@shdP_epTable Hdr tag v r₂) := by
  refine ⟨?_, funext fun j => ?_⟩
  · unfold shdP_epTable; dsimp only
    exact congrArg List.ofFn (funext fun i => by rw [epxMsg_congr hm v i, hp])
  · unfold shdP_epTable; dsimp only
    split_ifs with hj
    · unfold PlaneCommit.column PlaneCommit.word shdP_cin epTokenCommit epPlaneCommit
      dsimp only
      exact congrArg List.ofFn (funext fun i =>
        congrArg Fp.ofGF (congrFun (congrArg₂ (ZK60.Exec.encWord epPts epForm)
          (epxMsg_congr hm v i) (congrFun hp i)) ⟨j, hj⟩))
    · rfl

/-- Changing any single leaf salt in `JFullSaltedCoins` preserves EVERY non-salt field of `dSampleStatic`. -/
theorem dSampleStatic_setLeaf_dataEq {Hdr PB Θ : Type}
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (id : JLeafId) (e : Dig) :
    SampleDataEq
      (dSampleStatic R hR hWeights hIn hOut cfg dBase x (jCoinsSetLeaf cs id e))
      (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs) := by
  obtain ⟨hTe, hInAH, hOutAH, hL1, hL2⟩ := jCoinsSetLeaf_nonSalt cs id e
  have hInL2 : ((jCoinsSetLeaf cs id e).1.2 ⟨0, by decide⟩).1 = (cs.1.2 ⟨0, by decide⟩).1 := hL2 ⟨0, by decide⟩
  have hOutL2 : ((jCoinsSetLeaf cs id e).1.2 ⟨27, by decide⟩).1 = (cs.1.2 ⟨27, by decide⟩).1 := hL2 ⟨27, by decide⟩
  have hInM : MTableDataEq (dSampleStatic R hR hWeights hIn hOut cfg dBase x (jCoinsSetLeaf cs id e)).input.m
      (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).input.m := by
    unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.inOfWitness
      jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
      CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
      IdealFullTowerDrawsBridge.jInstallFullL1Draws
      shdP_incM IncRandU1.toR13 jIncCoinsToRand
    dsimp only
    exact mkMTable_dataEq 4 (packSegMA_of_fst ⟨0, by decide⟩ hInL2)
      (by rw [hInL2]) (by rw [hInL2]) (by rw [hInL2]) (by rw [hInL2]) _ _
  have hOutM : MTableDataEq (dSampleStatic R hR hWeights hIn hOut cfg dBase x (jCoinsSetLeaf cs id e)).output.m
      (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).output.m := by
    unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.outOfWitness
      jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
      CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
      IdealFullTowerDrawsBridge.jInstallFullL1Draws
      shdP_outcM jOutcCoinsToRand
    dsimp only
    exact mkMTable_dataEq 8 (packSegMA_of_fst ⟨27, by decide⟩ hOutL2)
      (by rw [hOutL2]) (by rw [hOutL2]) (by rw [hOutL2]) (by rw [hOutL2]) _ _
  have hTok : TableDataEq (dSampleStatic R hR hWeights hIn hOut cfg dBase x (jCoinsSetLeaf cs id e)).token
      (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).token := by
    unfold dSampleStatic ShieldSample.fromAdmissible
      jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
      CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
      IdealFullTowerDrawsBridge.jInstallFullL1Draws
    dsimp only
    exact shdP_epTable_dataEq Hdr (dInstStatic cfg (verdictOf x)).stageTag x.1
      (by unfold jTeCoinsToEpx; dsimp only; rw [hTe])
      (by unfold jTeCoinsToEpx; dsimp only; rw [hTe])
  have hInA : TableDataEq (dSampleStatic R hR hWeights hIn hOut cfg dBase x (jCoinsSetLeaf cs id e)).input.a
      (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).input.a := by
    have hD : ∀ (r : IncRand), (shdP_incTA x.1 r).rows = mkRows 41 4096 256 (shdP_incTAData x.1 r) r.aPads ∧
        (shdP_incTA x.1 r).cols = (mkPcsTable 12 2 256 (by norm_num) (mkRows 41 4096 256 (shdP_incTAData x.1 r) r.aPads) r.aSalts).cols :=
      fun _ => ⟨rfl, rfl⟩
    constructor
    · unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.inOfWitness shdP_incTA shdP_incTAData
        jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
        CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
        IdealFullTowerDrawsBridge.jInstallFullL1Draws
        IncRandU1.toR13 jIncCoinsToRand mkPcsTable
      dsimp only; rw [hInAH]
    · unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.inOfWitness shdP_incTA shdP_incTAData
        jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
        CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
        IdealFullTowerDrawsBridge.jInstallFullL1Draws
        IncRandU1.toR13 jIncCoinsToRand mkPcsTable
      dsimp only; rw [hInAH]
  have hInH : ∀ ch, TableDataEq ((dSampleStatic R hR hWeights hIn hOut cfg dBase x (jCoinsSetLeaf cs id e)).input.h ch)
      ((dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).input.h ch) := fun ch => by
    constructor
    · unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.inOfWitness shdP_incTH shdP_incTHData shdP_incHUVal
        jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
        CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
        IdealFullTowerDrawsBridge.jInstallFullL1Draws
        IncRandU1.toR13 jIncCoinsToRand mkPcsTable
      dsimp only; rw [hInAH]
    · unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.inOfWitness shdP_incTH shdP_incTHData shdP_incHUVal
        jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
        CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
        IdealFullTowerDrawsBridge.jInstallFullL1Draws
        IncRandU1.toR13 jIncCoinsToRand mkPcsTable
      dsimp only; rw [hInAH]
  have hOutA : TableDataEq (dSampleStatic R hR hWeights hIn hOut cfg dBase x (jCoinsSetLeaf cs id e)).output.a
      (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).output.a := by
    constructor
    · unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.outOfWitness shdP_outcTA shdP_outcTAData
        jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
        CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
        IdealFullTowerDrawsBridge.jInstallFullL1Draws
        jOutcCoinsToRand mkPcsTable
      dsimp only; rw [hOutAH]
    · unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.outOfWitness shdP_outcTA shdP_outcTAData
        jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
        CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
        IdealFullTowerDrawsBridge.jInstallFullL1Draws
        jOutcCoinsToRand mkPcsTable
      dsimp only; rw [hOutAH]
  have hOutH : ∀ ch, TableDataEq ((dSampleStatic R hR hWeights hIn hOut cfg dBase x (jCoinsSetLeaf cs id e)).output.h ch)
      ((dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).output.h ch) := fun ch => by
    constructor
    · unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.outOfWitness shdP_outcTH shdP_outcTHData shdP_outcHUVal
        jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
        CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
        IdealFullTowerDrawsBridge.jInstallFullL1Draws
        jOutcCoinsToRand mkPcsTable
      dsimp only; rw [hOutAH]
    · unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.outOfWitness shdP_outcTH shdP_outcTHData shdP_outcHUVal
        jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
        CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
        IdealFullTowerDrawsBridge.jInstallFullL1Draws
        jOutcCoinsToRand mkPcsTable
      dsimp only; rw [hOutAH]
  have hJntSw : TowerCoinsDataEq
      (dSampleStatic R hR hWeights hIn hOut cfg dBase x (jCoinsSetLeaf cs id e)).joint.switch
      (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).joint.switch := by
    unfold TowerCoinsDataEq SwitchCoinsDataEq BaseCoinsDataEq dSampleStatic ShieldSample.fromAdmissible
      jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
      CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
      IdealFullTowerDrawsBridge.jInstallFullL1Draws
      FullSaltedCoinsCountBridge.jInstallTowerSalts
    dsimp only; rw [hL1]; exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have hMid : ∀ k, BlkSampleDataEq
      ((dSampleStatic R hR hWeights hIn hOut cfg dBase x (jCoinsSetLeaf cs id e)).middle k)
      ((dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).middle k) := fun k => by
    have hkL2 := hL2 ⟨k.val + 1, by show k.val + 1 < 28; have := k.isLt; change k.val < 26 at this; omega⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.blockOfWitness blkU1TAData
        jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
        CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
        IdealFullTowerDrawsBridge.jInstallFullL1Draws
        FullSaltedCoinsCountBridge.jInstallTowerSalts jBlkL2ToRand
      dsimp only; rw [hL1]
    · funext draws
      unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.blockOfWitness blkU1THData
        HonestShieldU1.blkU1HValK HonestShieldU1.blkU1HUVal
        jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
        CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
        IdealFullTowerDrawsBridge.jInstallFullL1Draws
        FullSaltedCoinsCountBridge.jInstallTowerSalts jBlkL2ToRand
      dsimp only; rw [hL1]
    · unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.blockOfWitness
        jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
        CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
        IdealFullTowerDrawsBridge.jInstallFullL1Draws
      dsimp only; rw [hL1]
    · unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.blockOfWitness
        jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
        CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
        IdealFullTowerDrawsBridge.jInstallFullL1Draws
      dsimp only; rw [hL1]
    · unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.blockOfWitness
        jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
        CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
        IdealFullTowerDrawsBridge.jInstallFullL1Draws
        FullSaltedCoinsCountBridge.jInstallTowerSalts
      dsimp only; rw [hL1]
    · unfold dSampleStatic ShieldSample.fromAdmissible NativeWiring.blockOfWitness blkU1TM
        jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
        CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
        IdealFullTowerDrawsBridge.jInstallFullL1Draws
        jBlkL2ToRand
      dsimp only
      exact mkMTable_dataEq 23
        (funext fun t => by rw [packSegMA_of_fst ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩ hkL2])
        (by rw [hkL2]) (by rw [hkL2]) (by rw [hkL2]) (by rw [hkL2]) _ _
    · unfold TowerCoinsDataEq SwitchCoinsDataEq BaseCoinsDataEq dSampleStatic ShieldSample.fromAdmissible
        NativeWiring.blockOfWitness
        jInstallFullSaltedDrawsS jInstallSourcePads FullSaltedCoinsCountBridge.jInstallFullSaltedDraws
        CompleteNativeCoinsBridge.jInstallCompleteDraws CompleteNativeCoinsBridge.jInstallEpAndL2Draws
        IdealFullTowerDrawsBridge.jInstallFullL1Draws
        FullSaltedCoinsCountBridge.jInstallTowerSalts
      dsimp only; rw [hL1]; exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_, hJntSw, hTok, ⟨hInA, hInM, hInH⟩, ⟨hOutA, hOutM, hOutH⟩, hMid⟩
  · unfold dSampleStatic ShieldSample.fromAdmissible jInstallFullSaltedDrawsS jInstallSourcePads
      FullSaltedCoinsCountBridge.jInstallFullSaltedDraws CompleteNativeCoinsBridge.jInstallCompleteDraws
      IdealFullTowerDrawsBridge.jInstallFullL1Draws
    dsimp only; rw [hL1]
  · unfold dSampleStatic ShieldSample.fromAdmissible jInstallFullSaltedDrawsS jInstallSourcePads
      FullSaltedCoinsCountBridge.jInstallFullSaltedDraws CompleteNativeCoinsBridge.jInstallCompleteDraws
      IdealFullTowerDrawsBridge.jInstallFullL1Draws
    dsimp only; rw [hL1]
  · unfold dSampleStatic ShieldSample.fromAdmissible jInstallFullSaltedDrawsS jInstallSourcePads
      FullSaltedCoinsCountBridge.jInstallFullSaltedDraws CompleteNativeCoinsBridge.jInstallCompleteDraws
      IdealFullTowerDrawsBridge.jInstallFullL1Draws
    dsimp only; rw [hL1]
  · unfold dSampleStatic ShieldSample.fromAdmissible jInstallFullSaltedDrawsS jInstallSourcePads
      FullSaltedCoinsCountBridge.jInstallFullSaltedDraws CompleteNativeCoinsBridge.jInstallCompleteDraws
      IdealFullTowerDrawsBridge.jInstallFullL1Draws
    dsimp only; rw [hL1]

end DataEq

/-! ## 2. Salt-Invariant Stage Propagation, Leaf-`ptAt` Independence, and Unopened-Leaf `.outOf` Invariance -/

section SaltInv

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

private theorem res_andThen_of {Q D α β : Type} (H : Q → D) (v : ℕ → D)
    {p : PProg Q D α} {f : α → PProg Q D β} {n base : ℕ} {a : α}
    (hp : p.PtLen n) (ha : p.res H v base = a) :
    (p.andThen f).res H v base = (f a).res H v (base + n) := by
  rw [PProg.res_andThen H v p f n base hp, ha]

private theorem trAbsOpsFixedProg_congr (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) (t : Tr)
    {ops₁ ops₂ : List (List UInt8 × List UInt8)}
    (h₁ : ∀ p ∈ ops₁, p.1.length ≤ 64) (h₂ : ∀ p ∈ ops₂, p.1.length ≤ 64)
    (heq : ops₁ = ops₂) :
    trAbsOpsFixedProg Lq hL20 tk t ops₁ h₁ = trAbsOpsFixedProg Lq hL20 tk t ops₂ h₂ := by
  subst heq; rfl

private theorem chIdxFixedProg_res (Lq : ℕ) (h47 : 47 ≤ Lq) (tk : JTrTag) (n bound : ℕ) (t : Tr)
    (H : QB Lq → Dig) (vv : ℕ → Dig) (base : ℕ) :
    ((chIdxFixedProg Lq h47 tk n bound t).res H vv base).1 =
      decodeChIdx bound n ((List.range ((n + 3) / 4)).map fun i => vv (base + i)) := by
  unfold chIdxFixedProg
  rw [res_andThen_of H vv (trSqueezeVecKeyed_ptLen Lq h47 tk.key ((n + 3) / 4) t)
      (trSqueezeVecKeyed_res Lq h47 tk.key H vv ((n + 3) / 4) t base)]
  rfl

private theorem proComOpening_dataEq {o₁ o₂ : OracleData} (h : OracleDataEq o₁ o₂) (pos : ℕ) :
    ProverCommit.opening o₂ pos = (ProverCommit.opening o₁ pos).map (fun c => { c with salt := o₂.salts pos }) := by
  unfold ProverCommit.opening
  rcases h with ⟨hsh, -, hrows, htree⟩
  rw [hsh, hrows, htree]
  simp only [guard, pure]
  by_cases hlt : pos < o₂.shape.domain
  · rw [ite_eq_left hlt]
    simp only [bind, Option.bind_some]
    cases ((o₂.tree.take o₂.shape.codeLog).zipIdx.mapM fun x =>
        let j := pos / 2 ^ x.2; x.1[if j % 2 = 0 then j + 1 else j - 1]?) with
    | none => rfl
    | some path => rfl
  · rw [ite_eq_right hlt]; rfl

private theorem proComOpening_eq_of_salt {o₁ o₂ : OracleData} (h : OracleDataEq o₁ o₂) (pos : ℕ)
    (hs : o₁.salts pos = o₂.salts pos) :
    ProverCommit.opening o₁ pos = ProverCommit.opening o₂ pos := by
  unfold ProverCommit.opening
  rcases h with ⟨hsh, -, hrows, htree⟩
  rw [hsh, hrows, htree, hs]

private theorem openAt_words_eq {c₁ c₂ : Committed} (h : CommittedDataEq c₁ c₂) (pos : List ℕ) :
    ((openAt c₁ pos).getD []).map (fun o => (o.pos, o.col.words)) =
      ((openAt c₂ pos).getD []).map (fun o => (o.pos, o.col.words)) := by
  have haux : ∀ ps : List ℕ,
      (ps.mapM fun p => (ProverCommit.opening c₂.oracle p).map fun col => (⟨p, col⟩ : Opened)) =
        (ps.mapM fun p => (ProverCommit.opening c₁.oracle p).map fun col => (⟨p, col⟩ : Opened)).map
          (List.map fun o => (⟨o.pos, { o.col with salt := c₂.oracle.salts o.pos }⟩ : Opened)) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.mapM_cons, pure, bind, proComOpening_dataEq h.2 p, ih]
      cases ProverCommit.opening c₁.oracle p with
      | none => rfl
      | some col =>
        cases (rest.mapM fun q => (ProverCommit.opening c₁.oracle q).map fun col => (⟨q, col⟩ : Opened)) with
        | none => rfl
        | some rs => rfl
  unfold openAt
  rw [haux pos]
  cases (pos.mapM fun p => (ProverCommit.opening c₁.oracle p).map fun col => (⟨p, col⟩ : Opened)) with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.getD_some, List.map_map]
    rfl

private theorem openAt_eq_of_salts {c₁ c₂ : Committed} (h : CommittedDataEq c₁ c₂) (pos : List ℕ)
    (hs : ∀ p ∈ pos, c₁.oracle.salts p = c₂.oracle.salts p) :
    openAt c₁ pos = openAt c₂ pos := by
  unfold openAt
  induction pos with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.mapM_cons, bind]
    rw [proComOpening_eq_of_salt h.2 p (hs p List.mem_cons_self)]
    cases ProverCommit.opening c₂.oracle p with
    | none => rfl
    | some col =>
      have := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
      rw [this]

private theorem pairOpen_words_eq {a₁ a₂ h₁ h₂ : Committed}
    (ha : CommittedDataEq a₁ a₂) (hh : CommittedDataEq h₁ h₂) (pos : List ℕ) :
    let mk (a h : Committed) : List OldCol := (pos.mapM fun p => do
      let ac ← ProverCommit.opening a.oracle p
      let hc ← ProverCommit.opening h.oracle p
      some (⟨p, ac, hc⟩ : OldCol)).getD []
    (mk a₁ h₁).map (fun o => (o.pos, o.a.words, o.h.words)) =
      (mk a₂ h₂).map (fun o => (o.pos, o.a.words, o.h.words)) := by
  have haux : ∀ ps : List ℕ,
      (ps.mapM fun p => do let ac ← ProverCommit.opening a₂.oracle p; let hc ← ProverCommit.opening h₂.oracle p; some (⟨p, ac, hc⟩ : OldCol)) =
      (ps.mapM fun p => do let ac ← ProverCommit.opening a₁.oracle p; let hc ← ProverCommit.opening h₁.oracle p; some (⟨p, ac, hc⟩ : OldCol)).map
        (List.map fun (o : OldCol) => (⟨o.pos, { o.a with salt := a₂.oracle.salts o.pos }, { o.h with salt := h₂.oracle.salts o.pos }⟩ : OldCol)) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.mapM_cons, bind, pure,
        proComOpening_dataEq ha.2 p, proComOpening_dataEq hh.2 p]
      simp only [bind] at ih
      rw [ih]
      cases ProverCommit.opening a₁.oracle p with
      | none => rfl
      | some ac =>
        cases ProverCommit.opening h₁.oracle p with
        | none => rfl
        | some hc =>
          cases (rest.mapM fun q => Option.bind (ProverCommit.opening a₁.oracle q) fun ac =>
            Option.bind (ProverCommit.opening h₁.oracle q) fun hc => some (⟨q, ac, hc⟩ : OldCol)) with
          | none => rfl
          | some rs => rfl
  dsimp only
  rw [haux pos]
  cases (pos.mapM fun p => Option.bind (ProverCommit.opening a₁.oracle p) fun ac =>
      Option.bind (ProverCommit.opening h₁.oracle p) fun hc => some (⟨p, ac, hc⟩ : OldCol)) with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.getD_some, List.map_map]; rfl

private theorem pairOpen_eq_of_salts {a₁ a₂ h₁ h₂ : Committed}
    (ha : CommittedDataEq a₁ a₂) (hh : CommittedDataEq h₁ h₂) (pos : List ℕ)
    (hsa : ∀ p ∈ pos, a₁.oracle.salts p = a₂.oracle.salts p)
    (hsh : ∀ p ∈ pos, h₁.oracle.salts p = h₂.oracle.salts p) :
    (pos.mapM fun p => do let ac ← ProverCommit.opening a₁.oracle p; let hc ← ProverCommit.opening h₁.oracle p; some (⟨p, ac, hc⟩ : OldCol)) =
    (pos.mapM fun p => do let ac ← ProverCommit.opening a₂.oracle p; let hc ← ProverCommit.opening h₂.oracle p; some (⟨p, ac, hc⟩ : OldCol)) := by
  induction pos with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.mapM_cons, bind]
    rw [proComOpening_eq_of_salt ha.2 p (hsa p List.mem_cons_self),
        proComOpening_eq_of_salt hh.2 p (hsh p List.mem_cons_self)]
    cases ProverCommit.opening a₂.oracle p with
    | none => rfl
    | some ac =>
      cases ProverCommit.opening h₂.oracle p with
      | none => rfl
      | some hc =>
        have hih := ih (fun q hq => hsa q (List.mem_cons_of_mem _ hq)) (fun q hq => hsh q (List.mem_cons_of_mem _ hq))
        simp only [bind] at hih
        rw [hih]

private theorem zip_mapM_congr_of_proj {α β γ δ : Type} (proj : β → δ) (f : α × δ → Option γ)
    (ps : List α) {xs ys : List β} (h : xs.map proj = ys.map proj) :
    ((List.zip ps xs).mapM fun x => f (x.1, proj x.2)) =
      ((List.zip ps ys).mapM fun x => f (x.1, proj x.2)) := by
  induction ps generalizing xs ys with
  | nil => rfl
  | cons p rest ih =>
    cases xs with
    | nil => cases ys with | nil => rfl | cons _ _ => cases h
    | cons x xr =>
      cases ys with
      | nil => cases h
      | cons y yr =>
        obtain ⟨h1, h2⟩ := List.cons.inj h
        simp only [List.zip_cons_cons, List.mapM_cons, h1]
        rw [ih h2]

private theorem zkBMaskFixedProg_saltInv (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (active : Bool) {M₁ M₂ : MTable} (hM : MTableDataEq M₁ M₂)
    (S : ℕ) (tree : MerkleLevels 12) (fs : List Exec.Block.MaskFunctional) (t : Tr)
    (H : QB Lq → Dig) (vv : ℕ → Dig) (base : ℕ) :
    let r₁ := (zkBMaskFixedProg Lq hL20 key U hbij active M₁ S tree fs t).res H vv base
    let r₂ := (zkBMaskFixedProg Lq hL20 key U hbij active M₂ S tree fs t).res H vv base
    r₁.2 = r₂.2 ∧
    ((∀ p ∈ idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map fun i => vv (base + 1 + 1 + (2 * S + 2) + 1 + i)),
        M₁.salts p = M₂.salts p) → r₁ = r₂) := by
  have hqPoly : ∀ th, qPoly U (algebraMap GF K (rootFp 9).toGF) M₁ S (fs.map toMF) th =
      qPoly U (algebraMap GF K (rootFp 9).toGF) M₂ S (fs.map toMF) th := fun th => by
    unfold qPoly ZK60.HonestOpen.mA ZK60.HonestOpen.mB ZK60.HonestOpen.pairK; rw [hM]
  have hpPoly : ∀ rs, pPoly U M₁ S rs = pPoly U M₂ S rs := fun rs => by
    unfold pPoly ZK60.HonestOpen.mUp ZK60.HonestOpen.pairK; rw [hM]
  have hmCol : ∀ j, mCol S (cosetPt (rootFp 12)) M₁ j = mCol S (cosetPt (rootFp 12)) M₂ j := fun j => by
    unfold mCol; rw [hM]
  dsimp only
  unfold zkBMaskFixedProg
  rw [PProg.res_andThen H vv _ _ 1 base (trChallengeFp2Keyed_ptLen Lq (by omega) key t),
      PProg.res_andThen H vv _ _ 1 base (trChallengeFp2Keyed_ptLen Lq (by omega) key t)]
  generalize (trChallengeFp2Keyed Lq (by omega) key t).res H vv base = th
  rw [hqPoly]
  rw [PProg.res_andThen H vv _ _ 1 (base + 1) (trAbsorbFp2Keyed_ptLen Lq hL20 key th.2 _ _ _),
      PProg.res_andThen H vv _ _ 1 (base + 1) (trAbsorbFp2Keyed_ptLen Lq hL20 key th.2 _ _ _)]
  generalize (trAbsorbFp2Keyed Lq hL20 key th.2 maskQLabel (by decide) _).res H vv (base + 1) = t1
  rw [PProg.res_andThen H vv _ _ (2 * S + 2) (base + 1 + 1) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key (2 * S + 2) t1),
      PProg.res_andThen H vv _ _ (2 * S + 2) (base + 1 + 1) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key (2 * S + 2) t1)]
  generalize (trChallengeFp2VecKeyed Lq (by omega) key (2 * S + 2) t1).res H vv (base + 1 + 1) = rs
  rw [hpPoly]
  rw [PProg.res_andThen H vv _ _ 1 (base + 1 + 1 + (2 * S + 2)) (trAbsorbFp2Keyed_ptLen Lq hL20 key rs.2 _ _ _),
      PProg.res_andThen H vv _ _ 1 (base + 1 + 1 + (2 * S + 2)) (trAbsorbFp2Keyed_ptLen Lq hL20 key rs.2 _ _ _)]
  generalize (trAbsorbFp2Keyed Lq hL20 key rs.2 maskProxLabel (by decide) _).res H vv (base + 1 + 1 + (2 * S + 2)) = t2
  rw [PProg.res_andThen H vv _ _ ((mQ + 3) / 4) (base + 1 + 1 + (2 * S + 2) + 1)
        (trSqueezeVecKeyed_ptLen Lq (by omega) key ((mQ + 3) / 4) t2),
      PProg.res_andThen H vv _ _ ((mQ + 3) / 4) (base + 1 + 1 + (2 * S + 2) + 1)
        (trSqueezeVecKeyed_ptLen Lq (by omega) key ((mQ + 3) / 4) t2),
      trSqueezeVecKeyed_res Lq (by omega) key H vv ((mQ + 3) / 4) t2 (base + 1 + 1 + (2 * S + 2) + 1)]
  dsimp only [PProg.res]
  refine ⟨rfl, fun hsalts => ?_⟩
  congr 1; congr 1
  exact List.map_congr_left fun p hp => by rw [hmCol p, hsalts p hp]

private theorem openingAuditFixedProg_saltInv (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (g : OpenGeom)
    {T₁ T₂ : Table} (hT : TableDataEq T₁ T₂) (tree : MerkleLevels depth)
    (active hdrOk : Bool) (cl : List Exec.Block.ZClaim) (t : Tr)
    (H : QB Lq → Dig) (vv : ℕ → Dig) (base : ℕ) :
    let r₁ := (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T₁ tree active hdrOk cl t).res H vv base
    let r₂ := (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T₂ tree active hdrOk cl t).res H vv base
    r₁.1.isSome = r₂.1.isSome ∧ r₁.2 = r₂.2 ∧
    ((∀ p ∈ idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map fun i => vv (base + nClaims + rows + nGroups + 1 + i)),
        T₁.salts p = T₂.salts p) → r₁ = r₂) := by
  have hpg : pGroups prm T₁ (cl.map toZClaim) = pGroups prm T₂ (cl.map toZClaim) := by
    unfold pGroups; rw [hT.1]
  dsimp only
  unfold openingAuditFixedProg
  rw [hpg, hT.1]
  rw [PProg.res_andThen H vv _ _ nClaims base (trChallengeFp2VecKeyed_ptLen Lq (by omega) key nClaims t),
      PProg.res_andThen H vv _ _ nClaims base (trChallengeFp2VecKeyed_ptLen Lq (by omega) key nClaims t)]
  generalize (trChallengeFp2VecKeyed Lq (by omega) key nClaims t).res H vv base = lams
  rw [PProg.res_andThen H vv _ _ rows (base + nClaims) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key rows lams.2),
      PProg.res_andThen H vv _ _ rows (base + nClaims) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key rows lams.2)]
  generalize (trChallengeFp2VecKeyed Lq (by omega) key rows lams.2).res H vv (base + nClaims) = proxR
  rw [PProg.res_andThen H vv _ _ nGroups (base + nClaims + rows) (trAbsorbVecsFixed_ptLen Lq hL20 key nGroups _ proxR.2),
      PProg.res_andThen H vv _ _ nGroups (base + nClaims + rows) (trAbsorbVecsFixed_ptLen Lq hL20 key nGroups _ proxR.2)]
  generalize (trAbsorbVecsFixed Lq hL20 key nGroups _ proxR.2).res H vv (base + nClaims + rows) = t1
  rw [PProg.res_andThen H vv _ _ 1 (base + nClaims + rows + nGroups) (trAbsorbFp2Keyed_ptLen Lq hL20 key t1 _ _ _),
      PProg.res_andThen H vv _ _ 1 (base + nClaims + rows + nGroups) (trAbsorbFp2Keyed_ptLen Lq hL20 key t1 _ _ _)]
  generalize (trAbsorbFp2Keyed Lq hL20 key t1 pcsProxLabel (by decide) _).res H vv (base + nClaims + rows + nGroups) = t2
  rw [PProg.res_andThen H vv _ _ ((prm.nQ + 3) / 4) (base + nClaims + rows + nGroups + 1)
        (trSqueezeVecKeyed_ptLen Lq (by omega) key ((prm.nQ + 3) / 4) t2),
      PProg.res_andThen H vv _ _ ((prm.nQ + 3) / 4) (base + nClaims + rows + nGroups + 1)
        (trSqueezeVecKeyed_ptLen Lq (by omega) key ((prm.nQ + 3) / 4) t2),
      trSqueezeVecKeyed_res Lq (by omega) key H vv ((prm.nQ + 3) / 4) t2 (base + nClaims + rows + nGroups + 1)]
  dsimp only [PProg.res]
  refine ⟨by split_ifs <;> rfl, rfl, fun hsalts => ?_⟩
  have hcols : ((idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map fun i => vv (base + nClaims + rows + nGroups + 1 + i))).map
      fun j => ofOCol (j, T₁.cols j, T₁.salts j, tree.pathD j)) =
      ((idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map fun i => vv (base + nClaims + rows + nGroups + 1 + i))).map
      fun j => ofOCol (j, T₂.cols j, T₂.salts j, tree.pathD j)) :=
    List.map_congr_left fun p hp => by rw [hT.2, hsalts p hp]
  rw [hcols]

private theorem openMAHFixedProg_saltInv (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (prm : PcsPrm) (depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH : ℕ)
    (gA gH : OpenGeom) {M₁ M₂ : MTable} (hM : MTableDataEq M₁ M₂)
    {TA₁ TA₂ TH₁ TH₂ : Table} (hA : TableDataEq TA₁ TA₂) (hH : TableDataEq TH₁ TH₂)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels depth)
    (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (active : Bool) (st : SlotCursor)
    (H : QB Lq → Dig) (vv : ℕ → Dig) (base : ℕ) :
    let r₁ := (openMAHFixedProg Lq hL20 U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
        gA gH M₁ TA₁ TH₁ treeM treeA treeH nF outStage logup active st).res H vv base
    let r₂ := (openMAHFixedProg Lq hL20 U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
        gA gH M₂ TA₂ TH₂ treeM treeA treeH nF outStage logup active st).res H vv base
    r₁.2 = r₂.2 ∧ r₁.1.isSome = r₂.1.isSome ∧
    ((∀ p ∈ idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map fun i => vv (base + 1 + 1 + (2 * S + 2) + 1 + i)),
        M₁.salts p = M₂.salts p) →
     (∀ p ∈ idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map fun i =>
        vv (base + zkBMaskFixedLen S + nClaimsA + rowsA + nGroupsA + 1 + i)),
        TA₁.salts p = TA₂.salts p) →
     (∀ p ∈ idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map fun i =>
        vv (base + zkBMaskFixedLen S + openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ + nClaimsH + rowsH + nGroupsH + 1 + i)),
        TH₁.salts p = TH₂.salts p) →
     r₁ = r₂) := by
  dsimp only
  unfold openMAHFixedProg
  have hMpt₁ := zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key U hbij
    (active && decide ((st.acc.fs ++ st.acc.hostFs).length = nF)) M₁ S treeM (st.acc.fs ++ st.acc.hostFs) st.tr
  have hMpt₂ := zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key U hbij
    (active && decide ((st.acc.fs ++ st.acc.hostFs).length = nF)) M₂ S treeM (st.acc.fs ++ st.acc.hostFs) st.tr
  obtain ⟨rM₁, hrM₁⟩ : ∃ x, x = (zkBMaskFixedProg Lq hL20 JTrTag.stage.key U hbij
    (active && decide ((st.acc.fs ++ st.acc.hostFs).length = nF)) M₁ S treeM (st.acc.fs ++ st.acc.hostFs) st.tr).res H vv base := ⟨_, rfl⟩
  obtain ⟨rM₂, hrM₂⟩ : ∃ x, x = (zkBMaskFixedProg Lq hL20 JTrTag.stage.key U hbij
    (active && decide ((st.acc.fs ++ st.acc.hostFs).length = nF)) M₂ S treeM (st.acc.fs ++ st.acc.hostFs) st.tr).res H vv base := ⟨_, rfl⟩
  have hMs := zkBMaskFixedProg_saltInv Lq hL20 JTrTag.stage.key U hbij
    (active && decide ((st.acc.fs ++ st.acc.hostFs).length = nF)) hM S treeM (st.acc.fs ++ st.acc.hostFs) st.tr H vv base
  dsimp only at hMs; rw [← hrM₁, ← hrM₂] at hMs
  rw [res_andThen_of H vv hMpt₁ hrM₁.symm, res_andThen_of H vv hMpt₂ hrM₂.symm]
  have hMtr : rM₁.2 = rM₂.2 := hMs.1
  rw [← hMtr]
  set bA := base + zkBMaskFixedLen S
  have hApt₁ := openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA₁ treeA
    (active && decide ((st.acc.fs ++ st.acc.hostFs).length = nF) && !(outStage && !st.acc.claims.out.isEmpty))
    (openingHdrOk gA prm.logCols st.acc.claims.a) st.acc.claims.a rM₁.2
  have hApt₂ := openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA₂ treeA
    (active && decide ((st.acc.fs ++ st.acc.hostFs).length = nF) && !(outStage && !st.acc.claims.out.isEmpty))
    (openingHdrOk gA prm.logCols st.acc.claims.a) st.acc.claims.a rM₁.2
  obtain ⟨rA₁, hrA₁⟩ : ∃ x, x = (openingAuditFixedProg Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA₁ treeA
    (active && decide ((st.acc.fs ++ st.acc.hostFs).length = nF) && !(outStage && !st.acc.claims.out.isEmpty))
    (openingHdrOk gA prm.logCols st.acc.claims.a) st.acc.claims.a rM₁.2).res H vv bA := ⟨_, rfl⟩
  obtain ⟨rA₂, hrA₂⟩ : ∃ x, x = (openingAuditFixedProg Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA₂ treeA
    (active && decide ((st.acc.fs ++ st.acc.hostFs).length = nF) && !(outStage && !st.acc.claims.out.isEmpty))
    (openingHdrOk gA prm.logCols st.acc.claims.a) st.acc.claims.a rM₁.2).res H vv bA := ⟨_, rfl⟩
  have hAs := openingAuditFixedProg_saltInv Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA hA treeA
    (active && decide ((st.acc.fs ++ st.acc.hostFs).length = nF) && !(outStage && !st.acc.claims.out.isEmpty))
    (openingHdrOk gA prm.logCols st.acc.claims.a) st.acc.claims.a rM₁.2 H vv bA
  dsimp only at hAs; rw [← hrA₁, ← hrA₂] at hAs
  rw [res_andThen_of H vv hApt₁ hrA₁.symm, res_andThen_of H vv hApt₂ hrA₂.symm]
  have hAis : rA₁.1.isSome = rA₂.1.isSome := hAs.1
  have hAtr : rA₁.2 = rA₂.2 := hAs.2.1
  rw [← hAis, ← hAtr]
  set bH := bA + openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ
  have hHpt₁ := openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH₁ treeH
    rA₁.1.isSome (openingHdrOk gH prm.logCols (st.acc.claims.h ++ [logup])) (st.acc.claims.h ++ [logup]) rA₁.2
  have hHpt₂ := openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH₂ treeH
    rA₁.1.isSome (openingHdrOk gH prm.logCols (st.acc.claims.h ++ [logup])) (st.acc.claims.h ++ [logup]) rA₁.2
  obtain ⟨rH₁, hrH₁⟩ : ∃ x, x = (openingAuditFixedProg Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH₁ treeH
    rA₁.1.isSome (openingHdrOk gH prm.logCols (st.acc.claims.h ++ [logup])) (st.acc.claims.h ++ [logup]) rA₁.2).res H vv bH := ⟨_, rfl⟩
  obtain ⟨rH₂, hrH₂⟩ : ∃ x, x = (openingAuditFixedProg Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH₂ treeH
    rA₁.1.isSome (openingHdrOk gH prm.logCols (st.acc.claims.h ++ [logup])) (st.acc.claims.h ++ [logup]) rA₁.2).res H vv bH := ⟨_, rfl⟩
  have hHs := openingAuditFixedProg_saltInv Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH hH treeH
    rA₁.1.isSome (openingHdrOk gH prm.logCols (st.acc.claims.h ++ [logup])) (st.acc.claims.h ++ [logup]) rA₁.2 H vv bH
  dsimp only at hHs; rw [← hrH₁, ← hrH₂] at hHs
  rw [res_andThen_of H vv hHpt₁ hrH₁.symm, res_andThen_of H vv hHpt₂ hrH₂.symm]
  dsimp only [PProg.res]
  refine ⟨hHs.2.1, ?_, fun hsM hsA hsH => ?_⟩
  · have hHis := hHs.1
    cases h1 : rA₁.1 <;> cases h2 : rA₂.1
    · rfl
    · rw [h1, h2] at hAis; cases hAis
    · rw [h1, h2] at hAis; cases hAis
    · cases h3 : rH₁.1 <;> cases h4 : rH₂.1
      · rfl
      · rw [h3, h4] at hHis; cases hHis
      · rw [h3, h4] at hHis; cases hHis
      · rfl
  · have heM := hMs.2 hsM
    have heA := hAs.2.2 hsA
    have heH := hHs.2.2 hsH
    rw [heM, heA, heH]

private theorem laterRungFixedProg_saltInv (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tidNxt : JTreeId)
    {d₁ d₂ : Committed} (hd : CommittedDataEq d₁ d₂) (batch : Batch)
    {c₁ c₂ : SwitchCoins} (hc : SwitchCoinsDataEq c₁ c₂)
    (H : QB Lq → Dig) (vv : ℕ → Dig) (base : ℕ) :
    let r₁ := (laterRungFixedProg Lq hL20 cs₁ tk nttLog T tidNxt d₁ batch c₁).res H vv base
    let r₂ := (laterRungFixedProg Lq hL20 cs₂ tk nttLog T tidNxt d₂ batch c₂).res H vv base
    CommittedDataEq r₁.2.1 r₂.2.1 ∧ r₁.2.2 = r₂.2.2 ∧
    r₁.2.1.oracle.salts = c₁.salts ∧ r₂.2.1.oracle.salts = c₂.salts ∧
    ((∀ p ∈ decodeChIdx T.src.domain T.src.checks
        ((List.range ((T.src.checks + 3) / 4)).map fun i => vv (base + laterRungTreeOff T + treePtLen tidNxt + 1 + i)),
        d₁.oracle.salts p = d₂.oracle.salts p) → r₁.1 = r₂.1) ∧
    ∀ (p : Fin (2 ^ jTreeDepth tidNxt)),
      jLeafSalt cs₁ ⟨tidNxt, p⟩ = jLeafSalt cs₂ ⟨tidNxt, p⟩ →
      (laterRungFixedProg Lq hL20 cs₁ tk nttLog T tidNxt d₁ batch c₁).ptAt H vv base (base + laterRungTreeOff T + p.val) =
        (laterRungFixedProg Lq hL20 cs₂ tk nttLog T tidNxt d₂ batch c₂).ptAt H vv base (base + laterRungTreeOff T + p.val) := by
  have hswEq : ∀ fld, switchPack T.src T.nxt fld d₁.source.u c₁ = switchPack T.src T.nxt fld d₂.source.u c₂ := fun fld => by
    unfold switchPack; rw [hd.1, hc.1, hc.2.1, hc.2.2]
  have hb0 : base + 5 = base + 5 := rfl
  have hb1 : base + 5 + 1 = base + 6 := by omega
  have hb2 : base + 6 + 2 * T.src.rowVars = base + laterRungTreeOff T := by unfold laterRungTreeOff; omega
  have hb3 : base + laterRungTreeOff T + treePtLen tidNxt = base + laterRungTreeOff T + treePtLen tidNxt := rfl
  have hlen5 : (laterT0Ops T d₂.oracle.root batch.target (maskCubeSum T.src.rowVars (d₂.source.u.take T.src.maskWords))).length = 5 := rfl
  dsimp only
  have hEqMain :
      let r₁ := (laterRungFixedProg Lq hL20 cs₁ tk nttLog T tidNxt d₁ batch c₁).res H vv base
      let r₂ := (laterRungFixedProg Lq hL20 cs₂ tk nttLog T tidNxt d₂ batch c₂).res H vv base
      CommittedDataEq r₁.2.1 r₂.2.1 ∧ r₁.2.2 = r₂.2.2 ∧
      r₁.2.1.oracle.salts = c₁.salts ∧ r₂.2.1.oracle.salts = c₂.salts ∧
      ((∀ p ∈ decodeChIdx T.src.domain T.src.checks
          ((List.range ((T.src.checks + 3) / 4)).map fun i => vv (base + laterRungTreeOff T + treePtLen tidNxt + 1 + i)),
          d₁.oracle.salts p = d₂.oracle.salts p) → r₁.1 = r₂.1) := by
    dsimp only
    unfold laterRungFixedProg
    dsimp only
    have ht0Eq : trAbsOpsFixedProg Lq hL20 tk batch.tr
        (laterT0Ops T d₁.oracle.root batch.target (maskCubeSum T.src.rowVars (d₁.source.u.take T.src.maskWords)))
        (laterT0Ops_lab64 _ _ _ _) =
      trAbsOpsFixedProg Lq hL20 tk batch.tr
        (laterT0Ops T d₂.oracle.root batch.target (maskCubeSum T.src.rowVars (d₂.source.u.take T.src.maskWords)))
        (laterT0Ops_lab64 _ _ _ _) :=
      trAbsOpsFixedProg_congr Lq hL20 tk batch.tr _ _ (by rw [hd.1, hd.2.2.1])
    rw [ht0Eq]
    have ht0pt := trAbsOpsFixedProg_ptLen Lq hL20 tk batch.tr
      (laterT0Ops T d₂.oracle.root batch.target (maskCubeSum T.src.rowVars (d₂.source.u.take T.src.maskWords)))
      (laterT0Ops_lab64 _ _ _ _)
    rw [hlen5] at ht0pt
    obtain ⟨t0, ht0⟩ : ∃ x, x = (trAbsOpsFixedProg Lq hL20 tk batch.tr
      (laterT0Ops T d₂.oracle.root batch.target (maskCubeSum T.src.rowVars (d₂.source.u.take T.src.maskWords)))
      (laterT0Ops_lab64 _ _ _ _)).res H vv base := ⟨_, rfl⟩
    rw [res_andThen_of H vv ht0pt ht0.symm, res_andThen_of H vv ht0pt ht0.symm]
    obtain ⟨rEps, hrEps⟩ : ∃ x, x = (trChallengeFp2Keyed Lq (by omega) tk.key t0).res H vv (base + 5) := ⟨_, rfl⟩
    rw [res_andThen_of H vv (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key t0) hrEps.symm,
        res_andThen_of H vv (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key t0) hrEps.symm, hb1]
    rw [hd.1]
    obtain ⟨rFold, hrFold⟩ : ∃ x, x = (foldRoundsFixedProg Lq hL20 tk T.src.rowVars (d₂.source.u.take T.src.maskWords) rEps.1 T.src.rowVars
      ⟨[], (maskCubeSum T.src.rowVars (d₂.source.u.take T.src.maskWords)).add (rEps.1.mul batch.target), rEps.2,
       padded T.src batch.weights, padded T.src d₂.source.data,
       d₂.source.pads ++ List.replicate ((2 ^ T.src.rowVars - T.src.rows) * T.src.pads) Fp2.zero⟩).res H vv (base + 6) := ⟨_, rfl⟩
    rw [res_andThen_of H vv (foldRoundsFixedProg_ptLen Lq hL20 tk T.src.rowVars _ _ _ _) hrFold.symm,
        res_andThen_of H vv (foldRoundsFixedProg_ptLen Lq hL20 tk T.src.rowVars _ _ _ _) hrFold.symm, hb2]
    have hsw : switchPack T.src T.nxt rFold.2 d₂.source.u c₁ = switchPack T.src T.nxt rFold.2 d₂.source.u c₂ := by
      have := hswEq rFold.2; rw [hd.1] at this; exact this
    rw [hsw]
    set nextSrc := (switchPack T.src T.nxt rFold.2 d₂.source.u c₂).getD ⟨[], [], []⟩
    obtain ⟨od₁, hod₁⟩ : ∃ x, x = (commitTowerTreeFixedProg Lq hL20 cs₁ tidNxt T.nxt T.nxt.maskWords nextSrc c₁.salts).res H vv (base + laterRungTreeOff T) := ⟨_, rfl⟩
    obtain ⟨od₂, hod₂⟩ : ∃ x, x = (commitTowerTreeFixedProg Lq hL20 cs₂ tidNxt T.nxt T.nxt.maskWords nextSrc c₂.salts).res H vv (base + laterRungTreeOff T) := ⟨_, rfl⟩
    have hodEq : OracleDataEq od₁ od₂ := by
      unfold OracleDataEq
      rw [hod₁, hod₂, commitTowerTreeFixedProg_res, commitTowerTreeFixedProg_res]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have hodS₁ : od₁.salts = c₁.salts := by rw [hod₁, commitTowerTreeFixedProg_res]
    have hodS₂ : od₂.salts = c₂.salts := by rw [hod₂, commitTowerTreeFixedProg_res]
    rw [res_andThen_of H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tidNxt T.nxt T.nxt.maskWords nextSrc c₁.salts) hod₁.symm,
        res_andThen_of H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tidNxt T.nxt T.nxt.maskWords nextSrc c₂.salts) hod₂.symm]
    rw [hodEq.2.1]
    obtain ⟨tBind, htBind⟩ : ∃ x, x = (trAbsorbKeyed Lq hL20 tk.key rFold.2.tr
      (ascii "b6b-later-bind-next-before-old-positions") (by decide +kernel) od₂.root.toList).res H vv (base + laterRungTreeOff T + treePtLen tidNxt) := ⟨_, rfl⟩
    rw [res_andThen_of H vv (trAbsorbKeyed_ptLen Lq hL20 tk.key _ _ _ _) htBind.symm,
        res_andThen_of H vv (trAbsorbKeyed_ptLen Lq hL20 tk.key _ _ _ _) htBind.symm]
    obtain ⟨rIdx, hrIdx⟩ : ∃ x, x = (chIdxFixedProg Lq (by omega) tk T.src.checks T.src.domain tBind).res H vv
      (base + laterRungTreeOff T + treePtLen tidNxt + 1) := ⟨_, rfl⟩
    have hrIdxVal : rIdx.1 = decodeChIdx T.src.domain T.src.checks
        ((List.range ((T.src.checks + 3) / 4)).map fun i => vv (base + laterRungTreeOff T + treePtLen tidNxt + 1 + i)) := by
      rw [hrIdx, chIdxFixedProg_res]
    rw [res_andThen_of H vv (chIdxFixedProg_ptLen Lq (by omega) tk T.src.checks T.src.domain tBind) hrIdx.symm,
        res_andThen_of H vv (chIdxFixedProg_ptLen Lq (by omega) tk T.src.checks T.src.domain tBind) hrIdx.symm]
    have hgensEq :
        ((List.zip rIdx.1 ((openAt d₁ rIdx.1).getD [])).mapM fun x =>
          (genTarget ((List.range T.src.rows).map (eqW rFold.2.point)) T.src.rows x.2.col).map fun fu =>
            (x.1, fu.1, fu.2)).getD [] =
        ((List.zip rIdx.1 ((openAt d₂ rIdx.1).getD [])).mapM fun x =>
          (genTarget ((List.range T.src.rows).map (eqW rFold.2.point)) T.src.rows x.2.col).map fun fu =>
            (x.1, fu.1, fu.2)).getD [] := by
      congr 1
      have hw := openAt_words_eq hd rIdx.1
      have hsub := zip_mapM_congr_of_proj (fun o : Opened => (o.pos, o.col.words))
        (fun x : ℕ × (ℕ × List Fp) =>
          (genTarget ((List.range T.src.rows).map (eqW rFold.2.point)) T.src.rows ⟨x.2.2, default, []⟩).map
            fun fu => (x.1, fu.1, fu.2)) rIdx.1 hw
      have hgen : ∀ (o : Opened),
          genTarget ((List.range T.src.rows).map (eqW rFold.2.point)) T.src.rows o.col =
          genTarget ((List.range T.src.rows).map (eqW rFold.2.point)) T.src.rows ⟨o.col.words, default, []⟩ := fun o => by
        unfold genTarget; rfl
      simpa only [hgen] using hsub
    set gens := ((List.zip rIdx.1 ((openAt d₂ rIdx.1).getD [])).mapM fun x =>
      (genTarget ((List.range T.src.rows).map (eqW rFold.2.point)) T.src.rows x.2.col).map fun fu =>
        (x.1, fu.1, fu.2)).getD []
    have ht3Eq : trAbsOpsFixedProg Lq hL20 tk rIdx.2
        (padAbsOps (1 + 2 * T.src.checks) (laterT3Ops rFold.2.sum
          (((List.zip rIdx.1 ((openAt d₁ rIdx.1).getD [])).mapM fun x =>
            (genTarget ((List.range T.src.rows).map (eqW rFold.2.point)) T.src.rows x.2.col).map fun fu =>
              (x.1, fu.1, fu.2)).getD [])))
        (padAbsOps_lab64 (laterT3Ops_lab64 rFold.2.sum _)) =
      trAbsOpsFixedProg Lq hL20 tk rIdx.2
        (padAbsOps (1 + 2 * T.src.checks) (laterT3Ops rFold.2.sum gens))
        (padAbsOps_lab64 (laterT3Ops_lab64 rFold.2.sum gens)) :=
      trAbsOpsFixedProg_congr Lq hL20 tk rIdx.2 _ _ (by rw [hgensEq])
    rw [ht3Eq]
    have ht3pt := trAbsOpsFixedProg_ptLen Lq hL20 tk rIdx.2 (padAbsOps (1 + 2 * T.src.checks) (laterT3Ops rFold.2.sum gens))
      (padAbsOps_lab64 (laterT3Ops_lab64 rFold.2.sum gens))
    rw [padAbsOps_length] at ht3pt
    obtain ⟨t3, ht3⟩ : ∃ x, x = (trAbsOpsFixedProg Lq hL20 tk rIdx.2 (padAbsOps (1 + 2 * T.src.checks) (laterT3Ops rFold.2.sum gens))
      (padAbsOps_lab64 (laterT3Ops_lab64 rFold.2.sum gens))).res H vv
      (base + laterRungTreeOff T + treePtLen tidNxt + 1 + (T.src.checks + 3) / 4) := ⟨_, rfl⟩
    rw [res_andThen_of H vv ht3pt ht3.symm, res_andThen_of H vv ht3pt ht3.symm, hgensEq]
    obtain ⟨rDr, hrDr⟩ : ∃ x, x = (drawsFixedProg Lq hL20 tk T.src.checks t3 (ascii "b6b-later-bat-weights") (by decide +kernel)
      rFold.2.sum gens).res H vv
      (base + laterRungTreeOff T + treePtLen tidNxt + 1 + (T.src.checks + 3) / 4 + (1 + 2 * T.src.checks)) := ⟨_, rfl⟩
    rw [res_andThen_of H vv (drawsFixedProg_ptLen Lq hL20 tk T.src.checks t3 _ _ rFold.2.sum gens) hrDr.symm,
        res_andThen_of H vv (drawsFixedProg_ptLen Lq hL20 tk T.src.checks t3 _ _ rFold.2.sum gens) hrDr.symm]
    dsimp only [PProg.res]
    refine ⟨⟨rfl, hodEq⟩, rfl, hodS₁, hodS₂, fun hsalts => ?_⟩
    rw [openAt_eq_of_salts hd rIdx.1 (fun p hp => hsalts p (hrIdxVal ▸ hp))]
  refine ⟨hEqMain.1, hEqMain.2.1, hEqMain.2.2.1, hEqMain.2.2.2.1, hEqMain.2.2.2.2, fun p hsp => ?_⟩
  have hpLt : p.val < treePtLen tidNxt := by have := p.isLt; unfold treePtLen; omega
  unfold laterRungFixedProg
  dsimp only
  have ht0Eq : trAbsOpsFixedProg Lq hL20 tk batch.tr
      (laterT0Ops T d₁.oracle.root batch.target (maskCubeSum T.src.rowVars (d₁.source.u.take T.src.maskWords)))
      (laterT0Ops_lab64 _ _ _ _) =
    trAbsOpsFixedProg Lq hL20 tk batch.tr
      (laterT0Ops T d₂.oracle.root batch.target (maskCubeSum T.src.rowVars (d₂.source.u.take T.src.maskWords)))
      (laterT0Ops_lab64 _ _ _ _) :=
    trAbsOpsFixedProg_congr Lq hL20 tk batch.tr _ _ (by rw [hd.1, hd.2.2.1])
  rw [ht0Eq]
  have ht0pt := trAbsOpsFixedProg_ptLen Lq hL20 tk batch.tr
    (laterT0Ops T d₂.oracle.root batch.target (maskCubeSum T.src.rowVars (d₂.source.u.take T.src.maskWords)))
    (laterT0Ops_lab64 _ _ _ _)
  rw [hlen5] at ht0pt
  obtain ⟨t0, ht0⟩ : ∃ x, x = (trAbsOpsFixedProg Lq hL20 tk batch.tr
    (laterT0Ops T d₂.oracle.root batch.target (maskCubeSum T.src.rowVars (d₂.source.u.take T.src.maskWords)))
    (laterT0Ops_lab64 _ _ _ _)).res H vv base := ⟨_, rfl⟩
  rw [ptAt_andThen_right_of H vv ht0pt hb0 (by unfold laterRungTreeOff; omega) ht0,
      ptAt_andThen_right_of H vv ht0pt hb0 (by unfold laterRungTreeOff; omega) ht0]
  obtain ⟨rEps, hrEps⟩ : ∃ x, x = (trChallengeFp2Keyed Lq (by omega) tk.key t0).res H vv (base + 5) := ⟨_, rfl⟩
  rw [ptAt_andThen_right_of H vv (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key t0) hb1 (by unfold laterRungTreeOff; omega) hrEps,
      ptAt_andThen_right_of H vv (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key t0) hb1 (by unfold laterRungTreeOff; omega) hrEps]
  rw [hd.1]
  obtain ⟨rFold, hrFold⟩ : ∃ x, x = (foldRoundsFixedProg Lq hL20 tk T.src.rowVars (d₂.source.u.take T.src.maskWords) rEps.1 T.src.rowVars
    ⟨[], (maskCubeSum T.src.rowVars (d₂.source.u.take T.src.maskWords)).add (rEps.1.mul batch.target), rEps.2,
     padded T.src batch.weights, padded T.src d₂.source.data,
     d₂.source.pads ++ List.replicate ((2 ^ T.src.rowVars - T.src.rows) * T.src.pads) Fp2.zero⟩).res H vv (base + 6) := ⟨_, rfl⟩
  rw [ptAt_andThen_right_of H vv (foldRoundsFixedProg_ptLen Lq hL20 tk T.src.rowVars _ _ _ _) hb2 (by omega) hrFold,
      ptAt_andThen_right_of H vv (foldRoundsFixedProg_ptLen Lq hL20 tk T.src.rowVars _ _ _ _) hb2 (by omega) hrFold]
  have hsw : switchPack T.src T.nxt rFold.2 d₂.source.u c₁ = switchPack T.src T.nxt rFold.2 d₂.source.u c₂ := by
    have := hswEq rFold.2; rw [hd.1] at this; exact this
  rw [hsw]
  rw [ptAt_andThen_of_lt H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tidNxt T.nxt T.nxt.maskWords _ c₁.salts) (by omega) (by omega),
      ptAt_andThen_of_lt H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tidNxt T.nxt T.nxt.maskWords _ c₂.salts) (by omega) (by omega)]
  exact commitTowerTreeFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidNxt T.nxt T.nxt.maskWords _ _ c₁.salts c₂.salts H vv
    (base + laterRungTreeOff T) (base + laterRungTreeOff T + p.val) fun q hq => by
      have hqp : q = p := Fin.ext (by omega)
      subst hqp; exact ⟨rfl, hsp⟩

private theorem baseLineFixedProg_saltInv (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (s : Shp) (tidMask : JTreeId)
    {d₁ d₂ : Committed} (hd : CommittedDataEq d₁ d₂) (batch : Batch)
    {c₁ c₂ : BaseCoins} (hc : BaseCoinsDataEq c₁ c₂)
    (H : QB Lq → Dig) (vv : ℕ → Dig) (base : ℕ) :
    let r₁ := (baseLineFixedProg Lq hL20 cs₁ tk s tidMask d₁ batch c₁).res H vv base
    let r₂ := (baseLineFixedProg Lq hL20 cs₂ tk s tidMask d₂ batch c₂).res H vv base
    r₁.2 = r₂.2 ∧
    ((∀ p ∈ decodeChIdx s.domain s.checks
        ((List.range ((s.checks + 3) / 4)).map fun i => vv (base + treePtLen tidMask + 4 + 1 + 2 + i)),
        d₁.oracle.salts p = d₂.oracle.salts p ∧ c₁.salts p = c₂.salts p) → r₁ = r₂) ∧
    ∀ (p : Fin (2 ^ jTreeDepth tidMask)),
      jLeafSalt cs₁ ⟨tidMask, p⟩ = jLeafSalt cs₂ ⟨tidMask, p⟩ →
      (baseLineFixedProg Lq hL20 cs₁ tk s tidMask d₁ batch c₁).ptAt H vv base (base + p.val) =
        (baseLineFixedProg Lq hL20 cs₂ tk s tidMask d₂ batch c₂).ptAt H vv base (base + p.val) := by
  dsimp only
  have hMain :
      let r₁ := (baseLineFixedProg Lq hL20 cs₁ tk s tidMask d₁ batch c₁).res H vv base
      let r₂ := (baseLineFixedProg Lq hL20 cs₂ tk s tidMask d₂ batch c₂).res H vv base
      r₁.2 = r₂.2 ∧
      ((∀ p ∈ decodeChIdx s.domain s.checks
          ((List.range ((s.checks + 3) / 4)).map fun i => vv (base + treePtLen tidMask + 4 + 1 + 2 + i)),
          d₁.oracle.salts p = d₂.oracle.salts p ∧ c₁.salts p = c₂.salts p) → r₁ = r₂) := by
    dsimp only
    unfold baseLineFixedProg
    set maskSrc₁ : SourceRows := ⟨c₁.message, c₁.pads, []⟩
    set maskSrc₂ : SourceRows := ⟨c₂.message, c₂.pads, []⟩
    have hmsEq : maskSrc₁ = maskSrc₂ := by unfold maskSrc₁ maskSrc₂; rw [hc.1, hc.2]
    obtain ⟨od₁, hod₁⟩ : ∃ x, x = (commitTowerTreeFixedProg Lq hL20 cs₁ tidMask (s.withRole .baseMask) (s.withRole .baseMask).maskWords maskSrc₁ c₁.salts).res H vv base := ⟨_, rfl⟩
    obtain ⟨od₂, hod₂⟩ : ∃ x, x = (commitTowerTreeFixedProg Lq hL20 cs₂ tidMask (s.withRole .baseMask) (s.withRole .baseMask).maskWords maskSrc₂ c₂.salts).res H vv base := ⟨_, rfl⟩
    have hodEq : OracleDataEq od₁ od₂ := by
      unfold OracleDataEq
      rw [hod₁, hod₂, commitTowerTreeFixedProg_res, commitTowerTreeFixedProg_res, hmsEq]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have hodS₁ : od₁.salts = c₁.salts := by rw [hod₁, commitTowerTreeFixedProg_res]
    have hodS₂ : od₂.salts = c₂.salts := by rw [hod₂, commitTowerTreeFixedProg_res]
    rw [res_andThen_of H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tidMask _ _ maskSrc₁ c₁.salts) hod₁.symm,
        res_andThen_of H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tidMask _ _ maskSrc₂ c₂.salts) hod₂.symm]
    dsimp only
    have ht0Eq : trAbsOpsFixedProg Lq hL20 tk batch.tr
        (baseHeadOps s d₁.oracle.root od₁.root batch.target (dot batch.weights c₁.message))
        (baseHeadOps_lab64 _ _ _ _ _) =
      trAbsOpsFixedProg Lq hL20 tk batch.tr
        (baseHeadOps s d₂.oracle.root od₂.root batch.target (dot batch.weights c₂.message))
        (baseHeadOps_lab64 _ _ _ _ _) :=
      trAbsOpsFixedProg_congr Lq hL20 tk batch.tr _ _ (by rw [hd.2.2.1, hodEq.2.1, hc.1])
    rw [ht0Eq]
    have ht0pt := trAbsOpsFixedProg_ptLen Lq hL20 tk batch.tr
      (baseHeadOps s d₂.oracle.root od₂.root batch.target (dot batch.weights c₂.message))
      (baseHeadOps_lab64 _ _ _ _ _)
    rw [show (baseHeadOps s d₂.oracle.root od₂.root batch.target (dot batch.weights c₂.message)).length = 4 from rfl] at ht0pt
    obtain ⟨t0, ht0⟩ : ∃ x, x = (trAbsOpsFixedProg Lq hL20 tk batch.tr
      (baseHeadOps s d₂.oracle.root od₂.root batch.target (dot batch.weights c₂.message))
      (baseHeadOps_lab64 _ _ _ _ _)).res H vv (base + treePtLen tidMask) := ⟨_, rfl⟩
    rw [res_andThen_of H vv ht0pt ht0.symm, res_andThen_of H vv ht0pt ht0.symm]
    obtain ⟨rLam, hrLam⟩ : ∃ x, x = (trChallengeFp2Keyed Lq (by omega) tk.key t0).res H vv (base + treePtLen tidMask + 4) := ⟨_, rfl⟩
    rw [res_andThen_of H vv (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key t0) hrLam.symm,
        res_andThen_of H vv (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key t0) hrLam.symm]
    have ht1Eq : trAbsOpsFixedProg Lq hL20 tk rLam.2
        (baseRespOps (List.zipWith (fun a b : Fp2 => b.add (a.mul rLam.1)) d₁.source.data c₁.message)
          (List.zipWith (fun a b : Fp2 => b.add (a.mul rLam.1)) d₁.source.pads c₁.pads))
        (baseRespOps_lab64 _ _) =
      trAbsOpsFixedProg Lq hL20 tk rLam.2
        (baseRespOps (List.zipWith (fun a b : Fp2 => b.add (a.mul rLam.1)) d₂.source.data c₂.message)
          (List.zipWith (fun a b : Fp2 => b.add (a.mul rLam.1)) d₂.source.pads c₂.pads))
        (baseRespOps_lab64 _ _) :=
      trAbsOpsFixedProg_congr Lq hL20 tk rLam.2 _ _ (by rw [hd.1, hc.1, hc.2])
    rw [ht1Eq]
    have ht1pt := trAbsOpsFixedProg_ptLen Lq hL20 tk rLam.2
      (baseRespOps (List.zipWith (fun a b : Fp2 => b.add (a.mul rLam.1)) d₂.source.data c₂.message)
        (List.zipWith (fun a b : Fp2 => b.add (a.mul rLam.1)) d₂.source.pads c₂.pads))
      (baseRespOps_lab64 _ _)
    rw [show (baseRespOps (List.zipWith (fun a b : Fp2 => b.add (a.mul rLam.1)) d₂.source.data c₂.message)
      (List.zipWith (fun a b : Fp2 => b.add (a.mul rLam.1)) d₂.source.pads c₂.pads)).length = 2 from rfl] at ht1pt
    obtain ⟨t1, ht1⟩ : ∃ x, x = (trAbsOpsFixedProg Lq hL20 tk rLam.2
      (baseRespOps (List.zipWith (fun a b : Fp2 => b.add (a.mul rLam.1)) d₂.source.data c₂.message)
        (List.zipWith (fun a b : Fp2 => b.add (a.mul rLam.1)) d₂.source.pads c₂.pads))
      (baseRespOps_lab64 _ _)).res H vv (base + treePtLen tidMask + 4 + 1) := ⟨_, rfl⟩
    rw [res_andThen_of H vv ht1pt ht1.symm, res_andThen_of H vv ht1pt ht1.symm]
    obtain ⟨rIdx, hrIdx⟩ : ∃ x, x = (chIdxFixedProg Lq (by omega) tk s.checks s.domain t1).res H vv (base + treePtLen tidMask + 4 + 1 + 2) := ⟨_, rfl⟩
    have hrIdxVal : rIdx.1 = decodeChIdx s.domain s.checks
        ((List.range ((s.checks + 3) / 4)).map fun i => vv (base + treePtLen tidMask + 4 + 1 + 2 + i)) := by
      rw [hrIdx, chIdxFixedProg_res]
    rw [res_andThen_of H vv (chIdxFixedProg_ptLen Lq (by omega) tk s.checks s.domain t1) hrIdx.symm,
        res_andThen_of H vv (chIdxFixedProg_ptLen Lq (by omega) tk s.checks s.domain t1) hrIdx.symm]
    dsimp only [PProg.res]
    refine ⟨rfl, fun hsalts => ?_⟩
    have hcols : (rIdx.1.mapM fun position => do
        let d ← ProverCommit.opening d₁.oracle position; let m ← ProverCommit.opening od₁ position; some (⟨position, d, m⟩ : BaseCol)) =
      (rIdx.1.mapM fun position => do
        let d ← ProverCommit.opening d₂.oracle position; let m ← ProverCommit.opening od₂ position; some (⟨position, d, m⟩ : BaseCol)) := by
      have hsub : ∀ ps : List ℕ, (∀ p ∈ ps, d₁.oracle.salts p = d₂.oracle.salts p ∧ od₁.salts p = od₂.salts p) →
          (ps.mapM fun position => do let d ← ProverCommit.opening d₁.oracle position; let m ← ProverCommit.opening od₁ position; some (⟨position, d, m⟩ : BaseCol)) =
          (ps.mapM fun position => do let d ← ProverCommit.opening d₂.oracle position; let m ← ProverCommit.opening od₂ position; some (⟨position, d, m⟩ : BaseCol)) := by
        intro ps hps
        induction ps with
        | nil => rfl
        | cons p rest ih =>
          simp only [List.mapM_cons, bind]
          have hp0 := hps p List.mem_cons_self
          rw [proComOpening_eq_of_salt hd.2 p hp0.1, proComOpening_eq_of_salt hodEq p hp0.2]
          cases ProverCommit.opening d₂.oracle p with
          | none => rfl
          | some dv =>
            cases ProverCommit.opening od₂ p with
            | none => rfl
            | some mv =>
              have hih := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
              simp only [bind] at hih
              rw [hih]
      exact hsub rIdx.1 fun p hp => by rw [hodS₁, hodS₂]; exact hsalts p (hrIdxVal ▸ hp)
    rw [hodEq.2.1, hc.1, hc.2, hd.1, hcols]
  refine ⟨hMain.1, hMain.2, fun p hsp => ?_⟩
  have hpLt : p.val < treePtLen tidMask := by have := p.isLt; unfold treePtLen; omega
  unfold baseLineFixedProg
  rw [ptAt_andThen_of_lt H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tidMask _ _ _ c₁.salts) (by omega) (by omega),
      ptAt_andThen_of_lt H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tidMask _ _ _ c₂.salts) (by omega) (by omega)]
  exact commitTowerTreeFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidMask _ _ _ _ c₁.salts c₂.salts H vv base (base + p.val)
    fun q hq => by
      have : q = p := Fin.ext (by omega)
      subst this
      exact ⟨by rw [hc.1, hc.2], hsp⟩

private theorem suffixFixedProg_saltInv (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (nttLog : ℕ) (G : LaterGeo)
    (tid3 tid4 tidM : JTreeId) {w2₁ w2₂ : Committed} (hw2 : CommittedDataEq w2₁ w2₂) (b2 : Batch)
    {c₁ c₂ : TowerCoins} (hc : TowerCoinsDataEq c₁ c₂)
    (H : QB Lq → Dig) (vv : ℕ → Dig) (base : ℕ) :
    let r₁ := (suffixFixedProg Lq hL20 cs₁ tk nttLog G tid3 tid4 tidM w2₁ b2 c₁).res H vv base
    let r₂ := (suffixFixedProg Lq hL20 cs₂ tk nttLog G tid3 tid4 tidM w2₂ b2 c₂).res H vv base
    let bR3 := base + laterRungLen ⟨G.w2, G.w3⟩ tid3
    let bBase := bR3 + laterRungLen ⟨G.w3, G.w4⟩ tid4
    r₁.2 = r₂.2 ∧
    ((∀ p ∈ decodeChIdx G.w2.domain G.w2.checks
        ((List.range ((G.w2.checks + 3) / 4)).map fun i => vv (base + laterRungTreeOff ⟨G.w2, G.w3⟩ + treePtLen tid3 + 1 + i)),
        w2₁.oracle.salts p = w2₂.oracle.salts p) →
     (∀ p ∈ decodeChIdx G.w3.domain G.w3.checks
        ((List.range ((G.w3.checks + 3) / 4)).map fun i => vv (bR3 + laterRungTreeOff ⟨G.w3, G.w4⟩ + treePtLen tid4 + 1 + i)),
        c₁.secondSwitch.salts p = c₂.secondSwitch.salts p) →
     (∀ p ∈ decodeChIdx G.w4.domain G.w4.checks
        ((List.range ((G.w4.checks + 3) / 4)).map fun i => vv (bBase + treePtLen tidM + 4 + 1 + 2 + i)),
        c₁.thirdSwitch.salts p = c₂.thirdSwitch.salts p ∧ c₁.base.salts p = c₂.base.salts p) →
     r₁ = r₂) ∧
    (∀ (p : Fin (2 ^ jTreeDepth tid3)), jLeafSalt cs₁ ⟨tid3, p⟩ = jLeafSalt cs₂ ⟨tid3, p⟩ →
      (suffixFixedProg Lq hL20 cs₁ tk nttLog G tid3 tid4 tidM w2₁ b2 c₁).ptAt H vv base (base + laterRungTreeOff ⟨G.w2, G.w3⟩ + p.val) =
      (suffixFixedProg Lq hL20 cs₂ tk nttLog G tid3 tid4 tidM w2₂ b2 c₂).ptAt H vv base (base + laterRungTreeOff ⟨G.w2, G.w3⟩ + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth tid4)), jLeafSalt cs₁ ⟨tid4, p⟩ = jLeafSalt cs₂ ⟨tid4, p⟩ →
      (suffixFixedProg Lq hL20 cs₁ tk nttLog G tid3 tid4 tidM w2₁ b2 c₁).ptAt H vv base (bR3 + laterRungTreeOff ⟨G.w3, G.w4⟩ + p.val) =
      (suffixFixedProg Lq hL20 cs₂ tk nttLog G tid3 tid4 tidM w2₂ b2 c₂).ptAt H vv base (bR3 + laterRungTreeOff ⟨G.w3, G.w4⟩ + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth tidM)), jLeafSalt cs₁ ⟨tidM, p⟩ = jLeafSalt cs₂ ⟨tidM, p⟩ →
      (suffixFixedProg Lq hL20 cs₁ tk nttLog G tid3 tid4 tidM w2₁ b2 c₁).ptAt H vv base (bBase + p.val) =
      (suffixFixedProg Lq hL20 cs₂ tk nttLog G tid3 tid4 tidM w2₂ b2 c₂).ptAt H vv base (bBase + p.val)) := by
  dsimp only
  set bR3 := base + laterRungLen ⟨G.w2, G.w3⟩ tid3
  set bBase := bR3 + laterRungLen ⟨G.w3, G.w4⟩ tid4
  obtain ⟨r2₁, hr2₁⟩ : ∃ x, x = (laterRungFixedProg Lq hL20 cs₁ tk nttLog ⟨G.w2, G.w3⟩ tid3 w2₁ b2 c₁.secondSwitch).res H vv base := ⟨_, rfl⟩
  obtain ⟨r2₂, hr2₂⟩ : ∃ x, x = (laterRungFixedProg Lq hL20 cs₂ tk nttLog ⟨G.w2, G.w3⟩ tid3 w2₂ b2 c₂.secondSwitch).res H vv base := ⟨_, rfl⟩
  have h2s := laterRungFixedProg_saltInv Lq hL20 cs₁ cs₂ tk nttLog ⟨G.w2, G.w3⟩ tid3 hw2 b2 hc.2.1 H vv base
  dsimp only at h2s; rw [← hr2₁, ← hr2₂] at h2s
  have hb3Eq : r2₁.2.2 = r2₂.2.2 := h2s.2.1
  obtain ⟨r3₁, hr3₁⟩ : ∃ x, x = (laterRungFixedProg Lq hL20 cs₁ tk nttLog ⟨G.w3, G.w4⟩ tid4 r2₁.2.1 r2₁.2.2 c₁.thirdSwitch).res H vv bR3 := ⟨_, rfl⟩
  obtain ⟨r3₂, hr3₂⟩ : ∃ x, x = (laterRungFixedProg Lq hL20 cs₂ tk nttLog ⟨G.w3, G.w4⟩ tid4 r2₂.2.1 r2₂.2.2 c₂.thirdSwitch).res H vv bR3 := ⟨_, rfl⟩
  have h3s := laterRungFixedProg_saltInv Lq hL20 cs₁ cs₂ tk nttLog ⟨G.w3, G.w4⟩ tid4 h2s.1 r2₁.2.2 hc.2.2.1 H vv bR3
  dsimp only at h3s; rw [← hb3Eq] at hr3₂; rw [← hr3₁, ← hr3₂] at h3s
  rw [hb3Eq] at hr3₂
  have hb4Eq : r3₁.2.2 = r3₂.2.2 := h3s.2.1
  obtain ⟨r4₁, hr4₁⟩ : ∃ x, x = (baseLineFixedProg Lq hL20 cs₁ tk G.w4 tidM r3₁.2.1 r3₁.2.2 c₁.base).res H vv bBase := ⟨_, rfl⟩
  obtain ⟨r4₂, hr4₂⟩ : ∃ x, x = (baseLineFixedProg Lq hL20 cs₂ tk G.w4 tidM r3₂.2.1 r3₂.2.2 c₂.base).res H vv bBase := ⟨_, rfl⟩
  have h4s := baseLineFixedProg_saltInv Lq hL20 cs₁ cs₂ tk G.w4 tidM h3s.1 r3₁.2.2 hc.2.2.2 H vv bBase
  dsimp only at h4s; rw [← hb4Eq] at hr4₂; rw [← hr4₁, ← hr4₂] at h4s
  rw [hb4Eq] at hr4₂
  have hRes₁ : (suffixFixedProg Lq hL20 cs₁ tk nttLog G tid3 tid4 tidM w2₁ b2 c₁).res H vv base = (⟨r2₁.1, r3₁.1, r4₁.1⟩, r4₁.2) := by
    unfold suffixFixedProg
    rw [res_andThen_of H vv (laterRungFixedProg_ptLen Lq hL20 cs₁ tk nttLog _ tid3 _ _ _) hr2₁.symm,
        res_andThen_of H vv (laterRungFixedProg_ptLen Lq hL20 cs₁ tk nttLog _ tid4 _ _ _) hr3₁.symm,
        res_andThen_of H vv (baseLineFixedProg_ptLen Lq hL20 cs₁ tk G.w4 tidM _ _ _) hr4₁.symm]
    rfl
  have hRes₂ : (suffixFixedProg Lq hL20 cs₂ tk nttLog G tid3 tid4 tidM w2₂ b2 c₂).res H vv base = (⟨r2₂.1, r3₂.1, r4₂.1⟩, r4₂.2) := by
    unfold suffixFixedProg
    rw [res_andThen_of H vv (laterRungFixedProg_ptLen Lq hL20 cs₂ tk nttLog _ tid3 _ _ _) hr2₂.symm,
        res_andThen_of H vv (laterRungFixedProg_ptLen Lq hL20 cs₂ tk nttLog _ tid4 _ _ _) hr3₂.symm,
        res_andThen_of H vv (baseLineFixedProg_ptLen Lq hL20 cs₂ tk G.w4 tidM _ _ _) hr4₂.symm]
    rfl
  refine ⟨by rw [hRes₁, hRes₂]; exact h4s.1, fun hs2 hs3 hs4 => ?_, fun p hsp => ?_, fun p hsp => ?_, fun p hsp => ?_⟩
  · rw [hRes₁, hRes₂]
    have e2 := h2s.2.2.2.2.1 hs2
    have e3 := h3s.2.2.2.2.1 (fun p hp => by rw [h2s.2.2.1, h2s.2.2.2.1]; exact hs3 p hp)
    have e4 := h4s.2.1 (fun p hp => by rw [h3s.2.2.1, h3s.2.2.2.1]; exact hs4 p hp)
    rw [e2, e3, e4]
  · have hlt : base + laterRungTreeOff ⟨G.w2, G.w3⟩ + p.val < bR3 := by
      have := p.isLt; unfold bR3 laterRungLen laterRungTrLen laterRungTreeOff treePtLen; omega
    unfold suffixFixedProg
    rw [ptAt_andThen_of_lt H vv (laterRungFixedProg_ptLen Lq hL20 cs₁ tk nttLog _ tid3 _ _ _) (by omega) hlt,
        ptAt_andThen_of_lt H vv (laterRungFixedProg_ptLen Lq hL20 cs₂ tk nttLog _ tid3 _ _ _) (by omega) hlt]
    exact h2s.2.2.2.2.2 p hsp
  · have hlt : bR3 + laterRungTreeOff ⟨G.w3, G.w4⟩ + p.val < bBase := by
      have := p.isLt; unfold bBase laterRungLen laterRungTrLen laterRungTreeOff treePtLen; omega
    unfold suffixFixedProg
    rw [ptAt_andThen_right_of H vv (laterRungFixedProg_ptLen Lq hL20 cs₁ tk nttLog _ tid3 _ _ _) rfl (by omega) hr2₁,
        ptAt_andThen_right_of H vv (laterRungFixedProg_ptLen Lq hL20 cs₂ tk nttLog _ tid3 _ _ _) rfl (by omega) hr2₂,
        ptAt_andThen_of_lt H vv (laterRungFixedProg_ptLen Lq hL20 cs₁ tk nttLog _ tid4 _ _ _) (by omega) hlt,
        ptAt_andThen_of_lt H vv (laterRungFixedProg_ptLen Lq hL20 cs₂ tk nttLog _ tid4 _ _ _) (by omega) hlt]
    rw [← hb3Eq]; exact h3s.2.2.2.2.2 p hsp
  · have hlt : bBase + p.val < bBase + baseLineLen G.w4 tidM := by
      have := p.isLt; unfold baseLineLen baseLineTrLen treePtLen; omega
    unfold suffixFixedProg
    rw [ptAt_andThen_right_of H vv (laterRungFixedProg_ptLen Lq hL20 cs₁ tk nttLog _ tid3 _ _ _) rfl (by omega) hr2₁,
        ptAt_andThen_right_of H vv (laterRungFixedProg_ptLen Lq hL20 cs₂ tk nttLog _ tid3 _ _ _) rfl (by omega) hr2₂,
        ptAt_andThen_right_of H vv (laterRungFixedProg_ptLen Lq hL20 cs₁ tk nttLog _ tid4 _ _ _) rfl (by omega) hr3₁,
        ptAt_andThen_right_of H vv (laterRungFixedProg_ptLen Lq hL20 cs₂ tk nttLog _ tid4 _ _ _) rfl (by omega) hr3₂,
        ptAt_andThen_of_lt H vv (baseLineFixedProg_ptLen Lq hL20 cs₁ tk G.w4 tidM _ _ _) (by omega) hlt,
        ptAt_andThen_of_lt H vv (baseLineFixedProg_ptLen Lq hL20 cs₂ tk G.w4 tidM _ _ _) (by omega) hlt]
    rw [← hb4Eq]; exact h4s.2.2 p hsp

private theorem blockTowerFixedProg_saltInv (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks)
    {a₁ a₂ h₁ h₂ : Committed} (ha : CommittedDataEq a₁ a₂) (hh : CommittedDataEq h₁ h₂)
    (claims : BlockSrc) (outer : Tr) {c₁ c₂ : TowerCoins} (hc : TowerCoinsDataEq c₁ c₂)
    (H : QB Lq → Dig) (vv : ℕ → Dig) :
    let bTow := jBlkBodyBase k + 1373
    let r₁ := (blockTowerFixedProg Lq hL20 cs₁ k a₁ h₁ claims outer c₁).res H vv bTow
    let r₂ := (blockTowerFixedProg Lq hL20 cs₂ k a₂ h₂ claims outer c₂).res H vv bTow
    r₁.2 = r₂.2 ∧
    ((∀ p ∈ jOpenedCols vv (.inr (.blkA k)), a₁.oracle.salts p = a₂.oracle.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr (.blkH k)), h₁.oracle.salts p = h₂.oracle.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr (.blkW2 k)), c₁.firstSwitch.salts p = c₂.firstSwitch.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr (.blkW3 k)), c₁.secondSwitch.salts p = c₂.secondSwitch.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr (.blkW4 k)), c₁.thirdSwitch.salts p = c₂.thirdSwitch.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr (.blkBaseMask k)), c₁.base.salts p = c₂.base.salts p) →
     r₁ = r₂) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr (.blkW2 k)))), jLeafSalt cs₁ ⟨.inr (.blkW2 k), p⟩ = jLeafSalt cs₂ ⟨.inr (.blkW2 k), p⟩ →
      (blockTowerFixedProg Lq hL20 cs₁ k a₁ h₁ claims outer c₁).ptAt H vv bTow (jTreeBase (.inr (.blkW2 k)) + p.val) =
      (blockTowerFixedProg Lq hL20 cs₂ k a₂ h₂ claims outer c₂).ptAt H vv bTow (jTreeBase (.inr (.blkW2 k)) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr (.blkW3 k)))), jLeafSalt cs₁ ⟨.inr (.blkW3 k), p⟩ = jLeafSalt cs₂ ⟨.inr (.blkW3 k), p⟩ →
      (blockTowerFixedProg Lq hL20 cs₁ k a₁ h₁ claims outer c₁).ptAt H vv bTow (jTreeBase (.inr (.blkW3 k)) + p.val) =
      (blockTowerFixedProg Lq hL20 cs₂ k a₂ h₂ claims outer c₂).ptAt H vv bTow (jTreeBase (.inr (.blkW3 k)) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr (.blkW4 k)))), jLeafSalt cs₁ ⟨.inr (.blkW4 k), p⟩ = jLeafSalt cs₂ ⟨.inr (.blkW4 k), p⟩ →
      (blockTowerFixedProg Lq hL20 cs₁ k a₁ h₁ claims outer c₁).ptAt H vv bTow (jTreeBase (.inr (.blkW4 k)) + p.val) =
      (blockTowerFixedProg Lq hL20 cs₂ k a₂ h₂ claims outer c₂).ptAt H vv bTow (jTreeBase (.inr (.blkW4 k)) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr (.blkBaseMask k)))), jLeafSalt cs₁ ⟨.inr (.blkBaseMask k), p⟩ = jLeafSalt cs₂ ⟨.inr (.blkBaseMask k), p⟩ →
      (blockTowerFixedProg Lq hL20 cs₁ k a₁ h₁ claims outer c₁).ptAt H vv bTow (jTreeBase (.inr (.blkBaseMask k)) + p.val) =
      (blockTowerFixedProg Lq hL20 cs₂ k a₂ h₂ claims outer c₂).ptAt H vv bTow (jTreeBase (.inr (.blkBaseMask k)) + p.val)) := by
  dsimp only
  set bTow := jBlkBodyBase k + 1373
  set G := blockFirstGeometry jV1OpeningTranscript 21
  set logS := unionShape G
  set b1 := bTow + (4 + blkTowerClaims)
  set b2 := b1 + 17
  set b3 := b2 + (2 * G.k + treePtLen (.inr (.blkW2 k)))
  set b4 := b3 + blockTowerIdxDrawLen G.a.checks
  have hprep : ∀ ws, blkPrepTuple G logS a₁ h₁ claims ws = blkPrepTuple G logS a₂ h₂ claims ws := fun ws => by
    unfold blkPrepTuple; rw [ha.1, hh.1]
  have hGaShp : G.a = shpAV2 := rfl
  have hbW2 : b2 + 2 * G.k = jTreeBase (.inr (.blkW2 k)) := by
    dsimp only [jTreeBase]; unfold b2 b1 bTow blkTowerW2Off G; omega
  have hbSuf : b4 = bTow + blkTowerSuffixOff k := by
    unfold b4 b3 b2 b1 bTow blkTowerSuffixOff blkTowerFirstTrLen blockTowerIdxDrawLen
    rw [hGaShp]; unfold G; omega
  have hbIdx : b3 + 1 = bTow + blkTowerW2Off + treePtLen (.inr (.blkW2 k)) + 1 := by
    unfold b3 b2 b1 bTow blkTowerW2Off G; omega
  obtain ⟨rWs, hrWs⟩ : ∃ x, x = (blockTowerBindProg Lq hL20 a₂.oracle.root h₂.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer).res H vv bTow := ⟨_, rfl⟩
  set tup := blkPrepTuple G logS a₂ h₂ claims rWs.1
  obtain ⟨rEps, hrEps⟩ : ∃ x, x = (blockTowerPrepProg Lq hL20 G a₂.oracle.root h₂.oracle.root rWs.2 tup.2.1.1 tup.2.2.2).res H vv b1 := ⟨_, rfl⟩
  obtain ⟨rFold, hrFold⟩ : ∃ x, x = (foldRoundsFixedProg Lq hL20 .blkOpen logS.rowVars (tup.1.u.take G.uWords) rEps.1 logS.rowVars
    ⟨[], tup.2.2.2.add (rEps.1.mul tup.2.1.1), rEps.2, padded logS tup.2.2.1, padded logS tup.1.data,
     tup.1.pads ++ List.replicate ((2 ^ logS.rowVars - logS.rows) * logS.pads) Fp2.zero⟩).res H vv b2 := ⟨_, rfl⟩
  have hswW2 : switchPack logS G.w2 rFold.2 tup.1.u c₁.firstSwitch = switchPack logS G.w2 rFold.2 tup.1.u c₂.firstSwitch := by
    unfold switchPack; rw [hc.1.1, hc.1.2.1, hc.1.2.2]
  set w2Src := (switchPack logS G.w2 rFold.2 tup.1.u c₂.firstSwitch).getD ⟨[], [], []⟩
  obtain ⟨odW2₁, hodW2₁⟩ : ∃ x, x = (commitTowerTreeFixedProg Lq hL20 cs₁ (.inr (.blkW2 k)) G.w2 G.w2.maskWords w2Src c₁.firstSwitch.salts).res H vv (b2 + 2 * G.k) := ⟨_, rfl⟩
  obtain ⟨odW2₂, hodW2₂⟩ : ∃ x, x = (commitTowerTreeFixedProg Lq hL20 cs₂ (.inr (.blkW2 k)) G.w2 G.w2.maskWords w2Src c₂.firstSwitch.salts).res H vv (b2 + 2 * G.k) := ⟨_, rfl⟩
  have hodW2Eq : OracleDataEq odW2₁ odW2₂ := by
    unfold OracleDataEq; rw [hodW2₁, hodW2₂, commitTowerTreeFixedProg_res, commitTowerTreeFixedProg_res]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hodW2S₁ : odW2₁.salts = c₁.firstSwitch.salts := by rw [hodW2₁, commitTowerTreeFixedProg_res]
  have hodW2S₂ : odW2₂.salts = c₂.firstSwitch.salts := by rw [hodW2₂, commitTowerTreeFixedProg_res]
  have hlogK : logS.rowVars = G.k := by decide
  have hFW₁ : (blockTowerFoldW2Prog Lq hL20 cs₁ (.inr (.blkW2 k)) G logS tup.1 tup.2.2.1 tup.2.1.1 tup.2.2.2 rEps.1 rEps.2 c₁).res H vv b2 = (rFold, w2Src, odW2₁) := by
    unfold blockTowerFoldW2Prog
    rw [res_andThen_of H vv (foldRoundsFixedProg_ptLen Lq hL20 .blkOpen logS.rowVars _ _ _ _) hrFold.symm, hlogK, hswW2,
        res_andThen_of H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ (.inr (.blkW2 k)) G.w2 G.w2.maskWords w2Src c₁.firstSwitch.salts) hodW2₁.symm]
    rfl
  have hFW₂ : (blockTowerFoldW2Prog Lq hL20 cs₂ (.inr (.blkW2 k)) G logS tup.1 tup.2.2.1 tup.2.1.1 tup.2.2.2 rEps.1 rEps.2 c₂).res H vv b2 = (rFold, w2Src, odW2₂) := by
    unfold blockTowerFoldW2Prog
    rw [res_andThen_of H vv (foldRoundsFixedProg_ptLen Lq hL20 .blkOpen logS.rowVars _ _ _ _) hrFold.symm, hlogK,
        res_andThen_of H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ (.inr (.blkW2 k)) G.w2 G.w2.maskWords w2Src c₂.firstSwitch.salts) hodW2₂.symm]
    rfl
  obtain ⟨rID₁, hrID₁⟩ : ∃ x, x = (blockTowerIdxDrawProg Lq hL20 G a₁ h₁ rFold.2 odW2₁).res H vv b3 := ⟨_, rfl⟩
  obtain ⟨rID₂, hrID₂⟩ : ∃ x, x = (blockTowerIdxDrawProg Lq hL20 G a₂ h₂ rFold.2 odW2₂).res H vv b3 := ⟨_, rfl⟩
  have hID : rID₁.2 = rID₂.2 ∧
      ((∀ p ∈ jOpenedCols vv (.inr (.blkA k)), a₁.oracle.salts p = a₂.oracle.salts p) →
       (∀ p ∈ jOpenedCols vv (.inr (.blkH k)), h₁.oracle.salts p = h₂.oracle.salts p) → rID₁ = rID₂) := by
    rw [hrID₁, hrID₂]; unfold blockTowerIdxDrawProg; rw [hodW2Eq.2.1]
    obtain ⟨tW2, htW2⟩ : ∃ x, x = (trAbsorbKeyed Lq hL20 JTrTag.blkOpen.key rFold.2.tr _ _ odW2₂.root.toList).res H vv b3 := ⟨_, rfl⟩
    rw [res_andThen_of H vv (trAbsorbKeyed_ptLen Lq hL20 JTrTag.blkOpen.key _ _ _ _) htW2.symm,
        res_andThen_of H vv (trAbsorbKeyed_ptLen Lq hL20 JTrTag.blkOpen.key _ _ _ _) htW2.symm]
    obtain ⟨rIdx, hrIdx⟩ : ∃ x, x = (chIdxFixedProg Lq (by omega) .blkOpen G.a.checks G.a.domain tW2).res H vv (b3 + 1) := ⟨_, rfl⟩
    have hrIdxVal : rIdx.1 = jOpenedCols vv (.inr (.blkA k)) := by
      rw [hrIdx, chIdxFixedProg_res, hbIdx]; rfl
    have hrIdxValH : rIdx.1 = jOpenedCols vv (.inr (.blkH k)) := by
      rw [hrIdx, chIdxFixedProg_res, hbIdx]; rfl
    rw [res_andThen_of H vv (chIdxFixedProg_ptLen Lq (by omega) .blkOpen G.a.checks G.a.domain tW2) hrIdx.symm,
        res_andThen_of H vv (chIdxFixedProg_ptLen Lq (by omega) .blkOpen G.a.checks G.a.domain tW2) hrIdx.symm]
    dsimp only
    have hgens :
        ((List.zip rIdx.1 ((rIdx.1.mapM fun p => do let ac ← ProverCommit.opening a₁.oracle p; let hc ← ProverCommit.opening h₁.oracle p; some (⟨p, ac, hc⟩ : OldCol)).getD [])).mapM fun x =>
          (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW rFold.2.point)) (G.a.rows + G.h.rows) (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)).getD [] =
        ((List.zip rIdx.1 ((rIdx.1.mapM fun p => do let ac ← ProverCommit.opening a₂.oracle p; let hc ← ProverCommit.opening h₂.oracle p; some (⟨p, ac, hc⟩ : OldCol)).getD [])).mapM fun x =>
          (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW rFold.2.point)) (G.a.rows + G.h.rows) (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)).getD [] := by
      congr 1
      exact zip_mapM_congr_of_proj (fun o : OldCol => (o.pos, o.a.words, o.h.words))
        (fun x : ℕ × (ℕ × List Fp × List Fp) =>
          (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW rFold.2.point)) (G.a.rows + G.h.rows) (x.2.2.1 ++ x.2.2.2)).map fun fu => (x.1, fu.1, fu.2))
        rIdx.1 (pairOpen_words_eq ha hh rIdx.1)
    set gens := ((List.zip rIdx.1 ((rIdx.1.mapM fun p => do let ac ← ProverCommit.opening a₂.oracle p; let hc ← ProverCommit.opening h₂.oracle p; some (⟨p, ac, hc⟩ : OldCol)).getD [])).mapM fun x =>
      (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW rFold.2.point)) (G.a.rows + G.h.rows) (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)).getD []
    have ht3Eq : trAbsOpsFixedProg Lq hL20 .blkOpen rIdx.2
        (padAbsOps (1 + 2 * G.a.checks) (blockT3Ops rFold.2.sum
          (((List.zip rIdx.1 ((rIdx.1.mapM fun p => do let ac ← ProverCommit.opening a₁.oracle p; let hc ← ProverCommit.opening h₁.oracle p; some (⟨p, ac, hc⟩ : OldCol)).getD [])).mapM fun x =>
            (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW rFold.2.point)) (G.a.rows + G.h.rows) (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)).getD [])))
        (padAbsOps_lab64 (blockT3Ops_lab64 rFold.2.sum _)) =
      trAbsOpsFixedProg Lq hL20 .blkOpen rIdx.2
        (padAbsOps (1 + 2 * G.a.checks) (blockT3Ops rFold.2.sum gens))
        (padAbsOps_lab64 (blockT3Ops_lab64 rFold.2.sum gens)) :=
      trAbsOpsFixedProg_congr Lq hL20 .blkOpen rIdx.2 _ _ (by rw [hgens])
    rw [ht3Eq]
    have ht3pt := trAbsOpsFixedProg_ptLen Lq hL20 .blkOpen rIdx.2 (padAbsOps (1 + 2 * G.a.checks) (blockT3Ops rFold.2.sum gens))
      (padAbsOps_lab64 (blockT3Ops_lab64 rFold.2.sum gens))
    rw [padAbsOps_length] at ht3pt
    obtain ⟨t3, ht3⟩ : ∃ x, x = (trAbsOpsFixedProg Lq hL20 .blkOpen rIdx.2 (padAbsOps (1 + 2 * G.a.checks) (blockT3Ops rFold.2.sum gens))
      (padAbsOps_lab64 (blockT3Ops_lab64 rFold.2.sum gens))).res H vv (b3 + 1 + (G.a.checks + 3) / 4) := ⟨_, rfl⟩
    rw [res_andThen_of H vv ht3pt ht3.symm, res_andThen_of H vv ht3pt ht3.symm, hgens]
    have hDrPair : ∀ (p : PProg (QB Lq) Dig (Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr)),
        p.PtLen (2 + 2 * G.a.checks) → ∀ (cols : List OldCol),
        (p.andThen fun rDr => .ret (cols, rDr)).res H vv (b3 + 1 + (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks)) =
          (cols, p.res H vv (b3 + 1 + (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks))) := fun p hpt cols => by
      rw [PProg.res_andThen H vv _ _ (2 + 2 * G.a.checks) _ hpt]; rfl
    have hDp := hDrPair (drawsFixedProg Lq hL20 .blkOpen G.a.checks t3 (ascii "b6b-w2-bat-weights") (by decide +kernel)
      rFold.2.sum gens) (drawsFixedProg_ptLen Lq hL20 .blkOpen G.a.checks t3 _ _ rFold.2.sum gens)
    rw [hDp, hDp]
    refine ⟨rfl, fun hsa hsh => ?_⟩
    exact Prod.ext (congrArg (fun x => x.getD [])
      (pairOpen_eq_of_salts ha hh rIdx.1 (fun p hp => hsa p (hrIdxVal ▸ hp)) (fun p hp => hsh p (hrIdxValH ▸ hp)))) rfl
  set b2Batch := blkMakeB2 G tup.2.1.2 rFold.2.point rEps.1 rID₂.2
  have hSuf := suffixFixedProg_saltInv Lq hL20 cs₁ cs₂ .blkOpen 21 laterV2
    (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) (⟨rfl, hodW2Eq⟩ : CommittedDataEq ⟨w2Src, odW2₁⟩ ⟨w2Src, odW2₂⟩)
    b2Batch hc H vv b4
  dsimp only at hSuf
  have hb4Def : b3 + (1 + (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks)) = b4 := rfl
  have hRes₂ :
      (blockTowerFixedProg Lq hL20 cs₂ k a₂ h₂ claims outer c₂).res H vv bTow =
      (blockTowerEndProg Lq hL20 cs₂ (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
        G ⟨w2Src, odW2₂⟩ b2Batch c₂ ⟨odW2₂.root, ⟨tup.2.2.2, rFold.1⟩, rID₂.1⟩ rWs.2).res H vv b4 := by
    unfold blockTowerFixedProg blockTowerFixedProgGen
    rw [res_andThen_of H vv (blockTowerBindProg_ptLen Lq hL20 _ _ _ _ _) hrWs.symm,
        res_andThen_of H vv (blockTowerPrepProg_ptLen Lq hL20 G _ _ _ _ _) hrEps.symm,
        res_andThen_of H vv (blockTowerFoldW2Prog_ptLen Lq hL20 cs₂ (.inr (.blkW2 k)) G _ _ _ _ _ _ _ _) hFW₂]
    dsimp only; rw [hlogK]
    rw [res_andThen_of H vv (blockTowerIdxDrawProg_ptLen Lq hL20 G a₂ h₂ _ _) hrID₂.symm, hb4Def]
  have hRes₁ :
      (blockTowerFixedProg Lq hL20 cs₁ k a₁ h₁ claims outer c₁).res H vv bTow =
      (blockTowerEndProg Lq hL20 cs₁ (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
        G ⟨w2Src, odW2₁⟩ b2Batch c₁ ⟨odW2₂.root, ⟨tup.2.2.2, rFold.1⟩, rID₁.1⟩ rWs.2).res H vv b4 := by
    unfold blockTowerFixedProg blockTowerFixedProgGen
    rw [ha.2.2.1, hh.2.2.1,
        res_andThen_of H vv (blockTowerBindProg_ptLen Lq hL20 _ _ _ _ _) hrWs.symm]
    change ((blockTowerPrepProg Lq hL20 G a₂.oracle.root h₂.oracle.root rWs.2
        (blkPrepTuple G logS a₁ h₁ claims rWs.1).2.1.1 (blkPrepTuple G logS a₁ h₁ claims rWs.1).2.2.2).andThen _).res H vv b1 = _
    rw [hprep,
        res_andThen_of H vv (blockTowerPrepProg_ptLen Lq hL20 G _ _ _ _ _) hrEps.symm,
        res_andThen_of H vv (blockTowerFoldW2Prog_ptLen Lq hL20 cs₁ (.inr (.blkW2 k)) G _ _ _ _ _ _ _ _) hFW₁]
    dsimp only; rw [hlogK]
    rw [res_andThen_of H vv (blockTowerIdxDrawProg_ptLen Lq hL20 G a₁ h₁ _ _) hrID₁.symm,
        hID.1, hodW2Eq.2.1, hb4Def]
  have hEndRes :
      let e₁ := (blockTowerEndProg Lq hL20 cs₁ (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
        G ⟨w2Src, odW2₁⟩ b2Batch c₁ ⟨odW2₂.root, ⟨tup.2.2.2, rFold.1⟩, rID₁.1⟩ rWs.2).res H vv b4
      let e₂ := (blockTowerEndProg Lq hL20 cs₂ (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
        G ⟨w2Src, odW2₂⟩ b2Batch c₂ ⟨odW2₂.root, ⟨tup.2.2.2, rFold.1⟩, rID₂.1⟩ rWs.2).res H vv b4
      e₁.2 = e₂.2 ∧
      ((∀ p ∈ jOpenedCols vv (.inr (.blkA k)), a₁.oracle.salts p = a₂.oracle.salts p) →
       (∀ p ∈ jOpenedCols vv (.inr (.blkH k)), h₁.oracle.salts p = h₂.oracle.salts p) →
       (∀ p ∈ jOpenedCols vv (.inr (.blkW2 k)), c₁.firstSwitch.salts p = c₂.firstSwitch.salts p) →
       (∀ p ∈ jOpenedCols vv (.inr (.blkW3 k)), c₁.secondSwitch.salts p = c₂.secondSwitch.salts p) →
       (∀ p ∈ jOpenedCols vv (.inr (.blkW4 k)), c₁.thirdSwitch.salts p = c₂.thirdSwitch.salts p) →
       (∀ p ∈ jOpenedCols vv (.inr (.blkBaseMask k)), c₁.base.salts p = c₂.base.salts p) →
       e₁ = e₂) := by
    dsimp only
    unfold blockTowerEndProg
    obtain ⟨rSuf₁, hrSuf₁⟩ : ∃ x, x = (suffixFixedProg Lq hL20 cs₁ .blkOpen 21 laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) ⟨w2Src, odW2₁⟩ b2Batch c₁).res H vv b4 := ⟨_, rfl⟩
    obtain ⟨rSuf₂, hrSuf₂⟩ : ∃ x, x = (suffixFixedProg Lq hL20 cs₂ .blkOpen 21 laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) ⟨w2Src, odW2₂⟩ b2Batch c₂).res H vv b4 := ⟨_, rfl⟩
    rw [res_andThen_of H vv (suffixFixedProg_ptLen Lq hL20 cs₁ .blkOpen 21 laterV2 _ _ _ _ _ _) hrSuf₁.symm,
        res_andThen_of H vv (suffixFixedProg_ptLen Lq hL20 cs₂ .blkOpen 21 laterV2 _ _ _ _ _ _) hrSuf₂.symm]
    have hSufTr : rSuf₁.2 = rSuf₂.2 := by rw [hrSuf₁, hrSuf₂]; exact hSuf.1
    have hAbsEq : trAbsOpsFixedProg Lq hL20 .stage rWs.2 (absorbTermOps rSuf₁.2) (absorbTermOps_lab64 rSuf₁.2) =
        trAbsOpsFixedProg Lq hL20 .stage rWs.2 (absorbTermOps rSuf₂.2) (absorbTermOps_lab64 rSuf₂.2) :=
      trAbsOpsFixedProg_congr Lq hL20 .stage rWs.2 _ _ (by rw [hSufTr])
    rw [hAbsEq]
    obtain ⟨endTr, hendTr⟩ : ∃ x, x = (trAbsOpsFixedProg Lq hL20 .stage rWs.2 (absorbTermOps rSuf₂.2) (absorbTermOps_lab64 rSuf₂.2)).res H vv
      (b4 + suffixLen laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))) := ⟨_, rfl⟩
    rw [res_andThen_of H vv (trAbsOpsFixedProg_ptLen Lq hL20 .stage _ _ _) hendTr.symm,
        res_andThen_of H vv (trAbsOpsFixedProg_ptLen Lq hL20 .stage _ _ _) hendTr.symm]
    dsimp only [PProg.res]
    refine ⟨rfl, fun hsa hsh hs2 hs3 hs4 hsM => ?_⟩
    have hIDeq := hID.2 hsa hsh
    have hSufEq : rSuf₁ = rSuf₂ := by
      rw [hrSuf₁, hrSuf₂]
      exact hSuf.2.1
        (fun p hp => by rw [hodW2S₁, hodW2S₂]; exact hs2 p (by unfold jOpenedCols; dsimp only; rw [← hbSuf]; exact hp))
        (fun p hp => hs3 p (by unfold jOpenedCols; dsimp only; rw [← hbSuf]; exact hp))
        (fun p hp => ⟨hs4 p (by unfold jOpenedCols; dsimp only; rw [← hbSuf]; exact hp),
                      hsM p (by unfold jOpenedCols; dsimp only; rw [← hbSuf]; exact hp)⟩)
    rw [hIDeq, hSufEq]
  refine ⟨by rw [hRes₁, hRes₂]; exact hEndRes.1,
    fun hsa hsh hs2 hs3 hs4 hsM => by rw [hRes₁, hRes₂]; exact hEndRes.2 hsa hsh hs2 hs3 hs4 hsM,
    fun p hsp => ?_, fun p hsp => ?_, fun p hsp => ?_, fun p hsp => ?_⟩
  · -- blkW2 k
    have hpLt : p.val < treePtLen (.inr (.blkW2 k)) := by have := p.isLt; unfold treePtLen; omega
    unfold blockTowerFixedProg blockTowerFixedProgGen
    rw [ha.2.2.1, hh.2.2.1]
    rw [ptAt_andThen_right_of H vv (blockTowerBindProg_ptLen Lq hL20 _ _ _ _ _) rfl (by rw [← hbW2]; unfold b2 b1; omega) hrWs,
        ptAt_andThen_right_of H vv (blockTowerBindProg_ptLen Lq hL20 _ _ _ _ _) rfl (by rw [← hbW2]; unfold b2 b1; omega) hrWs]
    change ((blockTowerPrepProg Lq hL20 G a₂.oracle.root h₂.oracle.root rWs.2
        (blkPrepTuple G logS a₁ h₁ claims rWs.1).2.1.1 (blkPrepTuple G logS a₁ h₁ claims rWs.1).2.2.2).andThen _).ptAt H vv b1 _ = _
    rw [hprep,
        ptAt_andThen_right_of H vv (blockTowerPrepProg_ptLen Lq hL20 G _ _ _ _ _) rfl (by rw [← hbW2]; omega) hrEps,
        ptAt_andThen_right_of H vv (blockTowerPrepProg_ptLen Lq hL20 G _ _ _ _ _) rfl (by rw [← hbW2]; omega) hrEps,
        ptAt_andThen_of_lt H vv (blockTowerFoldW2Prog_ptLen Lq hL20 cs₁ (.inr (.blkW2 k)) G _ _ _ _ _ _ _ _)
          (by rw [← hbW2]; omega) (by rw [hlogK, ← hbW2]; omega),
        ptAt_andThen_of_lt H vv (blockTowerFoldW2Prog_ptLen Lq hL20 cs₂ (.inr (.blkW2 k)) G _ _ _ _ _ _ _ _)
          (by rw [← hbW2]; omega) (by rw [hlogK, ← hbW2]; omega)]
    unfold blockTowerFoldW2Prog
    rw [ptAt_andThen_right_of H vv (foldRoundsFixedProg_ptLen Lq hL20 .blkOpen logS.rowVars _ _ _ _) (by rw [hlogK, hbW2]) (by omega) hrFold,
        ptAt_andThen_right_of H vv (foldRoundsFixedProg_ptLen Lq hL20 .blkOpen logS.rowVars _ _ _ _) (by rw [hlogK, hbW2]) (by omega) hrFold,
        hswW2,
        ptAt_andThen_of_lt H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ (.inr (.blkW2 k)) _ _ _ _) (by omega) (by omega),
        ptAt_andThen_of_lt H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ (.inr (.blkW2 k)) _ _ _ _) (by omega) (by omega)]
    exact commitTowerTreeFixedProg_ptAt_det Lq hL20 cs₁ cs₂ (.inr (.blkW2 k)) G.w2 G.w2.maskWords _ _ _ _ H vv
      (jTreeBase (.inr (.blkW2 k))) (jTreeBase (.inr (.blkW2 k)) + p.val)
      fun q hq => by have : q = p := Fin.ext (by omega); subst this; exact ⟨rfl, hsp⟩
  · -- blkW3 k
    have hpLt : p.val < treePtLen (.inr (.blkW3 k)) := by have := p.isLt; unfold treePtLen; omega
    have hIdxEq : jTreeBase (.inr (.blkW3 k)) + p.val = b4 + laterRungTreeOff ⟨laterV2.w2, laterV2.w3⟩ + p.val := by
      dsimp only [jTreeBase]; rw [← hbSuf]
    have hlt : b4 + laterRungTreeOff ⟨laterV2.w2, laterV2.w3⟩ + p.val < b4 + suffixLen laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) := by
      unfold suffixLen laterRungLen laterRungTrLen laterRungTreeOff; omega
    rw [hIdxEq]
    unfold blockTowerFixedProg blockTowerFixedProgGen
    rw [ha.2.2.1, hh.2.2.1]
    rw [ptAt_andThen_right_of H vv (blockTowerBindProg_ptLen Lq hL20 _ _ _ _ _) rfl (by unfold b4 b3 b2 b1; omega) hrWs,
        ptAt_andThen_right_of H vv (blockTowerBindProg_ptLen Lq hL20 _ _ _ _ _) rfl (by unfold b4 b3 b2 b1; omega) hrWs]
    change ((blockTowerPrepProg Lq hL20 G a₂.oracle.root h₂.oracle.root rWs.2
        (blkPrepTuple G logS a₁ h₁ claims rWs.1).2.1.1 (blkPrepTuple G logS a₁ h₁ claims rWs.1).2.2.2).andThen _).ptAt H vv b1 _ = _
    rw [hprep,
        ptAt_andThen_right_of H vv (blockTowerPrepProg_ptLen Lq hL20 G _ _ _ _ _) rfl (by unfold b4 b3 b2; omega) hrEps,
        ptAt_andThen_right_of H vv (blockTowerPrepProg_ptLen Lq hL20 G _ _ _ _ _) rfl (by unfold b4 b3 b2; omega) hrEps,
        ptAt_andThen_right_of H vv (blockTowerFoldW2Prog_ptLen Lq hL20 cs₁ (.inr (.blkW2 k)) G _ _ _ _ _ _ _ _) (by rw [hlogK]) (by unfold b4 b3; omega) hFW₁.symm,
        ptAt_andThen_right_of H vv (blockTowerFoldW2Prog_ptLen Lq hL20 cs₂ (.inr (.blkW2 k)) G _ _ _ _ _ _ _ _) (by rw [hlogK]) (by unfold b4 b3; omega) hFW₂.symm]
    dsimp only
    rw [ptAt_andThen_right_of H vv (blockTowerIdxDrawProg_ptLen Lq hL20 G a₁ h₁ _ _) hb4Def (by omega) hrID₁,
        ptAt_andThen_right_of H vv (blockTowerIdxDrawProg_ptLen Lq hL20 G a₂ h₂ _ _) hb4Def (by omega) hrID₂,
        hID.1]
    unfold blockTowerEndProg
    rw [ptAt_andThen_of_lt H vv (suffixFixedProg_ptLen Lq hL20 cs₁ .blkOpen 21 laterV2 _ _ _ _ _ _) (by omega) hlt,
        ptAt_andThen_of_lt H vv (suffixFixedProg_ptLen Lq hL20 cs₂ .blkOpen 21 laterV2 _ _ _ _ _ _) (by omega) hlt]
    exact hSuf.2.2.1 p hsp
  · -- blkW4 k
    have hpLt : p.val < treePtLen (.inr (.blkW4 k)) := by have := p.isLt; unfold treePtLen; omega
    have hIdxEq : jTreeBase (.inr (.blkW4 k)) + p.val =
        b4 + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) + laterRungTreeOff ⟨laterV2.w3, laterV2.w4⟩ + p.val := by
      dsimp only [jTreeBase]; rw [← hbSuf]
    have hlt : b4 + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) + laterRungTreeOff ⟨laterV2.w3, laterV2.w4⟩ + p.val <
        b4 + suffixLen laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) := by
      unfold suffixLen laterRungLen laterRungTrLen laterRungTreeOff; omega
    rw [hIdxEq]
    unfold blockTowerFixedProg blockTowerFixedProgGen
    rw [ha.2.2.1, hh.2.2.1]
    rw [ptAt_andThen_right_of H vv (blockTowerBindProg_ptLen Lq hL20 _ _ _ _ _) rfl (by unfold b4 b3 b2 b1; omega) hrWs,
        ptAt_andThen_right_of H vv (blockTowerBindProg_ptLen Lq hL20 _ _ _ _ _) rfl (by unfold b4 b3 b2 b1; omega) hrWs]
    change ((blockTowerPrepProg Lq hL20 G a₂.oracle.root h₂.oracle.root rWs.2
        (blkPrepTuple G logS a₁ h₁ claims rWs.1).2.1.1 (blkPrepTuple G logS a₁ h₁ claims rWs.1).2.2.2).andThen _).ptAt H vv b1 _ = _
    rw [hprep,
        ptAt_andThen_right_of H vv (blockTowerPrepProg_ptLen Lq hL20 G _ _ _ _ _) rfl (by unfold b4 b3 b2; omega) hrEps,
        ptAt_andThen_right_of H vv (blockTowerPrepProg_ptLen Lq hL20 G _ _ _ _ _) rfl (by unfold b4 b3 b2; omega) hrEps,
        ptAt_andThen_right_of H vv (blockTowerFoldW2Prog_ptLen Lq hL20 cs₁ (.inr (.blkW2 k)) G _ _ _ _ _ _ _ _) (by rw [hlogK]) (by unfold b4 b3; omega) hFW₁.symm,
        ptAt_andThen_right_of H vv (blockTowerFoldW2Prog_ptLen Lq hL20 cs₂ (.inr (.blkW2 k)) G _ _ _ _ _ _ _ _) (by rw [hlogK]) (by unfold b4 b3; omega) hFW₂.symm]
    dsimp only
    rw [ptAt_andThen_right_of H vv (blockTowerIdxDrawProg_ptLen Lq hL20 G a₁ h₁ _ _) hb4Def (by omega) hrID₁,
        ptAt_andThen_right_of H vv (blockTowerIdxDrawProg_ptLen Lq hL20 G a₂ h₂ _ _) hb4Def (by omega) hrID₂,
        hID.1]
    unfold blockTowerEndProg
    rw [ptAt_andThen_of_lt H vv (suffixFixedProg_ptLen Lq hL20 cs₁ .blkOpen 21 laterV2 _ _ _ _ _ _) (by omega) hlt,
        ptAt_andThen_of_lt H vv (suffixFixedProg_ptLen Lq hL20 cs₂ .blkOpen 21 laterV2 _ _ _ _ _ _) (by omega) hlt]
    exact hSuf.2.2.2.1 p hsp
  · -- blkBaseMask k
    have hpLt : p.val < treePtLen (.inr (.blkBaseMask k)) := by have := p.isLt; unfold treePtLen; omega
    have hIdxEq : jTreeBase (.inr (.blkBaseMask k)) + p.val =
        b4 + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) + laterRungLen ⟨laterV2.w3, laterV2.w4⟩ (.inr (.blkW4 k)) + p.val := by
      dsimp only [jTreeBase]; rw [← hbSuf]
    have hlt : b4 + laterRungLen ⟨laterV2.w2, laterV2.w3⟩ (.inr (.blkW3 k)) + laterRungLen ⟨laterV2.w3, laterV2.w4⟩ (.inr (.blkW4 k)) + p.val <
        b4 + suffixLen laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) := by
      unfold suffixLen baseLineLen baseLineTrLen; omega
    rw [hIdxEq]
    unfold blockTowerFixedProg blockTowerFixedProgGen
    rw [ha.2.2.1, hh.2.2.1]
    rw [ptAt_andThen_right_of H vv (blockTowerBindProg_ptLen Lq hL20 _ _ _ _ _) rfl (by unfold b4 b3 b2 b1; omega) hrWs,
        ptAt_andThen_right_of H vv (blockTowerBindProg_ptLen Lq hL20 _ _ _ _ _) rfl (by unfold b4 b3 b2 b1; omega) hrWs]
    change ((blockTowerPrepProg Lq hL20 G a₂.oracle.root h₂.oracle.root rWs.2
        (blkPrepTuple G logS a₁ h₁ claims rWs.1).2.1.1 (blkPrepTuple G logS a₁ h₁ claims rWs.1).2.2.2).andThen _).ptAt H vv b1 _ = _
    rw [hprep,
        ptAt_andThen_right_of H vv (blockTowerPrepProg_ptLen Lq hL20 G _ _ _ _ _) rfl (by unfold b4 b3 b2; omega) hrEps,
        ptAt_andThen_right_of H vv (blockTowerPrepProg_ptLen Lq hL20 G _ _ _ _ _) rfl (by unfold b4 b3 b2; omega) hrEps,
        ptAt_andThen_right_of H vv (blockTowerFoldW2Prog_ptLen Lq hL20 cs₁ (.inr (.blkW2 k)) G _ _ _ _ _ _ _ _) (by rw [hlogK]) (by unfold b4 b3; omega) hFW₁.symm,
        ptAt_andThen_right_of H vv (blockTowerFoldW2Prog_ptLen Lq hL20 cs₂ (.inr (.blkW2 k)) G _ _ _ _ _ _ _ _) (by rw [hlogK]) (by unfold b4 b3; omega) hFW₂.symm]
    dsimp only
    rw [ptAt_andThen_right_of H vv (blockTowerIdxDrawProg_ptLen Lq hL20 G a₁ h₁ _ _) hb4Def (by omega) hrID₁,
        ptAt_andThen_right_of H vv (blockTowerIdxDrawProg_ptLen Lq hL20 G a₂ h₂ _ _) hb4Def (by omega) hrID₂,
        hID.1]
    unfold blockTowerEndProg
    rw [ptAt_andThen_of_lt H vv (suffixFixedProg_ptLen Lq hL20 cs₁ .blkOpen 21 laterV2 _ _ _ _ _ _) (by omega) hlt,
        ptAt_andThen_of_lt H vv (suffixFixedProg_ptLen Lq hL20 cs₂ .blkOpen 21 laterV2 _ _ _ _ _ _) (by omega) hlt]
    exact hSuf.2.2.2.2 p hsp

private theorem jointTowerFixedProg_saltInv (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {src₁ src₂ : Committed} (hsrc : CommittedDataEq src₁ src₂)
    (claims : List SiteJ) (outer : Tr) {c₁ c₂ : TowerCoins} (hc : TowerCoinsDataEq c₁ c₂)
    (H : QB Lq → Dig) (vv : ℕ → Dig) :
    let bJnt := jOutOpenBase + 389
    let r₁ := (jointTowerFixedProg Lq hL20 cs₁ src₁ claims outer c₁).res H vv bJnt
    let r₂ := (jointTowerFixedProg Lq hL20 cs₂ src₂ claims outer c₂).res H vv bJnt
    r₁.2 = r₂.2 ∧
    ((∀ p ∈ jOpenedCols vv (.inr .jointSrc), src₁.oracle.salts p = src₂.oracle.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr .jointW2), c₁.firstSwitch.salts p = c₂.firstSwitch.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr .jointW3), c₁.secondSwitch.salts p = c₂.secondSwitch.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr .jointW4), c₁.thirdSwitch.salts p = c₂.thirdSwitch.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr .jointBaseMask), c₁.base.salts p = c₂.base.salts p) →
     r₁ = r₂) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr .jointW2))), jLeafSalt cs₁ ⟨.inr .jointW2, p⟩ = jLeafSalt cs₂ ⟨.inr .jointW2, p⟩ →
      (jointTowerFixedProg Lq hL20 cs₁ src₁ claims outer c₁).ptAt H vv bJnt (jTreeBase (.inr .jointW2) + p.val) =
      (jointTowerFixedProg Lq hL20 cs₂ src₂ claims outer c₂).ptAt H vv bJnt (jTreeBase (.inr .jointW2) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr .jointW3))), jLeafSalt cs₁ ⟨.inr .jointW3, p⟩ = jLeafSalt cs₂ ⟨.inr .jointW3, p⟩ →
      (jointTowerFixedProg Lq hL20 cs₁ src₁ claims outer c₁).ptAt H vv bJnt (jTreeBase (.inr .jointW3) + p.val) =
      (jointTowerFixedProg Lq hL20 cs₂ src₂ claims outer c₂).ptAt H vv bJnt (jTreeBase (.inr .jointW3) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr .jointW4))), jLeafSalt cs₁ ⟨.inr .jointW4, p⟩ = jLeafSalt cs₂ ⟨.inr .jointW4, p⟩ →
      (jointTowerFixedProg Lq hL20 cs₁ src₁ claims outer c₁).ptAt H vv bJnt (jTreeBase (.inr .jointW4) + p.val) =
      (jointTowerFixedProg Lq hL20 cs₂ src₂ claims outer c₂).ptAt H vv bJnt (jTreeBase (.inr .jointW4) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr .jointBaseMask))), jLeafSalt cs₁ ⟨.inr .jointBaseMask, p⟩ = jLeafSalt cs₂ ⟨.inr .jointBaseMask, p⟩ →
      (jointTowerFixedProg Lq hL20 cs₁ src₁ claims outer c₁).ptAt H vv bJnt (jTreeBase (.inr .jointBaseMask) + p.val) =
      (jointTowerFixedProg Lq hL20 cs₂ src₂ claims outer c₂).ptAt H vv bJnt (jTreeBase (.inr .jointBaseMask) + p.val)) := by
  dsimp only
  set bJnt := jOutOpenBase + 389
  set g := shield3bOutJointGeo
  set b1 := bJnt + (jointOuterAbsLen + sites)
  set b2 := b1 + 10
  set b3 := b2 + (2 * g.src.rowVars + treePtLen (.inr .jointW2))
  set b4 := b3 + jointTowerIdxDrawLen g.src.checks
  have hprep : ∀ ws, jntPrepTuple g src₁ claims ws = jntPrepTuple g src₂ claims ws := fun ws => by
    unfold jntPrepTuple; rw [hsrc.1]
  have hbW2 : b2 + 2 * g.src.rowVars = jTreeBase (.inr .jointW2) := by
    dsimp only [jTreeBase]; unfold b2 b1 bJnt jointTowerW2Off g; omega
  have hbSuf : b4 = bJnt + jointTowerSuffixOff := by
    unfold b4 b3 b2 b1 bJnt jointTowerSuffixOff jointTowerFirstTrLen jointTowerIdxDrawLen g; omega
  have hbIdx : b3 + 1 = bJnt + (jointOuterAbsLen + sites) + (9 + 1) + 2 * g.src.rowVars + treePtLen (.inr .jointW2) + 1 := by
    unfold b3 b2 b1 bJnt g; omega
  obtain ⟨rWs, hrWs⟩ : ∃ x, x = (jointTowerBindProg Lq hL20 src₂.oracle.root claims outer).res H vv bJnt := ⟨_, rfl⟩
  set tup := jntPrepTuple g src₂ claims rWs.1
  obtain ⟨rEps, hrEps⟩ : ∃ x, x = (jointTowerPrepProg Lq hL20 g src₂.oracle.root rWs.2 tup.1.1 tup.2.2.2).res H vv b1 := ⟨_, rfl⟩
  obtain ⟨rFold, hrFold⟩ : ∃ x, x = (foldRoundsFixedProg Lq hL20 .jointOpen g.src.rowVars tup.2.2.1 rEps.1 g.src.rowVars
    ⟨[], tup.2.2.2.add (rEps.1.mul tup.1.1), rEps.2, padded g.src tup.2.1, padded g.src src₂.source.data,
     src₂.source.pads ++ List.replicate ((2 ^ g.src.rowVars - g.src.rows) * g.src.pads) Fp2.zero⟩).res H vv b2 := ⟨_, rfl⟩
  have hswW2 : switchPack g.src g.later.w2 rFold.2 src₂.source.u c₁.firstSwitch = switchPack g.src g.later.w2 rFold.2 src₂.source.u c₂.firstSwitch := by
    unfold switchPack; rw [hc.1.1, hc.1.2.1, hc.1.2.2]
  set w2Src := (switchPack g.src g.later.w2 rFold.2 src₂.source.u c₂.firstSwitch).getD ⟨[], [], []⟩
  obtain ⟨odW2₁, hodW2₁⟩ : ∃ x, x = (commitTowerTreeFixedProg Lq hL20 cs₁ (.inr .jointW2) g.later.w2 g.later.w2.maskWords w2Src c₁.firstSwitch.salts).res H vv (b2 + 2 * g.src.rowVars) := ⟨_, rfl⟩
  obtain ⟨odW2₂, hodW2₂⟩ : ∃ x, x = (commitTowerTreeFixedProg Lq hL20 cs₂ (.inr .jointW2) g.later.w2 g.later.w2.maskWords w2Src c₂.firstSwitch.salts).res H vv (b2 + 2 * g.src.rowVars) := ⟨_, rfl⟩
  have hodW2Eq : OracleDataEq odW2₁ odW2₂ := by
    unfold OracleDataEq; rw [hodW2₁, hodW2₂, commitTowerTreeFixedProg_res, commitTowerTreeFixedProg_res]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hodW2S₁ : odW2₁.salts = c₁.firstSwitch.salts := by rw [hodW2₁, commitTowerTreeFixedProg_res]
  have hodW2S₂ : odW2₂.salts = c₂.firstSwitch.salts := by rw [hodW2₂, commitTowerTreeFixedProg_res]
  have hFW₁ : (jointTowerFoldW2Prog Lq hL20 cs₁ (.inr .jointW2) g src₁ tup.2.1 tup.2.2.1 tup.1.1 tup.2.2.2 rEps.1 rEps.2 c₁).res H vv b2 = (rFold, w2Src, odW2₁) := by
    unfold jointTowerFoldW2Prog; rw [hsrc.1]
    rw [res_andThen_of H vv (foldRoundsFixedProg_ptLen Lq hL20 .jointOpen g.src.rowVars _ _ _ _) hrFold.symm, hswW2,
        res_andThen_of H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ (.inr .jointW2) g.later.w2 g.later.w2.maskWords w2Src c₁.firstSwitch.salts) hodW2₁.symm]
    rfl
  have hFW₂ : (jointTowerFoldW2Prog Lq hL20 cs₂ (.inr .jointW2) g src₂ tup.2.1 tup.2.2.1 tup.1.1 tup.2.2.2 rEps.1 rEps.2 c₂).res H vv b2 = (rFold, w2Src, odW2₂) := by
    unfold jointTowerFoldW2Prog
    rw [res_andThen_of H vv (foldRoundsFixedProg_ptLen Lq hL20 .jointOpen g.src.rowVars _ _ _ _) hrFold.symm,
        res_andThen_of H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ (.inr .jointW2) g.later.w2 g.later.w2.maskWords w2Src c₂.firstSwitch.salts) hodW2₂.symm]
    rfl
  obtain ⟨rID₁, hrID₁⟩ : ∃ x, x = (jointTowerIdxDrawProg Lq hL20 g src₁ rFold.2 odW2₁).res H vv b3 := ⟨_, rfl⟩
  obtain ⟨rID₂, hrID₂⟩ : ∃ x, x = (jointTowerIdxDrawProg Lq hL20 g src₂ rFold.2 odW2₂).res H vv b3 := ⟨_, rfl⟩
  have hID : rID₁.2 = rID₂.2 ∧
      ((∀ p ∈ jOpenedCols vv (.inr .jointSrc), src₁.oracle.salts p = src₂.oracle.salts p) → rID₁ = rID₂) := by
    rw [hrID₁, hrID₂]; unfold jointTowerIdxDrawProg; rw [hodW2Eq.2.1]
    obtain ⟨tW2, htW2⟩ : ∃ x, x = (trAbsorbKeyed Lq hL20 JTrTag.jointOpen.key rFold.2.tr _ _ odW2₂.root.toList).res H vv b3 := ⟨_, rfl⟩
    rw [res_andThen_of H vv (trAbsorbKeyed_ptLen Lq hL20 JTrTag.jointOpen.key _ _ _ _) htW2.symm,
        res_andThen_of H vv (trAbsorbKeyed_ptLen Lq hL20 JTrTag.jointOpen.key _ _ _ _) htW2.symm]
    obtain ⟨rIdx, hrIdx⟩ : ∃ x, x = (chIdxFixedProg Lq (by omega) .jointOpen g.src.checks g.src.domain tW2).res H vv (b3 + 1) := ⟨_, rfl⟩
    have hrIdxVal : rIdx.1 = jOpenedCols vv (.inr .jointSrc) := by
      rw [hrIdx, chIdxFixedProg_res, hbIdx]; rfl
    rw [res_andThen_of H vv (chIdxFixedProg_ptLen Lq (by omega) .jointOpen g.src.checks g.src.domain tW2) hrIdx.symm,
        res_andThen_of H vv (chIdxFixedProg_ptLen Lq (by omega) .jointOpen g.src.checks g.src.domain tW2) hrIdx.symm]
    dsimp only
    have hgens :
        ((List.zip rIdx.1 ((openAt src₁ rIdx.1).getD [])).mapM fun x =>
          (srcCol ((List.range g.src.rows).map (eqW rFold.2.point)) g.src.rows x.2.col.words).map fun fu => (x.1, fu.1, fu.2)).getD [] =
        ((List.zip rIdx.1 ((openAt src₂ rIdx.1).getD [])).mapM fun x =>
          (srcCol ((List.range g.src.rows).map (eqW rFold.2.point)) g.src.rows x.2.col.words).map fun fu => (x.1, fu.1, fu.2)).getD [] := by
      congr 1
      exact zip_mapM_congr_of_proj (fun o : Opened => (o.pos, o.col.words))
        (fun x : ℕ × (ℕ × List Fp) =>
          (srcCol ((List.range g.src.rows).map (eqW rFold.2.point)) g.src.rows x.2.2).map fun fu => (x.1, fu.1, fu.2))
        rIdx.1 (openAt_words_eq hsrc rIdx.1)
    set gens := ((List.zip rIdx.1 ((openAt src₂ rIdx.1).getD [])).mapM fun x =>
      (srcCol ((List.range g.src.rows).map (eqW rFold.2.point)) g.src.rows x.2.col.words).map fun fu => (x.1, fu.1, fu.2)).getD []
    have ht3Eq : trAbsOpsFixedProg Lq hL20 .jointOpen rIdx.2
        (padAbsOps (1 + 2 * g.src.checks) (jointT3Ops rFold.2.sum
          (((List.zip rIdx.1 ((openAt src₁ rIdx.1).getD [])).mapM fun x =>
            (srcCol ((List.range g.src.rows).map (eqW rFold.2.point)) g.src.rows x.2.col.words).map fun fu => (x.1, fu.1, fu.2)).getD [])))
        (padAbsOps_lab64 (jointT3Ops_lab64 rFold.2.sum _)) =
      trAbsOpsFixedProg Lq hL20 .jointOpen rIdx.2
        (padAbsOps (1 + 2 * g.src.checks) (jointT3Ops rFold.2.sum gens))
        (padAbsOps_lab64 (jointT3Ops_lab64 rFold.2.sum gens)) :=
      trAbsOpsFixedProg_congr Lq hL20 .jointOpen rIdx.2 _ _ (by rw [hgens])
    rw [ht3Eq]
    have ht3pt := trAbsOpsFixedProg_ptLen Lq hL20 .jointOpen rIdx.2 (padAbsOps (1 + 2 * g.src.checks) (jointT3Ops rFold.2.sum gens))
      (padAbsOps_lab64 (jointT3Ops_lab64 rFold.2.sum gens))
    rw [padAbsOps_length] at ht3pt
    obtain ⟨t3, ht3⟩ : ∃ x, x = (trAbsOpsFixedProg Lq hL20 .jointOpen rIdx.2 (padAbsOps (1 + 2 * g.src.checks) (jointT3Ops rFold.2.sum gens))
      (padAbsOps_lab64 (jointT3Ops_lab64 rFold.2.sum gens))).res H vv (b3 + 1 + (g.src.checks + 3) / 4) := ⟨_, rfl⟩
    rw [res_andThen_of H vv ht3pt ht3.symm, res_andThen_of H vv ht3pt ht3.symm, hgens]
    have hDrPair : ∀ (p : PProg (QB Lq) Dig (Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr)),
        p.PtLen (2 + 2 * g.src.checks) → ∀ (cols : List Opened),
        (p.andThen fun rDr => .ret (cols, rDr)).res H vv (b3 + 1 + (g.src.checks + 3) / 4 + (1 + 2 * g.src.checks)) =
          (cols, p.res H vv (b3 + 1 + (g.src.checks + 3) / 4 + (1 + 2 * g.src.checks))) := fun p hpt cols => by
      rw [PProg.res_andThen H vv _ _ (2 + 2 * g.src.checks) _ hpt]; rfl
    have hDp := hDrPair (drawsFixedProg Lq hL20 .jointOpen g.src.checks t3 (ascii "joint-classifier-w2-bat-weights") (by decide +kernel)
      rFold.2.sum gens) (drawsFixedProg_ptLen Lq hL20 .jointOpen g.src.checks t3 _ _ rFold.2.sum gens)
    rw [hDp, hDp]
    refine ⟨rfl, fun hss => ?_⟩
    exact Prod.ext (congrArg (fun x => x.getD []) (openAt_eq_of_salts hsrc rIdx.1 (fun p hp => hss p (hrIdxVal ▸ hp)))) rfl
  set b2Batch := jntMakeB2 g tup.1.2 rFold.2.point rEps.1 rID₂.2
  have hSuf := suffixFixedProg_saltInv Lq hL20 cs₁ cs₂ .jointOpen 21 g.later
    (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) (⟨rfl, hodW2Eq⟩ : CommittedDataEq ⟨w2Src, odW2₁⟩ ⟨w2Src, odW2₂⟩)
    b2Batch hc H vv b4
  dsimp only at hSuf
  have hRes₂ :
      (jointTowerFixedProg Lq hL20 cs₂ src₂ claims outer c₂).res H vv bJnt =
      (jointTowerEndProg Lq hL20 cs₂ (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
        g ⟨w2Src, odW2₂⟩ b2Batch c₂ ⟨odW2₂.root, ⟨tup.2.2.2, rFold.1⟩, rID₂.1⟩ rWs.2).res H vv b4 := by
    unfold jointTowerFixedProg jointTowerFixedProgGen
    rw [res_andThen_of H vv (jointTowerBindProg_ptLen Lq hL20 _ _ _) hrWs.symm,
        res_andThen_of H vv (jointTowerPrepProg_ptLen Lq hL20 g _ _ _ _) hrEps.symm,
        res_andThen_of H vv (jointTowerFoldW2Prog_ptLen Lq hL20 cs₂ (.inr .jointW2) g _ _ _ _ _ _ _ _) hFW₂,
        res_andThen_of H vv (jointTowerIdxDrawProg_ptLen Lq hL20 g src₂ _ _) hrID₂.symm]
  have hRes₁ :
      (jointTowerFixedProg Lq hL20 cs₁ src₁ claims outer c₁).res H vv bJnt =
      (jointTowerEndProg Lq hL20 cs₁ (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
        g ⟨w2Src, odW2₁⟩ b2Batch c₁ ⟨odW2₂.root, ⟨tup.2.2.2, rFold.1⟩, rID₁.1⟩ rWs.2).res H vv b4 := by
    unfold jointTowerFixedProg jointTowerFixedProgGen
    rw [hsrc.2.2.1,
        res_andThen_of H vv (jointTowerBindProg_ptLen Lq hL20 _ _ _) hrWs.symm]
    change ((jointTowerPrepProg Lq hL20 g src₂.oracle.root rWs.2
        (jntPrepTuple g src₁ claims rWs.1).1.1 (jntPrepTuple g src₁ claims rWs.1).2.2.2).andThen _).res H vv b1 = _
    rw [hprep,
        res_andThen_of H vv (jointTowerPrepProg_ptLen Lq hL20 g _ _ _ _) hrEps.symm,
        res_andThen_of H vv (jointTowerFoldW2Prog_ptLen Lq hL20 cs₁ (.inr .jointW2) g _ _ _ _ _ _ _ _) hFW₁,
        res_andThen_of H vv (jointTowerIdxDrawProg_ptLen Lq hL20 g src₁ _ _) hrID₁.symm,
        hID.1, hodW2Eq.2.1]
  have hEndRes :
      let e₁ := (jointTowerEndProg Lq hL20 cs₁ (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
        g ⟨w2Src, odW2₁⟩ b2Batch c₁ ⟨odW2₂.root, ⟨tup.2.2.2, rFold.1⟩, rID₁.1⟩ rWs.2).res H vv b4
      let e₂ := (jointTowerEndProg Lq hL20 cs₂ (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
        g ⟨w2Src, odW2₂⟩ b2Batch c₂ ⟨odW2₂.root, ⟨tup.2.2.2, rFold.1⟩, rID₂.1⟩ rWs.2).res H vv b4
      e₁.2 = e₂.2 ∧
      ((∀ p ∈ jOpenedCols vv (.inr .jointSrc), src₁.oracle.salts p = src₂.oracle.salts p) →
       (∀ p ∈ jOpenedCols vv (.inr .jointW2), c₁.firstSwitch.salts p = c₂.firstSwitch.salts p) →
       (∀ p ∈ jOpenedCols vv (.inr .jointW3), c₁.secondSwitch.salts p = c₂.secondSwitch.salts p) →
       (∀ p ∈ jOpenedCols vv (.inr .jointW4), c₁.thirdSwitch.salts p = c₂.thirdSwitch.salts p) →
       (∀ p ∈ jOpenedCols vv (.inr .jointBaseMask), c₁.base.salts p = c₂.base.salts p) →
       e₁ = e₂) := by
    dsimp only
    unfold jointTowerEndProg
    obtain ⟨rSuf₁, hrSuf₁⟩ : ∃ x, x = (suffixFixedProg Lq hL20 cs₁ .jointOpen 21 g.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) ⟨w2Src, odW2₁⟩ b2Batch c₁).res H vv b4 := ⟨_, rfl⟩
    obtain ⟨rSuf₂, hrSuf₂⟩ : ∃ x, x = (suffixFixedProg Lq hL20 cs₂ .jointOpen 21 g.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) ⟨w2Src, odW2₂⟩ b2Batch c₂).res H vv b4 := ⟨_, rfl⟩
    rw [res_andThen_of H vv (suffixFixedProg_ptLen Lq hL20 cs₁ .jointOpen 21 g.later _ _ _ _ _ _) hrSuf₁.symm,
        res_andThen_of H vv (suffixFixedProg_ptLen Lq hL20 cs₂ .jointOpen 21 g.later _ _ _ _ _ _) hrSuf₂.symm]
    have hSufTr : rSuf₁.2 = rSuf₂.2 := by rw [hrSuf₁, hrSuf₂]; exact hSuf.1
    have hAbsEq : trAbsOpsFixedProg Lq hL20 .stage rWs.2 (absorbTermOps rSuf₁.2) (absorbTermOps_lab64 rSuf₁.2) =
        trAbsOpsFixedProg Lq hL20 .stage rWs.2 (absorbTermOps rSuf₂.2) (absorbTermOps_lab64 rSuf₂.2) :=
      trAbsOpsFixedProg_congr Lq hL20 .stage rWs.2 _ _ (by rw [hSufTr])
    rw [hAbsEq]
    obtain ⟨endTr, hendTr⟩ : ∃ x, x = (trAbsOpsFixedProg Lq hL20 .stage rWs.2 (absorbTermOps rSuf₂.2) (absorbTermOps_lab64 rSuf₂.2)).res H vv
      (b4 + suffixLen g.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)) := ⟨_, rfl⟩
    rw [res_andThen_of H vv (trAbsOpsFixedProg_ptLen Lq hL20 .stage _ _ _) hendTr.symm,
        res_andThen_of H vv (trAbsOpsFixedProg_ptLen Lq hL20 .stage _ _ _) hendTr.symm]
    dsimp only [PProg.res]
    refine ⟨rfl, fun hss hs2 hs3 hs4 hsM => ?_⟩
    have hIDeq := hID.2 hss
    have hSufEq : rSuf₁ = rSuf₂ := by
      rw [hrSuf₁, hrSuf₂]
      exact hSuf.2.1
        (fun p hp => by rw [hodW2S₁, hodW2S₂]; exact hs2 p (by unfold jOpenedCols; dsimp only; rw [← hbSuf]; exact hp))
        (fun p hp => hs3 p (by unfold jOpenedCols; dsimp only; rw [← hbSuf]; exact hp))
        (fun p hp => ⟨hs4 p (by unfold jOpenedCols; dsimp only; rw [← hbSuf]; exact hp),
                      hsM p (by unfold jOpenedCols; dsimp only; rw [← hbSuf]; exact hp)⟩)
    rw [hIDeq, hSufEq]
  refine ⟨by rw [hRes₁, hRes₂]; exact hEndRes.1,
    fun hss hs2 hs3 hs4 hsM => by rw [hRes₁, hRes₂]; exact hEndRes.2 hss hs2 hs3 hs4 hsM,
    fun p hsp => ?_, fun p hsp => ?_, fun p hsp => ?_, fun p hsp => ?_⟩
  · -- jointW2
    have hpLt : p.val < treePtLen (.inr .jointW2) := by have := p.isLt; unfold treePtLen; omega
    unfold jointTowerFixedProg jointTowerFixedProgGen
    rw [hsrc.2.2.1]
    rw [ptAt_andThen_right_of H vv (jointTowerBindProg_ptLen Lq hL20 _ _ _) rfl (by rw [← hbW2]; unfold b2 b1; omega) hrWs,
        ptAt_andThen_right_of H vv (jointTowerBindProg_ptLen Lq hL20 _ _ _) rfl (by rw [← hbW2]; unfold b2 b1; omega) hrWs]
    change ((jointTowerPrepProg Lq hL20 g src₂.oracle.root rWs.2
        (jntPrepTuple g src₁ claims rWs.1).1.1 (jntPrepTuple g src₁ claims rWs.1).2.2.2).andThen _).ptAt H vv b1 _ = _
    rw [hprep,
        ptAt_andThen_right_of H vv (jointTowerPrepProg_ptLen Lq hL20 g _ _ _ _) rfl (by rw [← hbW2]; omega) hrEps,
        ptAt_andThen_right_of H vv (jointTowerPrepProg_ptLen Lq hL20 g _ _ _ _) rfl (by rw [← hbW2]; omega) hrEps,
        ptAt_andThen_of_lt H vv (jointTowerFoldW2Prog_ptLen Lq hL20 cs₁ (.inr .jointW2) g _ _ _ _ _ _ _ _)
          (by rw [← hbW2]; omega) (by rw [← hbW2]; omega),
        ptAt_andThen_of_lt H vv (jointTowerFoldW2Prog_ptLen Lq hL20 cs₂ (.inr .jointW2) g _ _ _ _ _ _ _ _)
          (by rw [← hbW2]; omega) (by rw [← hbW2]; omega)]
    unfold jointTowerFoldW2Prog; rw [hsrc.1]
    rw [ptAt_andThen_right_of H vv (foldRoundsFixedProg_ptLen Lq hL20 .jointOpen g.src.rowVars _ _ _ _) hbW2 (by omega) hrFold,
        ptAt_andThen_right_of H vv (foldRoundsFixedProg_ptLen Lq hL20 .jointOpen g.src.rowVars _ _ _ _) hbW2 (by omega) hrFold,
        hswW2,
        ptAt_andThen_of_lt H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ (.inr .jointW2) _ _ _ _) (by omega) (by omega),
        ptAt_andThen_of_lt H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ (.inr .jointW2) _ _ _ _) (by omega) (by omega)]
    exact commitTowerTreeFixedProg_ptAt_det Lq hL20 cs₁ cs₂ (.inr .jointW2) g.later.w2 g.later.w2.maskWords _ _ _ _ H vv
      (jTreeBase (.inr .jointW2)) (jTreeBase (.inr .jointW2) + p.val)
      fun q hq => by have : q = p := Fin.ext (by omega); subst this; exact ⟨rfl, hsp⟩
  · -- jointW3
    have hpLt : p.val < treePtLen (.inr .jointW3) := by have := p.isLt; unfold treePtLen; omega
    have hIdxEq : jTreeBase (.inr .jointW3) + p.val = b4 + laterRungTreeOff ⟨g.later.w2, g.later.w3⟩ + p.val := by
      dsimp only [jTreeBase]; rw [← hbSuf]
    have hlt : b4 + laterRungTreeOff ⟨g.later.w2, g.later.w3⟩ + p.val < b4 + suffixLen g.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) := by
      unfold suffixLen laterRungLen laterRungTrLen laterRungTreeOff; omega
    rw [hIdxEq]
    unfold jointTowerFixedProg jointTowerFixedProgGen
    rw [hsrc.2.2.1]
    rw [ptAt_andThen_right_of H vv (jointTowerBindProg_ptLen Lq hL20 _ _ _) rfl (by unfold b4 b3 b2 b1; omega) hrWs,
        ptAt_andThen_right_of H vv (jointTowerBindProg_ptLen Lq hL20 _ _ _) rfl (by unfold b4 b3 b2 b1; omega) hrWs]
    change ((jointTowerPrepProg Lq hL20 g src₂.oracle.root rWs.2
        (jntPrepTuple g src₁ claims rWs.1).1.1 (jntPrepTuple g src₁ claims rWs.1).2.2.2).andThen _).ptAt H vv b1 _ = _
    rw [hprep,
        ptAt_andThen_right_of H vv (jointTowerPrepProg_ptLen Lq hL20 g _ _ _ _) rfl (by unfold b4 b3 b2; omega) hrEps,
        ptAt_andThen_right_of H vv (jointTowerPrepProg_ptLen Lq hL20 g _ _ _ _) rfl (by unfold b4 b3 b2; omega) hrEps,
        ptAt_andThen_right_of H vv (jointTowerFoldW2Prog_ptLen Lq hL20 cs₁ (.inr .jointW2) g _ _ _ _ _ _ _ _) rfl (by unfold b4 b3; omega) hFW₁.symm,
        ptAt_andThen_right_of H vv (jointTowerFoldW2Prog_ptLen Lq hL20 cs₂ (.inr .jointW2) g _ _ _ _ _ _ _ _) rfl (by unfold b4 b3; omega) hFW₂.symm,
        ptAt_andThen_right_of H vv (jointTowerIdxDrawProg_ptLen Lq hL20 g src₁ _ _) rfl (by omega) hrID₁,
        ptAt_andThen_right_of H vv (jointTowerIdxDrawProg_ptLen Lq hL20 g src₂ _ _) rfl (by omega) hrID₂,
        hID.1]
    unfold jointTowerEndProg
    rw [ptAt_andThen_of_lt H vv (suffixFixedProg_ptLen Lq hL20 cs₁ .jointOpen 21 g.later _ _ _ _ _ _) (by omega) hlt,
        ptAt_andThen_of_lt H vv (suffixFixedProg_ptLen Lq hL20 cs₂ .jointOpen 21 g.later _ _ _ _ _ _) (by omega) hlt]
    exact hSuf.2.2.1 p hsp
  · -- jointW4
    have hpLt : p.val < treePtLen (.inr .jointW4) := by have := p.isLt; unfold treePtLen; omega
    have hIdxEq : jTreeBase (.inr .jointW4) + p.val =
        b4 + laterRungLen ⟨g.later.w2, g.later.w3⟩ (.inr .jointW3) + laterRungTreeOff ⟨g.later.w3, g.later.w4⟩ + p.val := by
      dsimp only [jTreeBase]; rw [← hbSuf]
    have hlt : b4 + laterRungLen ⟨g.later.w2, g.later.w3⟩ (.inr .jointW3) + laterRungTreeOff ⟨g.later.w3, g.later.w4⟩ + p.val <
        b4 + suffixLen g.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) := by
      unfold suffixLen laterRungLen laterRungTrLen laterRungTreeOff; omega
    rw [hIdxEq]
    unfold jointTowerFixedProg jointTowerFixedProgGen
    rw [hsrc.2.2.1]
    rw [ptAt_andThen_right_of H vv (jointTowerBindProg_ptLen Lq hL20 _ _ _) rfl (by unfold b4 b3 b2 b1; omega) hrWs,
        ptAt_andThen_right_of H vv (jointTowerBindProg_ptLen Lq hL20 _ _ _) rfl (by unfold b4 b3 b2 b1; omega) hrWs]
    change ((jointTowerPrepProg Lq hL20 g src₂.oracle.root rWs.2
        (jntPrepTuple g src₁ claims rWs.1).1.1 (jntPrepTuple g src₁ claims rWs.1).2.2.2).andThen _).ptAt H vv b1 _ = _
    rw [hprep,
        ptAt_andThen_right_of H vv (jointTowerPrepProg_ptLen Lq hL20 g _ _ _ _) rfl (by unfold b4 b3 b2; omega) hrEps,
        ptAt_andThen_right_of H vv (jointTowerPrepProg_ptLen Lq hL20 g _ _ _ _) rfl (by unfold b4 b3 b2; omega) hrEps,
        ptAt_andThen_right_of H vv (jointTowerFoldW2Prog_ptLen Lq hL20 cs₁ (.inr .jointW2) g _ _ _ _ _ _ _ _) rfl (by unfold b4 b3; omega) hFW₁.symm,
        ptAt_andThen_right_of H vv (jointTowerFoldW2Prog_ptLen Lq hL20 cs₂ (.inr .jointW2) g _ _ _ _ _ _ _ _) rfl (by unfold b4 b3; omega) hFW₂.symm,
        ptAt_andThen_right_of H vv (jointTowerIdxDrawProg_ptLen Lq hL20 g src₁ _ _) rfl (by omega) hrID₁,
        ptAt_andThen_right_of H vv (jointTowerIdxDrawProg_ptLen Lq hL20 g src₂ _ _) rfl (by omega) hrID₂,
        hID.1]
    unfold jointTowerEndProg
    rw [ptAt_andThen_of_lt H vv (suffixFixedProg_ptLen Lq hL20 cs₁ .jointOpen 21 g.later _ _ _ _ _ _) (by omega) hlt,
        ptAt_andThen_of_lt H vv (suffixFixedProg_ptLen Lq hL20 cs₂ .jointOpen 21 g.later _ _ _ _ _ _) (by omega) hlt]
    exact hSuf.2.2.2.1 p hsp
  · -- jointBaseMask
    have hpLt : p.val < treePtLen (.inr .jointBaseMask) := by have := p.isLt; unfold treePtLen; omega
    have hIdxEq : jTreeBase (.inr .jointBaseMask) + p.val =
        b4 + laterRungLen ⟨g.later.w2, g.later.w3⟩ (.inr .jointW3) + laterRungLen ⟨g.later.w3, g.later.w4⟩ (.inr .jointW4) + p.val := by
      dsimp only [jTreeBase]; rw [← hbSuf]
    have hlt : b4 + laterRungLen ⟨g.later.w2, g.later.w3⟩ (.inr .jointW3) + laterRungLen ⟨g.later.w3, g.later.w4⟩ (.inr .jointW4) + p.val <
        b4 + suffixLen g.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) := by
      unfold suffixLen baseLineLen baseLineTrLen; omega
    rw [hIdxEq]
    unfold jointTowerFixedProg jointTowerFixedProgGen
    rw [hsrc.2.2.1]
    rw [ptAt_andThen_right_of H vv (jointTowerBindProg_ptLen Lq hL20 _ _ _) rfl (by unfold b4 b3 b2 b1; omega) hrWs,
        ptAt_andThen_right_of H vv (jointTowerBindProg_ptLen Lq hL20 _ _ _) rfl (by unfold b4 b3 b2 b1; omega) hrWs]
    change ((jointTowerPrepProg Lq hL20 g src₂.oracle.root rWs.2
        (jntPrepTuple g src₁ claims rWs.1).1.1 (jntPrepTuple g src₁ claims rWs.1).2.2.2).andThen _).ptAt H vv b1 _ = _
    rw [hprep,
        ptAt_andThen_right_of H vv (jointTowerPrepProg_ptLen Lq hL20 g _ _ _ _) rfl (by unfold b4 b3 b2; omega) hrEps,
        ptAt_andThen_right_of H vv (jointTowerPrepProg_ptLen Lq hL20 g _ _ _ _) rfl (by unfold b4 b3 b2; omega) hrEps,
        ptAt_andThen_right_of H vv (jointTowerFoldW2Prog_ptLen Lq hL20 cs₁ (.inr .jointW2) g _ _ _ _ _ _ _ _) rfl (by unfold b4 b3; omega) hFW₁.symm,
        ptAt_andThen_right_of H vv (jointTowerFoldW2Prog_ptLen Lq hL20 cs₂ (.inr .jointW2) g _ _ _ _ _ _ _ _) rfl (by unfold b4 b3; omega) hFW₂.symm,
        ptAt_andThen_right_of H vv (jointTowerIdxDrawProg_ptLen Lq hL20 g src₁ _ _) rfl (by omega) hrID₁,
        ptAt_andThen_right_of H vv (jointTowerIdxDrawProg_ptLen Lq hL20 g src₂ _ _) rfl (by omega) hrID₂,
        hID.1]
    unfold jointTowerEndProg
    rw [ptAt_andThen_of_lt H vv (suffixFixedProg_ptLen Lq hL20 cs₁ .jointOpen 21 g.later _ _ _ _ _ _) (by omega) hlt,
        ptAt_andThen_of_lt H vv (suffixFixedProg_ptLen Lq hL20 cs₂ .jointOpen 21 g.later _ _ _ _ _ _) (by omega) hlt]
    exact hSuf.2.2.2.2 p hsp

private theorem jIncAssemble_dataEq (C : NativeConfig) {bf₁ bf₂ : WireRun.RunState Committed} (hbf : RunStateDataEq bf₁ bf₂)
    (tBind : Tr) (ws endTag : Dig) (head : EndpointSlotHead)
    (rSl : Option (List SlotProof × SlotCursor))
    (rMAH₁ rMAH₂ : Option OwnedEndpoints.Opened) (rTok₁ rTok₂ : Option Exec.Block.OpeningZk) (trEnd : Tr) :
    let o₁ := jIncAssemble C bf₁ tBind ws endTag head rSl rMAH₁ rTok₁ trEnd
    let o₂ := jIncAssemble C bf₂ tBind ws endTag head rSl rMAH₂ rTok₂ trEnd
    o₁.2 = o₂.2 ∧
    (∀ st₁ f₁ e₁ st₂ f₂ e₂, o₁.1 = some (st₁, f₁, e₁) → o₂.1 = some (st₂, f₂, e₂) →
      RunStateDataEq st₁ st₂ ∧ e₁ = e₂) ∧
    (rMAH₁ = rMAH₂ → rTok₁ = rTok₂ →
      o₁.1.isSome = o₂.1.isSome ∧
      ∀ st₁ f₁ e₁ st₂ f₂ e₂, o₁.1 = some (st₁, f₁, e₁) → o₂.1 = some (st₂, f₂, e₂) → f₁ = f₂) := by
  dsimp only
  have h1 : ∀ bf rM rT, (jIncAssemble C bf tBind ws endTag head rSl rM rT trEnd).2 = trEnd := fun bf rM rT => by
    unfold jIncAssemble; cases rSl with | none => rfl | some _ => cases rM with | none => rfl | some _ =>
      cases rT with | none => rfl | some _ =>
      dsimp only
      split_ifs
      · cases encodeInJPure _ _ _ _ _ _ <;> rfl
      · rfl
  refine ⟨by rw [h1, h1], fun st₁ f₁ e₁ st₂ f₂ e₂ h₁ h₂ => ?_, fun hM hT => ?_⟩
  · unfold jIncAssemble at h₁ h₂
    cases rSl with | none => cases h₁ | some p =>
    cases rMAH₁ with | none => cases h₁ | some o1 =>
    cases rTok₁ with | none => cases h₁ | some cl1 =>
    cases rMAH₂ with | none => cases h₂ | some o2 =>
    cases rTok₂ with | none => cases h₂ | some cl2 =>
    dsimp only at h₁ h₂
    split_ifs at h₁ with hc1
    split_ifs at h₂
    cases he1 : encodeInJPure (InWire.jInStageGeom C.input) ⟨none, o1.core head p.1, [cl1]⟩ bf₁.owner.sourceSeal.root bf₁.binding ws endTag with
    | error _ => rw [he1] at h₁; cases h₁
    | ok fr1 =>
      rw [he1] at h₁
      cases he2 : encodeInJPure (InWire.jInStageGeom C.input) ⟨none, o2.core head p.1, [cl2]⟩ bf₂.owner.sourceSeal.root bf₂.binding ws endTag with
      | error _ => rw [he2] at h₂; cases h₂
      | ok fr2 =>
        rw [he2] at h₂
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₁)
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₂)
        have hbfOpen : RunStateDataEq
            ⟨bf₁.cursor, tBind, bf₁.binding, some bf₁.owner.sourceSeal.root, bf₁.joint, bf₁.owner⟩
            ⟨bf₂.cursor, tBind, bf₂.binding, some bf₂.owner.sourceSeal.root, bf₂.joint, bf₂.owner⟩ :=
          ⟨hbf.1, hbf.2.1, by rw [hbf.2.2.2.2.2.2.1], rfl, hbf.2.2.2.2.1, hbf.2.2.2.2.2.1,
            hbf.2.2.2.2.2.2.1, hbf.2.2.2.2.2.2.2.1, hbf.2.2.2.2.2.2.2.2.1, hbf.2.2.2.2.2.2.2.2.2⟩
        exact ⟨stateAfter_dataEq hbfOpen _ _ _ _, rfl⟩
  · subst hM hT
    unfold jIncAssemble
    rw [hbf.2.2.2.2.2.2.1, hbf.2.1]
    cases rSl with
    | none => exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
    | some p =>
      cases rMAH₁ with
      | none => exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
      | some o =>
        cases rTok₁ with
        | none => exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
        | some cl =>
          dsimp only
          split_ifs with hc
          · cases encodeInJPure (InWire.jInStageGeom C.input) ⟨none, o.core head p.1, [cl]⟩ bf₂.owner.sourceSeal.root bf₂.binding ws endTag with
            | error _ => exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
            | ok fr =>
              refine ⟨rfl, fun _ _ _ _ _ _ h₁ h₂ => ?_⟩
              obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Option.some.inj h₁)
              obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Option.some.inj h₂)
              rfl
          · exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩

private theorem jIncFixedProg_saltInv {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R) (ver : ℕ)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {s₁ s₂ : NativeSample} (hData : SampleDataEq s₁ s₂) (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (treeTok : MerkleLevels 11) (active : Bool)
    {bf₁ bf₂ : WireRun.RunState Committed} (hbf : RunStateDataEq bf₁ bf₂) (hbfS : RunStateShapeEq bf₁ bf₂)
    (H : QB Lq → Dig) (vv : ℕ → Dig) :
    let C := shieldConfigR lrV2 (dInstStatic cfg ver)
    let r₁ := (jIncFixedProg Lq hL20 cs₁ C s₁ treeTok active bf₁).res H vv jInBase
    let r₂ := (jIncFixedProg Lq hL20 cs₂ C s₂ treeTok active bf₂).res H vv jInBase
    r₁.2 = r₂.2 ∧ r₁.1.isSome = r₂.1.isSome ∧
    (∀ st₁ f₁ e₁ st₂ f₂ e₂, r₁.1 = some (st₁, f₁, e₁) → r₂.1 = some (st₂, f₂, e₂) →
      RunStateDataEq st₁ st₂ ∧ RunStateShapeEq st₁ st₂ ∧ e₁ = e₂) ∧
    ((∀ p ∈ jOpenedCols vv (.inl (.segM ⟨0, by decide⟩)), s₁.input.m.salts p = s₂.input.m.salts p) →
     (∀ p ∈ jOpenedCols vv (.inl .inA), s₁.input.a.salts p = s₂.input.a.salts p) →
     (∀ ch, ∀ p ∈ jOpenedCols vv (.inl .inH), (s₁.input.h ch).salts p = (s₂.input.h ch).salts p) →
     (∀ p ∈ jOpenedCols vv (.inl .te), s₁.token.salts p = s₂.token.salts p) →
     ∀ st₁ f₁ e₁ st₂ f₂ e₂, r₁.1 = some (st₁, f₁, e₁) → r₂.1 = some (st₂, f₂, e₂) → f₁ = f₂) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inl .inA))), jLeafSalt cs₁ ⟨.inl .inA, p⟩ = jLeafSalt cs₂ ⟨.inl .inA, p⟩ →
      (jIncFixedProg Lq hL20 cs₁ C s₁ treeTok active bf₁).ptAt H vv jInBase (jTreeBase (.inl .inA) + p.val) =
      (jIncFixedProg Lq hL20 cs₂ C s₂ treeTok active bf₂).ptAt H vv jInBase (jTreeBase (.inl .inA) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inl (.segM ⟨0, by decide⟩)))),
      jLeafSalt cs₁ ⟨.inl (.segM ⟨0, by decide⟩), p⟩ = jLeafSalt cs₂ ⟨.inl (.segM ⟨0, by decide⟩), p⟩ →
      (jIncFixedProg Lq hL20 cs₁ C s₁ treeTok active bf₁).ptAt H vv jInBase (jTreeBase (.inl (.segM ⟨0, by decide⟩)) + p.val) =
      (jIncFixedProg Lq hL20 cs₂ C s₂ treeTok active bf₂).ptAt H vv jInBase (jTreeBase (.inl (.segM ⟨0, by decide⟩)) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inl .inH))), jLeafSalt cs₁ ⟨.inl .inH, p⟩ = jLeafSalt cs₂ ⟨.inl .inH, p⟩ →
      (jIncFixedProg Lq hL20 cs₁ C s₁ treeTok active bf₁).ptAt H vv jInBase (jTreeBase (.inl .inH) + p.val) =
      (jIncFixedProg Lq hL20 cs₂ C s₂ treeTok active bf₂).ptAt H vv jInBase (jTreeBase (.inl .inH) + p.val)) := by
  dsimp only
  obtain ⟨P0, hP0⟩ : ∃ P, P = dInstStatic cfg ver := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = shieldConfigR lrV2 P0 := ⟨_, rfl⟩
  rw [← hP0, ← hC]
  have hInStg : ∀ cx, StgSame (C.input.bp cx) jIncP0 := by rw [hC]; exact shieldConfigR_inc_stgSame P0
  have hShape := jIncFixedProg_res_shape_indep hL20 cfg ver ver cs₁ cs₂ hs₁ hs₂ treeTok treeTok active
    hbfS H vv jInBase
  dsimp only at hShape; rw [← hP0, ← hC] at hShape
  have hBindEq : jIncBindProg Lq hL20 C bf₁ = jIncBindProg Lq hL20 C bf₂ := by
    unfold jIncBindProg; rw [hbf.2.2.2.1, hbf.2.1, hbf.2.2.2.2.2.2.1]
  obtain ⟨rBind, hrBind⟩ : ∃ x, x = (jIncBindProg Lq hL20 C bf₂).res H vv jInBase := ⟨_, rfl⟩
  set bAM := jInBase + 4
  obtain ⟨rAM, hrAM₁⟩ : ∃ x, x = (jIncAMHeadProg Lq hL20 cs₁ (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s₁ rBind.2).res H vv bAM := ⟨_, rfl⟩
  have hrAM₂ : rAM = (jIncAMHeadProg Lq hL20 cs₂ (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s₂ rBind.2).res H vv bAM := by
    rw [hrAM₁]; unfold jIncAMHeadProg
    rw [PProg.res_andThen H vv _ _ (treePtLen (.inl .inA)) bAM (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl .inA) _),
        PProg.res_andThen H vv _ _ (treePtLen (.inl .inA)) bAM (commitTableFixedProg_ptLen Lq hL20 cs₂ (.inl .inA) _),
        commitTableFixedProg_res, commitTableFixedProg_res,
        PProg.res_andThen H vv _ _ (treePtLen (.inl (.segM ⟨0, by decide⟩))) _ (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl (.segM ⟨0, by decide⟩)) _),
        PProg.res_andThen H vv _ _ (treePtLen (.inl (.segM ⟨0, by decide⟩))) _ (commitTableFixedProg_ptLen Lq hL20 cs₂ (.inl (.segM ⟨0, by decide⟩)) _),
        commitTableFixedProg_res, commitTableFixedProg_res]
  set bSl := bAM + jIncAMHeadLen (.inl .inA) (.inl (.segM ⟨0, by decide⟩))
  set slAct := active && decide (bf₂.cursor = .inC ∧ bf₂.root = none ∧ bf₂.transcript.key.isSome = true) &&
    !incAlphaBad (incCtx C.input.pub rAM.2.2.1)
  have hActEq : (active && decide (bf₁.cursor = .inC ∧ bf₁.root = none ∧ bf₁.transcript.key.isSome = true) &&
      !incAlphaBad (incCtx C.input.pub rAM.2.2.1)) = slAct := by
    rw [hbf.1, hbf.2.2.1, hbf.2.2.2.1]
  obtain ⟨rSl, hrSl₁⟩ : ∃ x, x = (jIncSlotsProg Lq hL20 cs₁ (.inl .inH) C s₁ bf₁ slAct rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2).res H vv bSl := ⟨_, rfl⟩
  have hrSl₂ : rSl = (jIncSlotsProg Lq hL20 cs₂ (.inl .inH) C s₂ bf₂ slAct rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2).res H vv bSl := by
    rw [hrSl₁]; unfold jIncSlotsProg
    rw [PProg.res_andThen H vv _ _ (treePtLen (.inl .inH)) bSl (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl .inH) _),
        PProg.res_andThen H vv _ _ (treePtLen (.inl .inH)) bSl (commitTableFixedProg_ptLen Lq hL20 cs₂ (.inl .inH) _),
        commitTableFixedProg_res, commitTableFixedProg_res,
        algorithmsR_inSlot_eq C hData, hbf.2.2.2.2.2.2.2.1, hbf.2.2.2.2.1, hbf.2.2.2.2.2.1]
  set bOpen := bSl + jIncSlotsLen (.inl .inH)
  have hbOpenEq : bOpen = jInOpenBase := rfl
  set cur1 : SlotCursor := match rSl.2.2.1 with
    | some (_, cur') => cur'
    | none => { slotStart rSl.2.1 bf₂.owner.pairs bf₂.joint.census with tr := rSl.2.2.2 }
  have hdA : jTreeDepth (.inl .inA) = 14 := rfl
  have hdM : jTreeDepth (.inl (.segM ⟨0, by decide⟩)) = 12 := rfl
  have hdH : jTreeDepth (.inl .inH) = 14 := rfl
  let tA : MerkleLevels 14 := cast (congrArg MerkleLevels hdA) rAM.1
  let tM : MerkleLevels 12 := cast (congrArg MerkleLevels hdM) rAM.2.1
  let tH : MerkleLevels 14 := cast (congrArg MerkleLevels hdH) rSl.1
  obtain ⟨rMAH₁, hrMAH₁⟩ : ∃ x, x = (openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
      (QLInC.geoA C.input) (QLInC.geoH C.input) s₁.input.m s₁.input.a (s₁.input.h rAM.2.2.1)
      tM tA tH C.input.lay.nFunctionals false C.input.lay.logupSumClaim rSl.2.2.1.isSome cur1).res H vv bOpen := ⟨_, rfl⟩
  obtain ⟨rMAH₂, hrMAH₂⟩ : ∃ x, x = (openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
      (QLInC.geoA C.input) (QLInC.geoH C.input) s₂.input.m s₂.input.a (s₂.input.h rAM.2.2.1)
      tM tA tH C.input.lay.nFunctionals false C.input.lay.logupSumClaim rSl.2.2.1.isSome cur1).res H vv bOpen := ⟨_, rfl⟩
  have hMAHs := openMAHFixedProg_saltInv Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
    (QLInC.geoA C.input) (QLInC.geoH C.input) hData.2.2.2.2.2.2.1.2.1 hData.2.2.2.2.2.2.1.1
    (hData.2.2.2.2.2.2.1.2.2 rAM.2.2.1) tM tA tH C.input.lay.nFunctionals false
    C.input.lay.logupSumClaim rSl.2.2.1.isSome cur1 H vv bOpen
  dsimp only at hMAHs; rw [← hrMAH₁, ← hrMAH₂] at hMAHs
  have hMAHtr : rMAH₁.2 = rMAH₂.2 := hMAHs.1
  have hMAHis : rMAH₁.1.isSome = rMAH₂.1.isSome := hMAHs.2.1
  set bTok := bOpen + 338
  have hMAHlen : openMAHFixedLen 4 3 41 3 4 76 4 shdP_stgPrm.nQ = 338 := by decide
  obtain ⟨rTok₁, hrTok₁⟩ : ∃ x, x = (openingAuditFixedProg Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1
      shdP_epOpenGeom s₁.token treeTok (rSl.2.2.1.isSome && rMAH₂.1.isSome)
      (tokenEpHdrOk cur1.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN)
      cur1.acc.claims.inp rMAH₂.2).res H vv bTok := ⟨_, rfl⟩
  obtain ⟨rTok₂, hrTok₂⟩ : ∃ x, x = (openingAuditFixedProg Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1
      shdP_epOpenGeom s₂.token treeTok (rSl.2.2.1.isSome && rMAH₂.1.isSome)
      (tokenEpHdrOk cur1.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN)
      cur1.acc.claims.inp rMAH₂.2).res H vv bTok := ⟨_, rfl⟩
  have hToks := openingAuditFixedProg_saltInv Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1
    shdP_epOpenGeom hData.2.2.2.2.2.1 treeTok (rSl.2.2.1.isSome && rMAH₂.1.isSome)
    (tokenEpHdrOk cur1.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN)
    cur1.acc.claims.inp rMAH₂.2 H vv bTok
  dsimp only at hToks; rw [← hrTok₁, ← hrTok₂] at hToks
  have hTokTr : rTok₁.2 = rTok₂.2 := hToks.2.1
  set bPos := bTok + openingAuditFixedLen 1 6 1 shdP_epPrm.nQ
  obtain ⟨endTag, hendTag⟩ : ∃ x, x = (posTagKeyed Lq (by omega) JTrTag.stage.key rTok₂.2).res H vv bPos := ⟨_, rfl⟩
  have hRes₁ : (jIncFixedProg Lq hL20 cs₁ C s₁ treeTok active bf₁).res H vv jInBase =
      jIncAssemble C bf₁ rBind.2 rBind.1 endTag rSl.2.1 rSl.2.2.1 rMAH₁.1 rTok₁.1 rTok₂.2 := by
    change (jIncFixedProgGen Lq hL20 cs₁ (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) hdA hdM hdH C s₁ treeTok active bf₁).res H vv jInBase = _
    unfold jIncFixedProgGen; rw [hBindEq]
    rw [res_andThen_of H vv (jIncBindProg_ptLen Lq hL20 C bf₂) hrBind.symm,
        res_andThen_of H vv (jIncAMHeadProg_ptLen Lq hL20 cs₁ (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s₁ rBind.2) hrAM₁.symm,
        hActEq,
        res_andThen_of H vv (jIncSlotsProg_ptLen Lq hL20 cs₁ (.inl .inH) C hInStg s₁ bf₁ slAct _ _ _ _) hrSl₁.symm]
    unfold jIncOpenEndProg; dsimp only
    rw [hbf.2.2.2.2.1, hbf.2.2.2.2.2.1]
    change ((openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
        (QLInC.geoA C.input) (QLInC.geoH C.input) s₁.input.m s₁.input.a (s₁.input.h rAM.2.2.1)
        tM tA tH C.input.lay.nFunctionals false C.input.lay.logupSumClaim rSl.2.2.1.isSome cur1).andThen fun rMAH =>
      (openingAuditFixedProg Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1
        shdP_epOpenGeom s₁.token treeTok (rSl.2.2.1.isSome && rMAH.1.isSome)
        (tokenEpHdrOk cur1.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN)
        cur1.acc.claims.inp rMAH.2).andThen fun rTok =>
      (posTagKeyed Lq (by omega) JTrTag.stage.key rTok.2).andThen fun endTag =>
        .ret (jIncAssemble C bf₁ rBind.2 rBind.1 endTag rSl.2.1 rSl.2.2.1 rMAH.1 rTok.1 rTok.2)).res H vv bOpen = _
    have hMpt := openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
      (QLInC.geoA C.input) (QLInC.geoH C.input) s₁.input.m s₁.input.a (s₁.input.h rAM.2.2.1)
      tM tA tH C.input.lay.nFunctionals false C.input.lay.logupSumClaim rSl.2.2.1.isSome cur1
    rw [hMAHlen] at hMpt
    rw [res_andThen_of H vv hMpt hrMAH₁.symm, hMAHis, hMAHtr,
        res_andThen_of H vv (openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1 _ _ _ _ _ _ _) hrTok₁.symm,
        hTokTr,
        res_andThen_of H vv (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key rTok₂.2) hendTag.symm]
    rfl
  have hRes₂ : (jIncFixedProg Lq hL20 cs₂ C s₂ treeTok active bf₂).res H vv jInBase =
      jIncAssemble C bf₂ rBind.2 rBind.1 endTag rSl.2.1 rSl.2.2.1 rMAH₂.1 rTok₂.1 rTok₂.2 := by
    change (jIncFixedProgGen Lq hL20 cs₂ (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) hdA hdM hdH C s₂ treeTok active bf₂).res H vv jInBase = _
    unfold jIncFixedProgGen
    rw [res_andThen_of H vv (jIncBindProg_ptLen Lq hL20 C bf₂) hrBind.symm,
        res_andThen_of H vv (jIncAMHeadProg_ptLen Lq hL20 cs₂ (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s₂ rBind.2) hrAM₂.symm,
        res_andThen_of H vv (jIncSlotsProg_ptLen Lq hL20 cs₂ (.inl .inH) C hInStg s₂ bf₂ slAct _ _ _ _) hrSl₂.symm]
    unfold jIncOpenEndProg; dsimp only
    change ((openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
        (QLInC.geoA C.input) (QLInC.geoH C.input) s₂.input.m s₂.input.a (s₂.input.h rAM.2.2.1)
        tM tA tH C.input.lay.nFunctionals false C.input.lay.logupSumClaim rSl.2.2.1.isSome cur1).andThen fun rMAH =>
      (openingAuditFixedProg Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1
        shdP_epOpenGeom s₂.token treeTok (rSl.2.2.1.isSome && rMAH.1.isSome)
        (tokenEpHdrOk cur1.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN)
        cur1.acc.claims.inp rMAH.2).andThen fun rTok =>
      (posTagKeyed Lq (by omega) JTrTag.stage.key rTok.2).andThen fun endTag =>
        .ret (jIncAssemble C bf₂ rBind.2 rBind.1 endTag rSl.2.1 rSl.2.2.1 rMAH.1 rTok.1 rTok.2)).res H vv bOpen = _
    have hMpt := openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
      (QLInC.geoA C.input) (QLInC.geoH C.input) s₂.input.m s₂.input.a (s₂.input.h rAM.2.2.1)
      tM tA tH C.input.lay.nFunctionals false C.input.lay.logupSumClaim rSl.2.2.1.isSome cur1
    rw [hMAHlen] at hMpt
    rw [res_andThen_of H vv hMpt hrMAH₂.symm,
        res_andThen_of H vv (openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1 _ _ _ _ _ _ _) hrTok₂.symm,
        res_andThen_of H vv (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key rTok₂.2) hendTag.symm]
    rfl
  have hAssem := jIncAssemble_dataEq C hbf rBind.2 rBind.1 endTag rSl.2.1 rSl.2.2.1 rMAH₁.1 rMAH₂.1 rTok₁.1 rTok₂.1 rTok₂.2
  dsimp only at hAssem
  refine ⟨by rw [hRes₁, hRes₂]; exact hAssem.1, hShape.2.2.2.1,
    fun st₁ f₁ e₁ st₂ f₂ e₂ h₁ h₂ => by
      have hsh := (hShape.2.2.2.2 st₁ f₁ e₁ st₂ f₂ e₂ h₁ h₂).1
      rw [hRes₁] at h₁; rw [hRes₂] at h₂
      have hd := hAssem.2.1 st₁ f₁ e₁ st₂ f₂ e₂ h₁ h₂
      exact ⟨hd.1, hsh, hd.2⟩,
    fun hsM hsA hsH hsT st₁ f₁ e₁ st₂ f₂ e₂ h₁ h₂ => by
      rw [hRes₁] at h₁; rw [hRes₂] at h₂
      have heMAH : rMAH₁ = rMAH₂ := hMAHs.2.2
        (fun p hp => hsM p (by unfold jOpenedCols; dsimp only; exact hp))
        (fun p hp => hsA p (by unfold jOpenedCols; dsimp only; exact hp))
        (fun p hp => hsH rAM.2.2.1 p (by unfold jOpenedCols; dsimp only; exact hp))
      have heTok : rTok₁ = rTok₂ := hToks.2.2 (fun p hp => hsT p (by unfold jOpenedCols; dsimp only; exact hp))
      exact (hAssem.2.2 (congrArg Prod.fst heMAH) (congrArg Prod.fst heTok)).2 st₁ f₁ e₁ st₂ f₂ e₂ h₁ h₂,
    fun p hsp => ?_, fun p hsp => ?_, fun p hsp => ?_⟩
  · -- inA
    have hpLt : p.val < treePtLen (.inl .inA) := by have := p.isLt; unfold treePtLen; omega
    have hltAM : bAM + p.val < bAM + jIncAMHeadLen (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) := by
      unfold jIncAMHeadLen; omega
    show (jIncFixedProg Lq hL20 cs₁ C s₁ treeTok active bf₁).ptAt H vv jInBase (bAM + p.val) =
         (jIncFixedProg Lq hL20 cs₂ C s₂ treeTok active bf₂).ptAt H vv jInBase (bAM + p.val)
    unfold jIncFixedProg jIncFixedProgGen; rw [hBindEq]
    rw [ptAt_andThen_right_of H vv (jIncBindProg_ptLen Lq hL20 C bf₂) rfl (by omega) hrBind,
        ptAt_andThen_right_of H vv (jIncBindProg_ptLen Lq hL20 C bf₂) rfl (by omega) hrBind,
        ptAt_andThen_of_lt H vv (jIncAMHeadProg_ptLen Lq hL20 cs₁ (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s₁ rBind.2) (by omega) hltAM,
        ptAt_andThen_of_lt H vv (jIncAMHeadProg_ptLen Lq hL20 cs₂ (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s₂ rBind.2) (by omega) hltAM]
    unfold jIncAMHeadProg
    rw [ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl .inA) _) (by omega) (by omega),
        ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs₂ (.inl .inA) _) (by omega) (by omega)]
    exact commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs₂ (.inl .inA) s₁.input.a s₂.input.a H vv bAM (bAM + p.val)
      fun q hq => by have : q = p := Fin.ext (by omega); subst this; exact ⟨by rw [hData.2.2.2.2.2.2.1.1.2], hsp⟩
  · -- segM 0
    have hpLt : p.val < treePtLen (.inl (.segM ⟨0, by decide⟩)) := by have := p.isLt; unfold treePtLen; omega
    have hBase : jTreeBase (.inl (.segM ⟨0, by decide⟩)) = bAM + treePtLen (.inl .inA) := rfl
    have hltAM : bAM + treePtLen (.inl .inA) + p.val < bAM + jIncAMHeadLen (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) := by
      unfold jIncAMHeadLen; omega
    rw [hBase]
    unfold jIncFixedProg jIncFixedProgGen; rw [hBindEq]
    rw [ptAt_andThen_right_of H vv (jIncBindProg_ptLen Lq hL20 C bf₂) rfl (by omega) hrBind,
        ptAt_andThen_right_of H vv (jIncBindProg_ptLen Lq hL20 C bf₂) rfl (by omega) hrBind,
        ptAt_andThen_of_lt H vv (jIncAMHeadProg_ptLen Lq hL20 cs₁ (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s₁ rBind.2) (by omega) hltAM,
        ptAt_andThen_of_lt H vv (jIncAMHeadProg_ptLen Lq hL20 cs₂ (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s₂ rBind.2) (by omega) hltAM]
    unfold jIncAMHeadProg
    rw [ptAt_andThen_right_of H vv (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl .inA) _) rfl (by omega)
          (commitTableFixedProg_res Lq hL20 cs₁ (.inl .inA) s₁.input.a H vv bAM).symm,
        ptAt_andThen_right_of H vv (commitTableFixedProg_ptLen Lq hL20 cs₂ (.inl .inA) _) rfl (by omega)
          (commitTableFixedProg_res Lq hL20 cs₂ (.inl .inA) s₂.input.a H vv bAM).symm,
        ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl (.segM ⟨0, by decide⟩)) _) (by omega) (by omega),
        ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs₂ (.inl (.segM ⟨0, by decide⟩)) _) (by omega) (by omega)]
    exact commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs₂ (.inl (.segM ⟨0, by decide⟩)) _ _ H vv
      (bAM + treePtLen (.inl .inA)) (bAM + treePtLen (.inl .inA) + p.val)
      fun q hq => by
        have : q = p := Fin.ext (by omega); subst this
        exact ⟨by rw [(mTab_dataEq 4 (cosetPt (rootFp 12)) hData.2.2.2.2.2.2.1.2.1).2], hsp⟩
  · -- inH
    have hpLt : p.val < treePtLen (.inl .inH) := by have := p.isLt; unfold treePtLen; omega
    have hBase : jTreeBase (.inl .inH) = bSl := rfl
    have hltSl : bSl + p.val < bSl + jIncSlotsLen (.inl .inH) := by unfold jIncSlotsLen; omega
    rw [hBase]
    unfold jIncFixedProg jIncFixedProgGen; rw [hBindEq]
    rw [ptAt_andThen_right_of H vv (jIncBindProg_ptLen Lq hL20 C bf₂) rfl (by unfold bSl; omega) hrBind,
        ptAt_andThen_right_of H vv (jIncBindProg_ptLen Lq hL20 C bf₂) rfl (by unfold bSl; omega) hrBind,
        ptAt_andThen_right_of H vv (jIncAMHeadProg_ptLen Lq hL20 cs₁ (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s₁ rBind.2) rfl (by omega) hrAM₁,
        ptAt_andThen_right_of H vv (jIncAMHeadProg_ptLen Lq hL20 cs₂ (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s₂ rBind.2) rfl (by omega) hrAM₂,
        hActEq,
        ptAt_andThen_of_lt H vv (jIncSlotsProg_ptLen Lq hL20 cs₁ (.inl .inH) C hInStg s₁ bf₁ slAct _ _ _ _) (by omega) hltSl,
        ptAt_andThen_of_lt H vv (jIncSlotsProg_ptLen Lq hL20 cs₂ (.inl .inH) C hInStg s₂ bf₂ slAct _ _ _ _) (by omega) hltSl]
    unfold jIncSlotsProg
    rw [ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl .inH) _) (by omega) (by omega),
        ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs₂ (.inl .inH) _) (by omega) (by omega)]
    exact commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs₂ (.inl .inH) (s₁.input.h rAM.2.2.1) (s₂.input.h rAM.2.2.1) H vv bSl (bSl + p.val)
      fun q hq => by have : q = p := Fin.ext (by omega); subst this; exact ⟨by rw [(hData.2.2.2.2.2.2.1.2.2 rAM.2.2.1).2], hsp⟩

private theorem jBlkAssemble_dataEq (C : NativeConfig) (k : Fin blocks) (blkAct : Bool)
    {bf₁ bf₂ : WireRun.RunState Committed} (hbf : RunStateDataEq bf₁ bf₂)
    (ws endTag ar hr mr : Dig) (rSl : Option (List SlotProof × SlotCursor))
    (mo₁ mo₂ : Block.MaskOpening) (tb₁ tb₂ : List UInt8) (trEnd : Tr) :
    let o₁ := jBlkAssemble C k blkAct bf₁ ws endTag ar hr mr rSl mo₁ tb₁ trEnd
    let o₂ := jBlkAssemble C k blkAct bf₂ ws endTag ar hr mr rSl mo₂ tb₂ trEnd
    o₁.2 = o₂.2 ∧
    (∀ st₁ f₁ e₁ st₂ f₂ e₂, o₁.1 = some (st₁, f₁, e₁) → o₂.1 = some (st₂, f₂, e₂) →
      RunStateDataEq st₁ st₂ ∧ e₁ = e₂) ∧
    (mo₁ = mo₂ → tb₁ = tb₂ →
      o₁.1.isSome = o₂.1.isSome ∧
      ∀ st₁ f₁ e₁ st₂ f₂ e₂, o₁.1 = some (st₁, f₁, e₁) → o₂.1 = some (st₂, f₂, e₂) → f₁ = f₂) := by
  dsimp only
  have h1 : ∀ bf mo tb, (jBlkAssemble C k blkAct bf ws endTag ar hr mr rSl mo tb trEnd).2 = trEnd := fun bf mo tb => by
    unfold jBlkAssemble; cases rSl with | none => rfl | some _ =>
      dsimp only
      split_ifs
      · cases encodeBlockJPure _ _ _ _ _ _ _ <;> rfl
      · rfl
  refine ⟨by rw [h1, h1], fun st₁ f₁ e₁ st₂ f₂ e₂ h₁ h₂ => ?_, fun hmo htb => ?_⟩
  · unfold jBlkAssemble at h₁ h₂
    cases rSl with | none => cases h₁ | some p =>
    dsimp only at h₁ h₂
    split_ifs at h₁ with hc1
    split_ifs at h₂
    cases he1 : encodeBlockJPure (C.middle k).geom true k ⟨ar, hr, mr, p.1, mo₁, tb₁⟩ bf₁.binding ws endTag with
    | error _ => rw [he1] at h₁; cases h₁
    | ok fr1 =>
      rw [he1] at h₁
      cases he2 : encodeBlockJPure (C.middle k).geom true k ⟨ar, hr, mr, p.1, mo₂, tb₂⟩ bf₂.binding ws endTag with
      | error _ => rw [he2] at h₂; cases h₂
      | ok fr2 =>
        rw [he2] at h₂
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₁)
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₂)
        exact ⟨⟨rfl, hbf.2.1, hbf.2.2.1, rfl, rfl, rfl, hbf.2.2.2.2.2.2.1,
          hbf.2.2.2.2.2.2.2.1, hbf.2.2.2.2.2.2.2.2.1, hbf.2.2.2.2.2.2.2.2.2⟩, rfl⟩
  · subst hmo htb
    unfold jBlkAssemble; rw [hbf.2.1]
    cases rSl with
    | none => exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
    | some p =>
      dsimp only
      split_ifs with hc
      · cases encodeBlockJPure (C.middle k).geom true k ⟨ar, hr, mr, p.1, mo₁, tb₁⟩ bf₂.binding ws endTag with
        | error _ => exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
        | ok fr =>
          refine ⟨rfl, fun _ _ _ _ _ _ h₁ h₂ => ?_⟩
          obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Option.some.inj h₁)
          obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Option.some.inj h₂)
          rfl
      · exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩

private theorem jBlkFixedProg_saltInv {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R) (ver : ℕ)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {s₁ s₂ : NativeSample} (hData : SampleDataEq s₁ s₂) (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (k : Fin blocks) (active : Bool)
    {bf₁ bf₂ : WireRun.RunState Committed} (hbf : RunStateDataEq bf₁ bf₂) (hbfS : RunStateShapeEq bf₁ bf₂) (ws : Dig)
    (H : QB Lq → Dig) (vv : ℕ → Dig) :
    let P0 := dInstStatic cfg ver
    let C := shieldConfigR lrV2 P0
    let bad := shieldBad P0
    let bK := jBlkBase + jBlkLen * k.val
    let segK : Fin 28 := ⟨k.val + 1, by have := k.isLt; unfold blocks at this; omega⟩
    let r₁ := (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k active bf₁ ws).res H vv bK
    let r₂ := (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k active bf₂ ws).res H vv bK
    r₁.2 = r₂.2 ∧ r₁.1.isSome = r₂.1.isSome ∧
    (∀ st₁ f₁ e₁ st₂ f₂ e₂, r₁.1 = some (st₁, f₁, e₁) → r₂.1 = some (st₂, f₂, e₂) →
      RunStateDataEq st₁ st₂ ∧ RunStateShapeEq st₁ st₂ ∧ e₁ = e₂) ∧
    ((∀ p ∈ jOpenedCols vv (.inl (.segM segK)), (s₁.middle k).mask.salts p = (s₂.middle k).mask.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr (.blkA k)), (s₁.middle k).aSalt p = (s₂.middle k).aSalt p) →
     (∀ p ∈ jOpenedCols vv (.inr (.blkH k)), (s₁.middle k).hSalt p = (s₂.middle k).hSalt p) →
     (∀ p ∈ jOpenedCols vv (.inr (.blkW2 k)), (s₁.middle k).tower.firstSwitch.salts p = (s₂.middle k).tower.firstSwitch.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr (.blkW3 k)), (s₁.middle k).tower.secondSwitch.salts p = (s₂.middle k).tower.secondSwitch.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr (.blkW4 k)), (s₁.middle k).tower.thirdSwitch.salts p = (s₂.middle k).tower.thirdSwitch.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr (.blkBaseMask k)), (s₁.middle k).tower.base.salts p = (s₂.middle k).tower.base.salts p) →
     ∀ st₁ f₁ e₁ st₂ f₂ e₂, r₁.1 = some (st₁, f₁, e₁) → r₂.1 = some (st₂, f₂, e₂) → f₁ = f₂) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr (.blkA k)))), jLeafSalt cs₁ ⟨.inr (.blkA k), p⟩ = jLeafSalt cs₂ ⟨.inr (.blkA k), p⟩ →
      (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k active bf₁ ws).ptAt H vv bK (jTreeBase (.inr (.blkA k)) + p.val) =
      (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k active bf₂ ws).ptAt H vv bK (jTreeBase (.inr (.blkA k)) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inl (.segM segK)))), jLeafSalt cs₁ ⟨.inl (.segM segK), p⟩ = jLeafSalt cs₂ ⟨.inl (.segM segK), p⟩ →
      (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k active bf₁ ws).ptAt H vv bK (jTreeBase (.inl (.segM segK)) + p.val) =
      (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k active bf₂ ws).ptAt H vv bK (jTreeBase (.inl (.segM segK)) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr (.blkH k)))), jLeafSalt cs₁ ⟨.inr (.blkH k), p⟩ = jLeafSalt cs₂ ⟨.inr (.blkH k), p⟩ →
      (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k active bf₁ ws).ptAt H vv bK (jTreeBase (.inr (.blkH k)) + p.val) =
      (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k active bf₂ ws).ptAt H vv bK (jTreeBase (.inr (.blkH k)) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr (.blkW2 k)))), jLeafSalt cs₁ ⟨.inr (.blkW2 k), p⟩ = jLeafSalt cs₂ ⟨.inr (.blkW2 k), p⟩ →
      (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k active bf₁ ws).ptAt H vv bK (jTreeBase (.inr (.blkW2 k)) + p.val) =
      (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k active bf₂ ws).ptAt H vv bK (jTreeBase (.inr (.blkW2 k)) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr (.blkW3 k)))), jLeafSalt cs₁ ⟨.inr (.blkW3 k), p⟩ = jLeafSalt cs₂ ⟨.inr (.blkW3 k), p⟩ →
      (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k active bf₁ ws).ptAt H vv bK (jTreeBase (.inr (.blkW3 k)) + p.val) =
      (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k active bf₂ ws).ptAt H vv bK (jTreeBase (.inr (.blkW3 k)) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr (.blkW4 k)))), jLeafSalt cs₁ ⟨.inr (.blkW4 k), p⟩ = jLeafSalt cs₂ ⟨.inr (.blkW4 k), p⟩ →
      (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k active bf₁ ws).ptAt H vv bK (jTreeBase (.inr (.blkW4 k)) + p.val) =
      (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k active bf₂ ws).ptAt H vv bK (jTreeBase (.inr (.blkW4 k)) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr (.blkBaseMask k)))), jLeafSalt cs₁ ⟨.inr (.blkBaseMask k), p⟩ = jLeafSalt cs₂ ⟨.inr (.blkBaseMask k), p⟩ →
      (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k active bf₁ ws).ptAt H vv bK (jTreeBase (.inr (.blkBaseMask k)) + p.val) =
      (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k active bf₂ ws).ptAt H vv bK (jTreeBase (.inr (.blkBaseMask k)) + p.val)) := by
  dsimp only
  obtain ⟨P0, hP0⟩ : ∃ P, P = dInstStatic cfg ver := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = shieldConfigR lrV2 P0 := ⟨_, rfl⟩
  obtain ⟨bad, hBad⟩ : ∃ b, b = shieldBad P0 := ⟨_, rfl⟩
  rw [← hP0, ← hC, ← hBad]
  have hBlkStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP := by rw [hC]; exact shieldConfigR_blk_stgSame P0
  set bK := jBlkBase + jBlkLen * k.val
  set segK : Fin 28 := ⟨k.val + 1, by have := k.isLt; unfold blocks at this; omega⟩
  set tidA : JTreeId := .inr (.blkA k)
  set tidM : JTreeId := .inl (.segM segK)
  set tidH : JTreeId := .inr (.blkH k)
  have hShape := jBlkFixedProg_res_shape_indep hL20 cfg ver ver cs₁ cs₂ hs₁ hs₂ k active
    hbfS ws ws H vv bK
  dsimp only at hShape; rw [← hP0, ← hC, ← hBad] at hShape
  have hMid := hData.2.2.2.2.2.2.2.2 k
  have hSrcA : blkSrcA (s₁.middle k) = blkSrcA (s₂.middle k) := by
    unfold blkSrcA; rw [hMid.1, hMid.2.2.1]
  have hSrcH : ∀ bga, blkSrcH (s₁.middle k) bga = blkSrcH (s₂.middle k) bga := fun bga => by
    unfold blkSrcH; rw [hMid.2.1, hMid.2.2.2.1, hMid.2.2.2.2.1]
  -- Phase 1: `jBlkCommitAMProg`
  obtain ⟨rAM₁, hrAM₁⟩ : ∃ x, x = (jBlkCommitAMProg Lq hL20 cs₁ tidA tidM C s₁ k bf₁).res H vv bK := ⟨_, rfl⟩
  obtain ⟨rAM₂, hrAM₂⟩ : ∃ x, x = (jBlkCommitAMProg Lq hL20 cs₂ tidA tidM C s₂ k bf₂).res H vv bK := ⟨_, rfl⟩
  have hAM : rAM₁.1 = rAM₂.1 ∧ OracleDataEq rAM₁.2.1 rAM₂.2.1 ∧ rAM₁.2.2 = rAM₂.2.2 ∧
      rAM₁.2.1.salts = (s₁.middle k).aSalt ∧ rAM₂.2.1.salts = (s₂.middle k).aSalt := by
    rw [hrAM₁, hrAM₂]; unfold jBlkCommitAMProg; rw [hbf.2.2.2.1, hSrcA]
    have hpt1 := trAbsOpsFixedProg_ptLen Lq hL20 .stage bf₂.transcript (jStagePairs k.val (C.blockDigest k.val)) (jStagePairs_lab64 k.val _)
    rw [show (jStagePairs k.val (C.blockDigest k.val)).length = 2 from rfl] at hpt1
    obtain ⟨tS, htS⟩ : ∃ x, x = (trAbsOpsFixedProg Lq hL20 .stage bf₂.transcript (jStagePairs k.val (C.blockDigest k.val)) (jStagePairs_lab64 k.val _)).res H vv bK := ⟨_, rfl⟩
    rw [res_andThen_of H vv hpt1 htS.symm, res_andThen_of H vv hpt1 htS.symm,
        PProg.res_andThen H vv _ _ (treePtLen tidA) (bK + 2) (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tidA _ _ _ _),
        PProg.res_andThen H vv _ _ (treePtLen tidA) (bK + 2) (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tidA _ _ _ _),
        PProg.res_andThen H vv _ _ (treePtLen tidM) _ (commitTableFixedProg_ptLen Lq hL20 cs₁ tidM _),
        PProg.res_andThen H vv _ _ (treePtLen tidM) _ (commitTableFixedProg_ptLen Lq hL20 cs₂ tidM _),
        commitTowerTreeFixedProg_res, commitTowerTreeFixedProg_res, commitTableFixedProg_res, commitTableFixedProg_res]
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  -- Phase 2: `jBlkDrawHProg`
  set bDraw := bK + jBlkCommitAMLen tidA tidM
  obtain ⟨rH₁, hrH₁⟩ : ∃ x, x = (jBlkDrawHProg Lq hL20 cs₁ tidH s₁ k rAM₁.2.1.root rAM₁.2.2.getRoot rAM₁.1).res H vv bDraw := ⟨_, rfl⟩
  obtain ⟨rH₂, hrH₂⟩ : ∃ x, x = (jBlkDrawHProg Lq hL20 cs₂ tidH s₂ k rAM₂.2.1.root rAM₂.2.2.getRoot rAM₂.1).res H vv bDraw := ⟨_, rfl⟩
  have hH : rH₁.1 = rH₂.1 ∧ OracleDataEq rH₁.2.1 rH₂.2.1 ∧ rH₁.2.2 = rH₂.2.2 ∧
      rH₁.2.1.salts = (s₁.middle k).hSalt ∧ rH₂.2.1.salts = (s₂.middle k).hSalt := by
    rw [hrH₁, hrH₂, hAM.1, hAM.2.1.2.1, hAM.2.2.1]; unfold jBlkDrawHProg
    have hpt1 := trAbsOpsFixedProg_ptLen Lq hL20 .stage rAM₂.1 (jRootAPairs rAM₂.2.1.root rAM₂.2.2.getRoot) (jRootAPairs_lab64 _ _)
    rw [show (jRootAPairs rAM₂.2.1.root rAM₂.2.2.getRoot).length = 7 from rfl] at hpt1
    obtain ⟨tA, htA⟩ : ∃ x, x = (trAbsOpsFixedProg Lq hL20 .stage rAM₂.1 (jRootAPairs rAM₂.2.1.root rAM₂.2.2.getRoot) (jRootAPairs_lab64 _ _)).res H vv bDraw := ⟨_, rfl⟩
    rw [res_andThen_of H vv hpt1 htA.symm, res_andThen_of H vv hpt1 htA.symm]
    obtain ⟨rBga, hrBga⟩ : ∃ x, x = (trChallengeFp2VecKeyed Lq (by omega) JTrTag.stage.key 3 tA).res H vv (bDraw + 7) := ⟨_, rfl⟩
    rw [res_andThen_of H vv (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 3 tA) hrBga.symm,
        res_andThen_of H vv (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 3 tA) hrBga.symm,
        hSrcH (bgaOfList rBga.1)]
    obtain ⟨odH₁, hodH₁⟩ : ∃ x, x = (commitTowerTreeFixedProg Lq hL20 cs₁ tidH jBlkFirstGeo.h jBlkFirstGeo.uWords (blkSrcH (s₂.middle k) (bgaOfList rBga.1)) (s₁.middle k).hSalt).res H vv (bDraw + 7 + 3) := ⟨_, rfl⟩
    obtain ⟨odH₂, hodH₂⟩ : ∃ x, x = (commitTowerTreeFixedProg Lq hL20 cs₂ tidH jBlkFirstGeo.h jBlkFirstGeo.uWords (blkSrcH (s₂.middle k) (bgaOfList rBga.1)) (s₂.middle k).hSalt).res H vv (bDraw + 7 + 3) := ⟨_, rfl⟩
    have hodEq : OracleDataEq odH₁ odH₂ := by
      unfold OracleDataEq; rw [hodH₁, hodH₂, commitTowerTreeFixedProg_res, commitTowerTreeFixedProg_res]; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [res_andThen_of H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tidH _ _ _ _) hodH₁.symm,
        res_andThen_of H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tidH _ _ _ _) hodH₂.symm]
    have htrH : trAbsOpsFixedProg Lq hL20 .stage rBga.2 (jRootHPairs odH₁.root) (jRootHPairs_lab64 _) =
        trAbsOpsFixedProg Lq hL20 .stage rBga.2 (jRootHPairs odH₂.root) (jRootHPairs_lab64 _) :=
      trAbsOpsFixedProg_congr Lq hL20 .stage rBga.2 _ _ (by rw [hodEq.2.1])
    rw [htrH]
    have hptH := trAbsOpsFixedProg_ptLen Lq hL20 .stage rBga.2 (jRootHPairs odH₂.root) (jRootHPairs_lab64 _)
    obtain ⟨tH, htH⟩ : ∃ x, x = (trAbsOpsFixedProg Lq hL20 .stage rBga.2 (jRootHPairs odH₂.root) (jRootHPairs_lab64 _)).res H vv (bDraw + 7 + 3 + treePtLen tidH) := ⟨_, rfl⟩
    rw [res_andThen_of H vv hptH htH.symm, res_andThen_of H vv hptH htH.symm]
    dsimp only [PProg.res]
    exact ⟨rfl, hodEq, rfl, by rw [hodH₁, commitTowerTreeFixedProg_res], by rw [hodH₂, commitTowerTreeFixedProg_res]⟩
  -- Phase 3: `jBlkBodyProg`
  set bBody := bDraw + jBlkDrawHLen tidH
  have hbBodyEq : bBody = jBlkBodyBase k := rfl
  set blkAct := active && decide (bf₂.cursor = .block k ∧ bf₂.root = some bf₂.owner.sourceSeal.root) &&
    (BlockSources.packSource BlockSources.shieldA (s₂.middle k).a).isSome &&
    (BlockSources.packSource BlockSources.shieldH ((s₂.middle k).h rH₂.1)).isSome && !bad k rH₂.1
  have hBlkActEq : (active && decide (bf₁.cursor = .block k ∧ bf₁.root = some bf₁.owner.sourceSeal.root) &&
      (BlockSources.packSource BlockSources.shieldA (s₁.middle k).a).isSome &&
      (BlockSources.packSource BlockSources.shieldH ((s₁.middle k).h rH₁.1)).isSome && !bad k rH₁.1) = blkAct := by
    rw [hbf.1, hbf.2.2.1, hbf.2.2.2.2.2.2.1, hMid.1, hMid.2.1, hH.1]
  have hdM : jTreeDepth tidM = 12 := rfl
  obtain ⟨rB₁, hrB₁⟩ : ∃ x, x = (jBlkBodyProg Lq hL20 C s₁ k bf₁ blkAct rH₁.1 (cast (congrArg MerkleLevels hdM) rAM₁.2.2) rH₁.2.2).res H vv bBody := ⟨_, rfl⟩
  obtain ⟨rB₂, hrB₂⟩ : ∃ x, x = (jBlkBodyProg Lq hL20 C s₂ k bf₂ blkAct rH₂.1 (cast (congrArg MerkleLevels hdM) rAM₂.2.2) rH₂.2.2).res H vv bBody := ⟨_, rfl⟩
  have hB : rB₁.1 = rB₂.1 ∧ rB₁.2.2 = rB₂.2.2 ∧
      ((∀ p ∈ jOpenedCols vv (.inl (.segM segK)), (s₁.middle k).mask.salts p = (s₂.middle k).mask.salts p) → rB₁ = rB₂) := by
    rw [hrB₁, hrB₂, hH.1, hAM.2.2.1, hH.2.2.1]
    unfold jBlkBodyProg
    rw [algorithmsR_blockSlot_eq C k hData, hbf.2.2.2.2.2.2.2.1, hbf.2.2.2.2.1, hbf.2.2.2.2.2.1]
    have hSlLen : slotsFixedLen (C.middle k) 0 23 = 1258 := by
      rw [slotsFixedLen_of_stgSame (hBlkStg k)]; exact slotsFixedLen_cBlkP
    have hSlPt : (ownedSlotsFixedProg Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN) (ZK60.J.Blk.selected k.val)
        ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₂ k) bf₂.owner.sourceSeal.prepared (.block k.val)
        rH₂.1.1 rH₂.1.2.1 rH₂.1.2.2 23 blkAct 0 ⟨[], {}, [], rH₂.2.2, bf₂.owner.pairs, bf₂.joint.census⟩).PtLen 1258 :=
      hSlLen ▸ ownedSlotsFixedProg_ptLen Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN) (ZK60.J.Blk.selected k.val)
        ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₂ k) bf₂.owner.sourceSeal.prepared (.block k.val)
        rH₂.1.1 rH₂.1.2.1 rH₂.1.2.2 23 blkAct 0 ⟨[], {}, [], rH₂.2.2, bf₂.owner.pairs, bf₂.joint.census⟩
    obtain ⟨rSl, hrSl⟩ : ∃ x, x = (ownedSlotsFixedProg Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN) (ZK60.J.Blk.selected k.val)
      ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s₂ k) bf₂.owner.sourceSeal.prepared (.block k.val)
      rH₂.1.1 rH₂.1.2.1 rH₂.1.2.2 23 blkAct 0 ⟨[], {}, [], rH₂.2.2, bf₂.owner.pairs, bf₂.joint.census⟩).res H vv bBody := ⟨_, rfl⟩
    rw [res_andThen_of H vv hSlPt hrSl.symm, res_andThen_of H vv hSlPt hrSl.symm]
    dsimp only
    have hMaskStep : ∀ (act : Bool) (cur : SlotCursor),
        let q₁ := ((zkBMaskFixedProg Lq hL20 JTrTag.stage.key shdP_U shdP_hbij act (s₁.middle k).mask
          23 (cast (congrArg MerkleLevels hdM) rAM₂.2.2) (cur.acc.fs ++ cur.acc.hostFs) cur.tr).andThen fun rMask =>
          PProg.ret (rSl.1, rMask.1, rMask.2)).res H vv (bBody + 1258)
        let q₂ := ((zkBMaskFixedProg Lq hL20 JTrTag.stage.key shdP_U shdP_hbij act (s₂.middle k).mask
          23 (cast (congrArg MerkleLevels hdM) rAM₂.2.2) (cur.acc.fs ++ cur.acc.hostFs) cur.tr).andThen fun rMask =>
          PProg.ret (rSl.1, rMask.1, rMask.2)).res H vv (bBody + 1258)
        q₁.1 = q₂.1 ∧ q₁.2.2 = q₂.2.2 ∧
          ((∀ p ∈ jOpenedCols vv (.inl (.segM segK)), (s₁.middle k).mask.salts p = (s₂.middle k).mask.salts p) → q₁ = q₂) := by
      intro act cur
      dsimp only
      obtain ⟨rM₁, hrM₁⟩ : ∃ x : Block.MaskOpening × Tr, x = (zkBMaskFixedProg Lq hL20 JTrTag.stage.key shdP_U shdP_hbij
        act (s₁.middle k).mask 23 (cast (congrArg MerkleLevels hdM) rAM₂.2.2) (cur.acc.fs ++ cur.acc.hostFs) cur.tr).res H vv (bBody + 1258) := ⟨_, rfl⟩
      obtain ⟨rM₂, hrM₂⟩ : ∃ x : Block.MaskOpening × Tr, x = (zkBMaskFixedProg Lq hL20 JTrTag.stage.key shdP_U shdP_hbij
        act (s₂.middle k).mask 23 (cast (congrArg MerkleLevels hdM) rAM₂.2.2) (cur.acc.fs ++ cur.acc.hostFs) cur.tr).res H vv (bBody + 1258) := ⟨_, rfl⟩
      have hMs := zkBMaskFixedProg_saltInv Lq hL20 JTrTag.stage.key shdP_U shdP_hbij
        act hMid.2.2.2.2.2.1 23 (cast (congrArg MerkleLevels hdM) rAM₂.2.2) (cur.acc.fs ++ cur.acc.hostFs) cur.tr H vv (bBody + 1258)
      dsimp only at hMs; rw [← hrM₁, ← hrM₂] at hMs
      rw [res_andThen_of H vv (zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key shdP_U shdP_hbij _ _ 23 _ _ _) hrM₁.symm,
          res_andThen_of H vv (zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key shdP_U shdP_hbij _ _ 23 _ _ _) hrM₂.symm]
      dsimp only [PProg.res]
      refine ⟨rfl, hMs.1, fun hsM => ?_⟩
      have hme := hMs.2 fun p hp => hsM p (by
        unfold jOpenedCols; dsimp only [segK]
        have h0 : k.val + 1 ≠ 0 := by omega
        have hle : k.val + 1 ≤ blocks := by have := k.isLt; change k.val < 26 at this; unfold blocks; omega
        rw [dite_eq_right h0, dite_eq_left hle]
        have hkEq : (⟨k.val + 1 - 1, by have := k.isLt; change k.val < 26 at this; change k.val + 1 - 1 < 26; omega⟩ : Fin blocks) = k :=
          Fin.ext (by dsimp only; omega)
        rw [hkEq]; exact hp)
      rw [hme]
    exact hMaskStep _ _
  -- Phase 4: `jBlkEndProg` (`blockTowerFixedProg` + `posTagKeyed`)
  set bTow := bBody + 1373
  set claims : BlockSrc := match rB₂.1 with
    | none => ⟨[], [], false⟩
    | some (_, cur') =>
      match OwnedBlock.openingInput BlockSources.mapShieldClaims cur'.acc.claims.a
          (cur'.acc.claims.h ++ [(C.middle k).logupSumClaim]) with
      | .ok (src0, _, _) => src0
      | .error _ => ⟨[], [], false⟩
  set ca₁ : Committed := ⟨blkSrcA (s₁.middle k), rAM₁.2.1⟩
  set ca₂ : Committed := ⟨blkSrcA (s₂.middle k), rAM₂.2.1⟩
  set ch₁ : Committed := ⟨blkSrcH (s₁.middle k) rH₁.1, rH₁.2.1⟩
  set ch₂ : Committed := ⟨blkSrcH (s₂.middle k) rH₂.1, rH₂.2.1⟩
  have hca : CommittedDataEq ca₁ ca₂ := ⟨hSrcA, hAM.2.1⟩
  have hch : CommittedDataEq ch₁ ch₂ := ⟨by dsimp only [ch₁, ch₂]; rw [hH.1, hSrcH], hH.2.1⟩
  have hTow := blockTowerFixedProg_saltInv Lq hL20 cs₁ cs₂ k hca hch claims rB₂.2.2 hMid.2.2.2.2.2.2 H vv
  dsimp only at hTow
  obtain ⟨rTow₁, hrTow₁⟩ : ∃ x, x = (blockTowerFixedProg Lq hL20 cs₁ k ca₁ ch₁ claims rB₂.2.2 (s₁.middle k).tower).res H vv bTow := ⟨_, rfl⟩
  obtain ⟨rTow₂, hrTow₂⟩ : ∃ x, x = (blockTowerFixedProg Lq hL20 cs₂ k ca₂ ch₂ claims rB₂.2.2 (s₂.middle k).tower).res H vv bTow := ⟨_, rfl⟩
  have hTowTr : rTow₁.2 = rTow₂.2 := by rw [hrTow₁, hrTow₂]; exact hTow.1
  obtain ⟨endTag, hendTag⟩ : ∃ x, x = (posTagKeyed Lq (by omega) JTrTag.stage.key rTow₂.2).res H vv (bTow + blkTowerLen k) := ⟨_, rfl⟩
  have hEnd₁ : (jBlkEndProg Lq hL20 cs₁ C s₁ k blkAct bf₁ ws ca₁ ch₁ rAM₁.2.2.getRoot rB₁.1 rB₁.2.1 rB₁.2.2).res H vv bTow =
      jBlkAssemble C k blkAct bf₁ ws endTag rAM₂.2.1.root rH₂.2.1.root rAM₂.2.2.getRoot rB₂.1 rB₁.2.1 rTow₁.1 rTow₂.2 := by
    rw [hB.1, hB.2.1, hAM.2.2.1]
    unfold jBlkEndProg; dsimp only
    change ((blockTowerFixedProg Lq hL20 cs₁ k ca₁ ch₁ claims rB₂.2.2 (s₁.middle k).tower).andThen _).res H vv bTow = _
    rw [res_andThen_of H vv (blockTowerFixedProg_ptLen_resIndepH hL20 cs₁ k _ _ _ _ _).1 hrTow₁.symm,
        hTowTr, res_andThen_of H vv (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key rTow₂.2) hendTag.symm]
    dsimp only [PProg.res, ca₁, ch₁]; rw [hAM.2.1.2.1, hH.2.1.2.1]
  have hEnd₂ : (jBlkEndProg Lq hL20 cs₂ C s₂ k blkAct bf₂ ws ca₂ ch₂ rAM₂.2.2.getRoot rB₂.1 rB₂.2.1 rB₂.2.2).res H vv bTow =
      jBlkAssemble C k blkAct bf₂ ws endTag rAM₂.2.1.root rH₂.2.1.root rAM₂.2.2.getRoot rB₂.1 rB₂.2.1 rTow₂.1 rTow₂.2 := by
    unfold jBlkEndProg; dsimp only
    change ((blockTowerFixedProg Lq hL20 cs₂ k ca₂ ch₂ claims rB₂.2.2 (s₂.middle k).tower).andThen _).res H vv bTow = _
    rw [res_andThen_of H vv (blockTowerFixedProg_ptLen_resIndepH hL20 cs₂ k _ _ _ _ _).1 hrTow₂.symm,
        res_andThen_of H vv (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key rTow₂.2) hendTag.symm]
    rfl
  have hRes₁ : (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k active bf₁ ws).res H vv bK =
      jBlkAssemble C k blkAct bf₁ ws endTag rAM₂.2.1.root rH₂.2.1.root rAM₂.2.2.getRoot rB₂.1 rB₁.2.1 rTow₁.1 rTow₂.2 := by
    change (jBlkFixedProgGen Lq hL20 cs₁ tidA tidM tidH hdM C bad s₁ k active bf₁ ws).res H vv bK = _
    unfold jBlkFixedProgGen
    rw [res_andThen_of H vv (jBlkCommitAMProg_ptLen Lq hL20 cs₁ tidA tidM C s₁ k bf₁) hrAM₁.symm,
        res_andThen_of H vv (jBlkDrawHProg_ptLen Lq hL20 cs₁ tidH s₁ k _ _ _) hrH₁.symm]
    dsimp only; rw [hBlkActEq, show bDraw + jBlkDrawHLen tidH = bBody from rfl,
        res_andThen_of H vv (jBlkBodyProg_ptLen Lq hL20 C hBlkStg s₁ k bf₁ blkAct _ _ _) hrB₁.symm]
    exact hEnd₁
  have hRes₂ : (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k active bf₂ ws).res H vv bK =
      jBlkAssemble C k blkAct bf₂ ws endTag rAM₂.2.1.root rH₂.2.1.root rAM₂.2.2.getRoot rB₂.1 rB₂.2.1 rTow₂.1 rTow₂.2 := by
    change (jBlkFixedProgGen Lq hL20 cs₂ tidA tidM tidH hdM C bad s₂ k active bf₂ ws).res H vv bK = _
    unfold jBlkFixedProgGen
    rw [res_andThen_of H vv (jBlkCommitAMProg_ptLen Lq hL20 cs₂ tidA tidM C s₂ k bf₂) hrAM₂.symm,
        res_andThen_of H vv (jBlkDrawHProg_ptLen Lq hL20 cs₂ tidH s₂ k _ _ _) hrH₂.symm]
    dsimp only; rw [show bDraw + jBlkDrawHLen tidH = bBody from rfl,
        res_andThen_of H vv (jBlkBodyProg_ptLen Lq hL20 C hBlkStg s₂ k bf₂ blkAct _ _ _) hrB₂.symm]
    exact hEnd₂
  have hAssem := jBlkAssemble_dataEq C k blkAct hbf ws endTag rAM₂.2.1.root rH₂.2.1.root rAM₂.2.2.getRoot rB₂.1 rB₁.2.1 rB₂.2.1 rTow₁.1 rTow₂.1 rTow₂.2
  dsimp only at hAssem
  -- Helper to step into `blockTowerFixedProg` for `ptAt` on `blkW2/3/4/BaseMask k`:
  have hPtTow : ∀ j, bTow ≤ j → j < bTow + blkTowerLen k →
      ((blockTowerFixedProg Lq hL20 cs₁ k ca₁ ch₁ claims rB₂.2.2 (s₁.middle k).tower).ptAt H vv bTow j =
       (blockTowerFixedProg Lq hL20 cs₂ k ca₂ ch₂ claims rB₂.2.2 (s₂.middle k).tower).ptAt H vv bTow j) →
      (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k active bf₁ ws).ptAt H vv bK j =
      (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k active bf₂ ws).ptAt H vv bK j := fun j hj1 hj2 heq => by
    change (jBlkFixedProgGen Lq hL20 cs₁ tidA tidM tidH hdM C bad s₁ k active bf₁ ws).ptAt H vv bK j =
           (jBlkFixedProgGen Lq hL20 cs₂ tidA tidM tidH hdM C bad s₂ k active bf₂ ws).ptAt H vv bK j
    unfold jBlkFixedProgGen
    rw [ptAt_andThen_right_of H vv (jBlkCommitAMProg_ptLen Lq hL20 cs₁ tidA tidM C s₁ k bf₁) rfl (by unfold bTow bBody bDraw at hj1; omega) hrAM₁,
        ptAt_andThen_right_of H vv (jBlkCommitAMProg_ptLen Lq hL20 cs₂ tidA tidM C s₂ k bf₂) rfl (by unfold bTow bBody bDraw at hj1; omega) hrAM₂,
        ptAt_andThen_right_of H vv (jBlkDrawHProg_ptLen Lq hL20 cs₁ tidH s₁ k _ _ _) rfl (by unfold bTow bBody at hj1; omega) hrH₁,
        ptAt_andThen_right_of H vv (jBlkDrawHProg_ptLen Lq hL20 cs₂ tidH s₂ k _ _ _) rfl (by unfold bTow bBody at hj1; omega) hrH₂]
    dsimp only; rw [hBlkActEq, show bDraw + jBlkDrawHLen tidH = bBody from rfl]
    rw [ptAt_andThen_right_of H vv (jBlkBodyProg_ptLen Lq hL20 C hBlkStg s₁ k bf₁ blkAct _ _ _) rfl hj1 hrB₁,
        ptAt_andThen_right_of H vv (jBlkBodyProg_ptLen Lq hL20 C hBlkStg s₂ k bf₂ blkAct _ _ _) rfl hj1 hrB₂,
        hB.1, hB.2.1]
    unfold jBlkEndProg; dsimp only
    change ((blockTowerFixedProg Lq hL20 cs₁ k ca₁ ch₁ claims rB₂.2.2 (s₁.middle k).tower).andThen _).ptAt H vv bTow j =
           ((blockTowerFixedProg Lq hL20 cs₂ k ca₂ ch₂ claims rB₂.2.2 (s₂.middle k).tower).andThen _).ptAt H vv bTow j
    rw [ptAt_andThen_of_lt H vv (blockTowerFixedProg_ptLen_resIndepH hL20 cs₁ k _ _ _ _ _).1 hj1 hj2,
        ptAt_andThen_of_lt H vv (blockTowerFixedProg_ptLen_resIndepH hL20 cs₂ k _ _ _ _ _).1 hj1 hj2]
    exact heq
  refine ⟨by rw [hRes₁, hRes₂]; exact hAssem.1, hShape.2.2.2.1,
    fun st₁ f₁ e₁ st₂ f₂ e₂ h₁ h₂ => by
      have hsh := (hShape.2.2.2.2 st₁ f₁ e₁ st₂ f₂ e₂ h₁ h₂).1
      rw [hRes₁] at h₁; rw [hRes₂] at h₂
      have hd := hAssem.2.1 st₁ f₁ e₁ st₂ f₂ e₂ h₁ h₂
      exact ⟨hd.1, hsh, hd.2⟩,
    fun hsM hsA hsH hs2 hs3 hs4 hsBM st₁ f₁ e₁ st₂ f₂ e₂ h₁ h₂ => by
      rw [hRes₁] at h₁; rw [hRes₂] at h₂
      have heB := hB.2.2 hsM
      have heT : rTow₁ = rTow₂ := by
        rw [hrTow₁, hrTow₂]
        exact hTow.2.1
          (fun p hp => by dsimp only [ca₁, ca₂]; rw [hAM.2.2.2.1, hAM.2.2.2.2]; exact hsA p hp)
          (fun p hp => by dsimp only [ch₁, ch₂]; rw [hH.2.2.2.1, hH.2.2.2.2]; exact hsH p hp)
          hs2 hs3 hs4 hsBM
      exact (hAssem.2.2 (congrArg (fun x => x.2.1) heB) (congrArg Prod.fst heT)).2 st₁ f₁ e₁ st₂ f₂ e₂ h₁ h₂,
    fun p hsp => ?_, fun p hsp => ?_, fun p hsp => ?_, fun p hsp => ?_, fun p hsp => ?_, fun p hsp => ?_, fun p hsp => ?_⟩
  · -- blkA k
    have hpLt : p.val < treePtLen tidA := by have := p.isLt; unfold treePtLen; omega
    have hBase : jTreeBase tidA = bK + 2 := rfl
    rw [hBase]
    change (jBlkFixedProgGen Lq hL20 cs₁ tidA tidM tidH rfl C bad s₁ k active bf₁ ws).ptAt H vv bK (bK + 2 + p.val) =
           (jBlkFixedProgGen Lq hL20 cs₂ tidA tidM tidH rfl C bad s₂ k active bf₂ ws).ptAt H vv bK (bK + 2 + p.val)
    unfold jBlkFixedProgGen
    rw [ptAt_andThen_of_lt H vv (jBlkCommitAMProg_ptLen Lq hL20 cs₁ tidA tidM C s₁ k bf₁) (by omega) (by unfold jBlkCommitAMLen; omega),
        ptAt_andThen_of_lt H vv (jBlkCommitAMProg_ptLen Lq hL20 cs₂ tidA tidM C s₂ k bf₂) (by omega) (by unfold jBlkCommitAMLen; omega)]
    unfold jBlkCommitAMProg; rw [hbf.2.2.2.1, hSrcA]
    have hpt1 := trAbsOpsFixedProg_ptLen Lq hL20 .stage bf₂.transcript (jStagePairs k.val (C.blockDigest k.val)) (jStagePairs_lab64 k.val _)
    rw [show (jStagePairs k.val (C.blockDigest k.val)).length = 2 from rfl] at hpt1
    obtain ⟨tS, htS⟩ : ∃ x, x = (trAbsOpsFixedProg Lq hL20 .stage bf₂.transcript (jStagePairs k.val (C.blockDigest k.val)) (jStagePairs_lab64 k.val _)).res H vv bK := ⟨_, rfl⟩
    rw [ptAt_andThen_right_of H vv hpt1 rfl (by omega) htS, ptAt_andThen_right_of H vv hpt1 rfl (by omega) htS,
        ptAt_andThen_of_lt H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tidA _ _ _ _) (by omega) (by omega),
        ptAt_andThen_of_lt H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tidA _ _ _ _) (by omega) (by omega)]
    exact commitTowerTreeFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidA _ _ _ _ _ _ H vv (bK + 2) (bK + 2 + p.val)
      fun q hq => by have : q = p := Fin.ext (by omega); subst this; exact ⟨rfl, hsp⟩
  · -- segM (k+1)
    have hpLt : p.val < treePtLen tidM := by have := p.isLt; unfold treePtLen; dsimp only [tidM, segK] at this ⊢; omega
    have hBase : jTreeBase tidM = bK + 2 + treePtLen tidA := by
      unfold jTreeBase; dsimp only [tidM, segK]
      have h0 : k.val + 1 ≠ 0 := by omega
      have hle : k.val + 1 ≤ blocks := by have := k.isLt; unfold blocks at this ⊢; omega
      rw [ite_eq_right h0, dite_eq_left hle]
      have hkEq : (⟨k.val + 1 - 1, by have := k.isLt; unfold blocks at this ⊢; omega⟩ : Fin blocks) = k :=
        Fin.ext (by dsimp only; omega)
      rw [hkEq]; rfl
    change (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k active bf₁ ws).ptAt H vv bK (jTreeBase tidM + p.val) =
           (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k active bf₂ ws).ptAt H vv bK (jTreeBase tidM + p.val)
    rw [hBase]
    change (jBlkFixedProgGen Lq hL20 cs₁ tidA tidM tidH hdM C bad s₁ k active bf₁ ws).ptAt H vv bK (bK + 2 + treePtLen tidA + p.val) =
           (jBlkFixedProgGen Lq hL20 cs₂ tidA tidM tidH hdM C bad s₂ k active bf₂ ws).ptAt H vv bK (bK + 2 + treePtLen tidA + p.val)
    unfold jBlkFixedProgGen
    rw [ptAt_andThen_of_lt H vv (jBlkCommitAMProg_ptLen Lq hL20 cs₁ tidA tidM C s₁ k bf₁) (by omega) (by unfold jBlkCommitAMLen; omega),
        ptAt_andThen_of_lt H vv (jBlkCommitAMProg_ptLen Lq hL20 cs₂ tidA tidM C s₂ k bf₂) (by omega) (by unfold jBlkCommitAMLen; omega)]
    unfold jBlkCommitAMProg; rw [hbf.2.2.2.1, hSrcA]
    have hpt1 := trAbsOpsFixedProg_ptLen Lq hL20 .stage bf₂.transcript (jStagePairs k.val (C.blockDigest k.val)) (jStagePairs_lab64 k.val _)
    rw [show (jStagePairs k.val (C.blockDigest k.val)).length = 2 from rfl] at hpt1
    obtain ⟨tS, htS⟩ : ∃ x, x = (trAbsOpsFixedProg Lq hL20 .stage bf₂.transcript (jStagePairs k.val (C.blockDigest k.val)) (jStagePairs_lab64 k.val _)).res H vv bK := ⟨_, rfl⟩
    obtain ⟨odA₁, hodA₁⟩ : ∃ x, x = (commitTowerTreeFixedProg Lq hL20 cs₁ tidA jBlkFirstGeo.a jBlkFirstGeo.a.maskWords (blkSrcA (s₂.middle k)) (s₁.middle k).aSalt).res H vv (bK + 2) := ⟨_, rfl⟩
    obtain ⟨odA₂, hodA₂⟩ : ∃ x, x = (commitTowerTreeFixedProg Lq hL20 cs₂ tidA jBlkFirstGeo.a jBlkFirstGeo.a.maskWords (blkSrcA (s₂.middle k)) (s₂.middle k).aSalt).res H vv (bK + 2) := ⟨_, rfl⟩
    rw [ptAt_andThen_right_of H vv hpt1 rfl (by omega) htS, ptAt_andThen_right_of H vv hpt1 rfl (by omega) htS,
        ptAt_andThen_right_of H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tidA _ _ _ _) rfl (by omega) hodA₁,
        ptAt_andThen_right_of H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tidA _ _ _ _) rfl (by omega) hodA₂,
        ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs₁ tidM _) (by omega) (by omega),
        ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs₂ tidM _) (by omega) (by omega)]
    exact commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidM _ _ H vv (bK + 2 + treePtLen tidA) (bK + 2 + treePtLen tidA + p.val)
      fun q hq => by
        have : q = p := Fin.ext (by omega); subst this
        exact ⟨by rw [(mTab_dataEq 23 (cosetPt (rootFp 12)) hMid.2.2.2.2.2.1).2], hsp⟩
  · -- blkH k
    have hpLt : p.val < treePtLen tidH := by have := p.isLt; unfold treePtLen; omega
    have hBase : jTreeBase tidH = bDraw + 10 := rfl
    rw [hBase]
    change (jBlkFixedProgGen Lq hL20 cs₁ tidA tidM tidH hdM C bad s₁ k active bf₁ ws).ptAt H vv bK (bDraw + 10 + p.val) =
           (jBlkFixedProgGen Lq hL20 cs₂ tidA tidM tidH hdM C bad s₂ k active bf₂ ws).ptAt H vv bK (bDraw + 10 + p.val)
    unfold jBlkFixedProgGen
    rw [ptAt_andThen_right_of H vv (jBlkCommitAMProg_ptLen Lq hL20 cs₁ tidA tidM C s₁ k bf₁) rfl (by omega) hrAM₁,
        ptAt_andThen_right_of H vv (jBlkCommitAMProg_ptLen Lq hL20 cs₂ tidA tidM C s₂ k bf₂) rfl (by omega) hrAM₂,
        ptAt_andThen_of_lt H vv (jBlkDrawHProg_ptLen Lq hL20 cs₁ tidH s₁ k _ _ _) (by omega) (by unfold jBlkDrawHLen; omega),
        ptAt_andThen_of_lt H vv (jBlkDrawHProg_ptLen Lq hL20 cs₂ tidH s₂ k _ _ _) (by omega) (by unfold jBlkDrawHLen; omega),
        hAM.1, hAM.2.1.2.1, hAM.2.2.1]
    unfold jBlkDrawHProg
    have hpt1 := trAbsOpsFixedProg_ptLen Lq hL20 .stage rAM₂.1 (jRootAPairs rAM₂.2.1.root rAM₂.2.2.getRoot) (jRootAPairs_lab64 _ _)
    rw [show (jRootAPairs rAM₂.2.1.root rAM₂.2.2.getRoot).length = 7 from rfl] at hpt1
    obtain ⟨tA, htA⟩ : ∃ x, x = (trAbsOpsFixedProg Lq hL20 .stage rAM₂.1 (jRootAPairs rAM₂.2.1.root rAM₂.2.2.getRoot) (jRootAPairs_lab64 _ _)).res H vv bDraw := ⟨_, rfl⟩
    obtain ⟨rBga, hrBga⟩ : ∃ x, x = (trChallengeFp2VecKeyed Lq (by omega) JTrTag.stage.key 3 tA).res H vv (bDraw + 7) := ⟨_, rfl⟩
    rw [ptAt_andThen_right_of H vv hpt1 rfl (by omega) htA, ptAt_andThen_right_of H vv hpt1 rfl (by omega) htA,
        ptAt_andThen_right_of H vv (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 3 tA) (show bDraw + 7 + 3 = bDraw + 10 by omega) (by omega) hrBga,
        ptAt_andThen_right_of H vv (trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key 3 tA) (show bDraw + 7 + 3 = bDraw + 10 by omega) (by omega) hrBga,
        hSrcH (bgaOfList rBga.1),
        ptAt_andThen_of_lt H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ tidH _ _ _ _) (by omega) (by omega),
        ptAt_andThen_of_lt H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₂ tidH _ _ _ _) (by omega) (by omega)]
    exact commitTowerTreeFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidH _ _ _ _ _ _ H vv (bDraw + 10) (bDraw + 10 + p.val)
      fun q hq => by have : q = p := Fin.ext (by omega); subst this; exact ⟨rfl, hsp⟩
  · -- blkW2 k
    exact hPtTow _ (by dsimp only [jTreeBase, bTow]; rw [hbBodyEq]; omega)
      (by have := p.isLt; have := Nat.two_pow_pos (jTreeDepth (.inr (.blkW2 k))); dsimp only [jTreeBase, bTow]; rw [hbBodyEq]; unfold blkTowerLen blkTowerSuffixOff blkTowerFirstTrLen blkTowerW2Off treePtLen; omega)
      (hTow.2.2.1 p hsp)
  · -- blkW3 k
    exact hPtTow _ (by dsimp only [jTreeBase, bTow]; rw [hbBodyEq]; omega)
      (by have := p.isLt; have := Nat.two_pow_pos (jTreeDepth (.inr (.blkW3 k))); have := Nat.two_pow_pos (jTreeDepth (.inr (.blkW4 k))); dsimp only [jTreeBase, bTow]; rw [hbBodyEq]; unfold blkTowerLen suffixLen laterRungLen laterRungTrLen laterRungTreeOff treePtLen; omega)
      (hTow.2.2.2.1 p hsp)
  · -- blkW4 k
    exact hPtTow _ (by dsimp only [jTreeBase, bTow]; rw [hbBodyEq]; omega)
      (by have := p.isLt; have := Nat.two_pow_pos (jTreeDepth (.inr (.blkW4 k))); dsimp only [jTreeBase, bTow]; rw [hbBodyEq]; unfold blkTowerLen suffixLen laterRungLen laterRungTrLen laterRungTreeOff treePtLen; omega)
      (hTow.2.2.2.2.1 p hsp)
  · -- blkBaseMask k
    exact hPtTow _ (by dsimp only [jTreeBase, bTow]; rw [hbBodyEq]; omega)
      (by have := p.isLt; have := Nat.two_pow_pos (jTreeDepth (.inr (.blkBaseMask k))); dsimp only [jTreeBase, bTow]; rw [hbBodyEq]; unfold blkTowerLen suffixLen baseLineLen baseLineTrLen treePtLen; omega)
      (hTow.2.2.2.2.2 p hsp)

private theorem jBlkChainFixedProg_saltInv {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R) (ver : ℕ)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {s₁ s₂ : NativeSample} (hData : SampleDataEq s₁ s₂) (hs₁ : SampleShapeInv s₁) (hs₂ : SampleShapeInv s₂)
    (H : QB Lq → Dig) (vv : ℕ → Dig) :
    let P0 := dInstStatic cfg ver
    let C := shieldConfigR lrV2 P0
    let bad := shieldBad P0
    ∀ (count start : ℕ) (hbound : start + count ≤ blocks) (active : Bool)
      {bf₁ bf₂ : WireRun.RunState Committed}, RunStateDataEq bf₁ bf₂ → RunStateShapeEq bf₁ bf₂ → ∀ (ws : Dig),
      let base := jBlkBase + jBlkLen * start
      let r₁ := (jBlkChainFixedProg Lq hL20 cs₁ C bad s₁ start count hbound active bf₁ ws).res H vv base
      let r₂ := (jBlkChainFixedProg Lq hL20 cs₂ C bad s₂ start count hbound active bf₂ ws).res H vv base
      r₁.2 = r₂.2 ∧ r₁.1.isSome = r₂.1.isSome ∧
      (∀ st₁ fs₁ e₁ st₂ fs₂ e₂, r₁.1 = some (st₁, fs₁, e₁) → r₂.1 = some (st₂, fs₂, e₂) →
        RunStateDataEq st₁ st₂ ∧ RunStateShapeEq st₁ st₂ ∧ e₁ = e₂) ∧
      ((∀ (k : Fin blocks), start ≤ k.val → k.val < start + count →
         let segK : Fin 28 := ⟨k.val + 1, by have := k.isLt; unfold blocks at this; omega⟩
         (∀ p ∈ jOpenedCols vv (.inl (.segM segK)), (s₁.middle k).mask.salts p = (s₂.middle k).mask.salts p) ∧
         (∀ p ∈ jOpenedCols vv (.inr (.blkA k)), (s₁.middle k).aSalt p = (s₂.middle k).aSalt p) ∧
         (∀ p ∈ jOpenedCols vv (.inr (.blkH k)), (s₁.middle k).hSalt p = (s₂.middle k).hSalt p) ∧
         (∀ p ∈ jOpenedCols vv (.inr (.blkW2 k)), (s₁.middle k).tower.firstSwitch.salts p = (s₂.middle k).tower.firstSwitch.salts p) ∧
         (∀ p ∈ jOpenedCols vv (.inr (.blkW3 k)), (s₁.middle k).tower.secondSwitch.salts p = (s₂.middle k).tower.secondSwitch.salts p) ∧
         (∀ p ∈ jOpenedCols vv (.inr (.blkW4 k)), (s₁.middle k).tower.thirdSwitch.salts p = (s₂.middle k).tower.thirdSwitch.salts p) ∧
         (∀ p ∈ jOpenedCols vv (.inr (.blkBaseMask k)), (s₁.middle k).tower.base.salts p = (s₂.middle k).tower.base.salts p)) →
       ∀ st₁ fs₁ e₁ st₂ fs₂ e₂, r₁.1 = some (st₁, fs₁, e₁) → r₂.1 = some (st₂, fs₂, e₂) → fs₁ = fs₂) ∧
      (∀ (k : Fin blocks), start ≤ k.val → k.val < start + count →
        ∀ (tid : JTreeId) (p : Fin (2 ^ jTreeDepth tid)),
          jBlkBase + jBlkLen * k.val ≤ jTreeBase tid + p.val →
          jTreeBase tid + p.val < jBlkBase + jBlkLen * (k.val + 1) →
          (tid = .inr (.blkA k) ∨ tid = .inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩) ∨
           tid = .inr (.blkH k) ∨ tid = .inr (.blkW2 k) ∨ tid = .inr (.blkW3 k) ∨
           tid = .inr (.blkW4 k) ∨ tid = .inr (.blkBaseMask k)) →
          jLeafSalt cs₁ ⟨tid, p⟩ = jLeafSalt cs₂ ⟨tid, p⟩ →
          (jBlkChainFixedProg Lq hL20 cs₁ C bad s₁ start count hbound active bf₁ ws).ptAt H vv base (jTreeBase tid + p.val) =
          (jBlkChainFixedProg Lq hL20 cs₂ C bad s₂ start count hbound active bf₂ ws).ptAt H vv base (jTreeBase tid + p.val))
  | 0, start, hbound, active, bf₁, bf₂, hbf, hbfS, ws => by
    dsimp only [jBlkChainFixedProg, PProg.res]
    cases active with
    | false => exact ⟨hbf.2.2.2.1, rfl, (fun _ _ _ _ _ _ h _ => by cases h), (fun _ _ _ _ _ _ _ h _ => by cases h), fun _ h1 h2 => by omega⟩
    | true =>
      refine ⟨hbf.2.2.2.1, rfl, fun st₁ fs₁ e₁ st₂ fs₂ e₂ h₁ h₂ => ?_, fun _ st₁ fs₁ e₁ st₂ fs₂ e₂ h₁ h₂ => ?_, fun _ h1 h2 => by omega⟩
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₁)
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₂)
        exact ⟨hbf, hbfS, rfl⟩
      · obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Option.some.inj h₁)
        obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Option.some.inj h₂)
        rfl
  | m + 1, start, hbound, active, bf₁, bf₂, hbf, hbfS, ws => by
    dsimp only
    set P0 := dInstStatic cfg ver
    set C := shieldConfigR lrV2 P0
    set bad := shieldBad P0
    have hBlkStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP := shieldConfigR_blk_stgSame P0
    let k0 : Fin blocks := ⟨start, by omega⟩
    set base := jBlkBase + jBlkLen * start
    have hbNext : base + jBlkLen = jBlkBase + jBlkLen * (start + 1) := by unfold base; rw [Nat.mul_succ]; omega
    have h1 := jBlkFixedProg_saltInv Lq hL20 cfg ver cs₁ cs₂ hData hs₁ hs₂ k0 active hbf hbfS ws H vv
    dsimp only at h1
    obtain ⟨r1₁, hr1₁⟩ : ∃ x, x = (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k0 active bf₁ ws).res H vv base := ⟨_, rfl⟩
    obtain ⟨r1₂, hr1₂⟩ : ∃ x, x = (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k0 active bf₂ ws).res H vv base := ⟨_, rfl⟩
    rw [← hr1₁, ← hr1₂] at h1
    have hPt1₁ := jBlkFixedProg_ptLen Lq hL20 cs₁ C hBlkStg bad s₁ k0 active bf₁ ws
    have hPt1₂ := jBlkFixedProg_ptLen Lq hL20 cs₂ C hBlkStg bad s₂ k0 active bf₂ ws
    have hPtRest₁ : ∀ a st tg, (jBlkChainFixedProg Lq hL20 cs₁ C bad s₁ (start + 1) m (by omega) a st tg).PtLen (jBlkLen * m) :=
      fun a st tg => (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₁ C hBlkStg bad s₁ (start + 1) m (by omega) a st tg).1
    have hPtRest₂ : ∀ a st tg, (jBlkChainFixedProg Lq hL20 cs₂ C bad s₂ (start + 1) m (by omega) a st tg).PtLen (jBlkLen * m) :=
      fun a st tg => (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₂ C hBlkStg bad s₂ (start + 1) m (by omega) a st tg).1
    have hPtOne : ∀ (tid : JTreeId) (p : Fin (2 ^ jTreeDepth tid)),
        (tid = .inr (.blkA k0) ∨ tid = .inl (.segM ⟨k0.val + 1, by have := k0.isLt; change k0.val < 26 at this; omega⟩) ∨
         tid = .inr (.blkH k0) ∨ tid = .inr (.blkW2 k0) ∨ tid = .inr (.blkW3 k0) ∨
         tid = .inr (.blkW4 k0) ∨ tid = .inr (.blkBaseMask k0)) →
        jLeafSalt cs₁ ⟨tid, p⟩ = jLeafSalt cs₂ ⟨tid, p⟩ →
        (jBlkFixedProg Lq hL20 cs₁ C bad s₁ k0 active bf₁ ws).ptAt H vv base (jTreeBase tid + p.val) =
        (jBlkFixedProg Lq hL20 cs₂ C bad s₂ k0 active bf₂ ws).ptAt H vv base (jTreeBase tid + p.val) := fun tid p htid hsp => by
      rcases htid with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1.2.2.2.2.1 p hsp
      · exact h1.2.2.2.2.2.1 p hsp
      · exact h1.2.2.2.2.2.2.1 p hsp
      · exact h1.2.2.2.2.2.2.2.1 p hsp
      · exact h1.2.2.2.2.2.2.2.2.1 p hsp
      · exact h1.2.2.2.2.2.2.2.2.2.1 p hsp
      · exact h1.2.2.2.2.2.2.2.2.2.2 p hsp
    cases ho1 : r1₁.1 with
    | none =>
      have ho2 : r1₂.1 = none := by
        cases h2 : r1₂.1 with | none => rfl | some _ => have := h1.2.1; rw [ho1, h2] at this; cases this
      have hbfNext : RunStateDataEq { bf₁ with transcript := r1₁.2 } { bf₂ with transcript := r1₂.2 } :=
        ⟨hbf.1, hbf.2.1, hbf.2.2.1, h1.1, hbf.2.2.2.2.1, hbf.2.2.2.2.2.1, hbf.2.2.2.2.2.2.1,
         hbf.2.2.2.2.2.2.2.1, hbf.2.2.2.2.2.2.2.2.1, hbf.2.2.2.2.2.2.2.2.2⟩
      have ih := jBlkChainFixedProg_saltInv Lq hL20 cfg ver cs₁ cs₂ hData hs₁ hs₂ H vv m (start + 1) (by omega) false hbfNext (runStateShapeEq_withTr hbfS h1.1) ws
      dsimp only at ih
      have hRes₁ : (jBlkChainFixedProg Lq hL20 cs₁ C bad s₁ start (m + 1) hbound active bf₁ ws).res H vv base =
          (none, ((jBlkChainFixedProg Lq hL20 cs₁ C bad s₁ (start + 1) m (by omega) false { bf₁ with transcript := r1₁.2 } ws).res H vv (jBlkBase + jBlkLen * (start + 1))).2) := by
        conv_lhs => unfold jBlkChainFixedProg
        rw [res_andThen_of H vv hPt1₁ hr1₁.symm, ho1, hbNext,
            PProg.res_andThen H vv _ _ (jBlkLen * m) _ (hPtRest₁ false _ _)]
        dsimp only [PProg.res]
      have hRes₂ : (jBlkChainFixedProg Lq hL20 cs₂ C bad s₂ start (m + 1) hbound active bf₂ ws).res H vv base =
          (none, ((jBlkChainFixedProg Lq hL20 cs₂ C bad s₂ (start + 1) m (by omega) false { bf₂ with transcript := r1₂.2 } ws).res H vv (jBlkBase + jBlkLen * (start + 1))).2) := by
        conv_lhs => unfold jBlkChainFixedProg
        rw [res_andThen_of H vv hPt1₂ hr1₂.symm, ho2, hbNext,
            PProg.res_andThen H vv _ _ (jBlkLen * m) _ (hPtRest₂ false _ _)]
        dsimp only [PProg.res]
      refine ⟨by rw [hRes₁, hRes₂]; exact ih.1, by rw [hRes₁, hRes₂],
        (fun _ _ _ _ _ _ h _ => by rw [hRes₁] at h; cases h),
        (fun _ _ _ _ _ _ _ h _ => by rw [hRes₁] at h; cases h),
        fun k hk1 hk2 tid p hj1 hj2 htid hsp => ?_⟩
      by_cases hkeq : k.val = start
      · have hkf : k = k0 := Fin.ext hkeq
        subst hkf
        have hlt : jTreeBase tid + p.val < base + jBlkLen := by
          dsimp only [k0] at hj2; unfold base; rw [Nat.mul_succ] at hj2; omega
        unfold jBlkChainFixedProg
        rw [ptAt_andThen_of_lt H vv hPt1₁ hj1 hlt, ptAt_andThen_of_lt H vv hPt1₂ hj1 hlt]
        exact hPtOne tid p htid hsp
      · have hge : jBlkBase + jBlkLen * (start + 1) ≤ jTreeBase tid + p.val := by
          have : start + 1 ≤ k.val := by omega
          have := Nat.mul_le_mul_left jBlkLen this; omega
        have hlt : jTreeBase tid + p.val < jBlkBase + jBlkLen * (start + 1) + jBlkLen * m := by
          have : k.val + 1 ≤ start + 1 + m := by omega
          have := Nat.mul_le_mul_left jBlkLen this
          rw [Nat.mul_add jBlkLen (start + 1) m] at this; omega
        unfold jBlkChainFixedProg
        rw [ptAt_andThen_right_of H vv hPt1₁ hbNext hge hr1₁,
            ptAt_andThen_right_of H vv hPt1₂ hbNext hge hr1₂, ho1, ho2,
            ptAt_andThen_of_lt H vv (hPtRest₁ false _ _) hge hlt,
            ptAt_andThen_of_lt H vv (hPtRest₂ false _ _) hge hlt]
        exact ih.2.2.2.2 k (by omega) (by omega) tid p hj1 hj2 htid hsp
    | some p1 =>
      obtain ⟨mid₁, f1₁, e1₁⟩ := p1
      cases ho2 : r1₂.1 with
      | none => have := h1.2.1; rw [ho1, ho2] at this; cases this
      | some p2 =>
        obtain ⟨mid₂, f1₂, e1₂⟩ := p2
        obtain ⟨hMidEq, hMidS, heEq⟩ := h1.2.2.1 mid₁ f1₁ e1₁ mid₂ f1₂ e1₂ ho1 ho2
        subst heEq
        have ih := jBlkChainFixedProg_saltInv Lq hL20 cfg ver cs₁ cs₂ hData hs₁ hs₂ H vv m (start + 1) (by omega) true hMidEq hMidS e1₁
        dsimp only at ih
        obtain ⟨rest₁, hrest₁⟩ : ∃ x, x = (jBlkChainFixedProg Lq hL20 cs₁ C bad s₁ (start + 1) m (by omega) true mid₁ e1₁).res H vv (jBlkBase + jBlkLen * (start + 1)) := ⟨_, rfl⟩
        obtain ⟨rest₂, hrest₂⟩ : ∃ x, x = (jBlkChainFixedProg Lq hL20 cs₂ C bad s₂ (start + 1) m (by omega) true mid₂ e1₁).res H vv (jBlkBase + jBlkLen * (start + 1)) := ⟨_, rfl⟩
        rw [← hrest₁, ← hrest₂] at ih
        have hRes₁ : (jBlkChainFixedProg Lq hL20 cs₁ C bad s₁ start (m + 1) hbound active bf₁ ws).res H vv base = jBlkChainCons f1₁ rest₁ := by
          unfold jBlkChainFixedProg
          rw [res_andThen_of H vv hPt1₁ hr1₁.symm, ho1, hbNext,
              res_andThen_of H vv (hPtRest₁ true mid₁ e1₁) hrest₁.symm]
          rfl
        have hRes₂ : (jBlkChainFixedProg Lq hL20 cs₂ C bad s₂ start (m + 1) hbound active bf₂ ws).res H vv base = jBlkChainCons f1₂ rest₂ := by
          unfold jBlkChainFixedProg
          rw [res_andThen_of H vv hPt1₂ hr1₂.symm, ho2, hbNext,
              res_andThen_of H vv (hPtRest₂ true mid₂ e1₁) hrest₂.symm]
          rfl
        have hcsSnd : ∀ (f : Frame) (r : JBlkChainOut), (jBlkChainCons f r).2 = r.2 := fun _ r => by
          unfold jBlkChainCons; cases r.1 <;> rfl
        have hcsIs : ∀ (f : Frame) (r : JBlkChainOut), (jBlkChainCons f r).1.isSome = r.1.isSome := fun _ r => by
          unfold jBlkChainCons; cases r.1 <;> rfl
        refine ⟨by rw [hRes₁, hRes₂, hcsSnd, hcsSnd]; exact ih.1,
          by rw [hRes₁, hRes₂, hcsIs, hcsIs]; exact ih.2.1,
          fun st₁ fs₁ e₁ st₂ fs₂ e₂ h₁ h₂ => by
            rw [hRes₁] at h₁; rw [hRes₂] at h₂; unfold jBlkChainCons at h₁ h₂
            cases hr1 : rest₁.1 with | none => rw [hr1] at h₁; cases h₁ | some q1 =>
            cases hr2 : rest₂.1 with | none => rw [hr2] at h₂; cases h₂ | some q2 =>
            rw [hr1] at h₁; rw [hr2] at h₂
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₁)
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₂)
            exact ih.2.2.1 q1.1 q1.2.1 q1.2.2 q2.1 q2.2.1 q2.2.2 hr1 hr2,
          fun hall st₁ fs₁ e₁ st₂ fs₂ e₂ h₁ h₂ => by
            rw [hRes₁] at h₁; rw [hRes₂] at h₂; unfold jBlkChainCons at h₁ h₂
            cases hr1 : rest₁.1 with | none => rw [hr1] at h₁; cases h₁ | some q1 =>
            cases hr2 : rest₂.1 with | none => rw [hr2] at h₂; cases h₂ | some q2 =>
            rw [hr1] at h₁; rw [hr2] at h₂
            obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Option.some.inj h₁)
            obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Option.some.inj h₂)
            have hk0s := hall k0 le_rfl (by show start < start + (m + 1); omega)
            have hf1Eq := h1.2.2.2.1 hk0s.1 hk0s.2.1 hk0s.2.2.1 hk0s.2.2.2.1 hk0s.2.2.2.2.1 hk0s.2.2.2.2.2.1 hk0s.2.2.2.2.2.2
              mid₁ f1₁ e1₁ mid₂ f1₂ e1₁ ho1 ho2
            have htlEq := ih.2.2.2.1 (fun k hk1 hk2 => hall k (by omega) (by omega))
              q1.1 q1.2.1 q1.2.2 q2.1 q2.2.1 q2.2.2 hr1 hr2
            rw [hf1Eq, htlEq],
          fun k hk1 hk2 tid p hj1 hj2 htid hsp => ?_⟩
        by_cases hkeq : k.val = start
        · have hkf : k = k0 := Fin.ext hkeq
          subst hkf
          have hlt : jTreeBase tid + p.val < base + jBlkLen := by
            dsimp only [k0] at hj2; unfold base; rw [Nat.mul_succ] at hj2; omega
          unfold jBlkChainFixedProg
          rw [ptAt_andThen_of_lt H vv hPt1₁ hj1 hlt, ptAt_andThen_of_lt H vv hPt1₂ hj1 hlt]
          exact hPtOne tid p htid hsp
        · have hge : jBlkBase + jBlkLen * (start + 1) ≤ jTreeBase tid + p.val := by
            have : start + 1 ≤ k.val := by omega
            have := Nat.mul_le_mul_left jBlkLen this; omega
          have hlt : jTreeBase tid + p.val < jBlkBase + jBlkLen * (start + 1) + jBlkLen * m := by
            have : k.val + 1 ≤ start + 1 + m := by omega
            have := Nat.mul_le_mul_left jBlkLen this
            rw [Nat.mul_add jBlkLen (start + 1) m] at this; omega
          unfold jBlkChainFixedProg
          rw [ptAt_andThen_right_of H vv hPt1₁ hbNext hge hr1₁,
              ptAt_andThen_right_of H vv hPt1₂ hbNext hge hr1₂, ho1, ho2,
              ptAt_andThen_of_lt H vv (hPtRest₁ true mid₁ e1₁) hge hlt,
              ptAt_andThen_of_lt H vv (hPtRest₂ true mid₂ e1₁) hge hlt]
          exact ih.2.2.2.2 k (by omega) (by omega) tid p hj1 hj2 htid hsp

private theorem jointTowerFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins) :
    (jointTowerFixedProg Lq hL20 cs source claims outer coins).PtLen jointTowerLen :=
  ptLen_of_sliceSpecJ (jointTowerSliceSpecJ hL20 [] []
    ((by decide : (startMsg []).length ≤ 2 ^ 20).trans hL20)
    ((by decide : 48 + abLabShape.length + ([] : List UInt8).length ≤ 2 ^ 20).trans hL20)
    cs source claims outer coins 1 (fun _ => ⟨true, 0, by omega, false, fun h => by cases h⟩) rfl)

private theorem jOutcFixedProg_saltInv {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R) (ver : ℕ)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    {s₁ s₂ : NativeSample} (hData : SampleDataEq s₁ s₂)
    (active : Bool) {bf₁ bf₂ : WireRun.RunState Committed} (hbf : RunStateDataEq bf₁ bf₂) (ws : Dig)
    (H : QB Lq → Dig) (vv : ℕ → Dig) :
    let C := shieldConfigR lrV2 (dInstStatic cfg ver)
    let r₁ := (jOutcFixedProg Lq hL20 cs₁ C s₁ active bf₁ ws).res H vv jOutBase
    let r₂ := (jOutcFixedProg Lq hL20 cs₂ C s₂ active bf₂ ws).res H vv jOutBase
    ((∀ p ∈ jOpenedCols vv (.inl (.segM ⟨27, by decide⟩)), s₁.output.m.salts p = s₂.output.m.salts p) →
     (∀ p ∈ jOpenedCols vv (.inl .outA), s₁.output.a.salts p = s₂.output.a.salts p) →
     (∀ ch, ∀ p ∈ jOpenedCols vv (.inl .outH), (s₁.output.h ch).salts p = (s₂.output.h ch).salts p) →
     (∀ p ∈ jOpenedCols vv (.inr .jointSrc), bf₁.owner.sourceSeal.source.oracle.salts p = bf₂.owner.sourceSeal.source.oracle.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr .jointW2), s₁.joint.switch.firstSwitch.salts p = s₂.joint.switch.firstSwitch.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr .jointW3), s₁.joint.switch.secondSwitch.salts p = s₂.joint.switch.secondSwitch.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr .jointW4), s₁.joint.switch.thirdSwitch.salts p = s₂.joint.switch.thirdSwitch.salts p) →
     (∀ p ∈ jOpenedCols vv (.inr .jointBaseMask), s₁.joint.switch.base.salts p = s₂.joint.switch.base.salts p) →
     r₁.1.isSome = r₂.1.isSome ∧
     ∀ st₁ f₁ e₁ st₂ f₂ e₂, r₁.1 = some (st₁, f₁, e₁) → r₂.1 = some (st₂, f₂, e₂) → f₁ = f₂) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inl .outA))), jLeafSalt cs₁ ⟨.inl .outA, p⟩ = jLeafSalt cs₂ ⟨.inl .outA, p⟩ →
      (jOutcFixedProg Lq hL20 cs₁ C s₁ active bf₁ ws).ptAt H vv jOutBase (jTreeBase (.inl .outA) + p.val) =
      (jOutcFixedProg Lq hL20 cs₂ C s₂ active bf₂ ws).ptAt H vv jOutBase (jTreeBase (.inl .outA) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inl (.segM ⟨27, by decide⟩)))),
      jLeafSalt cs₁ ⟨.inl (.segM ⟨27, by decide⟩), p⟩ = jLeafSalt cs₂ ⟨.inl (.segM ⟨27, by decide⟩), p⟩ →
      (jOutcFixedProg Lq hL20 cs₁ C s₁ active bf₁ ws).ptAt H vv jOutBase (jTreeBase (.inl (.segM ⟨27, by decide⟩)) + p.val) =
      (jOutcFixedProg Lq hL20 cs₂ C s₂ active bf₂ ws).ptAt H vv jOutBase (jTreeBase (.inl (.segM ⟨27, by decide⟩)) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inl .outH))), jLeafSalt cs₁ ⟨.inl .outH, p⟩ = jLeafSalt cs₂ ⟨.inl .outH, p⟩ →
      (jOutcFixedProg Lq hL20 cs₁ C s₁ active bf₁ ws).ptAt H vv jOutBase (jTreeBase (.inl .outH) + p.val) =
      (jOutcFixedProg Lq hL20 cs₂ C s₂ active bf₂ ws).ptAt H vv jOutBase (jTreeBase (.inl .outH) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr .jointW2))), jLeafSalt cs₁ ⟨.inr .jointW2, p⟩ = jLeafSalt cs₂ ⟨.inr .jointW2, p⟩ →
      (jOutcFixedProg Lq hL20 cs₁ C s₁ active bf₁ ws).ptAt H vv jOutBase (jTreeBase (.inr .jointW2) + p.val) =
      (jOutcFixedProg Lq hL20 cs₂ C s₂ active bf₂ ws).ptAt H vv jOutBase (jTreeBase (.inr .jointW2) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr .jointW3))), jLeafSalt cs₁ ⟨.inr .jointW3, p⟩ = jLeafSalt cs₂ ⟨.inr .jointW3, p⟩ →
      (jOutcFixedProg Lq hL20 cs₁ C s₁ active bf₁ ws).ptAt H vv jOutBase (jTreeBase (.inr .jointW3) + p.val) =
      (jOutcFixedProg Lq hL20 cs₂ C s₂ active bf₂ ws).ptAt H vv jOutBase (jTreeBase (.inr .jointW3) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr .jointW4))), jLeafSalt cs₁ ⟨.inr .jointW4, p⟩ = jLeafSalt cs₂ ⟨.inr .jointW4, p⟩ →
      (jOutcFixedProg Lq hL20 cs₁ C s₁ active bf₁ ws).ptAt H vv jOutBase (jTreeBase (.inr .jointW4) + p.val) =
      (jOutcFixedProg Lq hL20 cs₂ C s₂ active bf₂ ws).ptAt H vv jOutBase (jTreeBase (.inr .jointW4) + p.val)) ∧
    (∀ (p : Fin (2 ^ jTreeDepth (.inr .jointBaseMask))), jLeafSalt cs₁ ⟨.inr .jointBaseMask, p⟩ = jLeafSalt cs₂ ⟨.inr .jointBaseMask, p⟩ →
      (jOutcFixedProg Lq hL20 cs₁ C s₁ active bf₁ ws).ptAt H vv jOutBase (jTreeBase (.inr .jointBaseMask) + p.val) =
      (jOutcFixedProg Lq hL20 cs₂ C s₂ active bf₂ ws).ptAt H vv jOutBase (jTreeBase (.inr .jointBaseMask) + p.val)) := by
  dsimp only
  obtain ⟨P0, hP0⟩ : ∃ P, P = dInstStatic cfg ver := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = shieldConfigR lrV2 P0 := ⟨_, rfl⟩
  rw [← hP0, ← hC]
  have hOutStg : StgSame C.output.bp cCfg.output.bp := by rw [hC]; exact shieldConfigR_outc_stgSame P0
  set tidA : JTreeId := .inl .outA
  set tidM : JTreeId := .inl (.segM ⟨27, by decide⟩)
  set tidH : JTreeId := .inl .outH
  obtain ⟨rAM, hrAM₁⟩ : ∃ x, x = (jOutcHeadProg Lq hL20 cs₁ tidA tidM C s₁ bf₁).res H vv jOutBase := ⟨_, rfl⟩
  have hrAM₂ : rAM = (jOutcHeadProg Lq hL20 cs₂ tidA tidM C s₂ bf₂).res H vv jOutBase := by
    rw [hrAM₁]; unfold jOutcHeadProg; rw [hbf.2.2.2.1]
    rw [PProg.res_andThen H vv _ _ (treePtLen tidA) jOutBase (commitTableFixedProg_ptLen Lq hL20 cs₁ tidA _),
        PProg.res_andThen H vv _ _ (treePtLen tidA) jOutBase (commitTableFixedProg_ptLen Lq hL20 cs₂ tidA _),
        commitTableFixedProg_res, commitTableFixedProg_res,
        PProg.res_andThen H vv _ _ (treePtLen tidM) _ (commitTableFixedProg_ptLen Lq hL20 cs₁ tidM _),
        PProg.res_andThen H vv _ _ (treePtLen tidM) _ (commitTableFixedProg_ptLen Lq hL20 cs₂ tidM _),
        commitTableFixedProg_res, commitTableFixedProg_res]
  set bSl := jOutBase + jOutcHeadLen tidA tidM
  set slAct := active && decide (bf₂.cursor = .outC ∧ bf₂.root = some bf₂.owner.sourceSeal.root) && !outcAlphaBad rAM.2.2.1
  have hActEq : (active && decide (bf₁.cursor = .outC ∧ bf₁.root = some bf₁.owner.sourceSeal.root) && !outcAlphaBad rAM.2.2.1) = slAct := by
    rw [hbf.1, hbf.2.2.1, hbf.2.2.2.2.2.2.1]
  obtain ⟨rSl, hrSl₁⟩ : ∃ x, x = (jOutcSlotsProg Lq hL20 cs₁ tidH C s₁ bf₁ slAct rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2).res H vv bSl := ⟨_, rfl⟩
  have hrSl₂ : rSl = (jOutcSlotsProg Lq hL20 cs₂ tidH C s₂ bf₂ slAct rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2).res H vv bSl := by
    rw [hrSl₁]; unfold jOutcSlotsProg
    rw [PProg.res_andThen H vv _ _ (treePtLen tidH) bSl (commitTableFixedProg_ptLen Lq hL20 cs₁ tidH _),
        PProg.res_andThen H vv _ _ (treePtLen tidH) bSl (commitTableFixedProg_ptLen Lq hL20 cs₂ tidH _),
        commitTableFixedProg_res, commitTableFixedProg_res,
        algorithmsR_outSlot_eq C hData, hbf.2.2.2.2.2.2.2.1, hbf.2.2.2.2.1, hbf.2.2.2.2.2.1]
  set bOpen := bSl + jOutcSlotsLen tidH
  have hbOpenEq : bOpen = jOutOpenBase := rfl
  set cur1 : SlotCursor := match rSl.2.2.1 with
    | some (_, cur') => cur'
    | none => { slotStart rSl.2.1 bf₂.owner.pairs bf₂.joint.census with tr := rSl.2.2.2 }
  set claims : List SiteJ :=
    (match finishCensusProjection ⟨cur1.pairs.next, cur1.census⟩ with
     | some c => WideExec.projectWide c
     | none => none).getD []
  have hdA : jTreeDepth tidA = 14 := rfl
  have hdM : jTreeDepth tidM = 12 := rfl
  have hdH : jTreeDepth tidH = 14 := rfl
  let tA : MerkleLevels 14 := cast (congrArg MerkleLevels hdA) rAM.1
  let tM : MerkleLevels 12 := cast (congrArg MerkleLevels hdM) rAM.2.1
  let tH : MerkleLevels 14 := cast (congrArg MerkleLevels hdH) rSl.1
  obtain ⟨rMAH₁, hrMAH₁⟩ : ∃ x, x = (openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (QLOutC.geoA C.output) (QLOutC.geoH C.output) s₁.output.m s₁.output.a (s₁.output.h rAM.2.2.1)
      tM tA tH C.output.lay.nFunctionals true C.output.lay.logupSumClaim rSl.2.2.1.isSome cur1).res H vv bOpen := ⟨_, rfl⟩
  obtain ⟨rMAH₂, hrMAH₂⟩ : ∃ x, x = (openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (QLOutC.geoA C.output) (QLOutC.geoH C.output) s₂.output.m s₂.output.a (s₂.output.h rAM.2.2.1)
      tM tA tH C.output.lay.nFunctionals true C.output.lay.logupSumClaim rSl.2.2.1.isSome cur1).res H vv bOpen := ⟨_, rfl⟩
  have hMAHs := openMAHFixedProg_saltInv Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
    (QLOutC.geoA C.output) (QLOutC.geoH C.output) hData.2.2.2.2.2.2.2.1.2.1 hData.2.2.2.2.2.2.2.1.1
    (hData.2.2.2.2.2.2.2.1.2.2 rAM.2.2.1) tM tA tH C.output.lay.nFunctionals true
    C.output.lay.logupSumClaim rSl.2.2.1.isSome cur1 H vv bOpen
  dsimp only at hMAHs; rw [← hrMAH₁, ← hrMAH₂] at hMAHs
  have hMAHtr : rMAH₁.2 = rMAH₂.2 := hMAHs.1
  have hMAHlen : openMAHFixedLen 8 29 76 16 10 38 5 shdP_stgPrm.nQ = 389 := by decide
  set bJnt := bOpen + 389
  have hTow := jointTowerFixedProg_saltInv Lq hL20 cs₁ cs₂ hbf.2.2.2.2.2.2.2.2.2 claims rMAH₂.2 hData.2.2.2.2.1 H vv
  dsimp only at hTow
  obtain ⟨rTow₁, hrTow₁⟩ : ∃ x, x = (jointTowerFixedProg Lq hL20 cs₁ bf₁.owner.sourceSeal.source claims rMAH₂.2 s₁.joint.switch).res H vv bJnt := ⟨_, rfl⟩
  obtain ⟨rTow₂, hrTow₂⟩ : ∃ x, x = (jointTowerFixedProg Lq hL20 cs₂ bf₂.owner.sourceSeal.source claims rMAH₂.2 s₂.joint.switch).res H vv bJnt := ⟨_, rfl⟩
  have hTowTr : rTow₁.2 = rTow₂.2 := by rw [hrTow₁, hrTow₂]; exact hTow.1
  obtain ⟨endTag, hendTag⟩ : ∃ x, x = (posTagKeyed Lq (by omega) JTrTag.stage.key rTow₂.2).res H vv (bJnt + jointTowerLen) := ⟨_, rfl⟩
  have hPtJnt : ∀ j, bJnt ≤ j → j < bJnt + jointTowerLen →
      ((jointTowerFixedProg Lq hL20 cs₁ bf₁.owner.sourceSeal.source claims rMAH₂.2 s₁.joint.switch).ptAt H vv bJnt j =
       (jointTowerFixedProg Lq hL20 cs₂ bf₂.owner.sourceSeal.source claims rMAH₂.2 s₂.joint.switch).ptAt H vv bJnt j) →
      (jOutcFixedProg Lq hL20 cs₁ C s₁ active bf₁ ws).ptAt H vv jOutBase j =
      (jOutcFixedProg Lq hL20 cs₂ C s₂ active bf₂ ws).ptAt H vv jOutBase j := fun j hj1 hj2 heq => by
    change (jOutcFixedProgGen Lq hL20 cs₁ tidA tidM tidH hdA hdM hdH C s₁ active bf₁ ws).ptAt H vv jOutBase j =
           (jOutcFixedProgGen Lq hL20 cs₂ tidA tidM tidH hdA hdM hdH C s₂ active bf₂ ws).ptAt H vv jOutBase j
    unfold jOutcFixedProgGen
    rw [ptAt_andThen_right_of H vv (jOutcHeadProg_ptLen Lq hL20 cs₁ tidA tidM C s₁ bf₁) rfl (by unfold bJnt bOpen bSl at hj1; omega) hrAM₁,
        ptAt_andThen_right_of H vv (jOutcHeadProg_ptLen Lq hL20 cs₂ tidA tidM C s₂ bf₂) rfl (by unfold bJnt bOpen bSl at hj1; omega) hrAM₂,
        hActEq,
        ptAt_andThen_right_of H vv (jOutcSlotsProg_ptLen Lq hL20 cs₁ tidH C hOutStg s₁ bf₁ slAct _ _ _ _) rfl (by unfold bJnt bOpen at hj1; omega) hrSl₁,
        ptAt_andThen_right_of H vv (jOutcSlotsProg_ptLen Lq hL20 cs₂ tidH C hOutStg s₂ bf₂ slAct _ _ _ _) rfl (by unfold bJnt bOpen at hj1; omega) hrSl₂]
    unfold jOutcOpenEndProg; dsimp only
    rw [hbf.2.2.2.2.1, hbf.2.2.2.2.2.1]
    change ((openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
        (QLOutC.geoA C.output) (QLOutC.geoH C.output) s₁.output.m s₁.output.a (s₁.output.h rAM.2.2.1)
        tM tA tH C.output.lay.nFunctionals true C.output.lay.logupSumClaim rSl.2.2.1.isSome cur1).andThen fun rMAH =>
      (jointTowerFixedProg Lq hL20 cs₁ bf₁.owner.sourceSeal.source claims rMAH.2 s₁.joint.switch).andThen fun rTow =>
      (posTagKeyed Lq (by omega) JTrTag.stage.key rTow.2).andThen fun endTag =>
        .ret (jOutcAssemble C bf₁ ws endTag rSl.2.1 rSl.2.2.1 rMAH.1 rTow.1 rTow.2)).ptAt H vv bOpen j =
      ((openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
        (QLOutC.geoA C.output) (QLOutC.geoH C.output) s₂.output.m s₂.output.a (s₂.output.h rAM.2.2.1)
        tM tA tH C.output.lay.nFunctionals true C.output.lay.logupSumClaim rSl.2.2.1.isSome cur1).andThen fun rMAH =>
      (jointTowerFixedProg Lq hL20 cs₂ bf₂.owner.sourceSeal.source claims rMAH.2 s₂.joint.switch).andThen fun rTow =>
      (posTagKeyed Lq (by omega) JTrTag.stage.key rTow.2).andThen fun endTag =>
        .ret (jOutcAssemble C bf₂ ws endTag rSl.2.1 rSl.2.2.1 rMAH.1 rTow.1 rTow.2)).ptAt H vv bOpen j
    have hMpt₁ := openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (QLOutC.geoA C.output) (QLOutC.geoH C.output) s₁.output.m s₁.output.a (s₁.output.h rAM.2.2.1)
      tM tA tH C.output.lay.nFunctionals true C.output.lay.logupSumClaim rSl.2.2.1.isSome cur1
    have hMpt₂ := openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (QLOutC.geoA C.output) (QLOutC.geoH C.output) s₂.output.m s₂.output.a (s₂.output.h rAM.2.2.1)
      tM tA tH C.output.lay.nFunctionals true C.output.lay.logupSumClaim rSl.2.2.1.isSome cur1
    rw [hMAHlen] at hMpt₁ hMpt₂
    rw [ptAt_andThen_right_of H vv hMpt₁ rfl hj1 hrMAH₁,
        ptAt_andThen_right_of H vv hMpt₂ rfl hj1 hrMAH₂, hMAHtr,
        ptAt_andThen_of_lt H vv (jointTowerFixedProg_ptLen Lq hL20 cs₁ _ _ _ _) hj1 hj2,
        ptAt_andThen_of_lt H vv (jointTowerFixedProg_ptLen Lq hL20 cs₂ _ _ _ _) hj1 hj2]
    exact heq
  refine ⟨fun hsM hsA hsH hsSrc hs2 hs3 hs4 hsBM => ?_,
    fun p hsp => ?_, fun p hsp => ?_, fun p hsp => ?_,
    fun p hsp => ?_, fun p hsp => ?_, fun p hsp => ?_, fun p hsp => ?_⟩
  · have hRes₁ : (jOutcFixedProg Lq hL20 cs₁ C s₁ active bf₁ ws).res H vv jOutBase =
        jOutcAssemble C bf₁ ws endTag rSl.2.1 rSl.2.2.1 rMAH₁.1 rTow₁.1 rTow₂.2 := by
      change (jOutcFixedProgGen Lq hL20 cs₁ tidA tidM tidH hdA hdM hdH C s₁ active bf₁ ws).res H vv jOutBase = _
      unfold jOutcFixedProgGen
      rw [res_andThen_of H vv (jOutcHeadProg_ptLen Lq hL20 cs₁ tidA tidM C s₁ bf₁) hrAM₁.symm, hActEq,
          res_andThen_of H vv (jOutcSlotsProg_ptLen Lq hL20 cs₁ tidH C hOutStg s₁ bf₁ slAct _ _ _ _) hrSl₁.symm]
      unfold jOutcOpenEndProg; dsimp only
      rw [hbf.2.2.2.2.1, hbf.2.2.2.2.2.1]
      change ((openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
          (QLOutC.geoA C.output) (QLOutC.geoH C.output) s₁.output.m s₁.output.a (s₁.output.h rAM.2.2.1)
          tM tA tH C.output.lay.nFunctionals true C.output.lay.logupSumClaim rSl.2.2.1.isSome cur1).andThen fun rMAH =>
        (jointTowerFixedProg Lq hL20 cs₁ bf₁.owner.sourceSeal.source claims rMAH.2 s₁.joint.switch).andThen fun rTow =>
        (posTagKeyed Lq (by omega) JTrTag.stage.key rTow.2).andThen fun endTag =>
          .ret (jOutcAssemble C bf₁ ws endTag rSl.2.1 rSl.2.2.1 rMAH.1 rTow.1 rTow.2)).res H vv bOpen = _
      have hMpt₁ := openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
        (QLOutC.geoA C.output) (QLOutC.geoH C.output) s₁.output.m s₁.output.a (s₁.output.h rAM.2.2.1)
        tM tA tH C.output.lay.nFunctionals true C.output.lay.logupSumClaim rSl.2.2.1.isSome cur1
      rw [hMAHlen] at hMpt₁
      rw [res_andThen_of H vv hMpt₁ hrMAH₁.symm, hMAHtr,
          res_andThen_of H vv (jointTowerFixedProg_ptLen Lq hL20 cs₁ _ _ _ _) hrTow₁.symm, hTowTr,
          res_andThen_of H vv (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key rTow₂.2) hendTag.symm]
      rfl
    have hRes₂ : (jOutcFixedProg Lq hL20 cs₂ C s₂ active bf₂ ws).res H vv jOutBase =
        jOutcAssemble C bf₂ ws endTag rSl.2.1 rSl.2.2.1 rMAH₂.1 rTow₂.1 rTow₂.2 := by
      change (jOutcFixedProgGen Lq hL20 cs₂ tidA tidM tidH hdA hdM hdH C s₂ active bf₂ ws).res H vv jOutBase = _
      unfold jOutcFixedProgGen
      rw [res_andThen_of H vv (jOutcHeadProg_ptLen Lq hL20 cs₂ tidA tidM C s₂ bf₂) hrAM₂.symm,
          res_andThen_of H vv (jOutcSlotsProg_ptLen Lq hL20 cs₂ tidH C hOutStg s₂ bf₂ slAct _ _ _ _) hrSl₂.symm]
      unfold jOutcOpenEndProg; dsimp only
      change ((openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
          (QLOutC.geoA C.output) (QLOutC.geoH C.output) s₂.output.m s₂.output.a (s₂.output.h rAM.2.2.1)
          tM tA tH C.output.lay.nFunctionals true C.output.lay.logupSumClaim rSl.2.2.1.isSome cur1).andThen fun rMAH =>
        (jointTowerFixedProg Lq hL20 cs₂ bf₂.owner.sourceSeal.source claims rMAH.2 s₂.joint.switch).andThen fun rTow =>
        (posTagKeyed Lq (by omega) JTrTag.stage.key rTow.2).andThen fun endTag =>
          .ret (jOutcAssemble C bf₂ ws endTag rSl.2.1 rSl.2.2.1 rMAH.1 rTow.1 rTow.2)).res H vv bOpen = _
      have hMpt₂ := openMAHFixedProg_ptLen Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
        (QLOutC.geoA C.output) (QLOutC.geoH C.output) s₂.output.m s₂.output.a (s₂.output.h rAM.2.2.1)
        tM tA tH C.output.lay.nFunctionals true C.output.lay.logupSumClaim rSl.2.2.1.isSome cur1
      rw [hMAHlen] at hMpt₂
      rw [res_andThen_of H vv hMpt₂ hrMAH₂.symm,
          res_andThen_of H vv (jointTowerFixedProg_ptLen Lq hL20 cs₂ _ _ _ _) hrTow₂.symm,
          res_andThen_of H vv (posTagKeyed_ptLen Lq (by omega) JTrTag.stage.key rTow₂.2) hendTag.symm]
      rfl
    have heMAH : rMAH₁ = rMAH₂ := hMAHs.2.2
      (fun p hp => hsM p (by unfold jOpenedCols; dsimp only; exact hp))
      (fun p hp => hsA p (by unfold jOpenedCols; dsimp only; exact hp))
      (fun p hp => hsH rAM.2.2.1 p (by unfold jOpenedCols; dsimp only; exact hp))
    have heTow : rTow₁ = rTow₂ := by rw [hrTow₁, hrTow₂]; exact hTow.2.1 hsSrc hs2 hs3 hs4 hsBM
    rw [hRes₁, hRes₂, heMAH, heTow]
    unfold jOutcAssemble
    rw [hbf.1, hbf.2.2.1, hbf.2.2.2.2.2.2.1, hbf.2.1]
    cases rSl.2.2.1 with
    | none => exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
    | some p =>
      cases rMAH₂.1 with
      | none => exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
      | some o =>
        dsimp only
        split_ifs with hc
        · cases InWire.validateStageWireShape _ _ with
          | error _ => exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
          | ok _ =>
            dsimp only
            cases finishCensusProjection _ with
            | none => exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
            | some fc =>
              dsimp only
              cases WideExec.projectWide fc with
              | none => exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
              | some _ =>
                dsimp only
                cases encodeJOutPure _ _ _ _ _ _ _ with
                | error _ => exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
                | ok fr =>
                  refine ⟨rfl, fun _ _ _ _ _ _ h₁ h₂ => ?_⟩
                  obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Option.some.inj h₁)
                  obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Option.some.inj h₂)
                  rfl
        · exact ⟨rfl, fun _ _ _ _ _ _ h _ => by cases h⟩
  · -- outA
    have hpLt : p.val < treePtLen tidA := by have := p.isLt; unfold treePtLen; omega
    have hBase : jTreeBase tidA = jOutBase := rfl
    rw [hBase]
    change (jOutcFixedProgGen Lq hL20 cs₁ tidA tidM tidH rfl rfl rfl C s₁ active bf₁ ws).ptAt H vv jOutBase (jOutBase + p.val) =
           (jOutcFixedProgGen Lq hL20 cs₂ tidA tidM tidH rfl rfl rfl C s₂ active bf₂ ws).ptAt H vv jOutBase (jOutBase + p.val)
    unfold jOutcFixedProgGen
    rw [ptAt_andThen_of_lt H vv (jOutcHeadProg_ptLen Lq hL20 cs₁ tidA tidM C s₁ bf₁) (by omega) (by unfold jOutcHeadLen; omega),
        ptAt_andThen_of_lt H vv (jOutcHeadProg_ptLen Lq hL20 cs₂ tidA tidM C s₂ bf₂) (by omega) (by unfold jOutcHeadLen; omega)]
    unfold jOutcHeadProg
    rw [ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs₁ tidA _) (by omega) (by omega),
        ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs₂ tidA _) (by omega) (by omega)]
    exact commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidA s₁.output.a s₂.output.a H vv jOutBase (jOutBase + p.val)
      fun q hq => by have : q = p := Fin.ext (by omega); subst this; exact ⟨by rw [hData.2.2.2.2.2.2.2.1.1.2], hsp⟩
  · -- segM 27
    have hpLt : p.val < treePtLen tidM := by have := p.isLt; unfold treePtLen; omega
    have hBase : jTreeBase tidM = jOutBase + treePtLen tidA := rfl
    rw [hBase]
    change (jOutcFixedProgGen Lq hL20 cs₁ tidA tidM tidH rfl rfl rfl C s₁ active bf₁ ws).ptAt H vv jOutBase (jOutBase + treePtLen tidA + p.val) =
           (jOutcFixedProgGen Lq hL20 cs₂ tidA tidM tidH rfl rfl rfl C s₂ active bf₂ ws).ptAt H vv jOutBase (jOutBase + treePtLen tidA + p.val)
    unfold jOutcFixedProgGen
    rw [ptAt_andThen_of_lt H vv (jOutcHeadProg_ptLen Lq hL20 cs₁ tidA tidM C s₁ bf₁) (by omega) (by unfold jOutcHeadLen; omega),
        ptAt_andThen_of_lt H vv (jOutcHeadProg_ptLen Lq hL20 cs₂ tidA tidM C s₂ bf₂) (by omega) (by unfold jOutcHeadLen; omega)]
    unfold jOutcHeadProg
    rw [ptAt_andThen_right_of H vv (commitTableFixedProg_ptLen Lq hL20 cs₁ tidA _) rfl (by omega)
          (commitTableFixedProg_res Lq hL20 cs₁ tidA s₁.output.a H vv jOutBase).symm,
        ptAt_andThen_right_of H vv (commitTableFixedProg_ptLen Lq hL20 cs₂ tidA _) rfl (by omega)
          (commitTableFixedProg_res Lq hL20 cs₂ tidA s₂.output.a H vv jOutBase).symm,
        ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs₁ tidM _) (by omega) (by omega),
        ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs₂ tidM _) (by omega) (by omega)]
    exact commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidM _ _ H vv (jOutBase + treePtLen tidA) (jOutBase + treePtLen tidA + p.val)
      fun q hq => by
        have : q = p := Fin.ext (by omega); subst this
        exact ⟨by rw [(mTab_dataEq 8 (cosetPt (rootFp 12)) hData.2.2.2.2.2.2.2.1.2.1).2], hsp⟩
  · -- outH
    have hpLt : p.val < treePtLen tidH := by have := p.isLt; unfold treePtLen; omega
    have hBase : jTreeBase tidH = bSl := rfl
    rw [hBase]
    change (jOutcFixedProgGen Lq hL20 cs₁ tidA tidM tidH rfl rfl rfl C s₁ active bf₁ ws).ptAt H vv jOutBase (bSl + p.val) =
           (jOutcFixedProgGen Lq hL20 cs₂ tidA tidM tidH rfl rfl rfl C s₂ active bf₂ ws).ptAt H vv jOutBase (bSl + p.val)
    unfold jOutcFixedProgGen
    rw [ptAt_andThen_right_of H vv (jOutcHeadProg_ptLen Lq hL20 cs₁ tidA tidM C s₁ bf₁) rfl (by omega) hrAM₁,
        ptAt_andThen_right_of H vv (jOutcHeadProg_ptLen Lq hL20 cs₂ tidA tidM C s₂ bf₂) rfl (by omega) hrAM₂,
        hActEq,
        ptAt_andThen_of_lt H vv (jOutcSlotsProg_ptLen Lq hL20 cs₁ tidH C hOutStg s₁ bf₁ slAct _ _ _ _) (by omega) (by unfold jOutcSlotsLen; omega),
        ptAt_andThen_of_lt H vv (jOutcSlotsProg_ptLen Lq hL20 cs₂ tidH C hOutStg s₂ bf₂ slAct _ _ _ _) (by omega) (by unfold jOutcSlotsLen; omega)]
    unfold jOutcSlotsProg
    rw [ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs₁ tidH _) (by omega) (by omega),
        ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs₂ tidH _) (by omega) (by omega)]
    exact commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs₂ tidH (s₁.output.h rAM.2.2.1) (s₂.output.h rAM.2.2.1) H vv bSl (bSl + p.val)
      fun q hq => by have : q = p := Fin.ext (by omega); subst this; exact ⟨by rw [(hData.2.2.2.2.2.2.2.1.2.2 rAM.2.2.1).2], hsp⟩
  · -- jointW2
    exact hPtJnt _ (by dsimp only [jTreeBase, bJnt]; rw [hbOpenEq]; omega)
      (by have := p.isLt; have := Nat.two_pow_pos (jTreeDepth (.inr .jointW2)); dsimp only [jTreeBase, bJnt]; rw [hbOpenEq]; unfold jointTowerLen jointTowerSuffixOff jointTowerFirstTrLen jointTowerW2Off treePtLen; omega)
      (hTow.2.2.1 p hsp)
  · -- jointW3
    exact hPtJnt _ (by dsimp only [jTreeBase, bJnt]; rw [hbOpenEq]; omega)
      (by have := p.isLt; have := Nat.two_pow_pos (jTreeDepth (.inr .jointW3)); have := Nat.two_pow_pos (jTreeDepth (.inr .jointW4)); dsimp only [jTreeBase, bJnt]; rw [hbOpenEq]; unfold jointTowerLen suffixLen laterRungLen laterRungTrLen laterRungTreeOff treePtLen; omega)
      (hTow.2.2.2.1 p hsp)
  · -- jointW4
    exact hPtJnt _ (by dsimp only [jTreeBase, bJnt]; rw [hbOpenEq]; omega)
      (by have := p.isLt; have := Nat.two_pow_pos (jTreeDepth (.inr .jointW4)); dsimp only [jTreeBase, bJnt]; rw [hbOpenEq]; unfold jointTowerLen suffixLen laterRungLen laterRungTrLen laterRungTreeOff treePtLen; omega)
      (hTow.2.2.2.2.1 p hsp)
  · -- jointBaseMask
    exact hPtJnt _ (by dsimp only [jTreeBase, bJnt]; rw [hbOpenEq]; omega)
      (by have := p.isLt; have := Nat.two_pow_pos (jTreeDepth (.inr .jointBaseMask)); dsimp only [jTreeBase, bJnt]; rw [hbOpenEq]; unfold jointTowerLen suffixLen baseLineLen baseLineTrLen treePtLen; omega)
      (hTow.2.2.2.2.2 p hsp)

/-- Helper: every `j < jRunPts` with `jRunSchedJ j = .leaf ⟨tid, p⟩` must equal `jTreeBase tid + p.val`. -/
theorem jRunSchedJ_eq_leaf_pos {Hdr PB Θ : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    {j : ℕ} {id : JLeafId} (hj : j < jRunPts) (hs : jRunSchedJ j = .leaf id) :
    j = jTreeBase id.1 + id.2.val := by
  have hsp := jRunSliceSpecJ hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs
  have hAt := jRunSchedJ_leaf_at id.1 id.2
  by_contra hne
  exact hsp.hleaf_inj j (jTreeBase id.1 + id.2.val) id id (Nat.zero_le _) (by omega)
    (Nat.zero_le _) (by omega) hs hAt.2 hne rfl

private theorem jRunTailProgOf_ptAt_out {Hdr : Type} {Lq : ℕ}
    (pIn₁ pIn₂ : PProg (QB Lq) Dig JStageOut)
    (pBlk₁ pBlk₂ : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JBlkChainOut)
    (pOut₁ pOut₂ : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JStageOut)
    (hdr : Hdr) (root : Dig) (v : ℕ) (st0₁ st0₂ : WireRun.RunState Committed)
    (H : QB Lq → Dig) (vv : ℕ → Dig) (j : ℕ) (hj1 : jOutBase ≤ j) (hj2 : j < jRunPts)
    (hInPt₁ : pIn₁.PtLen jIncLen) (hInPt₂ : pIn₂.PtLen jIncLen)
    (hBlkPt₁ : ∀ a st tg, (pBlk₁ a st tg).PtLen (jBlkLen * blocks))
    (hBlkPt₂ : ∀ a st tg, (pBlk₂ a st tg).PtLen (jBlkLen * blocks))
    (hOutPt₁ : ∀ a st tg, (pOut₁ a st tg).PtLen jOutcLen)
    (hOutPt₂ : ∀ a st tg, (pOut₂ a st tg).PtLen jOutcLen)
    (hSt0 : RunStateDataEq st0₁ st0₂)
    (hInIs : (pIn₁.res H vv jInBase).1.isSome = (pIn₂.res H vv jInBase).1.isSome)
    (hInSome : ∀ st₁ f₁ e₁ st₂ f₂ e₂, (pIn₁.res H vv jInBase).1 = some (st₁, f₁, e₁) → (pIn₂.res H vv jInBase).1 = some (st₂, f₂, e₂) →
      ((pBlk₁ true st₁ e₁).res H vv jBlkBase).2 = ((pBlk₂ true st₂ e₂).res H vv jBlkBase).2 ∧
      ((pBlk₁ true st₁ e₁).res H vv jBlkBase).1.isSome = ((pBlk₂ true st₂ e₂).res H vv jBlkBase).1.isSome ∧
      ∀ s₁ fs₁ t₁ s₂ fs₂ t₂, ((pBlk₁ true st₁ e₁).res H vv jBlkBase).1 = some (s₁, fs₁, t₁) →
        ((pBlk₂ true st₂ e₂).res H vv jBlkBase).1 = some (s₂, fs₂, t₂) →
        RunStateDataEq s₁ s₂ ∧ t₁ = t₂)
    (hBlkFalse : ((pBlk₁ false { st0₁ with transcript := (pIn₁.res H vv jInBase).2 } zeroDig).res H vv jBlkBase).2 =
      ((pBlk₂ false { st0₂ with transcript := (pIn₂.res H vv jInBase).2 } zeroDig).res H vv jBlkBase).2)
    (hOutEq : ∀ a (bf₁ bf₂ : WireRun.RunState Committed), RunStateDataEq bf₁ bf₂ → ∀ tg,
      (pOut₁ a bf₁ tg).ptAt H vv jOutBase j = (pOut₂ a bf₂ tg).ptAt H vv jOutBase j) :
    (jRunTailProgOf Lq pIn₁ pBlk₁ pOut₁ hdr root v st0₁).ptAt H vv jInBase j =
    (jRunTailProgOf Lq pIn₂ pBlk₂ pOut₂ hdr root v st0₂).ptAt H vv jInBase j := by
  have hb4 : jInBase + jIncLen = jBlkBase := rfl
  have hb5 : jBlkBase + jBlkLen * blocks = jOutBase := rfl
  have hgeBlk : jBlkBase ≤ j := by unfold jOutBase at hj1; omega
  have hltOut : j < jOutBase + jOutcLen := by unfold jRunPts at hj2; exact hj2
  unfold jRunTailProgOf
  rw [ptAt_andThen_right_of H vv hInPt₁ hb4 hgeBlk rfl, ptAt_andThen_right_of H vv hInPt₂ hb4 hgeBlk rfl]
  cases ho1 : (pIn₁.res H vv jInBase).1 with
  | none =>
    have ho2 : (pIn₂.res H vv jInBase).1 = none := by
      cases h2 : (pIn₂.res H vv jInBase).1 with | none => rfl | some _ => rw [ho1, h2] at hInIs; cases hInIs
    rw [ho2]
    rw [ptAt_andThen_right_of H vv (hBlkPt₁ false _ _) hb5 hj1 rfl,
        ptAt_andThen_right_of H vv (hBlkPt₂ false _ _) hb5 hj1 rfl]
    rw [ptAt_andThen_of_lt H vv (hOutPt₁ false _ _) hj1 hltOut,
        ptAt_andThen_of_lt H vv (hOutPt₂ false _ _) hj1 hltOut]
    exact hOutEq false _ _ (runStateDataEq_withTr hSt0 hBlkFalse) zeroDig
  | some p1 =>
    obtain ⟨st1₁, f1₁, tag1₁⟩ := p1
    cases ho2 : (pIn₂.res H vv jInBase).1 with
    | none => rw [ho1, ho2] at hInIs; cases hInIs
    | some p2 =>
      obtain ⟨st1₂, f1₂, tag1₂⟩ := p2
      obtain ⟨hBTr, hBIs, hBSome⟩ := hInSome st1₁ f1₁ tag1₁ st1₂ f1₂ tag1₂ ho1 ho2
      rw [ptAt_andThen_right_of H vv (hBlkPt₁ true st1₁ tag1₁) hb5 hj1 rfl,
          ptAt_andThen_right_of H vv (hBlkPt₂ true st1₂ tag1₂) hb5 hj1 rfl]
      cases hb1 : ((pBlk₁ true st1₁ tag1₁).res H vv jBlkBase).1 with
      | none =>
        have hb2 : ((pBlk₂ true st1₂ tag1₂).res H vv jBlkBase).1 = none := by
          cases h2 : ((pBlk₂ true st1₂ tag1₂).res H vv jBlkBase).1 with | none => rfl | some _ => rw [hb1, h2] at hBIs; cases hBIs
        rw [hb2]
        rw [ptAt_andThen_of_lt H vv (hOutPt₁ false _ _) hj1 hltOut,
            ptAt_andThen_of_lt H vv (hOutPt₂ false _ _) hj1 hltOut]
        exact hOutEq false _ _ (runStateDataEq_withTr hSt0 hBTr) zeroDig
      | some pB1 =>
        obtain ⟨st26₁, fsB₁, tag26₁⟩ := pB1
        cases hb2 : ((pBlk₂ true st1₂ tag1₂).res H vv jBlkBase).1 with
        | none => rw [hb1, hb2] at hBIs; cases hBIs
        | some pB2 =>
          obtain ⟨st26₂, fsB₂, tag26₂⟩ := pB2
          obtain ⟨hSt26, hTag26⟩ := hBSome st26₁ fsB₁ tag26₁ st26₂ fsB₂ tag26₂ hb1 hb2
          subst hTag26
          rw [ptAt_andThen_of_lt H vv (hOutPt₁ true st26₁ tag26₁) hj1 hltOut,
              ptAt_andThen_of_lt H vv (hOutPt₂ true st26₂ tag26₁) hj1 hltOut]
          exact hOutEq true st26₁ st26₂ hSt26 tag26₁

private theorem jRunTailProgOf_res {Hdr : Type} {Lq : ℕ}
    (pIn₁ pIn₂ : PProg (QB Lq) Dig JStageOut)
    (pBlk₁ pBlk₂ : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JBlkChainOut)
    (pOut₁ pOut₂ : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JStageOut)
    (hdr : Hdr) (root : Dig) (v : ℕ) (st0₁ st0₂ : WireRun.RunState Committed)
    (H : QB Lq → Dig) (vv : ℕ → Dig)
    (hInPt₁ : pIn₁.PtLen jIncLen) (hInPt₂ : pIn₂.PtLen jIncLen)
    (hBlkPt₁ : ∀ a st tg, (pBlk₁ a st tg).PtLen (jBlkLen * blocks))
    (hBlkPt₂ : ∀ a st tg, (pBlk₂ a st tg).PtLen (jBlkLen * blocks))
    (hOutPt₁ : ∀ a st tg, (pOut₁ a st tg).PtLen jOutcLen)
    (hOutPt₂ : ∀ a st tg, (pOut₂ a st tg).PtLen jOutcLen)
    (hInIs : (pIn₁.res H vv jInBase).1.isSome = (pIn₂.res H vv jInBase).1.isSome)
    (hInSome : ∀ st₁ f₁ e₁ st₂ f₂ e₂, (pIn₁.res H vv jInBase).1 = some (st₁, f₁, e₁) → (pIn₂.res H vv jInBase).1 = some (st₂, f₂, e₂) →
      f₁ = f₂ ∧
      ((pBlk₁ true st₁ e₁).res H vv jBlkBase).1.isSome = ((pBlk₂ true st₂ e₂).res H vv jBlkBase).1.isSome ∧
      ∀ s₁ fs₁ t₁ s₂ fs₂ t₂, ((pBlk₁ true st₁ e₁).res H vv jBlkBase).1 = some (s₁, fs₁, t₁) →
        ((pBlk₂ true st₂ e₂).res H vv jBlkBase).1 = some (s₂, fs₂, t₂) →
        fs₁ = fs₂ ∧
        ((pOut₁ true s₁ t₁).res H vv jOutBase).1.isSome = ((pOut₂ true s₂ t₂).res H vv jOutBase).1.isSome ∧
        ∀ u₁ fO₁ w₁ u₂ fO₂ w₂, ((pOut₁ true s₁ t₁).res H vv jOutBase).1 = some (u₁, fO₁, w₁) →
          ((pOut₂ true s₂ t₂).res H vv jOutBase).1 = some (u₂, fO₂, w₂) → fO₁ = fO₂) :
    (jRunTailProgOf Lq pIn₁ pBlk₁ pOut₁ hdr root v st0₁).res H vv jInBase =
    (jRunTailProgOf Lq pIn₂ pBlk₂ pOut₂ hdr root v st0₂).res H vv jInBase := by
  have hb4 : jInBase + jIncLen = jBlkBase := rfl
  have hb5 : jBlkBase + jBlkLen * blocks = jOutBase := rfl
  unfold jRunTailProgOf
  rw [PProg.res_andThen H vv _ _ jIncLen jInBase hInPt₁,
      PProg.res_andThen H vv _ _ jIncLen jInBase hInPt₂, hb4]
  cases ho1 : (pIn₁.res H vv jInBase).1 with
  | none =>
    have ho2 : (pIn₂.res H vv jInBase).1 = none := by
      cases h2 : (pIn₂.res H vv jInBase).1 with | none => rfl | some _ => rw [ho1, h2] at hInIs; cases hInIs
    rw [ho2]
    rw [PProg.res_andThen H vv _ _ (jBlkLen * blocks) jBlkBase (hBlkPt₁ false _ _),
        PProg.res_andThen H vv _ _ (jBlkLen * blocks) jBlkBase (hBlkPt₂ false _ _), hb5,
        PProg.res_andThen H vv _ _ jOutcLen jOutBase (hOutPt₁ false _ _),
        PProg.res_andThen H vv _ _ jOutcLen jOutBase (hOutPt₂ false _ _)]
  | some p1 =>
    obtain ⟨st1₁, f1₁, tag1₁⟩ := p1
    cases ho2 : (pIn₂.res H vv jInBase).1 with
    | none => rw [ho1, ho2] at hInIs; cases hInIs
    | some p2 =>
      obtain ⟨st1₂, f1₂, tag1₂⟩ := p2
      obtain ⟨hfIn, hBIs, hBSome⟩ := hInSome st1₁ f1₁ tag1₁ st1₂ f1₂ tag1₂ ho1 ho2
      rw [PProg.res_andThen H vv _ _ (jBlkLen * blocks) jBlkBase (hBlkPt₁ true st1₁ tag1₁),
          PProg.res_andThen H vv _ _ (jBlkLen * blocks) jBlkBase (hBlkPt₂ true st1₂ tag1₂), hb5]
      cases hb1 : ((pBlk₁ true st1₁ tag1₁).res H vv jBlkBase).1 with
      | none =>
        have hb2 : ((pBlk₂ true st1₂ tag1₂).res H vv jBlkBase).1 = none := by
          cases h2 : ((pBlk₂ true st1₂ tag1₂).res H vv jBlkBase).1 with | none => rfl | some _ => rw [hb1, h2] at hBIs; cases hBIs
        rw [hb2]
        rw [PProg.res_andThen H vv _ _ jOutcLen jOutBase (hOutPt₁ false _ _),
            PProg.res_andThen H vv _ _ jOutcLen jOutBase (hOutPt₂ false _ _)]
      | some pB1 =>
        obtain ⟨st26₁, fsB₁, tag26₁⟩ := pB1
        cases hb2 : ((pBlk₂ true st1₂ tag1₂).res H vv jBlkBase).1 with
        | none => rw [hb1, hb2] at hBIs; cases hBIs
        | some pB2 =>
          obtain ⟨st26₂, fsB₂, tag26₂⟩ := pB2
          obtain ⟨hfsB, hOIs, hOSome⟩ := hBSome st26₁ fsB₁ tag26₁ st26₂ fsB₂ tag26₂ hb1 hb2
          rw [PProg.res_andThen H vv _ _ jOutcLen jOutBase (hOutPt₁ true st26₁ tag26₁),
              PProg.res_andThen H vv _ _ jOutcLen jOutBase (hOutPt₂ true st26₂ tag26₂)]
          dsimp only [PProg.res]
          cases hoO1 : ((pOut₁ true st26₁ tag26₁).res H vv jOutBase).1 with
          | none =>
            have hoO2 : ((pOut₂ true st26₂ tag26₂).res H vv jOutBase).1 = none := by
              cases h2 : ((pOut₂ true st26₂ tag26₂).res H vv jOutBase).1 with | none => rfl | some _ => rw [hoO1, h2] at hOIs; cases hOIs
            rw [hoO2]
          | some pO1 =>
            obtain ⟨st27₁, fO₁, tag27₁⟩ := pO1
            cases hoO2 : ((pOut₂ true st26₂ tag26₂).res H vv jOutBase).1 with
            | none => rw [hoO1, hoO2] at hOIs; cases hOIs
            | some pO2 =>
              obtain ⟨st27₂, fO₂, tag27₂⟩ := pO2
              have hfO := hOSome st27₁ fO₁ tag27₁ st27₂ fO₂ tag27₂ hoO1 hoO2
              rw [hfIn, hfsB, hfO]

/-- **Whole-run leaf-salt independence (`hleaf_indep`)**: changing leaf salt `id` does not change
the query at any earlier leaf `id'` (in fact, at any leaf `id' ≠ id`). -/
theorem jRunFixedProg_leaf_indep {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (H : QB Lq → Dig)
    (i' i : Fin jZKShape.pts) (id' id : JLeafId)
    (hlt : i'.val < i.val) (hi' : i'.val < jRunPts) (hi : i.val < jRunPts)
    (hs' : jRunSchedJ i'.val = .leaf id') (hs : jRunSchedJ i.val = .leaf id)
    (cs : JFullSaltedCoins rJ tJ rB tB) (v : Fin jZKShape.pts → Dig) (e : Dig) :
    PProg.ptsOf (jPadQ Lq hL20) (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x (jCoinsSetLeaf cs id e)) H v i' =
      PProg.ptsOf (jPadQ Lq hL20) (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) H v i' := by
  have hsp := jRunSliceSpecJ hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs
  have hneId : id' ≠ id := hsp.hleaf_inj i'.val i.val id' id (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) hs' hs (by omega)
  have hpos : i'.val = jTreeBase id'.1 + id'.2.val :=
    jRunSchedJ_eq_leaf_pos hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs hi' hs'
  have hSaltEq : jLeafSalt (jCoinsSetLeaf cs id e) id' = jLeafSalt cs id' :=
    (jFullSaltedSaltLens rJ tJ rB tB).get_set_ne cs e hneId.symm
  set cs₁ := jCoinsSetLeaf cs id e
  set vv := extend v
  obtain ⟨ver, hVerDef⟩ : ∃ w, w = verdictOf x := ⟨_, rfl⟩
  obtain ⟨P0, hP0Def⟩ : ∃ P, P = dInstStatic cfg ver := ⟨_, rfl⟩
  obtain ⟨s₁, hs1Def⟩ : ∃ s, s = dSampleStatic R hR hWeights hIn hOut cfg dBase x cs₁ := ⟨_, rfl⟩
  obtain ⟨s₂, hs2Def⟩ : ∃ s, s = dSampleStatic R hR hWeights hIn hOut cfg dBase x cs := ⟨_, rfl⟩
  have hData : SampleDataEq s₁ s₂ := by
    rw [hs1Def, hs2Def]; exact dSampleStatic_setLeaf_dataEq R hR hWeights hIn hOut cfg dBase x cs id e
  have hs₁ : SampleShapeInv s₁ := hs1Def ▸ dSampleStatic_invariants Lq hL20 R hR hWeights hIn hOut cfg dBase x cs₁
  have hs₂ : SampleShapeInv s₂ := hs2Def ▸ dSampleStatic_invariants Lq hL20 R hR hWeights hIn hOut cfg dBase x cs
  obtain ⟨C, hC⟩ : ∃ C, C = shieldConfigR lrV2 P0 := ⟨_, rfl⟩
  obtain ⟨bad, hBad⟩ : ∃ b, b = shieldBad P0 := ⟨_, rfl⟩
  have hInStg : ∀ cx, StgSame (C.input.bp cx) jIncP0 := hC ▸ shieldConfigR_inc_stgSame P0
  have hBlkStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP := hC ▸ shieldConfigR_blk_stgSame P0
  have hOutStg : StgSame C.output.bp cCfg.output.bp := hC ▸ shieldConfigR_outc_stgSame P0
  have hptEq : (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs₁).ptAt H vv 0 (jTreeBase id'.1 + id'.2.val) =
      (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs).ptAt H vv 0 (jTreeBase id'.1 + id'.2.val) := by
    have hb1 : 0 + jTeLen = jHdrBase := rfl
    have hb2 : jHdrBase + 7 = jSrcBase := rfl
    have hb3 : jSrcBase + jSrcLen = jInBase := rfl
    have hb4 : jInBase + jIncLen = jBlkBase := rfl
    unfold jRunFixedProg; dsimp only
    rw [← hVerDef, ← hP0Def, ← hs1Def, ← hs2Def, ← hC, ← hBad]
    obtain ⟨treeTok, hTok₁⟩ : ∃ t : MerkleLevels 11, t = (commitTableFixedProg Lq hL20 cs₁ (.inl .te) s₁.token).res H vv 0 := ⟨_, rfl⟩
    have hTok₂ : treeTok = (commitTableFixedProg Lq hL20 cs (.inl .te) s₂.token).res H vv 0 := by
      rw [hTok₁, commitTableFixedProg_res, commitTableFixedProg_res]
    let t0 : Tr := ⟨vv jHdrTipIdx, 0, JTrTag.stage.key⟩
    have hSrcRowsEq :
        (⟨(s₁.prepared.filled s₁.unusedJoint).map Fp2.fromBase, s₁.joint.sourcePads.map Fp2.fromBase, s₁.joint.sourceU⟩ : SourceRows) =
        ⟨(s₂.prepared.filled s₂.unusedJoint).map Fp2.fromBase, s₂.joint.sourcePads.map Fp2.fromBase, s₂.joint.sourceU⟩ := by
      rw [hData.1, hData.2.1, hData.2.2.1, hData.2.2.2.1]
    set srcRows : SourceRows := ⟨(s₂.prepared.filled s₂.unusedJoint).map Fp2.fromBase, s₂.joint.sourcePads.map Fp2.fromBase, s₂.joint.sourceU⟩
    obtain ⟨odSrc₁, hSrc₁⟩ : ∃ o, o = (commitTowerTreeFixedProg Lq hL20 cs₁ (.inr .jointSrc) shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords srcRows s₁.joint.sourceSalt).res H vv jSrcBase := ⟨_, rfl⟩
    obtain ⟨odSrc₂, hSrc₂⟩ : ∃ o, o = (commitTowerTreeFixedProg Lq hL20 cs (.inr .jointSrc) shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords srcRows s₂.joint.sourceSalt).res H vv jSrcBase := ⟨_, rfl⟩
    have hodSrcEq : OracleDataEq odSrc₁ odSrc₂ := by
      unfold OracleDataEq; rw [hSrc₁, hSrc₂, commitTowerTreeFixedProg_res, commitTowerTreeFixedProg_res]
      exact ⟨rfl, rfl, rfl, rfl⟩
    let st0₁ := mkStartState s₁ t0 odSrc₁
    let st0₂ := mkStartState s₂ t0 odSrc₂
    obtain ⟨hSt0, hSt0S⟩ := mkStartState_eq hData t0 hodSrcEq
    -- Helper to advance past Steps 1–3 (`te`, `jHdr`, `jointSrc`) into `jRunTailProg` for `j ≥ jInBase`:
    have hSkipPre : ∀ j, jInBase ≤ j →
        ((commitTableFixedProg Lq hL20 cs₁ (.inl .te) s₁.token).andThen fun tTok =>
          (jHdrFixedProg Lq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh tTok.getRoot ver).andThen fun t0' =>
          (commitTowerTreeFixedProg Lq hL20 cs₁ (.inr .jointSrc) shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords
            ⟨(s₁.prepared.filled s₁.unusedJoint).map Fp2.fromBase, s₁.joint.sourcePads.map Fp2.fromBase, s₁.joint.sourceU⟩ s₁.joint.sourceSalt).andThen fun odS =>
          jRunTailProg Lq hL20 cs₁ C bad s₁ cfg.hdr ver tTok (mkStartState s₁ t0' odS)).ptAt H vv 0 j =
        (jRunTailProg Lq hL20 cs₁ C bad s₁ cfg.hdr ver treeTok st0₁).ptAt H vv jInBase j ∧
        ((commitTableFixedProg Lq hL20 cs (.inl .te) s₂.token).andThen fun tTok =>
          (jHdrFixedProg Lq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh tTok.getRoot ver).andThen fun t0' =>
          (commitTowerTreeFixedProg Lq hL20 cs (.inr .jointSrc) shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords
            ⟨(s₂.prepared.filled s₂.unusedJoint).map Fp2.fromBase, s₂.joint.sourcePads.map Fp2.fromBase, s₂.joint.sourceU⟩ s₂.joint.sourceSalt).andThen fun odS =>
          jRunTailProg Lq hL20 cs C bad s₂ cfg.hdr ver tTok (mkStartState s₂ t0' odS)).ptAt H vv 0 j =
        (jRunTailProg Lq hL20 cs C bad s₂ cfg.hdr ver treeTok st0₂).ptAt H vv jInBase j := fun j hj => by
      have hge1 : jHdrBase ≤ j := by unfold jInBase jSrcBase at hj; omega
      have hge2 : jSrcBase ≤ j := by unfold jInBase at hj; omega
      constructor
      · rw [ptAt_andThen_right_of H vv (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl .te) _) hb1 hge1 hTok₁,
            ptAt_andThen_right_of H vv (jHdrFixedProg_ptLen hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver) hb2 hge2
              (jHdrFixedProg_res_eq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver H vv).symm,
            hSrcRowsEq,
            ptAt_andThen_right_of H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ (.inr .jointSrc) _ _ _ _) hb3 hj hSrc₁]
      · rw [ptAt_andThen_right_of H vv (commitTableFixedProg_ptLen Lq hL20 cs (.inl .te) _) hb1 hge1 hTok₂,
            ptAt_andThen_right_of H vv (jHdrFixedProg_ptLen hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver) hb2 hge2
              (jHdrFixedProg_res_eq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver H vv).symm,
            ptAt_andThen_right_of H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs (.inr .jointSrc) _ _ _ _) hb3 hj hSrc₂]
    -- Stage `IN-C` salt-invariance
    have hInS := jIncFixedProg_saltInv Lq hL20 cfg ver cs₁ cs hData hs₁ hs₂ treeTok true hSt0 hSt0S H vv
    dsimp only at hInS; rw [← hP0Def, ← hC] at hInS
    have hInPt₁ : (jIncFixedProg Lq hL20 cs₁ C s₁ treeTok true st0₁).PtLen jIncLen :=
      ptLen_of_sliceSpecJ (jIncSliceSpecJ hL20 (fun _ => ∅) cs₁ C hInStg s₁ treeTok true st0₁
        1 0 (by decide) (fun _ => trChainTip 0 1 Nat.zero_lt_one) rfl rfl (by decide))
    have hInPt₂ : (jIncFixedProg Lq hL20 cs C s₂ treeTok true st0₂).PtLen jIncLen :=
      ptLen_of_sliceSpecJ (jIncSliceSpecJ hL20 (fun _ => ∅) cs C hInStg s₂ treeTok true st0₂
        1 0 (by decide) (fun _ => trChainTip 0 1 Nat.zero_lt_one) rfl rfl (by decide))
    have hBlkPt₁ : ∀ a st tg, (jBlkChainFixedProg Lq hL20 cs₁ C bad s₁ 0 blocks (by decide) a st tg).PtLen (jBlkLen * blocks) :=
      fun a st tg => (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₁ C hBlkStg bad s₁ 0 blocks (by decide) a st tg).1
    have hBlkPt₂ : ∀ a st tg, (jBlkChainFixedProg Lq hL20 cs C bad s₂ 0 blocks (by decide) a st tg).PtLen (jBlkLen * blocks) :=
      fun a st tg => (jBlkChainFixedProg_ptLen_resIndepH hL20 cs C hBlkStg bad s₂ 0 blocks (by decide) a st tg).1
    have hOutPt₁ : ∀ a st tg, (jOutcFixedProg Lq hL20 cs₁ C s₁ a st tg).PtLen jOutcLen :=
      fun a st tg => (jOutcFixedProg_ptLen_resIndepH hL20 cs₁ C hOutStg s₁ a st tg).1
    have hOutPt₂ : ∀ a st tg, (jOutcFixedProg Lq hL20 cs C s₂ a st tg).PtLen jOutcLen :=
      fun a st tg => (jOutcFixedProg_ptLen_resIndepH hL20 cs C hOutStg s₂ a st tg).1
    -- Helper: step into `jBlkChainFixedProg` for any block leaf `j` in `[jBlkBase, jOutBase)`.
    have hInTailBlk : ∀ (k : Fin blocks) (tid : JTreeId) (p : Fin (2 ^ jTreeDepth tid)),
        jBlkBase + jBlkLen * k.val ≤ jTreeBase tid + p.val →
        jTreeBase tid + p.val < jBlkBase + jBlkLen * (k.val + 1) →
        (tid = .inr (.blkA k) ∨ tid = .inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩) ∨
         tid = .inr (.blkH k) ∨ tid = .inr (.blkW2 k) ∨ tid = .inr (.blkW3 k) ∨
         tid = .inr (.blkW4 k) ∨ tid = .inr (.blkBaseMask k)) →
        jLeafSalt cs₁ ⟨tid, p⟩ = jLeafSalt cs ⟨tid, p⟩ →
        (jRunTailProg Lq hL20 cs₁ C bad s₁ cfg.hdr ver treeTok st0₁).ptAt H vv jInBase (jTreeBase tid + p.val) =
        (jRunTailProg Lq hL20 cs C bad s₂ cfg.hdr ver treeTok st0₂).ptAt H vv jInBase (jTreeBase tid + p.val) := fun k tid p hj1 hj2 htid hsp => by
      have hgeBlk : jBlkBase ≤ jTreeBase tid + p.val := by omega
      have hltOut : jTreeBase tid + p.val < jOutBase := by
        have : k.val + 1 ≤ blocks := k.isLt
        have := Nat.mul_le_mul_left jBlkLen this
        unfold jOutBase; omega
      obtain ⟨rIn₁, hrIn₁⟩ : ∃ x, x = (jIncFixedProg Lq hL20 cs₁ C s₁ treeTok true st0₁).res H vv jInBase := ⟨_, rfl⟩
      obtain ⟨rIn₂, hrIn₂⟩ : ∃ x, x = (jIncFixedProg Lq hL20 cs C s₂ treeTok true st0₂).res H vv jInBase := ⟨_, rfl⟩
      rw [← hrIn₁, ← hrIn₂] at hInS
      unfold jRunTailProg jRunTailProgOf
      rw [ptAt_andThen_right_of H vv hInPt₁ hb4 hgeBlk hrIn₁, ptAt_andThen_right_of H vv hInPt₂ hb4 hgeBlk hrIn₂]
      cases ho1 : rIn₁.1 with
      | none =>
        have ho2 : rIn₂.1 = none := by
          cases h2 : rIn₂.1 with | none => rfl | some _ => have := hInS.2.1; rw [ho1, h2] at this; cases this
        rw [ho2]
        rw [ptAt_andThen_of_lt H vv (hBlkPt₁ false _ _) hgeBlk hltOut,
            ptAt_andThen_of_lt H vv (hBlkPt₂ false _ _) hgeBlk hltOut]
        have hbfN : RunStateDataEq { st0₁ with transcript := rIn₁.2 } { st0₂ with transcript := rIn₂.2 } :=
          ⟨hSt0.1, hSt0.2.1, hSt0.2.2.1, hInS.1, hSt0.2.2.2.2.1, hSt0.2.2.2.2.2.1, hSt0.2.2.2.2.2.2.1,
           hSt0.2.2.2.2.2.2.2.1, hSt0.2.2.2.2.2.2.2.2.1, hSt0.2.2.2.2.2.2.2.2.2⟩
        have hch := jBlkChainFixedProg_saltInv Lq hL20 cfg ver cs₁ cs hData hs₁ hs₂ H vv blocks 0 (by decide) false hbfN (runStateShapeEq_withTr hSt0S hInS.1) zeroDig
        dsimp only at hch; rw [← hP0Def, ← hC, ← hBad, show jBlkBase + jBlkLen * 0 = jBlkBase by omega] at hch
        exact hch.2.2.2.2 k (Nat.zero_le _) (by simp [k.isLt]) tid p hj1 hj2 htid hsp
      | some p1 =>
        obtain ⟨st1₁, f1₁, tag1₁⟩ := p1
        cases ho2 : rIn₂.1 with
        | none => have := hInS.2.1; rw [ho1, ho2] at this; cases this
        | some p2 =>
          obtain ⟨st1₂, f1₂, tag1₂⟩ := p2
          obtain ⟨hSt1, hSt1S, hTag1⟩ := hInS.2.2.1 st1₁ f1₁ tag1₁ st1₂ f1₂ tag1₂ ho1 ho2
          subst hTag1
          rw [ptAt_andThen_of_lt H vv (hBlkPt₁ true st1₁ tag1₁) hgeBlk hltOut,
              ptAt_andThen_of_lt H vv (hBlkPt₂ true st1₂ tag1₁) hgeBlk hltOut]
          have hch := jBlkChainFixedProg_saltInv Lq hL20 cfg ver cs₁ cs hData hs₁ hs₂ H vv blocks 0 (by decide) true hSt1 hSt1S tag1₁
          dsimp only at hch; rw [← hP0Def, ← hC, ← hBad, show jBlkBase + jBlkLen * 0 = jBlkBase by omega] at hch
          exact hch.2.2.2.2 k (Nat.zero_le _) (by simp [k.isLt]) tid p hj1 hj2 htid hsp
    -- Helper: step into `jOutcFixedProg` for any OUT-C leaf `j` in `[jOutBase, jRunPts)`.
    have hInTailOut : ∀ j, jOutBase ≤ j → j < jRunPts →
        (∀ a (bf₁ bf₂ : WireRun.RunState Committed), RunStateDataEq bf₁ bf₂ → ∀ tg,
          (jOutcFixedProg Lq hL20 cs₁ C s₁ a bf₁ tg).ptAt H vv jOutBase j =
          (jOutcFixedProg Lq hL20 cs C s₂ a bf₂ tg).ptAt H vv jOutBase j) →
        (jRunTailProg Lq hL20 cs₁ C bad s₁ cfg.hdr ver treeTok st0₁).ptAt H vv jInBase j =
        (jRunTailProg Lq hL20 cs C bad s₂ cfg.hdr ver treeTok st0₂).ptAt H vv jInBase j := fun j hj1 hj2 hOutEq => by
      unfold jRunTailProg
      refine jRunTailProgOf_ptAt_out _ _ _ _ _ _ cfg.hdr treeTok.getRoot ver st0₁ st0₂ H vv j hj1 hj2
        hInPt₁ hInPt₂ hBlkPt₁ hBlkPt₂ hOutPt₁ hOutPt₂ hSt0 hInS.2.1 ?_ ?_ hOutEq
      · intro st1₁ f1₁ tag1₁ st1₂ f1₂ tag1₂ ho1 ho2
        obtain ⟨hSt1, hSt1S, hTag1⟩ := hInS.2.2.1 st1₁ f1₁ tag1₁ st1₂ f1₂ tag1₂ ho1 ho2
        subst hTag1
        have hch := jBlkChainFixedProg_saltInv Lq hL20 cfg ver cs₁ cs hData hs₁ hs₂ H vv blocks 0 (by decide) true hSt1 hSt1S tag1₁
        dsimp only at hch; rw [← hP0Def, ← hC, ← hBad, show jBlkBase + jBlkLen * 0 = jBlkBase by omega] at hch
        exact ⟨hch.1, hch.2.1, fun s₁ fs₁ t₁ s₂ fs₂ t₂ h1 h2 =>
          let ⟨hd, _, ht⟩ := hch.2.2.1 s₁ fs₁ t₁ s₂ fs₂ t₂ h1 h2; ⟨hd, ht⟩⟩
      · have hch := jBlkChainFixedProg_saltInv Lq hL20 cfg ver cs₁ cs hData hs₁ hs₂ H vv blocks 0 (by decide) false
          (runStateDataEq_withTr hSt0 hInS.1) (runStateShapeEq_withTr hSt0S hInS.1) zeroDig
        dsimp only at hch; rw [← hP0Def, ← hC, ← hBad, show jBlkBase + jBlkLen * 0 = jBlkBase by omega] at hch
        exact hch.1
    -- Now dispatch on the 194 trees via `cases id'`!
    rcases id' with ⟨tid', p'⟩
    dsimp only
    rcases tid' with ep | tw
    · cases ep with
      | te =>
        have hpLt : p'.val < treePtLen (.inl .te) := by
          have := p'.isLt; have := Nat.two_pow_pos (jTreeDepth (.inl .te)); unfold treePtLen; omega
        rw [show jTreeBase (.inl .te) = 0 from rfl, Nat.zero_add,
            ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl .te) _) (Nat.zero_le _) (by omega),
            ptAt_andThen_of_lt H vv (commitTableFixedProg_ptLen Lq hL20 cs (.inl .te) _) (Nat.zero_le _) (by omega)]
        exact commitTableFixedProg_ptAt_det Lq hL20 cs₁ cs (.inl .te) s₁.token s₂.token H vv 0 p'.val
          fun q hq => by have : q = p' := Fin.ext (by omega); subst this; exact ⟨by rw [hData.2.2.2.2.2.1.2], hSaltEq⟩
      | inA =>
        have h1 : jInBase ≤ jTreeBase (.inl .inA) + p'.val := by dsimp only [jTreeBase]; omega
        have hpLt : p'.val < treePtLen (.inl .inA) := by
          have := p'.isLt; have := Nat.two_pow_pos (jTreeDepth (.inl .inA)); unfold treePtLen; omega
        have h2 : jTreeBase (.inl .inA) + p'.val < jBlkBase := by
          dsimp only [jTreeBase]; unfold jBlkBase jIncLen jIncLenGen jIncAMHeadLen; omega
        rw [(hSkipPre _ h1).1, (hSkipPre _ h1).2]
        unfold jRunTailProg jRunTailProgOf
        rw [ptAt_andThen_of_lt H vv hInPt₁ h1 h2, ptAt_andThen_of_lt H vv hInPt₂ h1 h2]
        exact hInS.2.2.2.2.1 p' hSaltEq
      | inH =>
        have h1 : jInBase ≤ jTreeBase (.inl .inH) + p'.val := by dsimp only [jTreeBase]; omega
        have h2 : jTreeBase (.inl .inH) + p'.val < jBlkBase := by
          have := p'.isLt; have := Nat.two_pow_pos (jTreeDepth (.inl .inH))
          dsimp only [jTreeBase]; unfold jBlkBase jIncLen jIncLenGen jIncSlotsLen treePtLen; omega
        rw [(hSkipPre _ h1).1, (hSkipPre _ h1).2]
        unfold jRunTailProg jRunTailProgOf
        rw [ptAt_andThen_of_lt H vv hInPt₁ h1 h2, ptAt_andThen_of_lt H vv hInPt₂ h1 h2]
        exact hInS.2.2.2.2.2.2 p' hSaltEq
      | outA =>
        have h1 : jOutBase ≤ jTreeBase (.inl .outA) + p'.val := by dsimp only [jTreeBase]; omega
        have h2 : jTreeBase (.inl .outA) + p'.val < jRunPts := (jRunSchedJ_leaf_at (.inl .outA) p').1
        have hgeIn : jInBase ≤ jTreeBase (.inl .outA) + p'.val := by unfold jOutBase jBlkBase at h1; omega
        rw [(hSkipPre _ hgeIn).1, (hSkipPre _ hgeIn).2]
        exact hInTailOut _ h1 h2 fun a bf₁ bf₂ hbf tg => by
          have ho := jOutcFixedProg_saltInv Lq hL20 cfg ver cs₁ cs hData a hbf tg H vv
          dsimp only at ho; rw [← hP0Def, ← hC] at ho; exact ho.2.1 p' hSaltEq
      | outH =>
        have h1 : jOutBase ≤ jTreeBase (.inl .outH) + p'.val := by dsimp only [jTreeBase]; omega
        have h2 : jTreeBase (.inl .outH) + p'.val < jRunPts := (jRunSchedJ_leaf_at (.inl .outH) p').1
        have hgeIn : jInBase ≤ jTreeBase (.inl .outH) + p'.val := by unfold jOutBase jBlkBase at h1; omega
        rw [(hSkipPre _ hgeIn).1, (hSkipPre _ hgeIn).2]
        exact hInTailOut _ h1 h2 fun a bf₁ bf₂ hbf tg => by
          have ho := jOutcFixedProg_saltInv Lq hL20 cfg ver cs₁ cs hData a hbf tg H vv
          dsimp only at ho; rw [← hP0Def, ← hC] at ho; exact ho.2.2.2.1 p' hSaltEq
      | segM s =>
        by_cases hs0 : s.val = 0
        · have hsEq : s = ⟨0, by decide⟩ := Fin.ext hs0
          subst hsEq
          have h1 : jInBase ≤ jTreeBase (.inl (.segM ⟨0, by decide⟩)) + p'.val := by
            dsimp only [jTreeBase]; rw [ite_eq_left rfl]; omega
          have h2 : jTreeBase (.inl (.segM ⟨0, by decide⟩)) + p'.val < jBlkBase := by
            have := p'.isLt; have := Nat.two_pow_pos (jTreeDepth (.inl (.segM ⟨0, by decide⟩)))
            dsimp only [jTreeBase]; rw [ite_eq_left rfl]
            unfold jBlkBase jIncLen jIncLenGen jIncAMHeadLen treePtLen; omega
          rw [(hSkipPre _ h1).1, (hSkipPre _ h1).2]
          unfold jRunTailProg jRunTailProgOf
          rw [ptAt_andThen_of_lt H vv hInPt₁ h1 h2, ptAt_andThen_of_lt H vv hInPt₂ h1 h2]
          exact hInS.2.2.2.2.2.1 p' hSaltEq
        · by_cases hsB : s.val ≤ blocks
          · obtain ⟨k, hk⟩ : ∃ k : Fin blocks, s = ⟨k.val + 1, Nat.lt_trans (Nat.add_lt_add_right k.isLt 1) (by decide)⟩ :=
              ⟨⟨s.val - 1, by unfold blocks at hsB ⊢; omega⟩, Fin.ext (by dsimp only; omega)⟩
            subst hk
            let segK : Fin 28 := ⟨k.val + 1, Nat.lt_trans (Nat.add_lt_add_right k.isLt 1) (by decide)⟩
            have hBlkLenK : jBlkLen = jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM segK)) + jBlkDrawHLen (.inr (.blkH k)) + 1373 + (blkTowerLen k + 2) := rfl
            have hBase : jTreeBase (.inl (.segM segK)) = jBlkBase + jBlkLen * k.val + 2 + treePtLen (.inr (.blkA k)) := by
              dsimp only [jTreeBase, segK]
              rw [ite_eq_right (by omega), dite_eq_left hsB]
              have hkEq : (⟨k.val + 1 - 1, by unfold blocks at hsB ⊢; omega⟩ : Fin blocks) = k := Fin.ext (by dsimp only; omega)
              rw [hkEq, Nat.add_sub_cancel]
            have h1 : jBlkBase + jBlkLen * k.val ≤ jTreeBase (.inl (.segM segK)) + p'.val := by
              rw [hBase]; omega
            have h2 : jTreeBase (.inl (.segM segK)) + p'.val < jBlkBase + jBlkLen * (k.val + 1) := by
              have hpLt : p'.val < treePtLen (.inl (.segM segK)) := by
                have := p'.isLt; have := Nat.two_pow_pos (jTreeDepth (.inl (.segM segK)))
                unfold treePtLen; dsimp only [segK] at this ⊢; omega
              have hlt : 2 + treePtLen (.inr (.blkA k)) + p'.val < jBlkLen := by
                rw [hBlkLenK]; unfold jBlkCommitAMLen; omega
              rw [hBase, Nat.mul_succ]; omega
            have hgeIn : jInBase ≤ jTreeBase (.inl (.segM segK)) + p'.val := by unfold jBlkBase at h1; omega
            rw [(hSkipPre _ hgeIn).1, (hSkipPre _ hgeIn).2]
            exact hInTailBlk k _ p' h1 h2 (Or.inr (Or.inl rfl)) hSaltEq
          · have hs27 : s = ⟨27, by decide⟩ := Fin.ext (by dsimp only; have := s.isLt; unfold blocks at hsB; omega)
            subst hs27
            have h1 : jOutBase ≤ jTreeBase (.inl (.segM ⟨27, by decide⟩)) + p'.val := by
              dsimp only [jTreeBase]
              rw [ite_eq_right (by decide : ¬ (27 : ℕ) = 0), dite_eq_right (by decide : ¬ (27 : ℕ) ≤ blocks)]; omega
            have h2 : jTreeBase (.inl (.segM ⟨27, by decide⟩)) + p'.val < jRunPts := (jRunSchedJ_leaf_at _ p').1
            have hgeIn : jInBase ≤ jTreeBase (.inl (.segM ⟨27, by decide⟩)) + p'.val := by unfold jOutBase jBlkBase at h1; omega
            rw [(hSkipPre _ hgeIn).1, (hSkipPre _ hgeIn).2]
            exact hInTailOut _ h1 h2 fun a bf₁ bf₂ hbf tg => by
              have ho := jOutcFixedProg_saltInv Lq hL20 cfg ver cs₁ cs hData a hbf tg H vv
              dsimp only at ho; rw [← hP0Def, ← hC] at ho; exact ho.2.2.1 p' hSaltEq
    · cases tw with
      | jointSrc =>
        have hpLt : p'.val < treePtLen (.inr .jointSrc) := by have := p'.isLt; unfold treePtLen; omega
        have hge1 : jHdrBase ≤ jSrcBase + p'.val := by unfold jSrcBase; omega
        have hge2 : jSrcBase ≤ jSrcBase + p'.val := by omega
        rw [show jTreeBase (.inr .jointSrc) = jSrcBase from rfl,
            ptAt_andThen_right_of H vv (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl .te) _) hb1 hge1 hTok₁,
            ptAt_andThen_right_of H vv (commitTableFixedProg_ptLen Lq hL20 cs (.inl .te) _) hb1 hge1 hTok₂,
            ptAt_andThen_right_of H vv (jHdrFixedProg_ptLen hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver) hb2 hge2
              (jHdrFixedProg_res_eq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver H vv).symm,
            ptAt_andThen_right_of H vv (jHdrFixedProg_ptLen hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver) hb2 hge2
              (jHdrFixedProg_res_eq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver H vv).symm,
            hSrcRowsEq,
            ptAt_andThen_of_lt H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ (.inr .jointSrc) _ _ _ _) hge2 (by omega),
            ptAt_andThen_of_lt H vv (commitTowerTreeFixedProg_ptLen Lq hL20 cs (.inr .jointSrc) _ _ _ _) hge2 (by omega)]
        exact commitTowerTreeFixedProg_ptAt_det Lq hL20 cs₁ cs (.inr .jointSrc) _ _ _ _ _ _ H vv jSrcBase (jSrcBase + p'.val)
          fun q hq => by have : q = p' := Fin.ext (by omega); subst this; exact ⟨rfl, hSaltEq⟩
      | jointW2 =>
        have h1 : jOutBase ≤ jTreeBase (.inr .jointW2) + p'.val := by dsimp only [jTreeBase]; unfold jOutOpenBase; omega
        have h2 : jTreeBase (.inr .jointW2) + p'.val < jRunPts := (jRunSchedJ_leaf_at _ p').1
        have hgeIn : jInBase ≤ jTreeBase (.inr .jointW2) + p'.val := by unfold jOutBase jBlkBase at h1; omega
        rw [(hSkipPre _ hgeIn).1, (hSkipPre _ hgeIn).2]
        exact hInTailOut _ h1 h2 fun a bf₁ bf₂ hbf tg => by
          have ho := jOutcFixedProg_saltInv Lq hL20 cfg ver cs₁ cs hData a hbf tg H vv
          dsimp only at ho; rw [← hP0Def, ← hC] at ho; exact ho.2.2.2.2.1 p' hSaltEq
      | jointW3 =>
        have h1 : jOutBase ≤ jTreeBase (.inr .jointW3) + p'.val := by dsimp only [jTreeBase]; unfold jOutOpenBase; omega
        have h2 : jTreeBase (.inr .jointW3) + p'.val < jRunPts := (jRunSchedJ_leaf_at _ p').1
        have hgeIn : jInBase ≤ jTreeBase (.inr .jointW3) + p'.val := by unfold jOutBase jBlkBase at h1; omega
        rw [(hSkipPre _ hgeIn).1, (hSkipPre _ hgeIn).2]
        exact hInTailOut _ h1 h2 fun a bf₁ bf₂ hbf tg => by
          have ho := jOutcFixedProg_saltInv Lq hL20 cfg ver cs₁ cs hData a hbf tg H vv
          dsimp only at ho; rw [← hP0Def, ← hC] at ho; exact ho.2.2.2.2.2.1 p' hSaltEq
      | jointW4 =>
        have h1 : jOutBase ≤ jTreeBase (.inr .jointW4) + p'.val := by dsimp only [jTreeBase]; unfold jOutOpenBase; omega
        have h2 : jTreeBase (.inr .jointW4) + p'.val < jRunPts := (jRunSchedJ_leaf_at _ p').1
        have hgeIn : jInBase ≤ jTreeBase (.inr .jointW4) + p'.val := by unfold jOutBase jBlkBase at h1; omega
        rw [(hSkipPre _ hgeIn).1, (hSkipPre _ hgeIn).2]
        exact hInTailOut _ h1 h2 fun a bf₁ bf₂ hbf tg => by
          have ho := jOutcFixedProg_saltInv Lq hL20 cfg ver cs₁ cs hData a hbf tg H vv
          dsimp only at ho; rw [← hP0Def, ← hC] at ho; exact ho.2.2.2.2.2.2.1 p' hSaltEq
      | jointBaseMask =>
        have h1 : jOutBase ≤ jTreeBase (.inr .jointBaseMask) + p'.val := by dsimp only [jTreeBase]; unfold jOutOpenBase; omega
        have h2 : jTreeBase (.inr .jointBaseMask) + p'.val < jRunPts := (jRunSchedJ_leaf_at _ p').1
        have hgeIn : jInBase ≤ jTreeBase (.inr .jointBaseMask) + p'.val := by unfold jOutBase jBlkBase at h1; omega
        rw [(hSkipPre _ hgeIn).1, (hSkipPre _ hgeIn).2]
        exact hInTailOut _ h1 h2 fun a bf₁ bf₂ hbf tg => by
          have ho := jOutcFixedProg_saltInv Lq hL20 cfg ver cs₁ cs hData a hbf tg H vv
          dsimp only at ho; rw [← hP0Def, ← hC] at ho; exact ho.2.2.2.2.2.2.2 p' hSaltEq
      | blkA k =>
        have hBlkLenK : jBlkLen = jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; unfold blocks at this; omega⟩)) + jBlkDrawHLen (.inr (.blkH k)) + 1373 + (blkTowerLen k + 2) := rfl
        have h1 : jBlkBase + jBlkLen * k.val ≤ jTreeBase (.inr (.blkA k)) + p'.val := by dsimp only [jTreeBase]; omega
        have h2 : jTreeBase (.inr (.blkA k)) + p'.val < jBlkBase + jBlkLen * (k.val + 1) := by
          have hpLt : p'.val < treePtLen (.inr (.blkA k)) := by
            have := p'.isLt; have := Nat.two_pow_pos (jTreeDepth (.inr (.blkA k))); unfold treePtLen; omega
          have hlt : 2 + p'.val < jBlkLen := by rw [hBlkLenK]; unfold jBlkCommitAMLen; omega
          dsimp only [jTreeBase]; rw [Nat.mul_succ]; omega
        have hgeIn : jInBase ≤ jTreeBase (.inr (.blkA k)) + p'.val := by unfold jBlkBase at h1; omega
        rw [(hSkipPre _ hgeIn).1, (hSkipPre _ hgeIn).2]
        exact hInTailBlk k _ p' h1 h2 (Or.inl rfl) hSaltEq
      | blkH k =>
        have hBlkLenK : jBlkLen = jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) + jBlkDrawHLen (.inr (.blkH k)) + 1373 + (blkTowerLen k + 2) := rfl
        have h1 : jBlkBase + jBlkLen * k.val ≤ jTreeBase (.inr (.blkH k)) + p'.val := by dsimp only [jTreeBase]; omega
        have h2 : jTreeBase (.inr (.blkH k)) + p'.val < jBlkBase + jBlkLen * (k.val + 1) := by
          have := p'.isLt; have := Nat.two_pow_pos (jTreeDepth (.inr (.blkH k)))
          dsimp only [jTreeBase]; rw [Nat.mul_succ, hBlkLenK]; unfold jBlkDrawHLen treePtLen; omega
        have hgeIn : jInBase ≤ jTreeBase (.inr (.blkH k)) + p'.val := by unfold jBlkBase at h1; omega
        rw [(hSkipPre _ hgeIn).1, (hSkipPre _ hgeIn).2]
        exact hInTailBlk k _ p' h1 h2 (Or.inr (Or.inr (Or.inl rfl))) hSaltEq
      | blkW2 k =>
        have hBlkLenK : jBlkLen = jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) + jBlkDrawHLen (.inr (.blkH k)) + 1373 + (blkTowerLen k + 2) := rfl
        have h1 : jBlkBase + jBlkLen * k.val ≤ jTreeBase (.inr (.blkW2 k)) + p'.val := by dsimp only [jTreeBase, jBlkBodyBase]; omega
        have h2 : jTreeBase (.inr (.blkW2 k)) + p'.val < jBlkBase + jBlkLen * (k.val + 1) := by
          have := p'.isLt; have := Nat.two_pow_pos (jTreeDepth (.inr (.blkW2 k)))
          dsimp only [jTreeBase, jBlkBodyBase]; rw [Nat.mul_succ, hBlkLenK]
          unfold blkTowerLen blkTowerSuffixOff blkTowerFirstTrLen blkTowerW2Off treePtLen; omega
        have hgeIn : jInBase ≤ jTreeBase (.inr (.blkW2 k)) + p'.val := by unfold jBlkBase at h1; omega
        rw [(hSkipPre _ hgeIn).1, (hSkipPre _ hgeIn).2]
        exact hInTailBlk k _ p' h1 h2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hSaltEq
      | blkW3 k =>
        have hBlkLenK : jBlkLen = jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; unfold blocks at this; omega⟩)) + jBlkDrawHLen (.inr (.blkH k)) + 1373 + (blkTowerLen k + 2) := rfl
        have h1 : jBlkBase + jBlkLen * k.val ≤ jTreeBase (.inr (.blkW3 k)) + p'.val := by dsimp only [jTreeBase, jBlkBodyBase]; omega
        have h2 : jTreeBase (.inr (.blkW3 k)) + p'.val < jBlkBase + jBlkLen * (k.val + 1) := by
          have hpLt : p'.val < treePtLen (.inr (.blkW3 k)) := by
            have := p'.isLt; have := Nat.two_pow_pos (jTreeDepth (.inr (.blkW3 k))); unfold treePtLen; omega
          have hlt : jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; unfold blocks at this; omega⟩)) +
              jBlkDrawHLen (.inr (.blkH k)) + 1373 + blkTowerSuffixOff k +
              laterRungTreeOff ⟨laterV2.w2, laterV2.w3⟩ + p'.val < jBlkLen := by
            rw [hBlkLenK]; unfold blkTowerLen suffixLen laterRungLen laterRungTrLen laterRungTreeOff; omega
          dsimp only [jTreeBase, jBlkBodyBase]; rw [Nat.mul_succ]; omega
        have hgeIn : jInBase ≤ jTreeBase (.inr (.blkW3 k)) + p'.val := by unfold jBlkBase at h1; omega
        rw [(hSkipPre _ hgeIn).1, (hSkipPre _ hgeIn).2]
        exact hInTailBlk k _ p' h1 h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hSaltEq
      | blkW4 k =>
        have hBlkLenK : jBlkLen = jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) + jBlkDrawHLen (.inr (.blkH k)) + 1373 + (blkTowerLen k + 2) := rfl
        have h1 : jBlkBase + jBlkLen * k.val ≤ jTreeBase (.inr (.blkW4 k)) + p'.val := by dsimp only [jTreeBase, jBlkBodyBase]; omega
        have h2 : jTreeBase (.inr (.blkW4 k)) + p'.val < jBlkBase + jBlkLen * (k.val + 1) := by
          have := p'.isLt; have := Nat.two_pow_pos (jTreeDepth (.inr (.blkW4 k)))
          dsimp only [jTreeBase, jBlkBodyBase]; rw [Nat.mul_succ, hBlkLenK]
          unfold blkTowerLen suffixLen laterRungLen laterRungTrLen laterRungTreeOff treePtLen; omega
        have hgeIn : jInBase ≤ jTreeBase (.inr (.blkW4 k)) + p'.val := by unfold jBlkBase at h1; omega
        rw [(hSkipPre _ hgeIn).1, (hSkipPre _ hgeIn).2]
        exact hInTailBlk k _ p' h1 h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hSaltEq
      | blkBaseMask k =>
        have hBlkLenK : jBlkLen = jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) + jBlkDrawHLen (.inr (.blkH k)) + 1373 + (blkTowerLen k + 2) := rfl
        have h1 : jBlkBase + jBlkLen * k.val ≤ jTreeBase (.inr (.blkBaseMask k)) + p'.val := by dsimp only [jTreeBase, jBlkBodyBase]; omega
        have h2 : jTreeBase (.inr (.blkBaseMask k)) + p'.val < jBlkBase + jBlkLen * (k.val + 1) := by
          have := p'.isLt; have := Nat.two_pow_pos (jTreeDepth (.inr (.blkBaseMask k)))
          dsimp only [jTreeBase, jBlkBodyBase]; rw [Nat.mul_succ, hBlkLenK]
          unfold blkTowerLen suffixLen baseLineLen baseLineTrLen treePtLen; omega
        have hgeIn : jInBase ≤ jTreeBase (.inr (.blkBaseMask k)) + p'.val := by unfold jBlkBase at h1; omega
        rw [(hSkipPre _ hgeIn).1, (hSkipPre _ hgeIn).2]
        exact hInTailBlk k _ p' h1 h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hSaltEq
  show ((jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs₁).ptAt H vv 0 i'.val).getD _ =
       ((jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs).ptAt H vv 0 i'.val).getD _
  rw [hpos, hptEq]

/-- **Whole-run unopened-leaf `.outOf` invariance (`hout`)**: on any accepting `v`, if leaf `id` is
unopened (`¬ jVis ... v i`), modifying `jLeafSalt cs id` leaves `PProg.outOf` completely unchanged! -/
theorem jRunFixedProg_outOf_unopened {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (x : JAdmInput R) (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (i : Fin jZKShape.pts) (id : JLeafId)
    (hnv : ¬ jVis Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v i)
    (hi : i.val < jRunPts) (hs : jRunSchedJ i.val = .leaf id)
    (cs : JFullSaltedCoins rJ tJ rB tB) (e : Dig) :
    PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x (jCoinsSetLeaf cs id e)) v =
      PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) v := by
  have hnvAcc : ¬ jVisOnAccept v i := by
    intro hv; exact hnv (by unfold jVis; rw [ite_eq_left hacc]; exact hv)
  have hpos : i.val = jTreeBase id.1 + id.2.val :=
    jRunSchedJ_eq_leaf_pos hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs hi hs
  have hNotOpen : id.2.val ∉ jOpenedCols (extend v) id.1 := by
    intro hmem
    apply hnvAcc
    intro _ tid' p' hEq'
    have hAt' := jRunSchedJ_leaf_at tid' p'
    rw [← hEq', hs] at hAt'
    have hidEq : (⟨tid', p'⟩ : JLeafId) = id := by cases hAt'.2; rfl
    cases hidEq; exact hmem
  set cs₁ := jCoinsSetLeaf cs id e
  set H0 : QB Lq → Dig := fun _ => default
  set vv := extend v
  have hOpenSalt : ∀ (tid : JTreeId) (p : ℕ), p ∈ jOpenedCols vv tid → ∀ (hlt : p < 2 ^ jTreeDepth tid),
      jLeafSalt cs₁ ⟨tid, ⟨p, hlt⟩⟩ = jLeafSalt cs ⟨tid, ⟨p, hlt⟩⟩ := fun tid p hp hlt => by
    have hne : (⟨tid, ⟨p, hlt⟩⟩ : JLeafId) ≠ id := fun heq => by
      have : p = id.2.val := by cases heq; rfl
      have htid : tid = id.1 := by cases heq; rfl
      subst htid; rw [this] at hp; exact hNotOpen hp
    exact (jFullSaltedSaltLens rJ tJ rB tB).get_set_ne cs e hne.symm
  have hOpenLt : ∀ (tid : JTreeId) (p : ℕ), p ∈ jOpenedCols vv tid → p < 2 ^ jTreeDepth tid := by
    intro tid p hp
    cases tid with
    | inl ep =>
      cases ep with
      | te => exact idxOf_lt shdP_epPrm.nn shdP_epPrm.nQ (by decide) _ p hp
      | inA => exact idxOf_lt shdP_stgPrm.nn shdP_stgPrm.nQ (by decide) _ p hp
      | inH => exact idxOf_lt shdP_stgPrm.nn shdP_stgPrm.nQ (by decide) _ p hp
      | outA => exact idxOf_lt shdP_stgPrm.nn shdP_stgPrm.nQ (by decide) _ p hp
      | outH => exact idxOf_lt shdP_stgPrm.nn shdP_stgPrm.nQ (by decide) _ p hp
      | segM s =>
        unfold jOpenedCols at hp; dsimp only at hp
        split_ifs at hp <;> exact idxOf_lt mDom mQ (by decide) _ p hp
    | inr tw =>
      cases tw with
      | jointSrc => exact decodeChIdx_lt 20 shield3bOutJointGeo.src.checks _ p hp
      | jointW2 => exact decodeChIdx_lt 18 shield3bOutJointGeo.later.w2.checks _ p hp
      | jointW3 => exact decodeChIdx_lt 14 shield3bOutJointGeo.later.w3.checks _ p hp
      | jointW4 => exact decodeChIdx_lt 15 shield3bOutJointGeo.later.w4.checks _ p hp
      | jointBaseMask => exact decodeChIdx_lt 15 shield3bOutJointGeo.later.w4.checks _ p hp
      | blkA k => exact decodeChIdx_lt 21 jBlkFirstGeo.a.checks _ p hp
      | blkH k => exact decodeChIdx_lt 21 jBlkFirstGeo.a.checks _ p hp
      | blkW2 k => exact decodeChIdx_lt 18 laterV2.w2.checks _ p hp
      | blkW3 k => exact decodeChIdx_lt 15 laterV2.w3.checks _ p hp
      | blkW4 k => exact decodeChIdx_lt 16 laterV2.w4.checks _ p hp
      | blkBaseMask k => exact decodeChIdx_lt 16 laterV2.w4.checks _ p hp
  obtain ⟨ver, hVerDef⟩ : ∃ w, w = verdictOf x := ⟨_, rfl⟩
  obtain ⟨P0, hP0Def⟩ : ∃ P, P = dInstStatic cfg ver := ⟨_, rfl⟩
  obtain ⟨s₁, hs1Def⟩ : ∃ s, s = dSampleStatic R hR hWeights hIn hOut cfg dBase x cs₁ := ⟨_, rfl⟩
  obtain ⟨s₂, hs2Def⟩ : ∃ s, s = dSampleStatic R hR hWeights hIn hOut cfg dBase x cs := ⟨_, rfl⟩
  have hData : SampleDataEq s₁ s₂ := by
    rw [hs1Def, hs2Def]; exact dSampleStatic_setLeaf_dataEq R hR hWeights hIn hOut cfg dBase x cs id e
  have hs₁ : SampleShapeInv s₁ := hs1Def ▸ dSampleStatic_invariants Lq hL20 R hR hWeights hIn hOut cfg dBase x cs₁
  have hs₂ : SampleShapeInv s₂ := hs2Def ▸ dSampleStatic_invariants Lq hL20 R hR hWeights hIn hOut cfg dBase x cs
  have hSalts₁ := dSampleStatic_salts_exact Lq hL20 R hR hWeights hIn hOut cfg dBase x cs₁
  have hSalts₂ := dSampleStatic_salts_exact Lq hL20 R hR hWeights hIn hOut cfg dBase x cs
  dsimp only at hSalts₁ hSalts₂; rw [← hs1Def] at hSalts₁; rw [← hs2Def] at hSalts₂
  obtain ⟨C, hC⟩ : ∃ C, C = shieldConfigR lrV2 P0 := ⟨_, rfl⟩
  obtain ⟨bad, hBad⟩ : ∃ b, b = shieldBad P0 := ⟨_, rfl⟩
  have hInStg : ∀ cx, StgSame (C.input.bp cx) jIncP0 := hC ▸ shieldConfigR_inc_stgSame P0
  have hBlkStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP := hC ▸ shieldConfigR_blk_stgSame P0
  have hOutStg : StgSame C.output.bp cCfg.output.bp := hC ▸ shieldConfigR_outc_stgSame P0
  obtain ⟨treeTok, hTok₁⟩ : ∃ t : MerkleLevels 11, t = (commitTableFixedProg Lq hL20 cs₁ (.inl .te) s₁.token).res H0 vv 0 := ⟨_, rfl⟩
  have hTok₂ : treeTok = (commitTableFixedProg Lq hL20 cs (.inl .te) s₂.token).res H0 vv 0 := by
    rw [hTok₁, commitTableFixedProg_res, commitTableFixedProg_res]
  let t0 : Tr := ⟨vv jHdrTipIdx, 0, JTrTag.stage.key⟩
  have hSrcRowsEq :
      (⟨(s₁.prepared.filled s₁.unusedJoint).map Fp2.fromBase, s₁.joint.sourcePads.map Fp2.fromBase, s₁.joint.sourceU⟩ : SourceRows) =
      ⟨(s₂.prepared.filled s₂.unusedJoint).map Fp2.fromBase, s₂.joint.sourcePads.map Fp2.fromBase, s₂.joint.sourceU⟩ := by
    rw [hData.1, hData.2.1, hData.2.2.1, hData.2.2.2.1]
  set srcRows : SourceRows := ⟨(s₂.prepared.filled s₂.unusedJoint).map Fp2.fromBase, s₂.joint.sourcePads.map Fp2.fromBase, s₂.joint.sourceU⟩
  obtain ⟨odSrc₁, hSrc₁⟩ : ∃ o, o = (commitTowerTreeFixedProg Lq hL20 cs₁ (.inr .jointSrc) shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords srcRows s₁.joint.sourceSalt).res H0 vv jSrcBase := ⟨_, rfl⟩
  obtain ⟨odSrc₂, hSrc₂⟩ : ∃ o, o = (commitTowerTreeFixedProg Lq hL20 cs (.inr .jointSrc) shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords srcRows s₂.joint.sourceSalt).res H0 vv jSrcBase := ⟨_, rfl⟩
  have hodSrcEq : OracleDataEq odSrc₁ odSrc₂ := by
    unfold OracleDataEq; rw [hSrc₁, hSrc₂, commitTowerTreeFixedProg_res, commitTowerTreeFixedProg_res]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hodSrcS₁ : odSrc₁.salts = s₁.joint.sourceSalt := by rw [hSrc₁, commitTowerTreeFixedProg_res]
  have hodSrcS₂ : odSrc₂.salts = s₂.joint.sourceSalt := by rw [hSrc₂, commitTowerTreeFixedProg_res]
  let st0₁ := mkStartState s₁ t0 odSrc₁
  let st0₂ := mkStartState s₂ t0 odSrc₂
  obtain ⟨hSt0, hSt0S⟩ := mkStartState_eq hData t0 hodSrcEq
  have hb1 : 0 + jTeLen = jHdrBase := rfl
  have hb2 : jHdrBase + 7 = jSrcBase := rfl
  have hb3 : jSrcBase + jSrcLen = jInBase := rfl
  have hUnpack₁ :
      (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs₁).res H0 vv 0 =
      (jRunTailProg Lq hL20 cs₁ C bad s₁ cfg.hdr ver treeTok st0₁).res H0 vv jInBase := by
    unfold jRunFixedProg; dsimp only; rw [← hVerDef, ← hP0Def, ← hs1Def, ← hC, ← hBad]
    rw [PProg.res_andThen H0 vv _ _ jTeLen 0 (commitTableFixedProg_ptLen Lq hL20 cs₁ (.inl .te) _), ← hTok₁, hb1,
        PProg.res_andThen H0 vv _ _ 7 jHdrBase (jHdrFixedProg_ptLen hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver),
        jHdrFixedProg_res_eq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver H0 vv, hb2, hSrcRowsEq,
        PProg.res_andThen H0 vv _ _ jSrcLen jSrcBase (commitTowerTreeFixedProg_ptLen Lq hL20 cs₁ (.inr .jointSrc) _ _ _ _),
        ← hSrc₁, hb3]
  have hUnpack₂ :
      (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs).res H0 vv 0 =
      (jRunTailProg Lq hL20 cs C bad s₂ cfg.hdr ver treeTok st0₂).res H0 vv jInBase := by
    unfold jRunFixedProg; dsimp only; rw [← hVerDef, ← hP0Def, ← hs2Def, ← hC, ← hBad]
    rw [PProg.res_andThen H0 vv _ _ jTeLen 0 (commitTableFixedProg_ptLen Lq hL20 cs (.inl .te) _), ← hTok₂, hb1,
        PProg.res_andThen H0 vv _ _ 7 jHdrBase (jHdrFixedProg_ptLen hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver),
        jHdrFixedProg_res_eq hL20 cfg.domain (cfg.hw cfg.hdr) hdom hsh _ ver H0 vv, hb2,
        PProg.res_andThen H0 vv _ _ jSrcLen jSrcBase (commitTowerTreeFixedProg_ptLen Lq hL20 cs (.inr .jointSrc) _ _ _ _),
        ← hSrc₂, hb3]
  show (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs₁).res H0 vv 0 =
       (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs).res H0 vv 0
  rw [hUnpack₁, hUnpack₂]
  have hInPt₁ : (jIncFixedProg Lq hL20 cs₁ C s₁ treeTok true st0₁).PtLen jIncLen :=
    ptLen_of_sliceSpecJ (jIncSliceSpecJ hL20 (fun _ => ∅) cs₁ C hInStg s₁ treeTok true st0₁
      1 0 (by decide) (fun _ => trChainTip 0 1 Nat.zero_lt_one) rfl rfl (by decide))
  have hInPt₂ : (jIncFixedProg Lq hL20 cs C s₂ treeTok true st0₂).PtLen jIncLen :=
    ptLen_of_sliceSpecJ (jIncSliceSpecJ hL20 (fun _ => ∅) cs C hInStg s₂ treeTok true st0₂
      1 0 (by decide) (fun _ => trChainTip 0 1 Nat.zero_lt_one) rfl rfl (by decide))
  have hBlkPt₁ : ∀ a st tg, (jBlkChainFixedProg Lq hL20 cs₁ C bad s₁ 0 blocks (by decide) a st tg).PtLen (jBlkLen * blocks) :=
    fun a st tg => (jBlkChainFixedProg_ptLen_resIndepH hL20 cs₁ C hBlkStg bad s₁ 0 blocks (by decide) a st tg).1
  have hBlkPt₂ : ∀ a st tg, (jBlkChainFixedProg Lq hL20 cs C bad s₂ 0 blocks (by decide) a st tg).PtLen (jBlkLen * blocks) :=
    fun a st tg => (jBlkChainFixedProg_ptLen_resIndepH hL20 cs C hBlkStg bad s₂ 0 blocks (by decide) a st tg).1
  have hOutPt₁ : ∀ a st tg, (jOutcFixedProg Lq hL20 cs₁ C s₁ a st tg).PtLen jOutcLen :=
    fun a st tg => (jOutcFixedProg_ptLen_resIndepH hL20 cs₁ C hOutStg s₁ a st tg).1
  have hOutPt₂ : ∀ a st tg, (jOutcFixedProg Lq hL20 cs C s₂ a st tg).PtLen jOutcLen :=
    fun a st tg => (jOutcFixedProg_ptLen_resIndepH hL20 cs C hOutStg s₂ a st tg).1
  have hInS := jIncFixedProg_saltInv Lq hL20 cfg ver cs₁ cs hData hs₁ hs₂ treeTok true hSt0 hSt0S H0 vv
  dsimp only at hInS; rw [← hP0Def, ← hC] at hInS
  unfold jRunTailProg
  refine jRunTailProgOf_res _ _ _ _ _ _ cfg.hdr treeTok.getRoot ver st0₁ st0₂ H0 vv
    hInPt₁ hInPt₂ hBlkPt₁ hBlkPt₂ hOutPt₁ hOutPt₂ hInS.2.1 ?_
  intro st1₁ fIn₁ tag1₁ st1₂ fIn₂ tag1₂ hoIn₁ hoIn₂
  obtain ⟨hSt1, hSt1S, hTag1⟩ := hInS.2.2.1 st1₁ fIn₁ tag1₁ st1₂ fIn₂ tag1₂ hoIn₁ hoIn₂
  subst hTag1
  have hfInEq : fIn₁ = fIn₂ := hInS.2.2.2.1
    (fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.1 ⟨p, hlt⟩, hSalts₂.2.2.1 ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt)
    (fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.1 ⟨p, hlt⟩, hSalts₂.2.1 ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt)
    (fun ch p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.2.1 ch ⟨p, hlt⟩, hSalts₂.2.2.2.1 ch ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt)
    (fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.1 ⟨p, hlt⟩, hSalts₂.1 ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt)
    st1₁ fIn₁ tag1₁ st1₂ fIn₂ tag1₁ hoIn₁ hoIn₂
  have hch := jBlkChainFixedProg_saltInv Lq hL20 cfg ver cs₁ cs hData hs₁ hs₂ H0 vv blocks 0 (by decide) true hSt1 hSt1S tag1₁
  dsimp only at hch; rw [← hP0Def, ← hC, ← hBad, show jBlkBase + jBlkLen * 0 = jBlkBase by omega] at hch
  have hInSh := (jIncFixedProg_res_shape_indep hL20 cfg ver ver cs₁ cs hs₁ hs₂ treeTok treeTok true hSt0S H0 vv jInBase).2.2.2.2
  rw [← hP0Def, ← hC] at hInSh
  obtain ⟨hSt1Sh, hSSIn₁, hSSIn₂⟩ := hInSh st1₁ fIn₁ tag1₁ st1₂ fIn₂ tag1₁ hoIn₁ hoIn₂
  have hBlkSh := (jBlkChainFixedProg_res_shape_indep hL20 cfg ver ver cs₁ cs hs₁ hs₂ H0 vv blocks 0 (by decide) true hSt1Sh tag1₁ tag1₁ jBlkBase).2.2.2
  rw [← hP0Def, ← hC, ← hBad] at hBlkSh
  refine ⟨hfInEq, hch.2.1, fun st26₁ fsB₁ tag26₁ st26₂ fsB₂ tag26₂ hoB₁ hoB₂ => ?_⟩
  obtain ⟨hSt26, _, hTag26⟩ := hch.2.2.1 st26₁ fsB₁ tag26₁ st26₂ fsB₂ tag26₂ hoB₁ hoB₂
  subst hTag26
  have hfsBEq : fsB₁ = fsB₂ := hch.2.2.2.1
    (fun k _ _ => ⟨
      fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.2.2.1 k ⟨p, hlt⟩, hSalts₂.2.2.2.2.1 k ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt,
      fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.2.2.2.1 k ⟨p, hlt⟩, hSalts₂.2.2.2.2.2.1 k ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt,
      fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.2.2.2.2.1 k ⟨p, hlt⟩, hSalts₂.2.2.2.2.2.2.1 k ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt,
      fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.2.2.2.2.2.1 k ⟨p, hlt⟩, hSalts₂.2.2.2.2.2.2.2.1 k ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt,
      fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.2.2.2.2.2.2.1 k ⟨p, hlt⟩, hSalts₂.2.2.2.2.2.2.2.2.1 k ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt,
      fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.2.2.2.2.2.2.2.1 k ⟨p, hlt⟩, hSalts₂.2.2.2.2.2.2.2.2.2.1 k ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt,
      fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.2.2.2.2.2.2.2.2.1 k ⟨p, hlt⟩, hSalts₂.2.2.2.2.2.2.2.2.2.2.1 k ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt⟩)
    st26₁ fsB₁ tag26₁ st26₂ fsB₂ tag26₁ hoB₁ hoB₂
  obtain ⟨_, hSSB₁, hSSB₂⟩ := hBlkSh st26₁ fsB₁ tag26₁ st26₂ fsB₂ tag26₁ hoB₁ hoB₂
  have hSS1 : st26₁.owner.sourceSeal = st0₁.owner.sourceSeal := hSSB₁.trans hSSIn₁
  have hSS2 : st26₂.owner.sourceSeal = st0₂.owner.sourceSeal := hSSB₂.trans hSSIn₂
  have hOutS := jOutcFixedProg_saltInv Lq hL20 cfg ver cs₁ cs hData true hSt26 tag26₁ H0 vv
  dsimp only at hOutS; rw [← hP0Def, ← hC] at hOutS
  have hOutRes := hOutS.1
    (fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨p, hlt⟩, hSalts₂.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt)
    (fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.2.2.2.2.2.2.2.2.2.1 ⟨p, hlt⟩, hSalts₂.2.2.2.2.2.2.2.2.2.2.2.1 ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt)
    (fun ch p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ch ⟨p, hlt⟩, hSalts₂.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ch ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt)
    (fun p hp => by
      have hlt := hOpenLt _ p hp
      rw [hSS1, hSS2]; dsimp only [st0₁, st0₂, mkStartState, Bookends.freshJState]
      rw [hodSrcS₁, hodSrcS₂, hSalts₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨p, hlt⟩, hSalts₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨p, hlt⟩]
      exact hOpenSalt _ p hp hlt)
    (fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨p, hlt⟩, hSalts₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt)
    (fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨p, hlt⟩, hSalts₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt)
    (fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨p, hlt⟩, hSalts₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt)
    (fun p hp => by have hlt := hOpenLt _ p hp; rw [hSalts₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨p, hlt⟩, hSalts₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨p, hlt⟩]; exact hOpenSalt _ p hp hlt)
  exact ⟨hfsBEq, hOutRes.1, hOutRes.2⟩

end SaltInv

/-! ## 3. Accepting Hidden Leaves, Refusal Dependency (`href`), and `jRefDep` Disjointness -/

section RefusalAndSched

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- On accepting `v`, every non-visible point is strictly below `jRunPts` and is a `.leaf` in `jRunSchedJ`. -/
theorem jVisOnAccept_hid_leaf {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (i : Fin jZKShape.pts)
    (hnv : ¬ jVis Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v i) :
    i.val < jRunPts ∧ ∃ id, jRunSchedJ i.val = .leaf id := by
  have hnv' : ¬ jVisOnAccept v i := by
    intro h; exact hnv (by unfold jVis; rw [ite_eq_left hacc]; exact h)
  unfold jVisOnAccept at hnv'
  push Not at hnv'
  obtain ⟨hlt, tid, p, heq, _⟩ := hnv'
  exact ⟨hlt, ⟨tid, p⟩, by rw [heq]; exact (jRunSchedJ_leaf_at tid p).2⟩

/-- Lift a `jRefDep`-restricted coordinate vector to a full `Fin jZKShape.pts → Dig` vector. -/
def liftRefDep (f : {j : Fin jZKShape.pts // j ∈ jRefDep} → Dig) : Fin jZKShape.pts → Dig :=
  fun j => if hj : j ∈ jRefDep then f ⟨j, hj⟩ else default

/-- Pure-`jRefDep` refusal receipt output function `oR`. -/
noncomputable def jRefuseOut {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}
    (cfg : JDeployedConfigS Hdr PB Θ R) (x : JAdmInput R)
    (f : {j : Fin jZKShape.pts // j ∈ jRefDep} → Dig) :
    Option (ClsStmt Hdr) × Except Unit JFrames :=
  (some ⟨cfg.hdr, f ⟨jTeRootFin, Finset.mem_insert_self _ _⟩, verdictOf x⟩, .error ())

/-- Pure-`jRefDep` refusal visible-oracle function `pR`. -/
noncomputable def jRefuseProgVis {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (x : JAdmInput R) (H : QB Lq → Dig)
    (f : {j : Fin jZKShape.pts // j ∈ jRefDep} → Dig) (z : QB Lq) : Dig :=
  open Classical in
  if h : ∃ i, i ∈ jVisRefuse ∧
      jRefuseQ Lq hL20 R cfg hdom hsh (verdictOf x) H (liftRefDep f) i = z then
    f ⟨h.choose, jVisRefuse_subset_jRefDep h.choose_spec.1⟩
  else H z

private theorem except_eq_error_of_isOk_false {α : Type} : ∀ (e : Except Unit α), e.isOk = false → e = .error ()
  | .ok _, h => by cases h
  | .error (), _ => rfl

private theorem prod_eq_of_fst_snd {α β : Type} {p : α × β} {a : α} {b : β} (h1 : p.1 = a) (h2 : p.2 = b) :
    p = (a, b) := by
  cases p; cases h1; cases h2; rfl

/-- **Refusal output & `progVis` dependency theorem (`href`)**: on every refusing `v`, both
`PProg.outOf` and `(jB1FM ...).progVis` depend ONLY on `v|_{jRefDep}`! -/
theorem jRunFixedProg_refusal {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (x : JAdmInput R) (H : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (v : Fin jZKShape.pts → Dig)
    (hnoAcc : ¬ jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v) :
    PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) v =
      jRefuseOut cfg x (fun j => v j.1) ∧
    (jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB).progVis
        (PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) v) H v =
      jRefuseProgVis Lq hL20 R cfg hdom hsh x H (fun j => v j.1) := by
  classical
  have hOutEq : PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) v =
      jRefuseOut cfg x (fun j => v j.1) := by
    have hsp := jRunSliceSpecJ hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs
    have hpost := hsp.hpost (fun _ => default) (extend v) trivial
    have hTeVal : extend v jTeRootIdx = v jTeRootFin := by
      unfold extend jTeRootFin finOfRunPt
      have hTeLt : jTeRootIdx < jRunPts := by
        have h1 : jTeRootIdx = 4094 := by decide
        have h2 : 2 ^ jTreeDepth (.inl .te) = 2048 := by decide
        unfold jRunPts jOutBase jBlkBase jInBase jSrcBase jHdrBase jTeBase jTeLen treePtLen; omega
      rw [dite_eq_left (lt_of_lt_of_le hTeLt jRunPts_bounds.2.1)]
    have hfst : (PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) v).1 =
        some ⟨cfg.hdr, v jTeRootFin, verdictOf x⟩ := by
      rw [← hTeVal]; exact hpost
    have hnotOk : (PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) v).2.isOk = false := by
      have hiff := jAccepts_iff Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 x cs (fun _ => default) v
      cases hb : (PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) v).2.isOk with
      | false => rfl
      | true => exact False.elim (hnoAcc (hiff.mpr hb))
    exact prod_eq_of_fst_snd hfst (except_eq_error_of_isOk_false _ hnotOk)
  refine ⟨hOutEq, ?_⟩
  funext z
  unfold FSModelD.progVis jRefuseProgVis
  set M := jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB
  set out := PProg.outOf (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs) v
  have hPredEq : (fun i : Fin jZKShape.pts => M.vis v i ∧ M.vp out H v i = z) =
      (fun i : Fin jZKShape.pts => i ∈ jVisRefuse ∧ jRefuseQ Lq hL20 R cfg hdom hsh (verdictOf x) H (liftRefDep fun j => v j.1) i = z) := by
    funext i
    apply propext
    have hvisIff : M.vis v i ↔ i ∈ jVisRefuse := by
      show jVis Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v i ↔ i ∈ jVisRefuse
      unfold jVis; rw [ite_eq_right hnoAcc]
    constructor
    · rintro ⟨hv, hq⟩
      have hiRef : i ∈ jVisRefuse := hvisIff.mp hv
      refine ⟨hiRef, ?_⟩
      have hvp : M.vp out H v i = jRefuseQ Lq hL20 R cfg hdom hsh (verdictOf x) H v i := by
        show jVP Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase rJ tJ rB tB out H v i = _
        rw [jVP_eq_refuseQ Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase rJ tJ rB tB out H v i hiRef,
            jRunFixedProg_outVerdict Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs v]
      rw [← hq, hvp]
      exact jRefuseQ_congr_refDep Lq hL20 R cfg hdom hsh (verdictOf x) H v (liftRefDep fun j => v j.1)
        (fun j hj => by unfold liftRefDep; rw [dite_eq_left hj]) i hiRef
    · rintro ⟨hiRef, hq⟩
      refine ⟨hvisIff.mpr hiRef, ?_⟩
      have hvp : M.vp out H v i = jRefuseQ Lq hL20 R cfg hdom hsh (verdictOf x) H v i := by
        show jVP Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase rJ tJ rB tB out H v i = _
        rw [jVP_eq_refuseQ Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase rJ tJ rB tB out H v i hiRef,
            jRunFixedProg_outVerdict Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs v]
      rw [hvp, jRefuseQ_congr_refDep Lq hL20 R cfg hdom hsh (verdictOf x) H v (liftRefDep fun j => v j.1)
        (fun j hj => by unfold liftRefDep; rw [dite_eq_left hj]) i hiRef, hq]
  have hExIff : (∃ i, M.vis v i ∧ M.vp out H v i = z) ↔
      (∃ i, i ∈ jVisRefuse ∧ jRefuseQ Lq hL20 R cfg hdom hsh (verdictOf x) H (liftRefDep fun j => v j.1) i = z) :=
    ⟨fun ⟨i, hi⟩ => ⟨i, Eq.mp (congrFun hPredEq i) hi⟩, fun ⟨i, hi⟩ => ⟨i, Eq.mpr (congrFun hPredEq i) hi⟩⟩
  by_cases hex : ∃ i, i ∈ jVisRefuse ∧ jRefuseQ Lq hL20 R cfg hdom hsh (verdictOf x) H (liftRefDep fun j => v j.1) i = z
  · have hexL : ∃ i, M.vis v i ∧ M.vp out H v i = z := hExIff.mpr hex
    rw [dite_eq_left hexL, dite_eq_left hex]
    have hch : hexL.choose = hex.choose := by
      congr 1
    exact congrArg v hch
  · have hexL : ¬ ∃ i, M.vis v i ∧ M.vp out H v i = z := fun h => hex (hExIff.mp h)
    rw [dite_eq_right hexL, dite_eq_right hex]

private theorem not_mem_jVisRefuse_of_ref {Hdr PB Θ : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
    {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
    {hdom : (startMsg cfg.domain).length ≤ Lq}
    {hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq}
    {dBase : ShieldSample.Draws} {hx0 : Nonempty (JAdmInput R)}
    {i : Fin jZKShape.pts}
    (hri : ∃ v, ¬ jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v ∧
      ¬ jVis Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v i) :
    i ∉ jVisRefuse := by
  obtain ⟨v, hna, hnv⟩ := hri
  intro hmem; exact hnv (by unfold jVis; rw [ite_eq_right hna]; exact hmem)

private theorem jRefDep_le_bound {j : Fin jZKShape.pts} (hj : j ∈ jRefDep) :
    (j.val = 4094) ∨ (4095 ≤ j.val ∧ j.val < 4102) ∨ (2101253 ≤ j.val ∧ j.val < 2101256) := by
  rw [mem_jRefDep_iff] at hj
  have h1 : jTeRootIdx = 4094 := by decide
  have h2 : jHdrBase = 4095 := by decide
  have h3 : jSrcBase = 4102 := by decide
  have h4 : jInBase = 2101253 := by decide
  omega

/-- Key geometric/schedule lemma on `[jInBase + 4 .. jRunPts)`: EVERY node has `jInBase + 4 ≤ L < R`,
and EVERY `.tr` point across ALL 3 tags (`.stage`, `.blkOpen`, `.jointOpen`) has `jInBase + 3 ≤ trM`! -/
private theorem jRunSchedJ_after_bind_bounds {Hdr PB Θ : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (∀ m nk L R, jInBase + 4 ≤ m → m < jRunPts → jRunSchedJ m = .node nk L R → jInBase + 4 ≤ L ∧ L < R) ∧
    (∀ m tk, jInBase + 4 ≤ m → m < jRunPts → (jRunSchedJ m).trTag = some tk → jInBase + 3 ≤ (jRunSchedJ m).trM) := by
  let P0 := dInstStatic cfg (verdictOf x)
  let C := shieldConfigR lrV2 P0
  let s := dSampleStatic R hR hWeights hIn hOut cfg dBase x cs
  let bad := shieldBad P0
  have hInStg : ∀ cx, StgSame (C.input.bp cx) jIncP0 := shieldConfigR_inc_stgSame P0
  have hBlkStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP := shieldConfigR_blk_stgSame P0
  have hOutStg : StgSame C.output.bp cCfg.output.bp := shieldConfigR_outc_stgSame P0
  let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 cfg.domain (cfg.hw cfg.hdr).shape hdom hsh H : Set (QB Lq))
  let trDummy : Tr := ⟨zeroDig, 0, none⟩
  let odDummy : OracleData := ⟨shield3bOutJointGeo.src, zeroDig, [], (fun _ => zeroDig), []⟩
  let st0Dummy : WireRun.RunState Committed := mkStartState s trDummy odDummy
  let tree11 : MerkleLevels 11 := (commitTableFixedProg Lq hL20 cs (.inl .te) s.token).res (fun _ => default) (fun _ => default) 0
  let tree14 : MerkleLevels 14 := (commitTableFixedProg Lq hL20 cs (.inl .inA) s.input.a).res (fun _ => default) (fun _ => default) 0
  let tree12 : MerkleLevels 12 := (commitTableFixedProg Lq hL20 cs (.inl (.segM ⟨0, by decide⟩)) (mTab 4 (cosetPt (rootFp 12)) s.input.m)).res (fun _ => default) (fun _ => default) 0
  let headDummy : EndpointSlotHead := ⟨zeroDig, zeroDig, zeroDig, [], trDummy⟩
  have hTeDepth : 2 ^ jTreeDepth (.inl .te) = 2048 := by decide
  have hBlkSpec := jBlkChainSliceSpecJ hL20 cfg.domain (cfg.hw cfg.hdr).shape hdom hsh cs C hBlkStg bad s
    blocks 0 (by decide) true st0Dummy zeroDig jBlkBase
    (fun _ => ⟨true, jBlkBase - 3, by unfold jBlkBase jInBase jSrcBase jHdrBase jTeBase jTeLen treePtLen; omega, false, fun h => by cases h⟩) rfl
  have hOutSpec := jOutcSliceSpecJ hL20 cfg.domain (cfg.hw cfg.hdr).shape hdom hsh cs C hOutStg s
    true st0Dummy zeroDig jOutBase
    (fun _ => ⟨true, jOutBase - 3, by unfold jOutBase jBlkBase jInBase jSrcBase jHdrBase jTeBase jTeLen treePtLen; omega, false, fun h => by cases h⟩) rfl
  -- For `[jInBase + 4 .. jBlkBase)`, split into the 4 sub-slices of `jIncSchedJ`!
  let bAM := jInBase + 4
  let bSl := bAM + jIncAMHeadLen (.inl .inA) (.inl (.segM ⟨0, by decide⟩))
  let bOpen := bSl + jIncSlotsLen (.inl .inH)
  have hAMSpec := jIncAMHeadSliceSpecJ hL20 depS cs (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (fun h => by cases h) C s trDummy bAM
    (fun _ => ⟨true, jInBase + 3, by unfold bAM; omega, false, fun h => by cases h⟩) rfl
  have hSlSpec := jIncSlotsSliceSpecJ hL20 depS cs (.inl .inH) C hInStg s st0Dummy true zeroDig zeroDig [] trDummy bSl
    (fun _ => ⟨true, bSl - 1, by unfold bSl bAM jIncAMHeadLen; omega, false, fun h => by cases h⟩) rfl
  have hOpenSpec := jIncOpenEndSliceSpecJ hL20 depS cs C s st0Dummy tree11 tree14 tree14 tree12 zeroDig trDummy [] headDummy none trDummy bOpen
    (fun _ => ⟨true, bOpen - 1, by unfold bOpen bSl bAM jIncSlotsLen; omega, false, fun h => by cases h⟩) rfl rfl
  have hBlkEq : jBlkBase = bOpen + 413 := by
    unfold jBlkBase jIncLen jIncLenGen bOpen bSl bAM; omega
  have hGeIn : ∀ m, jInBase + 4 ≤ m → m < jBlkBase →
      jRunSchedJ m = jIncSchedJ jInBase jHdrTipIdx jSrcRootIdx m := fun m hm1 hm2 => by
    unfold jRunSchedJ spliceSchedJ
    have ha : jHdrBase ≤ jSrcBase := by unfold jSrcBase; omega
    have hb : jSrcBase ≤ jInBase := by unfold jInBase; omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hm2]
  have hGeBlk : ∀ m, jBlkBase ≤ m → m < jOutBase →
      jRunSchedJ m = jBlkChainSchedJ 0 blocks (by decide) jBlkBase (jBlkBase - 3) m := fun m hm1 hm2 => by
    unfold jRunSchedJ spliceSchedJ
    have ha : jHdrBase ≤ jSrcBase := by unfold jSrcBase; omega
    have hb : jSrcBase ≤ jInBase := by unfold jInBase; omega
    have hc : jInBase ≤ jBlkBase := by unfold jBlkBase; omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hm2]
  have hGeOut : ∀ m, jOutBase ≤ m → m < jRunPts →
      jRunSchedJ m = jOutcSchedJ jOutBase (jOutBase - 3) m := fun m hm1 hm2 => by
    unfold jRunSchedJ spliceSchedJ
    have ha : jHdrBase ≤ jSrcBase := by unfold jSrcBase; omega
    have hb : jSrcBase ≤ jInBase := by unfold jInBase; omega
    have hc : jInBase ≤ jBlkBase := by unfold jBlkBase; omega
    have hd : jBlkBase ≤ jOutBase := by unfold jOutBase; omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hInSub : ∀ m, jInBase + 4 ≤ m → m < jBlkBase →
      (m < bSl ∧ jRunSchedJ m = jIncAMHeadSchedGen (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) bAM (jInBase + 3) m) ∨
      (bSl ≤ m ∧ m < bOpen ∧ jRunSchedJ m = jIncSlotsSchedGen (.inl .inH) bSl (bSl - 1) m) ∨
      (bOpen ≤ m ∧ m < jBlkBase ∧ jRunSchedJ m = jIncOpenEndSchedJ bOpen (bOpen - 1) m) := fun m hm1 hm2 => by
    rw [hGeIn m hm1 hm2]; unfold jIncSchedJ jIncSchedGen spliceSchedJ
    rw [ite_eq_right (by omega : ¬ m < jInBase + 4)]
    by_cases h1 : m < bSl
    · exact Or.inl ⟨h1, by rw [ite_eq_left h1]; rfl⟩
    · rw [ite_eq_right h1]
      by_cases h2 : m < bOpen
      · exact Or.inr (Or.inl ⟨by omega, h2, by rw [ite_eq_left h2]⟩)
      · exact Or.inr (Or.inr ⟨by omega, hm2, by rw [ite_eq_right h2]⟩)
  have hAMge : 1 ≤ jIncAMHeadLen (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) := by unfold jIncAMHeadLen; omega
  have hSlge : 1 ≤ jIncSlotsLen (.inl .inH) := by unfold jIncSlotsLen; omega
  have hbSlGe : jInBase + 4 ≤ bSl - 1 := by unfold bSl bAM; omega
  have hbOpenGe : jInBase + 4 ≤ bOpen - 1 := by unfold bOpen; omega
  have hBlkGe : jInBase + 4 ≤ jBlkBase - 3 := by
    unfold jBlkBase jIncLen jIncLenGen; omega
  have hOutGe : jInBase + 4 ≤ jOutBase - 3 := by
    unfold jOutBase; omega
  constructor
  · intro m nk L R hm1 hm2 hnd
    by_cases hB : m < jBlkBase
    · rcases hInSub m hm1 hB with ⟨h1, heq⟩ | ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
      · rw [heq] at hnd; have hb := hAMSpec.hnode_bounds m nk L R hm1 h1 hnd; omega
      · rw [heq] at hnd; have hb := hSlSpec.hnode_bounds m nk L R h1 h2 hnd; unfold bSl bAM at hb; omega
      · rw [heq] at hnd; have hb := hOpenSpec.hnode_bounds m nk L R h1 (by omega) hnd; unfold bOpen bSl bAM at hb; omega
    · by_cases hO : m < jOutBase
      · rw [hGeBlk m (by omega) hO] at hnd
        have hb := hBlkSpec.hnode_bounds m nk L R (by omega) hO hnd
        omega
      · rw [hGeOut m (by omega) hm2] at hnd
        have hb := hOutSpec.hnode_bounds m nk L R (by omega) hm2 hnd
        omega
  · intro m tk hm1 hm2 htk
    by_cases hB : m < jBlkBase
    · rcases hInSub m hm1 hB with ⟨h1, heq⟩ | ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
      · rw [heq] at htk ⊢; exact hAMSpec.htr_entry m tk hm1 h1 htk rfl
      · rw [heq] at htk ⊢; have ht := hSlSpec.htr_entry m tk h1 h2 htk rfl
        dsimp only at ht; rw [ite_eq_left rfl] at ht; omega
      · rw [heq] at htk ⊢; have ht := hOpenSpec.htr_entry m tk h1 (by omega) htk rfl
        dsimp only at ht; rw [ite_eq_left rfl] at ht; omega
    · by_cases hO : m < jOutBase
      · rw [hGeBlk m (by omega) hO] at htk ⊢
        have ht := hBlkSpec.htr_entry m tk (by omega) hO htk rfl
        dsimp only at ht; rw [ite_eq_left rfl] at ht; omega
      · rw [hGeOut m (by omega) hm2] at htk ⊢
        have ht := hOutSpec.htr_entry m tk (by omega) hm2 htk rfl
        dsimp only at ht; rw [ite_eq_left rfl] at ht; omega

/-- **Node-refusal disjointness (`hnode_ref`)**: no non-refusal-visible `.node nk L R` reads any
coordinate in `jRefDep`. -/
theorem jRunSchedJ_node_ref {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (i : Fin jZKShape.pts) (nk : Option Dig) (L Rm : ℕ) (hi : i.val < jRunPts)
    (hnd : jRunSchedJ i.val = .node nk L Rm)
    (hri : ∃ v, ¬ jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v ∧
      ¬ jVis Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v i)
    (j : Fin jZKShape.pts) (hj : j ∈ jRefDep) :
    j.val ≠ L ∧ j.val ≠ Rm := by
  have hNotRef := not_mem_jVisRefuse_of_ref hL20 hri
  rw [mem_jVisRefuse_iff] at hNotRef
  have hTeV : jTeRootIdx = 4094 := by decide
  have hHdrV : jHdrBase = 4095 := by decide
  have hSrcV : jSrcBase = 4102 := by decide
  have hInV : jInBase = 2101253 := by decide
  have hjB := jRefDep_le_bound hj
  by_cases h1 : i.val < jHdrBase
  · -- TE tree `[0 .. 4094]`: `L < R < i ≤ 4094`
    have hsp := jRunSliceSpecJ hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs
    have hb := hsp.hnode_bounds i.val nk L Rm (Nat.zero_le _) (by omega) hnd
    rcases hjB with h | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · by_cases h2 : i.val < jSrcBase
    · exact False.elim (hNotRef (Or.inl ⟨by omega, h2⟩))
    · by_cases h3 : i.val < jInBase
      · -- jointSrc `[4102 .. 2101252]`: `4102 ≤ L < R < i < 2101253`
        have hEq : jRunSchedJ i.val = jMerkleSched (.inr .jointSrc) (jV2TowerTags shield3bOutJointGeo.src.role).node jSrcBase i.val := by
          unfold jRunSchedJ spliceSchedJ
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        rw [hEq] at hnd
        let depS : (QB Lq → Dig) → Set (QB Lq) := fun _ => ∅
        have hSrcSpec := commitTowerTreeSliceSpecJ hL20 depS cs (.inr .jointSrc) shield3bOutJointGeo.src
          shield3bOutJointGeo.src.maskWords ⟨[], [], []⟩ (fun _ => default) jSrcBase
          (fun _ => ⟨false, 0, (fun h => by cases h), false, (fun h => by cases h)⟩) (fun _ _ => True)
        have hLen : jSrcBase + (2 ^ jTreeDepth (.inr .jointSrc) + (2 ^ jTreeDepth (.inr .jointSrc) - 1)) = jInBase := by
          unfold jInBase jSrcLen treePtLen; rfl
        have hnd' : spliceSchedJ (jSrcBase + (2 ^ jTreeDepth (.inr .jointSrc) + (2 ^ jTreeDepth (.inr .jointSrc) - 1)))
            (jMerkleSched (.inr .jointSrc) (jV2TowerTags shield3bOutJointGeo.src.role).node jSrcBase)
            (fun _ => .absorb .stage 0) i.val = .node nk L Rm := by
          unfold spliceSchedJ; rw [ite_eq_left (by rw [hLen]; exact h3)]; exact hnd
        have hb := hSrcSpec.hnode_bounds i.val nk L Rm (by omega) (by rw [hLen]; exact h3) hnd'
        rcases hjB with h | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · by_cases h4 : i.val < jInBase + 3
        · exact False.elim (hNotRef (Or.inr ⟨by omega, h4⟩))
        · by_cases h5 : i.val = jInBase + 3
          · exfalso
            have hBlkGt : jInBase + 3 < jBlkBase := by
              unfold jBlkBase jIncLen jIncLenGen jIncAMHeadLen; omega
            have hEq : jRunSchedJ i.val = .absorbJRoot jSrcRootIdx := by
              rw [h5]; unfold jRunSchedJ spliceSchedJ
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hBlkGt]
              unfold jIncSchedJ jIncSchedGen jIncBindSchedJ spliceSchedJ
              rw [ite_eq_left (by omega), ite_eq_right (by omega)]
              dsimp only; rw [ite_eq_right (by omega)]
            rw [hEq] at hnd; cases hnd
          · have hb := (jRunSchedJ_after_bind_bounds hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs).1
              i.val nk L Rm (by omega) hi hnd
            rcases hjB with h | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- **Transcript-refusal disjointness (`htr_ref`)**: no non-refusal-visible `.tr` point reads any
coordinate in `jRefDep`. -/
theorem jRunSchedJ_tr_ref {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (i : Fin jZKShape.pts) (tk : JTrTag) (hi : i.val < jRunPts)
    (htr : (jRunSchedJ i.val).trTag = some tk)
    (hri : ∃ v, ¬ jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v ∧
      ¬ jVis Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v i)
    (j : Fin jZKShape.pts) (hj : j ∈ jRefDep) :
    j.val ≠ (jRunSchedJ i.val).trM := by
  have hNotRef := not_mem_jVisRefuse_of_ref hL20 hri
  rw [mem_jVisRefuse_iff] at hNotRef
  have hTeV : jTeRootIdx = 4094 := by decide
  have hHdrV : jHdrBase = 4095 := by decide
  have hSrcV : jSrcBase = 4102 := by decide
  have hInV : jInBase = 2101253 := by decide
  have hSrcRV : jSrcRootIdx = 2101252 := by decide
  have hjB := jRefDep_le_bound hj
  by_cases h1 : i.val < jHdrBase
  · exfalso
    have hEq : jRunSchedJ i.val = jMerkleSched (.inl .te) jV2StageTag.node jTeBase i.val := by
      unfold jRunSchedJ spliceSchedJ; rw [ite_eq_left h1]
    rw [hEq] at htr; unfold jMerkleSched at htr; dsimp only at htr
    split_ifs at htr <;> cases htr
  · by_cases h2 : i.val < jSrcBase
    · exact False.elim (hNotRef (Or.inl ⟨by omega, h2⟩))
    · by_cases h3 : i.val < jInBase
      · exfalso
        have hEq : jRunSchedJ i.val = jMerkleSched (.inr .jointSrc) (jV2TowerTags shield3bOutJointGeo.src.role).node jSrcBase i.val := by
          unfold jRunSchedJ spliceSchedJ; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        rw [hEq] at htr; unfold jMerkleSched at htr; dsimp only at htr
        split_ifs at htr <;> cases htr
      · by_cases h4 : i.val < jInBase + 3
        · exact False.elim (hNotRef (Or.inr ⟨by omega, h4⟩))
        · by_cases h5 : i.val = jInBase + 3
          · have hBlkGt : jInBase + 3 < jBlkBase := by
              unfold jBlkBase jIncLen jIncLenGen jIncAMHeadLen; omega
            have hEq : jRunSchedJ i.val = .absorbJRoot jSrcRootIdx := by
              rw [h5]; unfold jRunSchedJ spliceSchedJ
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hBlkGt]
              unfold jIncSchedJ jIncSchedGen jIncBindSchedJ spliceSchedJ
              rw [ite_eq_left (by omega), ite_eq_right (by omega)]
              dsimp only; rw [ite_eq_right (by omega)]
            rw [hEq]; dsimp only [RawPtSpecJ.trM]
            rcases hjB with h | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · have hge := (jRunSchedJ_after_bind_bounds hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x cs).2
              i.val tk (by omega) hi htr
            rcases hjB with h | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

end RefusalAndSched

/-! ## 4. Master Whole-Run `JB1SpecJ` Builder (`jB1ExpSpec`) -/

section MasterSpec

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Opaque-`prog` wrapper around `B1SliceCore.jB1SpecJ_of_sliceSpecJ` targeting `B1FSModel.modelD_of_slice`
(keeps `prog` a free variable so `DepInD` / `PtLen` / `PtLE` never unfold `jRunFixedProg`). -/
private noncomputable def jB1SpecJ_of_modelD_of_slice {X Out : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (prog : X → JFullSaltedCoins rJ tJ rB tB → PProg (QB Lq) Dig Out)
    (depF : (QB Lq → Dig) → Finset (QB Lq))
    (hdep_card : ∀ H, 2 * (depF H).card ≤ jZKShape.pts)
    (hdep_sep : ∀ H H', (∀ z ∈ (depF H : Set (QB Lq)), H z = H' z) →
      (depF H' : Set (QB Lq)) = (depF H : Set (QB Lq)))
    {nT nL nN : ℕ} {stIn : JTrTag → TrChainState 0} {stOut : JTrTag → TrChainState (0 + jRunPts)}
    {trees : JTreeId → Prop} {sched : ℕ → RawPtSpecJ}
    {post : X → (QB Lq → Dig) → (ℕ → Dig) → Out → Prop}
    (hsliceAll : ∀ x cs, SliceSpecJ Lq (fun H => (depF H : Set (QB Lq))) cs (prog x cs)
      0 jRunPts nT nL nN stIn stOut trees sched (fun _ _ => True) (post x))
    (vis : (Fin jZKShape.pts → Dig) → Fin jZKShape.pts → Prop)
    (vp : Out → (QB Lq → Dig) → (Fin jZKShape.pts → Dig) → Fin jZKShape.pts → QB Lq)
    (hvis : ∀ x cs H v i, vis v i →
      PProg.ptsOf (jPadQ Lq hL20) (prog x cs) H v i = vp (PProg.outOf (prog x cs) v) H v i)
    (hS_le : nT + nL + (jZKShape.pts - jRunPts) ≤ jZKShape.chain + jZKShape.leaves)
    (hD_le : nN ≤ jZKShape.nodes) (hH_le : nL ≤ jZKShape.leaves)
    (x : X) (H : QB Lq → Dig)
    (hleaf_indep : ∀ (i' i : Fin jZKShape.pts) (id' id : JLeafId),
      i'.val < i.val → i'.val < jRunPts → i.val < jRunPts →
      sched i'.val = .leaf id' → sched i.val = .leaf id →
      ∀ cs v e,
        PProg.ptsOf (jPadQ Lq hL20) (prog x (jCoinsSetLeaf cs id e)) H v i' =
          PProg.ptsOf (jPadQ Lq hL20) (prog x cs) H v i')
    (accepts : (Fin jZKShape.pts → Dig) → Prop)
    (hhid_leaf : ∀ v, accepts v → ∀ i : Fin jZKShape.pts, ¬ vis v i →
      i.val < jRunPts ∧ ∃ id, sched i.val = .leaf id)
    (hout : ∀ v, accepts v → ∀ (i : Fin jZKShape.pts) (id : JLeafId),
      ¬ vis v i → i.val < jRunPts → sched i.val = .leaf id →
      ∀ cs e, PProg.outOf (prog x (jCoinsSetLeaf cs id e)) v = PProg.outOf (prog x cs) v)
    (refDep : Finset (Fin jZKShape.pts))
    (oR : ({j : Fin jZKShape.pts // j ∈ refDep} → Dig) → Out)
    (pR : ({j : Fin jZKShape.pts // j ∈ refDep} → Dig) → (QB Lq → Dig))
    (href : ∀ cs v, ¬ accepts v →
      PProg.outOf (prog x cs) v = oR (fun j => v j.1)
        ∧ (modelD_of_slice hL20 prog depF hdep_sep hsliceAll vis vp hvis).progVis (PProg.outOf (prog x cs) v) H v = pR (fun j => v j.1))
    (href_lt : ∀ j ∈ refDep, j.val + 1 < jRunPts)
    (hnode_ref : ∀ (i : Fin jZKShape.pts) nk L R, i.val < jRunPts → sched i.val = .node nk L R →
      (∃ v, ¬ accepts v ∧ ¬ vis v i) → ∀ j ∈ refDep, j.val ≠ L ∧ j.val ≠ R)
    (htr_ref : ∀ (i : Fin jZKShape.pts) tk, i.val < jRunPts → (sched i.val).trTag = some tk →
      (∃ v, ¬ accepts v ∧ ¬ vis v i) → ∀ j ∈ refDep, j.val ≠ (sched i.val).trM) :
    JB1SpecJ (modelD_of_slice hL20 prog depF hdep_sep hsliceAll vis vp hvis) x H :=
  jB1SpecJ_of_sliceSpecJ hL20 depF hdep_card prog (fun _ _ => hdep_sep) (fun x' cs' => (hsliceAll x' cs').hdepInD)
    vis vp hvis jRunPts nT nL nN jRunPts_bounds.1 jRunPts_bounds.2.1 hS_le hD_le hH_le
    sched stIn stOut trees x H
    (fun cs => (hsliceAll x cs).congr rfl le_rfl le_rfl le_rfl rfl (fun _ h => h) (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial))
    hleaf_indep accepts hhid_leaf hout refDep oR pR href href_lt hnode_ref htr_ref

/-- **Profile J v2 whole-run exposure specification (`jB1ExpSpec`)**:
produces `JB1SpecJ (jB1FM ...) x H` for every admissible input `x : JAdmInput R` and every oracle `H`! -/
noncomputable def jB1ExpSpec {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (x : JAdmInput R) (H : QB Lq → Dig) :
    JB1SpecJ (jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB) x H :=
  let cs0 : JFullSaltedCoins rJ tJ rB tB := Classical.choice inferInstance
  jB1SpecJ_of_modelD_of_slice hL20
    (jRunFixedProg Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase)
    (jDepFinset hL20 cfg.domain (cfg.hw cfg.hdr).shape hdom hsh)
    (fun H' => by have h8 := jDepFinset_card_le hL20 cfg.domain (cfg.hw cfg.hdr).shape hdom hsh H'; have hpts := jZKShape_counts.2.2.2.1; omega)
    (jDepFinset_sep hL20 cfg.domain (cfg.hw cfg.hdr).shape hdom hsh)
    (jRunSliceSpecJ hL20 R hR hWeights hIn hOut cfg hdom hsh dBase)
    (jVis Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB)
    (jVP Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase rJ tJ rB tB)
    (jB1FM_hvis Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0)
    jRunPts_bounds.2.2.1 jRunPts_bounds.2.2.2.1 jRunPts_bounds.2.2.2.2
    x H
    (jRunFixedProg_leaf_indep Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase x H)
    (jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB)
    (jVisOnAccept_hid_leaf Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0)
    (jRunFixedProg_outOf_unopened Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 x)
    jRefDep
    (jRefuseOut cfg x)
    (jRefuseProgVis Lq hL20 R cfg hdom hsh x H)
    (jRunFixedProg_refusal Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 x H)
    jRefDep_lt
    (jRunSchedJ_node_ref Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 x cs0)
    (jRunSchedJ_tr_ref Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 x cs0)

end MasterSpec

/-! ## 5. Owned Non-Vacuity Fixture & Discriminating Failure Control -/

section NonVac

private def fxTable1 : Table := ⟨[[Fp.zero]], fun _ => [Fp.zero], fun _ => zeroDig⟩
private def fxTable2 : Table := ⟨[[Fp.zero]], fun _ => [Fp.zero], fun _ => ⟨List.replicate 32 1, by decide⟩⟩
private def fxTableBad : Table := ⟨[[Fp.one]], fun _ => [Fp.one], fun _ => zeroDig⟩

theorem b1ExpSpec_fixture :
    TableDataEq fxTable1 fxTable2 ∧
    fxTable1.salts 0 ≠ fxTable2.salts 0 ∧
    ¬ TableDataEq fxTable1 fxTableBad := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · intro h
    have hb : (0 : UInt8) = 1 := by
      have := congrArg (fun d : Dig => d.1.getD 0 0) h
      simp [fxTable1, fxTable2, zeroDig] at this
    cases hb
  · intro h
    have hf : Fp.zero = Fp.one := by
      have := congrArg (fun xs : List (List Fp) => (xs.getD 0 []).getD 0 Fp.zero) h.1
      simp only [fxTable1, fxTableBad, List.getD_cons_zero] at this
      exact this
    exact (by decide : Fp.zero ≠ Fp.one) hf

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Table × Table
  premises p := TableDataEq p.1 p.2
  honestAccepts p := TableDataEq p.1 p.2 ∧ p.1.rows.length = p.2.rows.length

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(fxTable1, fxTable2), b1ExpSpec_fixture.1, b1ExpSpec_fixture.1, congrArg List.length b1ExpSpec_fixture.1.1⟩

theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts (fxTable1, fxTableBad) :=
  fun h => b1ExpSpec_fixture.2.2 h.1

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1ExpSpec
