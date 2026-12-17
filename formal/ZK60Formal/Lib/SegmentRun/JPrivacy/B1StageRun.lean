/-
Route (b1), D110 (Part 2 of stage `.run` bridge): exact `.run` agreement of the 26 interior blocks
(`jBlkFixedProg`, `jBlkChainFixedProg`) and Stage `OUT-C` (`jOutcFixedProg`) with
`planStepR lrV2 (shieldPlanRC lrV2 P)` at S's honest objects (`dInstS`, `dSampleS`),
on BOTH accepting (`.ok`) and refusing (`.error ()`) runs.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageRunIn
import ZK60Formal.Lib.SegmentRun.JHonest.BlkCoverRJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkFactsSJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkTabBridgeJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutCoverGCRJ
import ZK60Formal.Lib.SegmentRun.JHonest.StepReadyRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1StageRun

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.ZKHonest ZK60.HonestShield
open ZK60.Circuit (GF gP)
open ZK60.HonestClassify (SlotData polySlotData honestW honestWords_length slotN slotD scProve slotC slotT4 slotRho)
open ZK60.HonestOpen (Table MTable mTab mCol_length)
open ZK60.B6b.TowerExec (BlockSrc FirstGeo SiteJ Role)
open ZK60.J (blocks sites Lane Stage TermClaim Census CensusInv)
open ZK60.J.Blk (JFrame jSrcAV2 jSrcHV2 shpAV2 shpHV2 laterV2 jCfgV2 jBga jHdr jBlockSlots jSlotsLoop selected jRootOpsA jRootOpsH)
open ZK60.J.Run (jBindOps jStageOps jIncSel jOutcSel jBindRootC jBindRootC_ops jStageAbsC jStageAbsC_ops jStSlotsLoop jOutcSlots)
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run shieldExportU1_uniform)
open ZK60.ProtocolClassify (StgSame shdP_U shdP_hU shdP_hbij shdP_K ClsHdrW ClsStmt abLabShape
  shdP_incPub_logs shdP_outcPub_logs shdP_clog2_256)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor slotStart proveLoop)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock (openingInput)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner)
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (StateReady expectedPairs)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS JConfigPinsS dT0R_key
  shieldInstanceOk_SS dSampleS_jointCoins)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (cfgAlgsRC inInstanceVR outInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.BlkDetSJ (HonestBlkDetR honestBlkDetR_S blkBgaAtR blkCur0R)
open ZK60.Lib.SegmentRun.JHonest.BlkOkRJ (BlkFactsR)
open ZK60.Lib.SegmentRun.JHonest.BlkFactsSJ (blkFactsR_S)
open ZK60.Lib.SegmentRun.JHonest.BlkCoverRJ (blk_encode_contradictR)
open ZK60.Lib.SegmentRun.JHonest.OutDetSJ (HonestOutDetR OutBodyQ honestOutDetR_S)
open ZK60.Lib.SegmentRun.JHonest.OutOpenRJ (HonestOutDataR honestOutDataR_S outVR_maskVerify outVR_pcsVerify_a
  outVR_pcsVerify_h out_head_mR out_head_aR out_head_hR)
open ZK60.Lib.SegmentRun.JHonest.OutAttachRJ (attach_iff_produceR out_outOk_extractR dSampleS_jointTowerCoins
  outc_ending_keyedR)
open ZK60.Lib.SegmentRun.JHonest.JointLoopTrueJ (CensusTrueJ)
open ZK60.Lib.SegmentRun.JHonest.StepReadyRJ (shieldPlanRC_step_preserves)
open private stateAfter from ZK60Formal.Lib.SegmentRun.JHonest.Bookends
open private outc_local_props from ZK60Formal.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.InOpenRJ (maskFromR_fwd pcsFromR_ok14)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 towerStepR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (rootOfR pathOfR bMaskR bOpenR maskRootOfR maskFromR
  produceBlockTowerR produceJointTowerR jointCommitR packOutR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR shieldConfigR planStepR emitJInR emitBlockR emitJOutR
  writeJOutFrameR encodeInstalledJInR encodeInstalledJBlockR nwCommitAR nwCommitHR attachVerifiedR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (ownedBlockProveRC shieldPlanRC shieldBad jBlkTabBad tabBadAt tabBadAt_iff)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg cBlkP topIncLay_eq topIncDraws_eq topIncHeadDraws_eq
  topBlk_geom topBlk_draws topOutcLay_eq topOutcDraws_eq)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix hiding nonVacuitySpec nonVacuity sliceSpecJ_congrSched
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn hiding nonVacuitySpec nonVacuity

/-! ## 4. Exact `.run` Agreement for Interior Blocks (`jBlkFixedProg`) & 26-Block Chain (`jBlkChainFixedProg`) -/

section BlkRun

open private asCore liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Exact equivalence: whenever `jBlkTabBad = false` and `α` is canonical, `α ∉ blkAlphaBadJ`! -/
theorem blkAlphaGood_of_tabBad_false (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2) (hcan : bga.2.2.Canon)
    (hbad : jBlkTabBad P.statement k.val bga = false) :
    bga.2.2.toK shdP_U ∉ BlkAlphaSiteJ.blkAlphaBadJ P k bga.1 bga.2.1 := by
  intro hmem
  unfold BlkAlphaSiteJ.blkAlphaBadJ at hmem
  rw [dite_eq_left hR] at hmem
  unfold HonestShieldU1.blkU1AlphaBadSet at hmem
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨t, _, ht⟩ := hmem
  rw [Finset.mem_image] at ht
  obtain ⟨i, hiMem, hfoldEq⟩ := ht
  have hi14 : i < 2 ^ 14 := lt_of_lt_of_le (Finset.mem_range.mp hiMem)
    (HonestShieldU1.blkU1TabActiveLen_le 4 le_rfl t)
  have hcanF : (Exec.Block.Join.W16.Tab.foldWd bga.1 bga.2.1
      (Exec.Block.Join.W16U1.Tab.tabTupU1 (HonestShieldU1.shdU1_blkPub P.statement hR k.val k.isLt)
        (HonestShieldU1.shdU1_layer k.val k.isLt).nG t.val i)).Canon := Fp2.canon_add _ _
  have htoK : (Exec.Block.Join.W16.Tab.foldWd bga.1 bga.2.1
      (Exec.Block.Join.W16U1.Tab.tabTupU1 (HonestShieldU1.shdU1_blkPub P.statement hR k.val k.isLt)
        (HonestShieldU1.shdU1_layer k.val k.isLt).nG t.val i)).toK shdP_U = bga.2.2.toK shdP_U := by
    rw [Exec.Block.Join.W16.Tab.toK_foldWd shdP_U shdP_hU]
    exact hfoldEq
  have heq := Fp2.toK_injective shdP_U shdP_hU hcanF hcan htoK
  have hT : tabBadAt (HonestShieldU1.shdU1_layer k.val k.isLt)
      (HonestShieldU1.shdU1_blkPub P.statement hR k.val k.isLt) bga = true :=
    (tabBadAt_iff _ _ bga).mpr ⟨t, ⟨i, hi14⟩, heq⟩
  rw [BlkTabBridgeJ.jBlkTabBad_eq P.statement hR k.val k.isLt bga, hT] at hbad
  cases hbad

private theorem commitRowsWithR_rows_length (H : HIn → Dig) (tags : Role → MTag)
    (s : ZK60.B6b.TowerExec.Shp) (uWords : ℕ) (source : SourceRows) (salts : ℕ → Dig) (od : OracleData)
    (hok : LeafRuleProver.commitRowsWithR lrV2 H tags s uWords source salts = some od) :
    od.rows.length = s.lanes := by
  unfold LeafRuleProver.commitRowsWithR at hok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hok
  obtain ⟨_, _, _, hgd2, _, _, hres⟩ := hok
  cases hres
  have hphys : (ProverCommit.physicalRows s uWords source).length = s.lanes := by
    unfold guard at hgd2
    split at hgd2
    · rename_i h; exact h.1
    · cases hgd2
  simp only [List.length_map, hphys]

private theorem jBlkCommitA_unpack (P : ShieldInstance) (hBkey : P.blockKey = jV1OpeningTranscript)
    (ms : NativeWiring.NativeBlockSample)
    (ca : Committed) (hA : nwCommitAR lrV2 (shieldConfigR lrV2 P) ms = some ca) :
    (BlockSources.packSource BlockSources.shieldA ms.a).isSome = true ∧
      ca.source = blkSrcA ms ∧
      LeafRuleProver.commitRowsWithR lrV2 P.H P.towerTags jBlkFirstGeo.a jBlkFirstGeo.a.maskWords
        (blkSrcA ms) ms.aSalt = some ca.oracle := by
  unfold nwCommitAR at hA
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hA
  obtain ⟨dataA, hpackA, hcomA⟩ := hA
  unfold LeafRuleProver.commitAR LeafRuleProver.commitSourceR LeafRuleProver.commitRowsR at hcomA
  obtain ⟨oA, hoA, rfl⟩ := Option.map_eq_some_iff.mp hcomA
  have hsrcEq : ({ data := dataA.map Fp2.fromBase, pads := ms.aPads.map Fp2.fromBase, u := [] } : SourceRows) =
      blkSrcA ms := by
    unfold blkSrcA; rw [hpackA]; rfl
  refine ⟨by rw [hpackA]; rfl, hsrcEq, ?_⟩
  rw [← hsrcEq]
  have hG : (blockFirstGeometry (shieldConfigR lrV2 P).blockKey (shieldConfigR lrV2 P).nttLog) = jBlkFirstGeo := by
    change blockFirstGeometry P.blockKey 21 = blockFirstGeometry jV1OpeningTranscript 21
    rw [hBkey]
  rw [hG] at hoA
  exact hoA

private theorem jBlkCommitH_unpack (P : ShieldInstance) (hBkey : P.blockKey = jV1OpeningTranscript)
    (ms : NativeWiring.NativeBlockSample)
    (bga : Fp2 × Fp2 × Fp2) (ch : Committed) (hH : nwCommitHR lrV2 (shieldConfigR lrV2 P) ms bga = some ch) :
    (BlockSources.packSource BlockSources.shieldH (ms.h bga)).isSome = true ∧
      ch.source = blkSrcH ms bga ∧
      LeafRuleProver.commitRowsWithR lrV2 P.H P.towerTags jBlkFirstGeo.h jBlkFirstGeo.uWords
        (blkSrcH ms bga) ms.hSalt = some ch.oracle := by
  unfold nwCommitHR at hH
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hH
  obtain ⟨dataH, hpackH, hcomH⟩ := hH
  unfold LeafRuleProver.commitHR at hcomH
  obtain ⟨oH, hoH, rfl⟩ := Option.map_eq_some_iff.mp hcomH
  have hsrcEq : ({ data := dataH.map Fp2.fromBase, pads := ms.hPads.map Fp2.fromBase, u := ms.firstU } : SourceRows) =
      blkSrcH ms bga := by
    unfold blkSrcH; rw [hpackH]; rfl
  refine ⟨by rw [hpackH]; rfl, hsrcEq, ?_⟩
  rw [← hsrcEq]
  have hG : (blockFirstGeometry (shieldConfigR lrV2 P).blockKey (shieldConfigR lrV2 P).nttLog) = jBlkFirstGeo := by
    change blockFirstGeometry P.blockKey 21 = blockFirstGeometry jV1OpeningTranscript 21
    rw [hBkey]
  rw [hG] at hoH
  exact hoH

private theorem bgaOfList_three (a b c : Fp2) : bgaOfList [a, b, c] = (a, b, c) := rfl

private theorem challengeFp2Vec_three (H : HIn → Dig) (t : Tr) :
    t.challengeFp2Vec H 3 =
      ([challengeFp2Of (t.squeeze H).1,
        challengeFp2Of ((t.squeeze H).2.squeeze H).1,
        challengeFp2Of (((t.squeeze H).2.squeeze H).2.squeeze H).1],
       (((t.squeeze H).2.squeeze H).2.squeeze H).2) := rfl

theorem jBlkBodyProg_run_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (C : NativeConfig) (s : NativeSample) (k : Fin blocks) (before : WireRun.RunState Committed)
    (bga : Fp2 × Fp2 × Fp2) (treeM : MerkleLevels 12) (tH : Tr) (G : QB Lq → Dig) :
    ((jBlkBodyProg Lq hL20 C s k before false bga treeM tH).run G).1 = none := by
  unfold jBlkBodyProg
  simp only [PProg.run_andThen, PProg.run]
  exact ownedSlotsFixedProg_run_inactive Lq hL20 _ _ _ _ _ _ _ _ _ G 23 0 _

theorem jBlkFixedProgGen_run_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (k : Fin blocks) (before : WireRun.RunState Committed) (wireStart : Dig) (G : QB Lq → Dig) :
    ((jBlkFixedProgGen Lq hL20 cs tidA tidM tidH hdM C bad s k false before wireStart).run G).1 = none := by
  unfold jBlkFixedProgGen
  simp only [Bool.false_and, PProg.run_andThen]
  set rAM := (jBlkCommitAMProg Lq hL20 cs tidA tidM C s k before).run G
  set rH := (jBlkDrawHProg Lq hL20 cs tidH s k rAM.2.1.root rAM.2.2.getRoot rAM.1).run G
  set rB := (jBlkBodyProg Lq hL20 C s k before false rH.1 (cast (congrArg MerkleLevels hdM) rAM.2.2) rH.2.2).run G
  have hNone : rB.1 = none :=
    jBlkBodyProg_run_inactive Lq hL20 C s k before rH.1 (cast (congrArg MerkleLevels hdM) rAM.2.2) rH.2.2 G
  unfold jBlkEndProg
  simp only [PProg.run_andThen, PProg.run]
  rw [hNone]
  exact jBlkAssemble_none C k false before wireStart _ _ _ _ _ _ _

theorem jBlkFixedProg_run_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (k : Fin blocks) (before : WireRun.RunState Committed) (wireStart : Dig) (G : QB Lq → Dig) :
    ((jBlkFixedProg Lq hL20 cs C bad s k false before wireStart).run G).1 = none :=
  jBlkFixedProgGen_run_inactive Lq hL20 cs (.inr (.blkA k))
    (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))
    (.inr (.blkH k)) rfl C bad s k before wireStart G

private theorem blkRoots_m_eq (P : ShieldInstance) (s : NativeSample) (k : Fin blocks) :
    ((cfgAlgsRC lrV2 P).blockRoots s k).m =
      rootOfR lrV2 P.H P.stageTag 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask) := rfl

private theorem blkOpen_mask_eq (P : ShieldInstance) (s : NativeSample) (k : Fin blocks) :
    ((cfgAlgsRC lrV2 P).blockOpen s k).mask =
      maskFromR lrV2 P.H P.stageTag shdP_U shdP_hbij 23 (s.middle k).mask := rfl

private theorem planStepR_blk_eq (P : ShieldInstance) (s : NativeSample) (k : Fin blocks)
    (before : WireRun.RunState Committed) :
    planStepR lrV2 (shieldPlanRC lrV2 P) (.block k) s before =
      (emitBlockR lrV2 P.H P.stageTag P.blockDigest
        (fun j => ((cfgAlgsRC lrV2 P).middle j).P.geom) (fun j => ((cfgAlgsRC lrV2 P).middle j).revision2)
        (ownedBlockProveRC lrV2 P.H (shieldBad P) (cfgAlgsRC lrV2 P).middle
          ((cfgAlgsRC lrV2 P).blockRoots s) ((cfgAlgsRC lrV2 P).blockOpen s)
          ((cfgAlgsRC lrV2 P).blockSlot s)) k before).mapError (fun _ => ()) := rfl

private theorem jBlkCommitAMProg_run_gen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidA tidM : JTreeId)
    (C : NativeConfig) (s : NativeSample) (k : Fin blocks)
    (before : WireRun.RunState Committed) (htrKey : before.transcript.key = JTrTag.stage.key)
    (G : QB Lq → Dig) (odA : OracleData)
    (hOdA : (commitTowerTreeFixedProg Lq hL20 cs tidA jBlkFirstGeo.a jBlkFirstGeo.a.maskWords
      (blkSrcA (s.middle k)) (s.middle k).aSalt).run G = odA)
    (treeM : MerkleLevels (jTreeDepth tidM))
    (htreeM : treeM = (commitTableFixedProg Lq hL20 cs tidM
      (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask)).run G) :
    (jBlkCommitAMProg Lq hL20 cs tidA tidM C s k before).run G =
      (jStageAbsC (liftH G) C.blockDigest k.val before.transcript, odA, treeM) := by
  unfold jBlkCommitAMProg
  rw [PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 .stage G before.transcript
    (jStagePairs k.val (C.blockDigest k.val)) _ htrKey (jStagePairs_fit hL20 k.val _),
    jStagePairs_foldl_eq, ← jStageAbsC_ops, PProg.run_andThen, hOdA, PProg.run_andThen, ← htreeM]
  rfl

private theorem jBlkDrawHProg_run_gen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidH : JTreeId)
    (s : NativeSample) (k : Fin blocks) (ar mr : Dig) (tStage : Tr)
    (htStageKey : tStage.key = JTrTag.stage.key) (G : QB Lq → Dig)
    (tA : Tr) (htA : (jRootAPairs ar mr).foldl (fun t p => t.absorb (liftH G) p.1 p.2) tStage = tA)
    (htAKey : tA.key = JTrTag.stage.key)
    (bga : Fp2 × Fp2 × Fp2) (hbga : bgaOfList (tA.challengeFp2Vec (liftH G) 3).1 = bga)
    (hbgaTrKey : (tA.challengeFp2Vec (liftH G) 3).2.key = JTrTag.stage.key)
    (odH : OracleData)
    (hOdH : (commitTowerTreeFixedProg Lq hL20 cs tidH jBlkFirstGeo.h jBlkFirstGeo.uWords
      (blkSrcH (s.middle k) bga) (s.middle k).hSalt).run G = odH)
    (tH : Tr)
    (htH : (jRootHPairs odH.root).foldl (fun t p => t.absorb (liftH G) p.1 p.2)
      (tA.challengeFp2Vec (liftH G) 3).2 = tH) :
    (jBlkDrawHProg Lq hL20 cs tidH s k ar mr tStage).run G = (bga, odH, tH) := by
  unfold jBlkDrawHProg
  rw [PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 .stage G tStage (jRootAPairs ar mr) _
    htStageKey (jRootAPairs_fit hL20 _ _), htA,
    PProg.run_andThen, trChallengeFp2VecKeyed_run Lq (by omega) JTrTag.stage.key G 3 tA htAKey,
    hbga, PProg.run_andThen, hOdH, PProg.run_andThen,
    trAbsOpsFixedProg_run Lq hL20 .stage G (tA.challengeFp2Vec (liftH G) 3).2 (jRootHPairs odH.root) _
      hbgaTrKey (jRootHPairs_fit hL20 _), htH]
  rfl

private theorem jBlkFixedProgGen_run_step (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (k : Fin blocks) (before : WireRun.RunState Committed) (wireStart : Dig) (G : QB Lq → Dig)
    (tStage : Tr) (odA : OracleData) (treeM : MerkleLevels (jTreeDepth tidM))
    (hrAM : (jBlkCommitAMProg Lq hL20 cs tidA tidM C s k before).run G = (tStage, odA, treeM))
    (bga : Fp2 × Fp2 × Fp2) (odH : OracleData) (tH : Tr)
    (hrH : (jBlkDrawHProg Lq hL20 cs tidH s k odA.root treeM.getRoot tStage).run G = (bga, odH, tH))
    (act : Bool)
    (hact : (decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
      (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
      (BlockSources.packSource BlockSources.shieldH ((s.middle k).h bga)).isSome &&
      !bad k bga) = act)
    (rB : Option (List SlotProof × SlotCursor) × Block.MaskOpening × Tr)
    (hrB : (jBlkBodyProg Lq hL20 C s k before act bga (cast (congrArg MerkleLevels hdM) treeM) tH).run G = rB) :
    (jBlkFixedProgGen Lq hL20 cs tidA tidM tidH hdM C bad s k true before wireStart).run G =
      (jBlkEndProg Lq hL20 cs C s k act before wireStart
        ⟨blkSrcA (s.middle k), odA⟩ ⟨blkSrcH (s.middle k) bga, odH⟩
        treeM.getRoot rB.1 rB.2.1 rB.2.2).run G := by
  unfold jBlkFixedProgGen
  rw [PProg.run_andThen, hrAM, PProg.run_andThen, hrH]
  dsimp only
  rw [Bool.true_and, hact, PProg.run_andThen, hrB]

private theorem jBlkFixedProg_run_step (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (k : Fin blocks) (before : WireRun.RunState Committed) (wireStart : Dig) (G : QB Lq → Dig)
    (tStage : Tr) (odA : OracleData)
    (treeM : MerkleLevels (jTreeDepth (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))))
    (hrAM : (jBlkCommitAMProg Lq hL20 cs (.inr (.blkA k))
      (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) C s k before).run G =
      (tStage, odA, treeM))
    (bga : Fp2 × Fp2 × Fp2) (odH : OracleData) (tH : Tr)
    (hrH : (jBlkDrawHProg Lq hL20 cs (.inr (.blkH k)) s k odA.root treeM.getRoot tStage).run G = (bga, odH, tH))
    (act : Bool)
    (hact : (decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
      (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
      (BlockSources.packSource BlockSources.shieldH ((s.middle k).h bga)).isSome &&
      !bad k bga) = act)
    (rB : Option (List SlotProof × SlotCursor) × Block.MaskOpening × Tr)
    (hrB : (jBlkBodyProg Lq hL20 C s k before act bga treeM tH).run G = rB) :
    (jBlkFixedProg Lq hL20 cs C bad s k true before wireStart).run G =
      (jBlkEndProg Lq hL20 cs C s k act before wireStart
        ⟨blkSrcA (s.middle k), odA⟩ ⟨blkSrcH (s.middle k) bga, odH⟩
        treeM.getRoot rB.1 rB.2.1 rB.2.2).run G :=
  jBlkFixedProgGen_run_step Lq hL20 cs (.inr (.blkA k))
    (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))
    (.inr (.blkH k)) rfl C bad s k before wireStart G tStage odA treeM hrAM bga odH tH hrH act hact rB hrB

private theorem blkR_P (P : ShieldInstance) (k : Fin blocks) :
    ((cfgAlgsRC lrV2 P).middle k).P = (shieldConfigR lrV2 P).middle k := rfl

private theorem asCore_fields (a h m : Dig) :
    (asCore a h m).aRoot = a ∧ (asCore a h m).hRoot = h ∧ (asCore a h m).maskRoot = m := ⟨rfl, rfl, rfl⟩

private theorem jBlockSlots_asCore_gen {SrcC FP : Type} (H : HIn → Dig) (v : ZK60.J.Blk.JParams SrcC FP)
    (k : ℕ) (a h m : Dig) (slots : List SlotProof) (t : Tr)
    (bga : Fp2 × Fp2 × Fp2) (hbga : (jBga H v (asCore a a m) t).1 = bga)
    (tH : Tr) (htH : jHdr H v (asCore a h m) t = tH)
    (r : List Block.SlotRec × Block.Acc × List (Lane × ZK60.J.TermClaim) × Tr)
    (hLoop : jSlotsLoop H v.P k bga.1 bga.2.1 bga.2.2 [] 0 slots {} [] tH = .ok r) :
    jBlockSlots H v k { asCore a h m with slots := slots } t = .ok (bga, r) := by
  unfold jBlockSlots; dsimp only
  have h1 : (jBga H v { asCore a h m with slots := slots } t).1 = bga := hbga
  have h2 : jHdr H v { asCore a h m with slots := slots } t = tH := htH
  rw [h1, h2]
  simp only [hLoop]

private theorem blkR_srcA (P : ShieldInstance) (k : Fin blocks) :
    ((cfgAlgsRC lrV2 P).middle k).srcA = jSrcAV2 := rfl

private theorem blkR_srcH (P : ShieldInstance) (k : Fin blocks) :
    ((cfgAlgsRC lrV2 P).middle k).srcH = jSrcHV2 := rfl

private theorem blkR_srcEval (P : ShieldInstance) (k : Fin blocks) :
    ((cfgAlgsRC lrV2 P).middle k).srcEval = BlockSources.mapShieldClaims := rfl

private theorem blockGeoJ_eq (P : ShieldInstance) :
    HonestTowerInputK.blockGeoJ P = blockFirstGeometry P.blockKey 21 := rfl

private theorem jCfgV2_eq (k : Dig) :
    jCfgV2 k 21 = ⟨laterV2, true, k, 21⟩ := rfl

private theorem blkR_towerVerify_eq (P : ShieldInstance) (k : Fin blocks) (sc : BlockSrc)
    (tr : Tr) (ar hr : Dig) (va vh : List Fp2) (tb : List UInt8) :
    LeafRuleExec.towerVerifyR lrV2 P.H ((cfgAlgsRC lrV2 P).middle k).tags
      ((cfgAlgsRC lrV2 P).middle k).cfg (((cfgAlgsRC lrV2 P).middle k).first sc) tr ar hr va vh tb =
    LeafRuleExec.towerVerifyR lrV2 P.H P.towerTags ⟨laterV2, true, P.blockKey, 21⟩
      (LeafRuleExec.firstBlockR lrV2 P.H P.towerTags (HonestTowerInputK.blockGeoJ P) P.blockKey 21 true sc
        (LeafRuleProver.firstDecodeR lrV2 P.H P.towerTags (HonestTowerInputK.blockGeoJ P))) tr ar hr va vh tb := rfl

private theorem proveLoop_blk_cfgEq (P : ShieldInstance) (s : NativeSample) (k : Fin blocks)
    (prep : PreparedPairSource) (b g a : Fp2) (n i : ℕ) (cur : SlotCursor) :
    proveLoop P.H ((cfgAlgsRC lrV2 P).middle k).P (fun _ => ((cfgAlgsRC lrV2 P).middle k).P.endpointLogN)
      (selected k.val) ((cfgAlgsRC lrV2 P).blockSlot s k) prep (.block k.val) b g a n i cur =
    proveLoop P.H ((shieldConfigR lrV2 P).middle k) (fun _ => ((shieldConfigR lrV2 P).middle k).endpointLogN)
      (selected k.val) ((algorithmsR lrV2 (shieldConfigR lrV2 P) shdP_U shdP_hbij).blockSlot s k)
      prep (.block k.val) b g a n i cur := rfl

private theorem blkRoots_a_eq (P : ShieldInstance) (s : NativeSample) (k : Fin blocks) :
    ((cfgAlgsRC lrV2 P).blockRoots s k).a =
      ((nwCommitAR lrV2 (shieldConfigR lrV2 P) (s.middle k)).map (fun r => r.oracle.root)).getD P.blockKey := rfl

private theorem blkRoots_h_eq (P : ShieldInstance) (s : NativeSample) (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2) :
    ((cfgAlgsRC lrV2 P).blockRoots s k).h bga =
      ((nwCommitHR lrV2 (shieldConfigR lrV2 P) (s.middle k) bga).map (fun r => r.oracle.root)).getD P.blockKey := rfl

private theorem blkOpen_tower_eq (P : ShieldInstance) (s : NativeSample) (k : Fin blocks) :
    ((cfgAlgsRC lrV2 P).blockOpen s k).tower =
      (LeafRuleProver.blockOpenersR lrV2 P.H P.towerTags P.blockKey 21 (fun bga' => do
        let ca0 ← nwCommitAR lrV2 (shieldConfigR lrV2 P) (s.middle k)
        let ch0 ← nwCommitHR lrV2 (shieldConfigR lrV2 P) (s.middle k) bga'
        some ⟨ca0, ch0⟩) (maskFromR lrV2 P.H P.stageTag shdP_U shdP_hbij 23 (s.middle k).mask)
        (s.middle k).tower).tower := rfl

private theorem emitBlockR_of_ok {Source : Type} (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (bdig : ℕ → Dig)
    (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool)
    (body : WireRun.LocalBlock Source) (k : Fin blocks) (before : WireRun.RunState Source)
    (hchk : ¬ (before.cursor ≠ .block k ∨ before.root ≠ some before.owner.sourceSeal.root)) :
    emitBlockR lr H tag bdig geom rev2 body k before =
      (do
        let (f, pairs, census, ending) ← body k { before with transcript := jStageAbsC H bdig k.val before.transcript }
        let raw ← encodeInstalledJBlockR lr H tag (geom k) (rev2 k) k f before.binding
          (posTag H before.transcript) (posTag H ending)
        .ok (⟨(Cursor.block k).next, ending, before.binding, before.root,
          ⟨pairs.next, census⟩, ⟨before.owner.sourceSeal, pairs⟩⟩, raw)) := by
  unfold emitBlockR; rw [ite_eq_right hchk]

private theorem ownedBlockProveRC_bad_gen {Source SrcC FP : Type} (lr : LeafRule) (H : HIn → Dig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (J : Fin blocks → ZK60.J.Blk.JParams SrcC FP)
    (roots : Fin blocks → OwnedBlock.Roots) (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (before : WireRun.RunState Source)
    (hRev : (J k).revision2 = true) (hPre : (J k).P.preChecks = .ok ()) (hTowOk : (J k).towerOk = true)
    (hbad : bad k (jBga H (J k) (asCore (roots k).a (roots k).a (roots k).m) before.transcript).1 = true) :
    ownedBlockProveRC lr H bad J roots openers data k before =
      .error "joint block table denominator is zero" := by
  unfold ownedBlockProveRC
  simp only [hRev, hPre, hTowOk, hbad, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]

private theorem ownedBlockProveRC_slotErr_gen {Source SrcC FP : Type} (lr : LeafRule) (H : HIn → Dig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (J : Fin blocks → ZK60.J.Blk.JParams SrcC FP)
    (roots : Fin blocks → OwnedBlock.Roots) (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (before : WireRun.RunState Source)
    (hRev : (J k).revision2 = true) (hPre : (J k).P.preChecks = .ok ())
    (hTowOk : (J k).towerOk = true) (hSlotsLen : (J k).P.geom.slots.length = 23)
    (bga : Fp2 × Fp2 × Fp2)
    (hbga : (jBga H (J k) (asCore (roots k).a (roots k).a (roots k).m) before.transcript).1 = bga)
    (hbad : bad k bga = false)
    (tH : Tr)
    (htH : jHdr H (J k) (asCore (roots k).a ((roots k).h bga) (roots k).m) before.transcript = tH)
    (hpl : proveLoop H (J k).P (fun _ => (J k).P.endpointLogN) (selected k.val)
      (data k) before.owner.sourceSeal.prepared (.block k.val)
      bga.1 bga.2.1 bga.2.2 23 0 ⟨[], {}, [], tH, before.owner.pairs, before.joint.census⟩ = .error ()) :
    ownedBlockProveRC lr H bad J roots openers data k before =
      .error "joint block owned slot failed" := by
  unfold ownedBlockProveRC
  simp only [hRev, hPre, hTowOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hSlotsLen]
  rw [hbga, hbad]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [htH, hpl]; rfl

private theorem ownedBlockProveRC_ok_gen {Source SrcC FP : Type} (lr : LeafRule) (H : HIn → Dig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (J : Fin blocks → ZK60.J.Blk.JParams SrcC FP)
    (roots : Fin blocks → OwnedBlock.Roots) (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (before : WireRun.RunState Source)
    (hRev : (J k).revision2 = true) (hPre : (J k).P.preChecks = .ok ())
    (hTowOk : (J k).towerOk = true) (hSlotsLen : (J k).P.geom.slots.length = 23)
    (bga : Fp2 × Fp2 × Fp2)
    (hbga : (jBga H (J k) (asCore (roots k).a (roots k).a (roots k).m) before.transcript).1 = bga)
    (hbad : bad k bga = false)
    (tH : Tr)
    (htH : jHdr H (J k) (asCore (roots k).a ((roots k).h bga) (roots k).m) before.transcript = tH)
    (slots : List SlotProof) (cur1 : SlotCursor)
    (hpl : proveLoop H (J k).P (fun _ => (J k).P.endpointLogN) (selected k.val)
      (data k) before.owner.sourceSeal.prepared (.block k.val)
      bga.1 bga.2.1 bga.2.2 23 0 ⟨[], {}, [], tH, before.owner.pairs, before.joint.census⟩ = .ok (slots, cur1))
    (hjBlk : jBlockSlots H (J k) k.val { asCore (roots k).a ((roots k).h bga) (roots k).m with slots := slots }
      before.transcript = .ok (bga, cur1.recs, cur1.acc, cur1.emitted, cur1.tr))
    (hfsLen : (cur1.acc.fs ++ cur1.acc.hostFs).length = (J k).P.nFunctionals)
    (mP : Block.MaskOpening) (mT : Tr)
    (hDm : (openers k).mask (roots k).m (cur1.acc.fs ++ cur1.acc.hostFs) cur1.tr = .ok mP)
    (hDepth : pathsDepth "M" (J k).P.maskPath 0 mP.columns = .ok ())
    (hmVer : (J k).P.maskVerify H (roots k).m (cur1.acc.fs ++ cur1.acc.hostFs) mP cur1.tr = .ok mT)
    (src : SrcC) (va vh : List Fp2)
    (hOpenInp : openingInput (J k).srcEval cur1.acc.claims.a (cur1.acc.claims.h ++ [(J k).P.logupSumClaim]) = .ok (src, va, vh))
    (tb : List UInt8) (endTr : Tr)
    (hTowOpen : (openers k).tower bga (roots k).a ((roots k).h bga) src va vh mT = .ok tb)
    (hTowStep : towerStepR lr H (J k) (roots k).a ((roots k).h bga) cur1.acc.claims.a
      (cur1.acc.claims.h ++ [(J k).P.logupSumClaim]) tb mT = some endTr)
    (hInpNil : cur1.acc.claims.inp = []) (hOutNil : cur1.acc.claims.out = []) :
    ownedBlockProveRC lr H bad J roots openers data k before =
      .ok (⟨(roots k).a, (roots k).h bga, (roots k).m, slots, mP, tb⟩, cur1.pairs, cur1.census, endTr) := by
  unfold ownedBlockProveRC
  simp only [hRev, hPre, hTowOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hSlotsLen]
  rw [hbga, hbad]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [htH, hpl]; dsimp only [liftLocal]
  rw [hjBlk]; dsimp only
  have hRead : OwnedEndpoints.readSlots cur1 (cur1.recs, cur1.acc, cur1.emitted, cur1.tr) = .ok cur1 := by
    simp [OwnedEndpoints.readSlots]
  rw [hRead]; dsimp only
  rw [ite_eq_right (not_not.mpr hfsLen)]
  have hmR : (asCore (roots k).a ((roots k).h bga) (roots k).m).maskRoot = (roots k).m := rfl
  have haR : (asCore (roots k).a ((roots k).h bga) (roots k).m).aRoot = (roots k).a := rfl
  have hhR : (asCore (roots k).a ((roots k).h bga) (roots k).m).hRoot = (roots k).h bga := rfl
  rw [hmR, haR, hhR, hDm]; dsimp only; rw [hDepth]; dsimp only
  rw [hmVer]; dsimp only; rw [hOpenInp]; dsimp only; rw [hTowOpen]; dsimp only
  rw [hTowStep]; simp only [hInpNil, hOutNil, List.isEmpty_nil, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]

/-- Core `.run` agreement of `jBlkFixedProg` over opaque `P`, `s`, `t0` (keeps `dInstS`/`dSampleS` completely
out of the proof term). -/
private theorem jBlkFixedProg_run_core (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (P : ShieldInstance) (s : NativeSample) (t0 : Tr)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks)
    (before : WireRun.RunState Committed) (wireStart : Dig)
    (hPH : P.H = liftH G) (hPtag : P.stageTag = jV2StageTag) (hTtags : P.towerTags = jV2TowerTags)
    (hBkey : P.blockKey = jV1OpeningTranscript) (hR : ShieldU1Run P.statement)
    (hKey0 : t0.key = JTrTag.stage.key)
    (hSaltM : ∀ i : Fin (2 ^ 12), (s.middle k).mask.salts i.val = jLeafSalt cs ⟨.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩), i⟩)
    (hSaltA : ∀ i : Fin (2 ^ 21), (s.middle k).aSalt i.val = jLeafSalt cs ⟨.inr (.blkA k), i⟩)
    (hSaltH : ∀ i : Fin (2 ^ 21), (s.middle k).hSalt i.val = jLeafSalt cs ⟨.inr (.blkH k), i⟩)
    (hSaltW2 : ∀ i : Fin (2 ^ 18), (s.middle k).tower.firstSwitch.salts i.val = jLeafSalt cs ⟨.inr (.blkW2 k), i⟩)
    (hSaltW3 : ∀ i : Fin (2 ^ 15), (s.middle k).tower.secondSwitch.salts i.val = jLeafSalt cs ⟨.inr (.blkW3 k), i⟩)
    (hSaltW4 : ∀ i : Fin (2 ^ 16), (s.middle k).tower.thirdSwitch.salts i.val = jLeafSalt cs ⟨.inr (.blkW4 k), i⟩)
    (hSaltBase : ∀ i : Fin (2 ^ 16), (s.middle k).tower.base.salts i.val = jLeafSalt cs ⟨.inr (.blkBaseMask k), i⟩)
    (hFacts : BlkFactsR lrV2 P t0 s) (hDet : HonestBlkDetR lrV2 P t0 s)
    (hr : StateReady s.prepared s.unusedJoint t0 (.block k) before)
    (hws : wireStart = posTag (liftH G) before.transcript) :
    let C := shieldConfigR lrV2 P
    let res := (jBlkFixedProg Lq hL20 cs C (shieldBad P) s k true before wireStart).run G
    match planStepR lrV2 (shieldPlanRC lrV2 P) (.block k) s before with
    | .ok (after, frame) => res.1 = some (after, frame, posTag (liftH G) after.transcript)
    | .error () => res.1 = none := by
  intro C res
  have htrKey : before.transcript.key = JTrTag.stage.key := hr.keyed.trans hKey0
  -- Step 1: unpack A commit and evaluate `jBlkCommitAMProg`
  obtain ⟨ca, _, hca, _⟩ := hFacts.blkCommit k (Fp2.zero, Fp2.zero, Fp2.zero)
  obtain ⟨hPackA, hCaSrc, hCaRows⟩ := jBlkCommitA_unpack P hBkey (s.middle k) ca hca
  have hCaRows' : LeafRuleProver.commitRowsWithR lrV2 (liftH G) jV2TowerTags jBlkFirstGeo.a
      jBlkFirstGeo.a.maskWords (blkSrcA (s.middle k)) (s.middle k).aSalt = some ca.oracle := by
    rw [← hPH, ← hTtags]; exact hCaRows
  have hOdA : (commitTowerTreeFixedProg Lq hL20 cs (.inr (.blkA k)) jBlkFirstGeo.a jBlkFirstGeo.a.maskWords
      (blkSrcA (s.middle k)) (s.middle k).aSalt).run G = ca.oracle :=
    commitTowerTreeFixedProg_run Lq hL20 cs (.inr (.blkA k)) jBlkFirstGeo.a rfl
      (by have : 8 * jBlkFirstGeo.a.lanes ≤ 1024 := (by decide +kernel); omega)
      jBlkFirstGeo.a.maskWords (blkSrcA (s.middle k)) (s.middle k).aSalt
      hSaltA G ca.oracle hCaRows'
  rcases mkOpaque ((commitTableFixedProg Lq hL20 cs
      (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))
      (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask)).run G) with ⟨treeM, htreeMDef⟩
  have hTreeM := commitTable_run_depth Lq hL20 cs
    (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) 12 rfl
    (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask)
    (mTab_col_fit hL20 23 (by decide) (s.middle k).mask) hSaltM G treeM htreeMDef
  have hTreeM_root : treeM.getRoot = rootOfR lrV2 (liftH G) jV2StageTag 12
      (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask) := hTreeM.1
  let tStage := jStageAbsC P.H P.blockDigest k.val before.transcript
  have htStageKey : tStage.key = JTrTag.stage.key := by
    dsimp only [tStage]; rw [jStageAbsC_ops, runOps_key']; exact htrKey
  have hAM : (jBlkCommitAMProg Lq hL20 cs (.inr (.blkA k))
      (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) C s k before).run G =
      (tStage, ca.oracle, treeM) := by
    have h1 := jBlkCommitAMProg_run_gen Lq hL20 cs (.inr (.blkA k))
      (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)) C s k before htrKey G
      ca.oracle hOdA treeM htreeMDef
    dsimp only [tStage]; rw [hPH]; exact h1
  -- Step 2: evaluate `jBlkDrawHProg`, connecting `bga`, `ch`, and `tH`
  let vJ := (cfgAlgsRC lrV2 P).middle k
  let ro := (cfgAlgsRC lrV2 P).blockRoots s k
  let skim := asCore ro.a ro.a ro.m
  have hroA : ro.a = ca.oracle.root := by
    dsimp only [ro]
    rw [blkRoots_a_eq]
    have hca' : nwCommitAR lrV2 (shieldConfigR lrV2 P) (s.middle k) = some ca := hca
    rw [hca']; rfl
  have hroM : ro.m = treeM.getRoot := by
    dsimp only [ro]
    rw [blkRoots_m_eq, hTreeM_root, ← hPtag, hPH]
  have hRootA_eq : runOps (liftH G) tStage (jRootOpsA vJ.srcA skim) =
      (jRootAPairs ca.oracle.root treeM.getRoot).foldl (fun t p => t.absorb (liftH G) p.1 p.2) tStage := by
    rw [jRootAPairs_foldl_eq]
    have h1 : vJ.srcA = jSrcAV2 := blkR_srcA P k
    dsimp only [skim]
    rw [h1, hroA, hroM]
  let tA := runOps (liftH G) tStage (jRootOpsA vJ.srcA skim)
  have htAKey : tA.key = JTrTag.stage.key := by
    dsimp only [tA]; rw [runOps_key']; exact htStageKey
  let bga := (jBga P.H vJ skim tStage).1
  have hbgaEq : bgaOfList (tA.challengeFp2Vec (liftH G) 3).1 = bga := by
    dsimp only [bga]; rw [QLBlock.jBga_sq, hPH, challengeFp2Vec_three, bgaOfList_three]
  have hbgaTrEq : (tA.challengeFp2Vec (liftH G) 3).2 =
      (((tA.squeeze (liftH G)).2.squeeze (liftH G)).2.squeeze (liftH G)).2 := by
    rw [challengeFp2Vec_three]
  have hbgaTrKey : (tA.challengeFp2Vec (liftH G) 3).2.key = JTrTag.stage.key := by
    rw [tr_challengeFp2Vec_key']; exact htAKey
  obtain ⟨_, ch, _, hch⟩ := hFacts.blkCommit k bga
  obtain ⟨hPackH, hChSrc, hChRows⟩ := jBlkCommitH_unpack P hBkey (s.middle k) bga ch hch
  have hChRows' : LeafRuleProver.commitRowsWithR lrV2 (liftH G) jV2TowerTags jBlkFirstGeo.h
      jBlkFirstGeo.uWords (blkSrcH (s.middle k) bga) (s.middle k).hSalt = some ch.oracle := by
    rw [← hPH, ← hTtags]; exact hChRows
  have hOdH : (commitTowerTreeFixedProg Lq hL20 cs (.inr (.blkH k)) jBlkFirstGeo.h jBlkFirstGeo.uWords
      (blkSrcH (s.middle k) bga) (s.middle k).hSalt).run G = ch.oracle :=
    commitTowerTreeFixedProg_run Lq hL20 cs (.inr (.blkH k)) jBlkFirstGeo.h rfl
      (by have : 8 * jBlkFirstGeo.h.lanes ≤ 1024 := (by decide +kernel); omega)
      jBlkFirstGeo.uWords (blkSrcH (s.middle k) bga) (s.middle k).hSalt
      hSaltH G ch.oracle hChRows'
  have hroH : ro.h bga = ch.oracle.root := by
    dsimp only [ro]
    rw [blkRoots_h_eq]
    have hch' : nwCommitHR lrV2 (shieldConfigR lrV2 P) (s.middle k) bga = some ch := hch
    rw [hch']; rfl
  let core := asCore ro.a (ro.h bga) ro.m
  let tH := jHdr P.H vJ core tStage
  have htHEq : (jRootHPairs ch.oracle.root).foldl (fun t p => t.absorb (liftH G) p.1 p.2)
      (tA.challengeFp2Vec (liftH G) 3).2 = tH := by
    rw [jRootHPairs_foldl_eq (liftH G) _ ca.oracle.root ch.oracle.root treeM.getRoot]
    dsimp only [tH]; rw [QLBlock.jHdr_sq, hbgaTrEq]
    have h1 : jRootOpsA vJ.srcA core = jRootOpsA vJ.srcA skim := by
      unfold jRootOpsA
      have hc := asCore_fields ro.a (ro.h bga) ro.m
      have hs := asCore_fields ro.a ro.a ro.m
      dsimp only [core, skim]; rw [hc.1, hc.2.2, hs.1, hs.2.2]
    have h2 : vJ.srcH = jSrcHV2 := blkR_srcH P k
    rw [hPH, h1, h2]
    dsimp only [core]
    rw [hroA, hroH, hroM]
  have htHKey : tH.key = JTrTag.stage.key := by
    rw [← htHEq, jRootHPairs_foldl_eq (liftH G) _ ca.oracle.root ch.oracle.root treeM.getRoot, runOps_key']
    exact hbgaTrKey
  have hDrawH : (jBlkDrawHProg Lq hL20 cs (.inr (.blkH k)) s k ca.oracle.root treeM.getRoot tStage).run G =
      (bga, ch.oracle, tH) :=
    jBlkDrawHProg_run_gen Lq hL20 cs (.inr (.blkH k)) s k ca.oracle.root treeM.getRoot tStage htStageKey G
      tA hRootA_eq.symm htAKey bga hbgaEq hbgaTrKey ch.oracle hOdH tH htHEq
  -- Unfold `planStepR` on `.block k` and `jBlkFixedProg`
  have hchkEmit : ¬ (before.cursor ≠ .block k ∨ before.root ≠ some before.owner.sourceSeal.root) := by
    push Not; exact ⟨hr.cursor, by simpa using hr.root⟩
  have hReadyCond : decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) = true :=
    decide_eq_true ⟨hr.cursor, by simpa using hr.root⟩
  let inBlock : WireRun.RunState Committed := { before with transcript := tStage }
  rw [planStepR_blk_eq, emitBlockR_of_ok lrV2 P.H P.stageTag P.blockDigest
    (fun j => ((cfgAlgsRC lrV2 P).middle j).P.geom) (fun j => ((cfgAlgsRC lrV2 P).middle j).revision2) _ k before hchkEmit]
  have hCaEq : (⟨blkSrcA (s.middle k), ca.oracle⟩ : Committed) = ca := by
    cases ca; simp only [Committed.mk.injEq, and_true]; exact hCaSrc.symm
  have hChEq : (⟨blkSrcH (s.middle k) bga, ch.oracle⟩ : Committed) = ch := by
    cases ch; simp only [Committed.mk.injEq, and_true]; exact hChSrc.symm
  -- Simplify `ownedBlockProveRC` down to the `bad k bga` check
  have hRev : vJ.revision2 = true := BlkDecompRJ.blkR_rev2 lrV2 P k
  have hPre : vJ.P.preChecks = .ok () := BlkDecompRJ.blkR_preChecks lrV2 P k
  have hTowOk : vJ.towerOk = true := BlkDecompRJ.blkR_towerOk lrV2 P k
  have hSlotsLen : vJ.P.geom.slots.length = 23 := BlkDecompRJ.blkR_slotsLen lrV2 P k
  -- Case split on `shieldBad P k bga`
  cases hbad : shieldBad P k bga with
  | true =>
    have hBlkBad := ownedBlockProveRC_bad_gen lrV2 P.H (shieldBad P) (cfgAlgsRC lrV2 P).middle
      ((cfgAlgsRC lrV2 P).blockRoots s) ((cfgAlgsRC lrV2 P).blockOpen s) ((cfgAlgsRC lrV2 P).blockSlot s) k inBlock
      hRev hPre hTowOk hbad
    rw [hBlkBad]
    dsimp only [Bind.bind, Except.bind, Except.mapError]
    rcases mkOpaque ((jBlkBodyProg Lq hL20 C s k before false bga treeM tH).run G) with ⟨rB, hrB⟩
    have hResStep : res = (jBlkEndProg Lq hL20 cs C s k false before wireStart ca ch treeM.getRoot
        rB.1 rB.2.1 rB.2.2).run G := by
      rw [← hCaEq, ← hChEq]
      exact jBlkFixedProg_run_step Lq hL20 cs C (shieldBad P) s k before wireStart G tStage ca.oracle treeM hAM
        bga ch.oracle tH hDrawH false (by rw [hReadyCond, hPackA, hPackH, hbad]; rfl) rB hrB.symm
    have hNone : rB.1 = none := by
      rw [hrB]; exact jBlkBodyProg_run_inactive Lq hL20 C s k before bga treeM tH G
    rw [hResStep]
    unfold jBlkEndProg
    simp only [PProg.run_andThen, PProg.run]
    rw [hNone]
    exact jBlkAssemble_none C k false before wireStart _ _ _ _ _ _ _
  | false =>
    -- Establish `blkAlphaGoodAtR` from `shieldBad = false` + canonical `α`
    have hAlphaCanon : bga.2.2.Canon := by
      dsimp only [bga]; rw [QLBlock.jBga_sq]
      exact canon_challengeFp2Of _
    have hGood : BlkSitesRJ.blkAlphaGoodAtR lrV2 P s k before :=
      blkAlphaGood_of_tabBad_false P hR k bga hAlphaCanon hbad
    -- Evaluate `ownedSlotsFixedProg`
    let cur0 : SlotCursor := ⟨[], {}, [], tH, before.owner.pairs, before.joint.census⟩
    have hLoopRun := ownedSlotsFixedProg_run Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN)
      (selected k.val) ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k) before.owner.sourceSeal.prepared
      (.block k.val) bga.1 bga.2.1 bga.2.2 G
      (concreteSlots_fitSc hL20 _ _ _ _ _ _ (blk_slotD_le5 P k) G)
      (concreteSlots_fitTerms hL20 _ _ _ _ _ _ (blk_slotTerms_le64 P k) G)
      23 0 cur0 htHKey
    dsimp only at hLoopRun
    cases hpl : proveLoop (liftH G) (C.middle k) (fun _ => (C.middle k).endpointLogN) (selected k.val)
        ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k) before.owner.sourceSeal.prepared
        (.block k.val) bga.1 bga.2.1 bga.2.2 23 0 cur0 with
    | error e =>
      cases e
      rw [hpl] at hLoopRun
      have hplC : proveLoop P.H vJ.P (fun _ => vJ.P.endpointLogN) (selected k.val)
          ((cfgAlgsRC lrV2 P).blockSlot s k) before.owner.sourceSeal.prepared (.block k.val)
          bga.1 bga.2.1 bga.2.2 23 0 cur0 = .error () := by
        rw [proveLoop_blk_cfgEq, hPH]; exact hpl
      have hBlkErr := ownedBlockProveRC_slotErr_gen lrV2 P.H (shieldBad P) (cfgAlgsRC lrV2 P).middle
        ((cfgAlgsRC lrV2 P).blockRoots s) ((cfgAlgsRC lrV2 P).blockOpen s) ((cfgAlgsRC lrV2 P).blockSlot s) k inBlock
        hRev hPre hTowOk hSlotsLen bga rfl hbad tH rfl hplC
      rw [hBlkErr]
      dsimp only [Bind.bind, Except.bind, Except.mapError]
      rcases mkOpaque ((jBlkBodyProg Lq hL20 C s k before true bga treeM tH).run G) with ⟨rB, hrB⟩
      have hResStep : res = (jBlkEndProg Lq hL20 cs C s k true before wireStart ca ch treeM.getRoot
          rB.1 rB.2.1 rB.2.2).run G := by
        rw [← hCaEq, ← hChEq]
        exact jBlkFixedProg_run_step Lq hL20 cs C (shieldBad P) s k before wireStart G tStage ca.oracle treeM hAM
          bga ch.oracle tH hDrawH true (by rw [hReadyCond, hPackA, hPackH, hbad]; rfl) rB hrB.symm
      have hNone : rB.1 = none := by
        rw [hrB]; unfold jBlkBodyProg; simp only [PProg.run_andThen, PProg.run]; exact hLoopRun
      rw [hResStep]
      unfold jBlkEndProg
      simp only [PProg.run_andThen, PProg.run]
      rw [hNone]
      exact jBlkAssemble_none C k true before wireStart _ _ _ _ _ _ _
    | ok sr =>
      obtain ⟨slots, cur1⟩ := sr
      rw [hpl] at hLoopRun
      dsimp only at hLoopRun
      obtain ⟨hLoopEq, hcur1Key⟩ := hLoopRun
      have hpl' : proveLoop P.H vJ.P (fun _ => vJ.P.endpointLogN) (selected k.val)
          ((cfgAlgsRC lrV2 P).blockSlot s k) s.prepared (.block k.val)
          bga.1 bga.2.1 bga.2.2 23 0 cur0 = .ok (slots, cur1) := by
        rw [proveLoop_blk_cfgEq, hPH, ← hr.prepared]; exact hpl
      -- Unpack `HonestBlkDetR` (`BlkBodyQ`) & `BlkFactsR`
      have hB := hDet k before.transcript before.owner.pairs before.joint.census
        hr.keyed hr.pairsAgrees hr.pairsCount hr.censusLen hr.censusInv hGood
      unfold BlkSwapRJ.BlkBodyQ at hB
      rw [← BlkSwapRJ.blkSlotR_eq] at hB
      rcases hB with ⟨hdDeg, hLoopArith, _, hPostDet⟩
      obtain ⟨hfsLen, hmTrue, hInpNil, hOutNil, ⟨src, va, vh, hOpenInp⟩⟩ := hPostDet slots cur1 hpl'
      have hF0 := hFacts.blkClaims k before.transcript before.owner.pairs before.joint.census
        hr.keyed hr.pairsAgrees hr.pairsCount hr.censusLen hr.censusInv
      dsimp only at hF0
      obtain ⟨hTA, hTH, hWF⟩ := hF0 slots cur1 hpl' src va vh hOpenInp ca ch hca hch
      -- Readback: `jBlockSlots` and `readSlots` succeed
      have hStSlots : jStSlotsLoop P.H vJ.P (fun _ => vJ.P.endpointLogN) (selected k.val) bga.1 bga.2.1 bga.2.2
          [] 0 slots {} [] cur0.tr = .ok (cur1.recs, cur1.acc, cur1.emitted, cur1.tr) :=
        OwnedSchedule.proveLoop_readback P.H vJ.P (fun _ => vJ.P.endpointLogN) (selected k.val)
          ((cfgAlgsRC lrV2 P).blockSlot s k) s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 shdP_U shdP_hU
          (fun i hi => hdDeg i (by rw [hSlotsLen] at hi; exact hi)) 23 0 cur0 slots cur1
          (by rw [hSlotsLen]) hLoopArith hpl'
      have hjSlots : jSlotsLoop P.H vJ.P k.val bga.1 bga.2.1 bga.2.2 [] 0 slots {} [] cur0.tr =
          .ok (cur1.recs, cur1.acc, cur1.emitted, cur1.tr) :=
        OwnedSchedule.ownBlock_accept_loop P.H vJ.P k.val bga.1 bga.2.1 bga.2.2 slots [] 0 {} [] cur0.tr _ hStSlots
      have hjBlockOk : jBlockSlots P.H vJ k.val { core with slots := slots } tStage =
          .ok (bga, cur1.recs, cur1.acc, cur1.emitted, cur1.tr) :=
        jBlockSlots_asCore_gen P.H vJ k.val ro.a (ro.h bga) ro.m slots tStage bga rfl tH rfl _ hjSlots
      -- Mask opening & verification
      let fs := cur1.acc.fs ++ cur1.acc.hostFs
      let mR := bMaskR lrV2 P.H jV2StageTag shdP_U shdP_hbij (s.middle k).mask 23 fs cur1.tr
      have hrootM : ro.m = rootOfR lrV2 P.H P.stageTag 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask) :=
        BlkDecompRJ.blkR_ro_m lrV2 P s k
      have hDm : ((cfgAlgsRC lrV2 P).blockOpen s k).mask ro.m fs cur1.tr = .ok mR.1 := by
        rw [blkOpen_mask_eq, hPtag]
        exact maskFromR_fwd lrV2 P.H jV2StageTag 23 (s.middle k).mask ro.m fs cur1.tr
          (by rw [← hPtag]; exact hrootM)
      have hDepth : pathsDepth "M" vJ.P.maskPath 0 mR.1.columns = .ok () := by
        rw [BlkDecompRJ.blkR_maskPath]
        exact (OpenerLawsRJ.bMaskR_laws lrV2 P.H jV2StageTag shdP_U shdP_hbij (s.middle k).mask 23 fs cur1.tr).2.2 "M" 0
      have hmVer : vJ.P.maskVerify P.H ro.m fs mR.1 cur1.tr = .ok mR.2 := by
        rw [BlkDecompRJ.blkR_maskVerify, hrootM, hPtag]
        exact OpenRJ.maskFieldR_of_prove lrV2 P.H jV2StageTag shdP_U shdP_hbij shdP_hU
          (s.middle k).mask 23 (hFacts.blkMHonest k) fs hmTrue cur1.tr
      have hmKey : mR.2.key = JTrTag.stage.key := by
        have h1 := hmVer
        rw [BlkDecompRJ.blkR_maskVerify] at h1
        exact (KeyRJ.maskFieldR_key lrV2 P.H P.stageTag 23 _ fs mR.1 cur1.tr mR.2 h1).trans hcur1Key
      have hmKeySome : mR.2.key.isSome = true := by rw [hmKey]; rfl
      have hMaskProgRun : (zkBMaskFixedProg Lq hL20 JTrTag.stage.key shdP_U shdP_hbij true
          (s.middle k).mask 23 treeM fs cur1.tr).run G = mR := by
        have h := zkBMaskFixedProg_runR Lq hL20 jV2StageTag JTrTag.stage.key shdP_U shdP_hbij (s.middle k).mask 23 treeM fs
          cur1.tr hcur1Key G (polyWords_fit_maskQ hL20 _) (polyWords_fit_maskProx hL20 _) hTreeM.2
        rw [← hPH] at h
        exact h
      -- Block tower production & verification (directly from `produceBlockTower_completeR`!)
      have hOpenInp' : openingInput BlockSources.mapShieldClaims cur1.acc.claims.a
          (cur1.acc.claims.h ++ [(C.middle k).logupSumClaim]) = .ok (src, va, vh) := hOpenInp
      obtain ⟨hMapSh, _, _⟩ := BlkTowerTrueJ.openingInput_facts BlockSources.mapShieldClaims
        cur1.acc.claims.a cur1.acc.claims.h (C.middle k).logupSumClaim src va vh hOpenInp'
      obtain ⟨saS, shS, termsS, hSiteA, hSiteH, _, _, hSrcEq⟩ := BlkTowerTrueJ.mapShield_facts hMapSh
      have hLenA : src.a.length = 111 := by
        rw [hSrcEq]; exact (BlkTowerTrueJ.siteClaims_facts hSiteA).1
      have hLenH : src.h.length = 45 := by
        rw [hSrcEq]; dsimp only; rw [List.length_append, (BlkTowerTrueJ.siteClaims_facts hSiteH).1]; rfl
      obtain ⟨saR, hcaRowR⟩ := TowerOkR.commitA_rowsR lrV2 P (s.middle k) ca hca
      obtain ⟨shR, hchRowR⟩ := TowerOkR.commitH_rowsR lrV2 P (s.middle k) bga ch hch
      obtain ⟨c1, c2, c3, cb⟩ := hFacts.blkCoins k
      have hWF' : HonestTowerInputK.BlockClaimsWellFormed (HonestTowerInputK.blockGeoJ P) src
          (src.a.map Prod.snd) (src.h.map Prod.snd) := by
        rw [hWF.2.2.2.1, hWF.2.2.2.2.1]; exact hWF
      obtain ⟨tb, endTr, hProd, hVer⟩ := TowerBlockTowerR.produceBlockTower_completeR lrV2 P.H P.towerTags
        (HonestTowerInputK.blockGeoJ P) laterV2 P.blockKey 21
        TowerBlockTower.limAJ TowerBlockTower.limHJ (TowerBlockTower.blockGeoOkJ_installed P.blockKey)
        ca ch saR shR hcaRowR hchRowR src hWF' hTA hTH (s.middle k).tower
        (TowerJointTower.switchCoins_of_J8 _ _ _ _ rfl c1)
        (TowerJointTower.switchCoins_of_J8 _ _ _ _ rfl c2)
        (TowerJointTower.switchCoins_of_J8 _ _ _ _ rfl c3)
        (TowerJointTower.baseCoins_of_J8 _ _ cb) mR.2 hmKeySome
      have hProd' : produceBlockTowerR lrV2 (liftH G) jV2TowerTags (blockFirstGeometry jV1OpeningTranscript 21)
          (jCfgV2 jV1OpeningTranscript 21) ca ch src mR.2 (s.middle k).tower = some (tb, endTr) := by
        rw [← hPH, ← hTtags, ← hBkey, ← blockGeoJ_eq P, jCfgV2_eq]; exact hProd
      have hTowOpen : ((cfgAlgsRC lrV2 P).blockOpen s k).tower bga ro.a (ro.h bga) src va vh mR.2 = .ok tb := by
        have hWva : src.a.map Prod.snd = va := hWF.2.2.2.1
        have hWvh : src.h.map Prod.snd = vh := hWF.2.2.2.2.1
        rw [blkOpen_tower_eq P s k]
        unfold LeafRuleProver.blockOpenersR
        have hcaN : nwCommitAR lrV2 (shieldConfigR lrV2 P) (s.middle k) = some ca := hca
        have hchN : nwCommitHR lrV2 (shieldConfigR lrV2 P) (s.middle k) bga = some ch := hch
        simp only [hcaN, hchN, Option.bind_some, hroA, hroH,
          ne_eq, not_true_eq_false, or_self, ite_false,
          Bind.bind, Except.bind, hWva, hWvh]
        have hpr : produceBlockTowerR lrV2 P.H P.towerTags (blockFirstGeometry P.blockKey 21)
            (jCfgV2 P.blockKey 21) ca ch src mR.2 (s.middle k).tower = some (tb, endTr) := by
          rw [← blockGeoJ_eq P, jCfgV2_eq]; exact hProd
        rw [hpr]
      have hTowStep : towerStepR lrV2 P.H vJ ro.a (ro.h bga) cur1.acc.claims.a
          (cur1.acc.claims.h ++ [vJ.P.logupSumClaim]) tb mR.2 = some endTr := by
        obtain ⟨hs0, bal0, hsplit0, hbal0, hev0, hva0, hvh0⟩ := TowerBlockTower.openingInput_ok _ _ _ _ _ _ hOpenInp
        have hWva : src.a.map Prod.snd = va := hWF.2.2.2.1
        have hWvh : src.h.map Prod.snd = vh := hWF.2.2.2.2.1
        rw [hroA, hroH]
        unfold towerStepR
        simp only [Option.bind_eq_bind]
        rw [blkR_P P k] at *
        rw [hsplit0]
        simp only [Option.bind_some, hbal0, guard, ite_true, Option.pure_def]
        rw [blkR_srcEval P k, hev0]; simp only [Option.bind_some]
        rw [← hva0, ← hvh0, ← hWva, ← hWvh, blkR_towerVerify_eq]
        exact hVer
      have hEndKey : endTr.key = JTrTag.stage.key :=
        (KeyRJ.towerStepR_key lrV2 P.H vJ ro.a (ro.h bga) _ _ tb mR.2 endTr hTowStep).trans hmKey
      -- Evaluate `blockTowerFixedProg`
      have hTowProgRun : (blockTowerFixedProg Lq hL20 cs k ca ch src mR.2 (s.middle k).tower).run G = (tb, endTr) :=
        blockTowerFixedProg_run Lq hL20 cs k ca ch src mR.2 (s.middle k).tower hmKey
          (by omega) (by omega) (by rw [hLenA, hLenH]; rfl)
          (commitRowsWithR_rows_length (liftH G) jV2TowerTags jBlkFirstGeo.a _ _ _ _ hCaRows')
          (commitRowsWithR_rows_length (liftH G) jV2TowerTags jBlkFirstGeo.h _ _ _ _ hChRows')
          hSaltW2 hSaltW3 hSaltW4 hSaltBase G tb endTr hProd'
      -- Assemble `ownedBlockProveRC` `.ok`
      let f : JFrame := ⟨ro.a, ro.h bga, ro.m, slots, mR.1, tb⟩
      have hplC : proveLoop P.H vJ.P (fun _ => vJ.P.endpointLogN) (selected k.val)
          ((cfgAlgsRC lrV2 P).blockSlot s k) before.owner.sourceSeal.prepared (.block k.val)
          bga.1 bga.2.1 bga.2.2 23 0 cur0 = .ok (slots, cur1) := by
        rw [proveLoop_blk_cfgEq, hPH]; exact hpl
      have hfsLenJ : (cur1.acc.fs ++ cur1.acc.hostFs).length = ((cfgAlgsRC lrV2 P).middle k).P.nFunctionals := by
        rw [blkR_P P k]; exact hfsLen
      have hOpenInpJ : openingInput ((cfgAlgsRC lrV2 P).middle k).srcEval cur1.acc.claims.a
          (cur1.acc.claims.h ++ [((cfgAlgsRC lrV2 P).middle k).P.logupSumClaim]) = .ok (src, va, vh) := by
        rw [blkR_srcEval P k, blkR_P P k]; exact hOpenInp
      have hTowOpenJ : ((cfgAlgsRC lrV2 P).blockOpen s k).tower bga ((cfgAlgsRC lrV2 P).blockRoots s k).a
          (((cfgAlgsRC lrV2 P).blockRoots s k).h bga) src va vh mR.2 = .ok tb := by
        dsimp only [ro] at hTowOpen; exact hTowOpen
      have hTowStepJ : towerStepR lrV2 P.H ((cfgAlgsRC lrV2 P).middle k) ((cfgAlgsRC lrV2 P).blockRoots s k).a
          (((cfgAlgsRC lrV2 P).blockRoots s k).h bga) cur1.acc.claims.a
          (cur1.acc.claims.h ++ [((cfgAlgsRC lrV2 P).middle k).P.logupSumClaim]) tb mR.2 = some endTr := by
        dsimp only [ro, vJ] at hTowStep; exact hTowStep
      have hBlkOk : ownedBlockProveRC lrV2 P.H (shieldBad P) (cfgAlgsRC lrV2 P).middle
          ((cfgAlgsRC lrV2 P).blockRoots s) ((cfgAlgsRC lrV2 P).blockOpen s) ((cfgAlgsRC lrV2 P).blockSlot s)
          k inBlock = .ok (f, cur1.pairs, cur1.census, endTr) :=
        ownedBlockProveRC_ok_gen lrV2 P.H (shieldBad P) (cfgAlgsRC lrV2 P).middle
          ((cfgAlgsRC lrV2 P).blockRoots s) ((cfgAlgsRC lrV2 P).blockOpen s) ((cfgAlgsRC lrV2 P).blockSlot s)
          k inBlock hRev hPre hTowOk hSlotsLen bga rfl hbad tH rfl slots cur1 hplC hjBlockOk
          hfsLenJ mR.1 mR.2 hDm hDepth hmVer src va vh hOpenInpJ tb endTr hTowOpenJ hTowStepJ hInpNil hOutNil
      rw [hBlkOk]; dsimp only [Bind.bind, Except.bind]
      have hEncEx : ∃ frame, encodeInstalledJBlockR lrV2 P.H P.stageTag
          ((cfgAlgsRC lrV2 P).middle k).P.geom ((cfgAlgsRC lrV2 P).middle k).revision2 k f
          before.binding (posTag P.H before.transcript) (posTag P.H endTr) = .ok frame := by
        cases hEnc : encodeInstalledJBlockR lrV2 P.H P.stageTag
            ((cfgAlgsRC lrV2 P).middle k).P.geom ((cfgAlgsRC lrV2 P).middle k).revision2 k f
            before.binding (posTag P.H before.transcript) (posTag P.H endTr) with
        | error eEnc =>
          exact False.elim (blk_encode_contradictR lrV2 P s k before eEnc f cur1.pairs cur1.census endTr hBlkOk hEnc)
        | ok frame => exact ⟨frame, rfl⟩
      obtain ⟨frame, hEnc⟩ := hEncEx
      rw [hEnc]; dsimp only [Bind.bind, Except.bind, Except.mapError]
      have hEncPure := encodeInstalledJBlockR_ok_eq_pure P.H P.stageTag
        ((cfgAlgsRC lrV2 P).middle k).P.geom ((cfgAlgsRC lrV2 P).middle k).revision2 k f before.binding
        (posTag P.H before.transcript) (posTag P.H endTr) frame hEnc
      rw [blkR_P P k, hPH, hRev, ← hws] at hEncPure
      have hPreC : (C.middle k).preChecks = .ok () := by rw [← blkR_P P k]; exact hPre
      have hDepthC : pathsDepth "M" (C.middle k).maskPath 0 mR.1.columns = .ok () := by
        rw [← blkR_P P k]; exact hDepth
      have hfsLenC : (cur1.acc.fs ++ cur1.acc.hostFs).length = (C.middle k).nFunctionals := by
        rw [← blkR_P P k]; exact hfsLen
      have hBodyRun : (jBlkBodyProg Lq hL20 C s k before true bga treeM tH).run G =
          (some (slots, cur1), mR.1, mR.2) := by
        unfold jBlkBodyProg; simp only [PProg.run_andThen, PProg.run]
        rw [hLoopEq]; dsimp only [Option.isSome_some, Bool.true_and]
        rw [decide_eq_true hfsLenC, Bool.and_self, hMaskProgRun]
      have hResStep : res = (jBlkEndProg Lq hL20 cs C s k true before wireStart ca ch treeM.getRoot
          (some (slots, cur1)) mR.1 mR.2).run G := by
        rw [← hCaEq, ← hChEq]
        exact jBlkFixedProg_run_step Lq hL20 cs C (shieldBad P) s k before wireStart G tStage ca.oracle treeM hAM
          bga ch.oracle tH hDrawH true (by rw [hReadyCond, hPackA, hPackH, hbad]; rfl)
          (some (slots, cur1), mR.1, mR.2) hBodyRun
      rw [hResStep]
      unfold jBlkEndProg; dsimp only
      rw [hOpenInp']; simp only [PProg.run_andThen, PProg.run]
      rw [hTowProgRun, posTagKeyed_run Lq (by omega) JTrTag.stage.key endTr hEndKey G]
      unfold jBlkAssemble; dsimp only
      rw [hPreC, hDepthC, hOpenInp', decide_eq_true hfsLenC, hInpNil, hOutNil]
      simp only [List.isEmpty_nil, Bool.and_self, ↓reduceIte]
      have hfEq : (⟨ca.oracle.root, ch.oracle.root, treeM.getRoot, slots, mR.1, tb⟩ : JFrame) = f := by
        dsimp only [f]; rw [hroA, hroH, hroM]
      rw [hfEq, hEncPure]

/-- Exact `.run` of `jBlkFixedProg` at S's objects against `planStepR lrV2 (shieldPlanRC lrV2 P) (.block k)`:
agrees on BOTH `.ok` and `.error ()` for every oracle `G`. -/
theorem jBlkFixedProg_run {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (dBase : ShieldSample.Draws) (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks)
    (before : WireRun.RunState Committed) (wireStart : Dig)
    (hr : StateReady (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).prepared
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).unusedJoint
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) (.block k) before)
    (hws : wireStart = posTag (liftH G) before.transcript) :
    let P := dInstS Lq hL20 R cfg tok v G cs
    let C := shieldConfigR lrV2 P
    let s := dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
    let res := (jBlkFixedProg Lq hL20 cs C (shieldBad P) s k true before wireStart).run G
    match planStepR lrV2 (shieldPlanRC lrV2 P) (.block k) s before with
    | .ok (after, frame) => res.1 = some (after, frame, posTag (liftH G) after.transcript)
    | .error () => res.1 = none := by
  have hSalts := dSampleS_salts_exact Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
  exact jBlkFixedProg_run_core Lq hL20 (dInstS Lq hL20 R cfg tok v G cs)
    (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
    (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) G cs k before wireStart
    rfl cfg.hkeys.stageTag cfg.hkeys.towerTags cfg.hkeys.blockKey (cfg.hStmt₀.symm ▸ hR)
    ((dT0R_key Lq R cfg G _).trans cfg.hkeys.key)
    (hSalts.2.2.2.2.1 k) (hSalts.2.2.2.2.2.1 k) (hSalts.2.2.2.2.2.2.1 k)
    (hSalts.2.2.2.2.2.2.2.1 k) (hSalts.2.2.2.2.2.2.2.2.1 k)
    (hSalts.2.2.2.2.2.2.2.2.2.1 k) (hSalts.2.2.2.2.2.2.2.2.2.2.1 k)
    (blkFactsR_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs _)
    (honestBlkDetR_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs _)
    hr hws

/-- Run `count` consecutive block steps of `shieldPlanRC lrV2 P` starting at `start`. -/
noncomputable def runBlkSteps (P : ShieldInstance) (s : NativeSample) :
    (start count : ℕ) → start + count ≤ blocks → WireRun.RunState Committed →
    Except Unit (WireRun.RunState Committed × List Frame)
  | _, 0, _, st => .ok (st, [])
  | start, m + 1, hbound, st => do
    let (st', f) ← planStepR lrV2 (shieldPlanRC lrV2 P) (.block ⟨start, by omega⟩) s st
    let (st'', fs) ← runBlkSteps P s (start + 1) m (by omega) st'
    .ok (st'', f :: fs)

private theorem match_stageOut_none_fst {Lq : ℕ} {α β : Type} (p : PProg (QB Lq) Dig JStageOut)
    (fNone : Tr → PProg (QB Lq) Dig (α × β))
    (fSome : WireRun.RunState Committed → Frame → Dig → PProg (QB Lq) Dig (α × β))
    (G : QB Lq → Dig) (h : (p.run G).1 = none) :
    ((p.andThen fun r => match r.1 with | none => fNone r.2 | some (st', f, e') => fSome st' f e').run G).1 =
      ((fNone (p.run G).2).run G).1 := by
  rw [PProg.run_andThen, h]

private theorem match_stageOut_some_fst {Lq : ℕ} {α β : Type} (p : PProg (QB Lq) Dig JStageOut)
    (fNone : Tr → PProg (QB Lq) Dig (α × β))
    (fSome : WireRun.RunState Committed → Frame → Dig → PProg (QB Lq) Dig (α × β))
    (G : QB Lq → Dig) (st' : WireRun.RunState Committed) (f : Frame) (e' : Dig)
    (h : (p.run G).1 = some (st', f, e')) :
    ((p.andThen fun r => match r.1 with | none => fNone r.2 | some (st', f, e') => fSome st' f e').run G).1 =
      ((fSome st' f e').run G).1 := by
  rw [PProg.run_andThen, h]

theorem jBlkChainFixedProg_run_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample) :
    ∀ (start count : ℕ) (hbound : start + count ≤ blocks) (before : WireRun.RunState Committed) (prevTag : Dig)
      (G : QB Lq → Dig),
      ((jBlkChainFixedProg Lq hL20 cs C bad s start count hbound false before prevTag).run G).1 = none
  | _, 0, _, _, _, _ => rfl
  | start, m + 1, hbound, before, prevTag, G => by
    unfold jBlkChainFixedProg
    refine (match_stageOut_none_fst _
      (fun t => (jBlkChainFixedProg Lq hL20 cs C bad s (start + 1) m (by omega) false
        { before with transcript := t } prevTag).andThen fun rest => .ret (none, rest.2))
      (fun st' f endTag' => (jBlkChainFixedProg Lq hL20 cs C bad s (start + 1) m (by omega) true
        st' endTag').andThen fun rest => .ret (jBlkChainCons f rest))
      G (jBlkFixedProg_run_inactive Lq hL20 cs C bad s ⟨start, by omega⟩ before prevTag G)).trans ?_
    rw [PProg.run_andThen]; rfl

private theorem jBlkChainFixedProg_step_none (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (s : NativeSample) (start m : ℕ) (hbound : start + (m + 1) ≤ blocks)
    (before : WireRun.RunState Committed) (prevTag : Dig) (G : QB Lq → Dig)
    (h1 : ((jBlkFixedProg Lq hL20 cs C bad s ⟨start, by omega⟩ true before prevTag).run G).1 = none) :
    ((jBlkChainFixedProg Lq hL20 cs C bad s start (m + 1) hbound true before prevTag).run G).1 = none := by
  unfold jBlkChainFixedProg
  refine (match_stageOut_none_fst _
    (fun t => (jBlkChainFixedProg Lq hL20 cs C bad s (start + 1) m (by omega) false
      { before with transcript := t } prevTag).andThen fun rest => .ret (none, rest.2))
    (fun st' f endTag' => (jBlkChainFixedProg Lq hL20 cs C bad s (start + 1) m (by omega) true
      st' endTag').andThen fun rest => .ret (jBlkChainCons f rest))
    G h1).trans ?_
  rw [PProg.run_andThen]; rfl

private theorem jBlkChainFixedProg_step_some (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (s : NativeSample) (start m : ℕ) (hbound : start + (m + 1) ≤ blocks)
    (before : WireRun.RunState Committed) (prevTag : Dig) (G : QB Lq → Dig)
    (st' : WireRun.RunState Committed) (f : Frame) (tag' : Dig)
    (h1 : ((jBlkFixedProg Lq hL20 cs C bad s ⟨start, by omega⟩ true before prevTag).run G).1 = some (st', f, tag')) :
    ((jBlkChainFixedProg Lq hL20 cs C bad s start (m + 1) hbound true before prevTag).run G).1 =
      (jBlkChainCons f ((jBlkChainFixedProg Lq hL20 cs C bad s (start + 1) m (by omega) true st' tag').run G)).1 := by
  conv_lhs => unfold jBlkChainFixedProg
  refine (match_stageOut_some_fst _
    (fun t => (jBlkChainFixedProg Lq hL20 cs C bad s (start + 1) m (by omega) false
      { before with transcript := t } prevTag).andThen fun rest => .ret (none, rest.2))
    (fun st' f endTag' => (jBlkChainFixedProg Lq hL20 cs C bad s (start + 1) m (by omega) true
      st' endTag').andThen fun rest => .ret (jBlkChainCons f rest))
    G st' f tag' h1).trans ?_
  rw [PProg.run_andThen]; rfl

private theorem runBlkSteps_succ (P : ShieldInstance) (s : NativeSample)
    (start m : ℕ) (hbound : start + (m + 1) ≤ blocks) (st : WireRun.RunState Committed) :
    runBlkSteps P s start (m + 1) hbound st =
      (do
        let (st', f) ← planStepR lrV2 (shieldPlanRC lrV2 P) (.block ⟨start, by omega⟩) s st
        let (st'', fs) ← runBlkSteps P s (start + 1) m (by omega) st'
        .ok (st'', f :: fs)) := rfl

private theorem jBlkChainFixedProg_run_core (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (P : ShieldInstance) (s : NativeSample) (t0 : Tr)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (hStepFn : ∀ (k : Fin blocks) (before : WireRun.RunState Committed) (wireStart : Dig),
      StateReady s.prepared s.unusedJoint t0 (.block k) before →
      wireStart = posTag (liftH G) before.transcript →
      match planStepR lrV2 (shieldPlanRC lrV2 P) (.block k) s before with
      | .ok (after, frame) =>
          ((jBlkFixedProg Lq hL20 cs (shieldConfigR lrV2 P) (shieldBad P) s k true before wireStart).run G).1 =
            some (after, frame, posTag (liftH G) after.transcript)
      | .error () =>
          ((jBlkFixedProg Lq hL20 cs (shieldConfigR lrV2 P) (shieldBad P) s k true before wireStart).run G).1 = none) :
    ∀ (count start : ℕ) (hbound : start + count ≤ blocks)
      (before : WireRun.RunState Committed) (prevTag : Dig),
      (∀ _ : 0 < count, StateReady s.prepared s.unusedJoint t0 (.block ⟨start, by omega⟩) before) →
      prevTag = posTag (liftH G) before.transcript →
      match runBlkSteps P s start count hbound before with
      | .ok (after, fs) =>
          ((jBlkChainFixedProg Lq hL20 cs (shieldConfigR lrV2 P) (shieldBad P) s start count hbound true before prevTag).run G).1 =
            some (after, fs, posTag (liftH G) after.transcript)
      | .error () =>
          ((jBlkChainFixedProg Lq hL20 cs (shieldConfigR lrV2 P) (shieldBad P) s start count hbound true before prevTag).run G).1 = none
  | 0, start, hbound, before, prevTag, _, hws => by
    dsimp only [runBlkSteps, jBlkChainFixedProg, PProg.run]
    rw [hws]; rfl
  | m + 1, start, hbound, before, prevTag, hr0, hws => by
    have hr := hr0 (Nat.succ_pos m)
    have hStep := hStepFn ⟨start, by omega⟩ before prevTag hr hws
    rw [runBlkSteps_succ]
    rcases mkOpaque (planStepR lrV2 (shieldPlanRC lrV2 P) (.block ⟨start, by omega⟩) s before) with ⟨r1, hr1⟩
    rw [← hr1] at hStep ⊢
    cases r1 with
    | error e =>
      cases e
      dsimp only [Bind.bind, Except.bind]
      exact jBlkChainFixedProg_step_none Lq hL20 cs (shieldConfigR lrV2 P) (shieldBad P) s start m hbound before prevTag G hStep
    | ok stf =>
      obtain ⟨st', f⟩ := stf
      dsimp only [Bind.bind, Except.bind]
      have hChainStep := jBlkChainFixedProg_step_some Lq hL20 cs (shieldConfigR lrV2 P) (shieldBad P) s start m hbound
        before prevTag G st' f (posTag (liftH G) st'.transcript) hStep
      have hPres := shieldPlanRC_step_preserves lrV2 P s t0 (.block ⟨start, by omega⟩) before st' f hr hr1.symm
      have hNextReady : ∀ _ : 0 < m, StateReady s.prepared s.unusedJoint t0 (.block ⟨start + 1, by omega⟩) st' := fun hm => by
        have hcurNext : (Cursor.block ⟨start, by omega⟩).next = .block ⟨start + 1, by omega⟩ := by
          unfold Cursor.next; dsimp only
          have hlt : start + 1 < blocks := by omega
          rw [dite_eq_left hlt]
        rw [← hcurNext]; exact hPres.2
      have ih := jBlkChainFixedProg_run_core Lq hL20 P s t0 G cs hStepFn
        m (start + 1) (by omega) st' (posTag (liftH G) st'.transcript) hNextReady rfl
      rcases mkOpaque (runBlkSteps P s (start + 1) m (by omega) st') with ⟨r2, hr2⟩
      rw [← hr2] at ih ⊢
      cases r2 with
      | error e =>
        cases e
        rw [hChainStep]; unfold jBlkChainCons; rw [ih]
      | ok stfs =>
        obtain ⟨st'', fs⟩ := stfs
        rw [hChainStep]; unfold jBlkChainCons; rw [ih]

/-- Exact `.run` of `jBlkChainFixedProg` against `runBlkSteps` on BOTH `.ok` and `.error ()`. -/
theorem jBlkChainFixedProg_run {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (dBase : ShieldSample.Draws) (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (count start : ℕ) (hbound : start + count ≤ blocks)
    (before : WireRun.RunState Committed) (prevTag : Dig)
    (hr0 : ∀ _ : 0 < count, StateReady (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).prepared
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).unusedJoint
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) (.block ⟨start, by omega⟩) before)
    (hws : prevTag = posTag (liftH G) before.transcript) :
    let P := dInstS Lq hL20 R cfg tok v G cs
    let C := shieldConfigR lrV2 P
    let s := dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
    let res := (jBlkChainFixedProg Lq hL20 cs C (shieldBad P) s start count hbound true before prevTag).run G
    match runBlkSteps P s start count hbound before with
    | .ok (after, fs) => res.1 = some (after, fs, posTag (liftH G) after.transcript)
    | .error () => res.1 = none :=
  jBlkChainFixedProg_run_core Lq hL20 (dInstS Lq hL20 R cfg tok v G cs)
    (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
    (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) G cs
    (fun k b w hr h => jBlkFixedProg_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs k b w hr h)
    count start hbound before prevTag hr0 hws

end BlkRun

/-! ## 5. Exact `.run` Agreement for Stage `OUT-C` (`jOutcFixedProg`) -/

section OutcRun

open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

private theorem projectSite_terms_len (x : ℕ × TermClaim) : (WideExec.projectSite x).terms.length = 3 := rfl

private theorem projectSite_points_le64 (c : Census) (hInv : CensusInv c) :
    ∀ s ∈ c.map WideExec.projectSite, ∀ m ∈ s.terms, (m.point.getD []).length ≤ 64 := by
  intro s hs m hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
  obtain ⟨j, hj, hxEq⟩ := List.mem_iff_getElem.mp hx
  have hok := hInv j hj
  rw [hxEq] at hok
  have hlog : x.2.logSize ≤ 19 := by
    have hw : 2 ^ x.2.logSize ≤ 2 ^ 19 := hok.1.1
    by_contra hgt
    have h20 : 2 ^ 20 ≤ 2 ^ x.2.logSize := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ 20 ≤ 2 ^ 19 := le_trans h20 hw
    omega
  have hplen : x.2.point.length = x.2.logSize := hok.1.2.2.2.2.1
  unfold WideExec.projectSite at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · simp only [ZK60.J.Run.termJ, Option.getD_some, List.length_map, hplen]; omega
  · simp only [ZK60.J.Run.termJ, Option.getD_none, List.length_nil]; decide
  · simp only [ZK60.J.Run.termJ, Option.getD_none, List.length_nil]; decide

theorem jOutcSlotsProg_run_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidH : JTreeId) (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (ar mr : Dig) (ch : List Fp2) (tCh : Tr) (G : QB Lq → Dig) :
    ((jOutcSlotsProg Lq hL20 cs tidH C s before false ar mr ch tCh).run G).2.2.1 = none := by
  unfold jOutcSlotsProg
  simp only [PProg.run_andThen, PProg.run]
  exact ownedSlotsFixedProg_run_inactive Lq hL20 _ _ _ _ _ _ _ _ _ G 8 0 _

theorem jOutcFixedProgGen_run_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12) (hdH : jTreeDepth tidH = 14)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed) (wireStart : Dig)
    (G : QB Lq → Dig) :
    ((jOutcFixedProgGen Lq hL20 cs tidA tidM tidH hdA hdM hdH C s false before wireStart).run G).1 = none := by
  unfold jOutcFixedProgGen
  simp only [Bool.false_and, PProg.run_andThen]
  rcases mkOpaque ((jOutcHeadProg Lq hL20 cs tidA tidM C s before).run G) with ⟨rAM, hrAM⟩
  rw [← hrAM]
  rcases mkOpaque ((jOutcSlotsProg Lq hL20 cs tidH C s before false rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2).run G) with ⟨rSl, hrSl⟩
  rw [← hrSl]
  have hNone : rSl.2.2.1 = none := by
    rw [hrSl]
    exact jOutcSlotsProg_run_inactive Lq hL20 cs tidH C s before rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2 G
  unfold jOutcOpenEndProg
  simp only [PProg.run_andThen, PProg.run]
  rw [hNone]
  exact jOutcAssemble_none C before wireStart _ _ _ _ _

theorem jOutcFixedProg_run_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed) (wireStart : Dig)
    (G : QB Lq → Dig) :
    ((jOutcFixedProg Lq hL20 cs C s false before wireStart).run G).1 = none :=
  jOutcFixedProgGen_run_inactive Lq hL20 cs (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) rfl rfl rfl
    C s before wireStart G

private theorem ownedOutc_bad_gen {Source : Type} (H : HIn → Dig) (V : OutcV)
    (roots : EndpointSlotRoots) (openings : OwnedEndpoints.LocalOpenings)
    (D : (s : ℕ) → Fp2 → HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (st : WireRun.RunState Source) (head : EndpointSlotHead)
    (hHead : jOutcSlotHead H V roots st.transcript = head)
    (hbad : outcAlphaBad head.draws = true) :
    OwnedEndpoints.outc H V roots openings D st = .error "joint OUT-C owned slot failed" := by
  unfold OwnedEndpoints.outc OwnedSchedule.ownedOutcSlots
  rw [hHead]; dsimp only; rw [hbad]; rfl

private theorem ownedOutc_slotErr_gen {Source : Type} (H : HIn → Dig) (V : OutcV)
    (roots : EndpointSlotRoots) (openings : OwnedEndpoints.LocalOpenings)
    (D : (s : ℕ) → Fp2 → HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (st : WireRun.RunState Source) (head : EndpointSlotHead)
    (hHead : jOutcSlotHead H V roots st.transcript = head)
    (hbad : outcAlphaBad head.draws = false) (hns : V.lay.ns = 8)
    (hpl : proveLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D st.owner.sourceSeal.prepared .outC
      (OutcV.bga head.draws).1 (OutcV.bga head.draws).2.1 (OutcV.bga head.draws).2.2 8 0
      (slotStart head st.owner.pairs st.joint.census) = .error ()) :
    OwnedEndpoints.outc H V roots openings D st = .error "joint OUT-C owned slot failed" := by
  unfold OwnedEndpoints.outc OwnedSchedule.ownedOutcSlots
  rw [hHead]; dsimp only; rw [hbad, ite_eq_right (by decide), hns, hpl]; rfl

private theorem ownedOutcSlots_ok_gen (H : HIn → Dig) (V : OutcV)
    (roots : EndpointSlotRoots)
    (D : (s : ℕ) → Fp2 → HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (prep : PreparedPairSource) (pairs : LivePairs) (census : ZK60.J.Census) (tr : Tr)
    (head : EndpointSlotHead) (ch : List Fp2) (hch : head.draws = ch) (slots : List SlotProof) (cur1 : SlotCursor)
    (hHead : jOutcSlotHead H V roots tr = head)
    (hbad : outcAlphaBad ch = false)
    (hns : V.lay.ns = 8)
    (hpl : proveLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel
      D prep .outC (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 0
      (slotStart head pairs census) = .ok (slots, cur1)) :
    OwnedSchedule.ownedOutcSlots H V roots D prep pairs census tr = .ok (slots, cur1) := by
  unfold OwnedSchedule.ownedOutcSlots
  rw [hHead]
  dsimp only
  rw [hch, hbad, ite_eq_right (by decide), hns]
  exact hpl

private theorem ownedOutc_step_gen {Source : Type} (H : HIn → Dig) (V : OutcV)
    (roots : EndpointSlotRoots) (openings : OwnedEndpoints.LocalOpenings)
    (D : (s : ℕ) → Fp2 → HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (st : WireRun.RunState Source) (head : EndpointSlotHead) (slots : List SlotProof) (cur1 : SlotCursor)
    (hHead : jOutcSlotHead H V roots st.transcript = head)
    (hOwned : OwnedSchedule.ownedOutcSlots H V roots D st.owner.sourceSeal.prepared st.owner.pairs
      st.joint.census st.transcript = .ok (slots, cur1))
    (hjSlots : jOutcSlots H V (head.slotCore slots) (V.frame H st.transcript) =
      .ok (head.draws, cur1.recs, cur1.acc, cur1.emitted, cur1.tr)) :
    OwnedEndpoints.outc H V roots openings D st =
      (do
        let opened ← OwnedEndpoints.openM_A_H openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H)
          head V.lay.nFunctionals true V.lay.logupSumClaim cur1
        if !cur1.acc.claims.inp.isEmpty then .error "unexpected legacy OUT-C input boundary claim" else
          .ok (⟨none, opened.core head slots, []⟩, cur1.pairs, cur1.census, opened.afterH)) := by
  unfold OwnedEndpoints.outc
  have hBind : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a := fun _ _ => rfl
  have hLift : liftLocal "joint OUT-C owned slot failed" (.ok (slots, cur1)) = .ok (slots, cur1) := rfl
  have hRead : OwnedEndpoints.readSlots cur1 (cur1.recs, cur1.acc, cur1.emitted, cur1.tr) = .ok cur1 := by
    simp [OwnedEndpoints.readSlots]
  rw [hOwned, hLift, hHead, hBind]; dsimp only
  rw [hjSlots, hBind]; dsimp only
  rw [hRead, hBind]

private theorem planStepR_outC_eq (P : ShieldInstance) (s : NativeSample) (before : WireRun.RunState Committed) :
    planStepR lrV2 (shieldPlanRC lrV2 P) .outC s before =
      ((emitJOutR lrV2 P.H P.stageTag
        (OutWire.jOutStageGeom (shieldConfigR lrV2 P).output.pub (shieldConfigR lrV2 P).output.geo.bLogN
          (shieldConfigR lrV2 P).output.blk)
        OutWire.shield3bOutJointGeo WideExec.projectWide
        (attachVerifiedR lrV2 (cfgAlgsRC lrV2 P) P.H P.towerTags P.jointKey 21 s)
        (OwnedEndpoints.outc P.H (shieldConfigR lrV2 P).output ((cfgAlgsRC lrV2 P).outRoots s)
          ((cfgAlgsRC lrV2 P).outOpen s) ((cfgAlgsRC lrV2 P).outSlot s)) before).map
        (fun o => (o.state, o.frame))).mapError (fun _ => ()) := rfl

private theorem outP_key (H : HIn → Dig) (V : OutcV) (a m : Dig) (t : Tr) :
    (QLOutC.outP H V a m t).2.key = t.key := by
  unfold QLOutC.outP; rw [tr_challengeFp2Vec_key', runOps_key']

private theorem jOutcHeadProg_run_gen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidA tidM : JTreeId)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (htrKey : before.transcript.key = JTrTag.stage.key) (G : QB Lq → Dig)
    (treeA : MerkleLevels (jTreeDepth tidA))
    (htreeA : treeA = (commitTableFixedProg Lq hL20 cs tidA s.output.a).run G)
    (treeM : MerkleLevels (jTreeDepth tidM))
    (htreeM : treeM = (commitTableFixedProg Lq hL20 cs tidM (mTab 8 (cosetPt (rootFp 12)) s.output.m)).run G) :
    (jOutcHeadProg Lq hL20 cs tidA tidM C s before).run G =
      (treeA, treeM,
       (QLOutC.outP (liftH G) C.output treeA.getRoot treeM.getRoot before.transcript).1,
       (QLOutC.outP (liftH G) C.output treeA.getRoot treeM.getRoot before.transcript).2) := by
  unfold jOutcHeadProg
  rw [PProg.run_andThen, ← htreeA, PProg.run_andThen, ← htreeM, PProg.run_andThen,
    trAbsOpsFixedProg_run Lq hL20 .stage G before.transcript (outcHeadPairs C.output treeA.getRoot treeM.getRoot) _
      htrKey (outcHeadPairs_fit hL20 C.output _ _),
    outcHeadPairs_foldl_eq, PProg.run_andThen,
    trChallengeFp2VecKeyed_run Lq (by omega) JTrTag.stage.key G 2 _ (by rw [runOps_key']; exact htrKey)]
  rfl

private theorem jOutcSlotsProg_run_gen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidH : JTreeId)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (ar mr : Dig) (ch : List Fp2) (tCh : Tr) (htChKey : tCh.key = JTrTag.stage.key)
    (G : QB Lq → Dig)
    (treeH : MerkleLevels (jTreeDepth tidH))
    (htreeH : treeH = (commitTableFixedProg Lq hL20 cs tidH (s.output.h ch)).run G) :
    let tH := runOps (liftH G) tCh (QLInC.rootAbsOps labH treeH.getRoot C.output.bp.hRows C.output.bp.logCols)
    let head : EndpointSlotHead := ⟨ar, mr, treeH.getRoot, ch, tH⟩
    let bga := OutcV.bga ch
    (jOutcSlotsProg Lq hL20 cs tidH C s before true ar mr ch tCh).run G =
      (treeH, head,
        ((ownedSlotsFixedProg Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
          ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s) before.owner.sourceSeal.prepared .outC
          bga.1 bga.2.1 bga.2.2 8 true 0
          (slotStart head before.owner.pairs before.joint.census)).run G).1,
        ((ownedSlotsFixedProg Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
          ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s) before.owner.sourceSeal.prepared .outC
          bga.1 bga.2.1 bga.2.2 8 true 0
          (slotStart head before.owner.pairs before.joint.census)).run G).2) := by
  unfold jOutcSlotsProg
  rw [PProg.run_andThen, ← htreeH, PProg.run_andThen,
    trAbsOpsFixedProg_run Lq hL20 .stage G tCh (rootAbsPairs labH treeH.getRoot C.output.bp.hRows C.output.bp.logCols) _
      htChKey (rootAbsPairs_fit hL20 labH (by decide) _ _ _),
    rootAbsPairs_foldl_eq, PProg.run_andThen]
  rfl

private theorem jOutcFixedProgGen_run_step (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidA tidM tidH : JTreeId)
    (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12) (hdH : jTreeDepth tidH = 14)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed) (wireStart : Dig)
    (G : QB Lq → Dig)
    (treeA : MerkleLevels (jTreeDepth tidA)) (treeM : MerkleLevels (jTreeDepth tidM))
    (ch : List Fp2) (tCh : Tr)
    (hrAM : (jOutcHeadProg Lq hL20 cs tidA tidM C s before).run G = (treeA, treeM, ch, tCh))
    (act : Bool)
    (hact : (decide (before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root) &&
      !outcAlphaBad ch) = act)
    (rSl : MerkleLevels (jTreeDepth tidH) × EndpointSlotHead × Option (List SlotProof × SlotCursor) × Tr)
    (hrSl : (jOutcSlotsProg Lq hL20 cs tidH C s before act treeA.getRoot treeM.getRoot ch tCh).run G = rSl) :
    (jOutcFixedProgGen Lq hL20 cs tidA tidM tidH hdA hdM hdH C s true before wireStart).run G =
      (jOutcOpenEndProg Lq hL20 cs C s before
        (cast (congrArg MerkleLevels hdA) treeA)
        (cast (congrArg MerkleLevels hdH) rSl.1)
        (cast (congrArg MerkleLevels hdM) treeM)
        wireStart ch rSl.2.1 rSl.2.2.1 rSl.2.2.2).run G := by
  unfold jOutcFixedProgGen
  rw [PProg.run_andThen, hrAM]
  dsimp only
  rw [Bool.true_and, hact, PProg.run_andThen, hrSl]

private theorem jOutcFixedProg_run_step (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed) (wireStart : Dig)
    (G : QB Lq → Dig)
    (treeA : MerkleLevels (jTreeDepth (.inl .outA)))
    (treeM : MerkleLevels (jTreeDepth (.inl (.segM ⟨27, by decide⟩))))
    (ch : List Fp2) (tCh : Tr)
    (hrAM : (jOutcHeadProg Lq hL20 cs (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) C s before).run G =
      (treeA, treeM, ch, tCh))
    (act : Bool)
    (hact : (decide (before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root) &&
      !outcAlphaBad ch) = act)
    (rSl : MerkleLevels (jTreeDepth (.inl .outH)) × EndpointSlotHead × Option (List SlotProof × SlotCursor) × Tr)
    (hrSl : (jOutcSlotsProg Lq hL20 cs (.inl .outH) C s before act treeA.getRoot treeM.getRoot ch tCh).run G = rSl) :
    (jOutcFixedProg Lq hL20 cs C s true before wireStart).run G =
      (jOutcOpenEndProg Lq hL20 cs C s before treeA rSl.1 treeM wireStart ch rSl.2.1 rSl.2.2.1 rSl.2.2.2).run G :=
  jOutcFixedProgGen_run_step Lq hL20 cs (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) rfl rfl rfl
    C s before wireStart G treeA treeM ch tCh hrAM act hact rSl hrSl

private theorem proveLoop_outc_cfgEq (P : ShieldInstance) (s : NativeSample)
    (prep : PreparedPairSource) (b g a : Fp2) (n i : ℕ) (cur : SlotCursor) :
    proveLoop P.H (shieldConfigR lrV2 P).output.bp (fun _ => (shieldConfigR lrV2 P).output.bp.endpointLogN)
      jOutcSel ((cfgAlgsRC lrV2 P).outSlot s) prep .outC b g a n i cur =
    proveLoop P.H (shieldConfigR lrV2 P).output.bp (fun _ => (shieldConfigR lrV2 P).output.bp.endpointLogN)
      jOutcSel ((algorithmsR lrV2 (shieldConfigR lrV2 P) shdP_U shdP_hbij).outSlot s)
      prep .outC b g a n i cur := rfl

private theorem jOutcOpenEndProg_run_none (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (treeA treeH : MerkleLevels 14) (treeM : MerkleLevels 12) (wireStart : Dig)
    (ch : List Fp2) (head : EndpointSlotHead) (tr : Tr) (G : QB Lq → Dig) :
    ((jOutcOpenEndProg Lq hL20 cs C s before treeA treeH treeM wireStart ch head none tr).run G).1 = none := by
  unfold jOutcOpenEndProg
  rw [PProg.run_andThen, PProg.run_andThen, PProg.run_andThen]
  exact jOutcAssemble_none C before wireStart _ _ _ _ _

private theorem jOutcOpenEndProg_run_noneMAH (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (treeA treeH : MerkleLevels 14) (treeM : MerkleLevels 12) (wireStart : Dig)
    (ch : List Fp2) (head : EndpointSlotHead) (sps : List SlotProof) (cur1 : SlotCursor) (tr : Tr)
    (G : QB Lq → Dig)
    (hOpen : ((openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (QLOutC.geoA C.output) (QLOutC.geoH C.output) s.output.m s.output.a (s.output.h ch)
      treeM treeA treeH C.output.lay.nFunctionals true C.output.lay.logupSumClaim true cur1).run G).1 = none) :
    ((jOutcOpenEndProg Lq hL20 cs C s before treeA treeH treeM wireStart ch head (some (sps, cur1)) tr).run G).1 = none := by
  unfold jOutcOpenEndProg
  dsimp only [Option.isSome_some]
  rw [PProg.run_andThen, PProg.run_andThen, PProg.run_andThen]
  dsimp only [PProg.run]
  rw [hOpen]
  exact jOutcAssemble_noneMAH C before wireStart _ _ _ _ _

private theorem jOutcFixedProg_run_core (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (P : ShieldInstance) (s : NativeSample) (t0 : Tr)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (before : WireRun.RunState Committed) (wireStart : Dig)
    (hPH : P.H = liftH G) (hPtag : P.stageTag = jV2StageTag) (hTtags : P.towerTags = jV2TowerTags)
    (hJkey : P.jointKey = jJointOpeningTranscript) (hKey0 : t0.key = JTrTag.stage.key)
    (hData : HonestOutDataR lrV2 P s) (hDet : HonestOutDetR lrV2 P t0 s)
    (hJCoins : CommitTotal.JointCoinsOk s)
    (hJTC : HonestTowerInputK.TowerCoinsOk (HonestTowerInputK.jointCfgJ P).geo.src
        (HonestTowerInputK.jointCfgJ P).geo.later s.joint.switch)
    (hSaltA : ∀ i : Fin (2 ^ 14), s.output.a.salts i.val = jLeafSalt cs ⟨.inl .outA, i⟩)
    (hSaltM : ∀ i : Fin (2 ^ 12), s.output.m.salts i.val = jLeafSalt cs ⟨.inl (.segM ⟨27, by decide⟩), i⟩)
    (hSaltH : ∀ ch (i : Fin (2 ^ 14)), (s.output.h ch).salts i.val = jLeafSalt cs ⟨.inl .outH, i⟩)
    (hSaltJW2 : ∀ i : Fin (2 ^ 18), s.joint.switch.firstSwitch.salts i.val = jLeafSalt cs ⟨.inr .jointW2, i⟩)
    (hSaltJW3 : ∀ i : Fin (2 ^ 14), s.joint.switch.secondSwitch.salts i.val = jLeafSalt cs ⟨.inr .jointW3, i⟩)
    (hSaltJW4 : ∀ i : Fin (2 ^ 15), s.joint.switch.thirdSwitch.salts i.val = jLeafSalt cs ⟨.inr .jointW4, i⟩)
    (hSaltJBase : ∀ i : Fin (2 ^ 15), s.joint.switch.base.salts i.val = jLeafSalt cs ⟨.inr .jointBaseMask, i⟩)
    (hr : StateReady s.prepared s.unusedJoint t0 .outC before)
    (hws : wireStart = posTag (liftH G) before.transcript)
    (hCT : CensusTrueJ s before.joint.census)
    (hSrc : jointCommitR lrV2 P.H P.towerTags P.jointKey 21 s.joint (s.prepared.filled s.unusedJoint) =
        some before.owner.sourceSeal.source) :
    let C := shieldConfigR lrV2 P
    let res := (jOutcFixedProg Lq hL20 cs C s true before wireStart).run G
    ∀ r, planStepR lrV2 (shieldPlanRC lrV2 P) .outC s before = r →
      match r with
      | .ok (after, frame) => res.1 = some (after, frame, posTag (liftH G) after.transcript)
      | .error () => res.1 = none := by
  intro C res r hStep
  have htrKey : before.transcript.key = JTrTag.stage.key := hr.keyed.trans hKey0
  have hDims : C.output.lay.aRows = 76 ∧ C.output.lay.hRows = 38 ∧ C.output.lay.ns = 8 := by
    dsimp only [C]; exact outcLay_dims P
  have hOutEq : outInstanceVR lrV2 P = C.output := rfl
  have hSlotsLen : C.output.bp.geom.slots.length = 8 := by
    have h : StgSame C.output.bp cCfg.output.bp := by dsimp only [C]; exact shieldConfigR_outc_stgSame P
    rw [h.2]; decide
  -- Step 1: evaluate `jOutcHeadProg`
  rcases mkOpaque ((commitTableFixedProg Lq hL20 cs (.inl .outA) s.output.a).run G) with ⟨treeA, htreeADef⟩
  rcases mkOpaque ((commitTableFixedProg Lq hL20 cs (.inl (.segM ⟨27, by decide⟩)) (mTab 8 (cosetPt (rootFp 12)) s.output.m)).run G) with ⟨treeM, htreeMDef⟩
  have hTreeA := commitTable_run_depth Lq hL20 cs (.inl .outA) 14 rfl s.output.a
    (tableOk_col_fit hL20 14 s.output.a hData.hOutA (by rw [hData.hOutARows, hOutEq, hDims.1]; omega))
    hSaltA G treeA htreeADef
  have hTreeM := commitTable_run_depth Lq hL20 cs (.inl (.segM ⟨27, by decide⟩)) 12 rfl
    (mTab 8 (cosetPt (rootFp 12)) s.output.m) (mTab_col_fit hL20 8 (by decide) s.output.m)
    hSaltM G treeM htreeMDef
  let ch := (QLOutC.outP (liftH G) C.output treeA.getRoot treeM.getRoot before.transcript).1
  let tCh := (QLOutC.outP (liftH G) C.output treeA.getRoot treeM.getRoot before.transcript).2
  have hAM : (jOutcHeadProg Lq hL20 cs (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) C s before).run G =
      (treeA, treeM, ch, tCh) :=
    jOutcHeadProg_run_gen Lq hL20 cs (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) C s before htrKey G
      treeA htreeADef treeM htreeMDef
  have htChKey : tCh.key = JTrTag.stage.key := (outP_key _ _ _ _ _).trans htrKey
  -- Connect `head` of `OwnedEndpoints.outc`
  rcases mkOpaque ((commitTableFixedProg Lq hL20 cs (.inl .outH) (s.output.h ch)).run G) with ⟨treeH, htreeHDef⟩
  have hTreeH := commitTable_run_depth Lq hL20 cs (.inl .outH) 14 rfl (s.output.h ch)
    (tableOk_col_fit hL20 14 (s.output.h ch) (hData.hOutH ch) (by rw [hData.hOutHRows ch, hOutEq, hDims.2.1]; omega))
    (hSaltH ch) G treeH htreeHDef
  have hTreeA_root : treeA.getRoot = rootOfR lrV2 (liftH G) jV2StageTag 14 s.output.a := hTreeA.1
  have hTreeM_root : treeM.getRoot = rootOfR lrV2 (liftH G) jV2StageTag 12 (mTab 8 (cosetPt (rootFp 12)) s.output.m) := hTreeM.1
  have hTreeH_root : treeH.getRoot = rootOfR lrV2 (liftH G) jV2StageTag 14 (s.output.h ch) := hTreeH.1
  have hrootA : ((cfgAlgsRC lrV2 P).outRoots s).a = treeA.getRoot := by
    rw [outRoots_a_eq, hTreeA_root, ← hPtag, hPH]
  have hrootM : ((cfgAlgsRC lrV2 P).outRoots s).m = treeM.getRoot := by
    rw [outRoots_m_eq, hTreeM_root, ← hPtag, hPH]
  have hrootH : ((cfgAlgsRC lrV2 P).outRoots s).h ch = treeH.getRoot := by
    rw [outRoots_h_eq, hTreeH_root, ← hPtag, hPH]
  let tH := runOps (liftH G) tCh (QLInC.rootAbsOps labH treeH.getRoot C.output.bp.hRows C.output.bp.logCols)
  have htHKey : tH.key = JTrTag.stage.key := (runOps_key' _ _ _).trans htChKey
  let head : EndpointSlotHead := ⟨treeA.getRoot, treeM.getRoot, treeH.getRoot, ch, tH⟩
  have hHeadEq : jOutcSlotHead P.H C.output ((cfgAlgsRC lrV2 P).outRoots s) before.transcript = head := by
    rw [QLOutC.jOutcSlotHead_eq, hPH, hrootA, hrootM, hrootH]
  have hReadyCond : decide (before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root) = true :=
    decide_eq_true ⟨hr.cursor, by simpa using hr.root⟩
  have hOns : C.output.lay.ns = 8 := hDims.2.2
  -- Unfold `planStepR` on `.outC`
  rw [planStepR_outC_eq] at hStep
  unfold emitJOutR at hStep
  -- Case split on `outcAlphaBad ch`
  cases hbad : outcAlphaBad ch with
  | true =>
    have hOutErr : OwnedEndpoints.outc P.H C.output ((cfgAlgsRC lrV2 P).outRoots s)
        ((cfgAlgsRC lrV2 P).outOpen s) ((cfgAlgsRC lrV2 P).outSlot s) before =
        .error "joint OUT-C owned slot failed" :=
      ownedOutc_bad_gen P.H C.output ((cfgAlgsRC lrV2 P).outRoots s)
        ((cfgAlgsRC lrV2 P).outOpen s) ((cfgAlgsRC lrV2 P).outSlot s) before head hHeadEq hbad
    rw [hOutErr] at hStep
    dsimp only [Bind.bind, Except.bind, Except.map, Except.mapError] at hStep
    subst hStep
    rcases mkOpaque ((jOutcSlotsProg Lq hL20 cs (.inl .outH) C s before false treeA.getRoot treeM.getRoot ch tCh).run G)
      with ⟨rSl, hrSl⟩
    have hResStep : res = (jOutcOpenEndProg Lq hL20 cs C s before treeA rSl.1 treeM wireStart ch rSl.2.1 rSl.2.2.1 rSl.2.2.2).run G :=
      jOutcFixedProg_run_step Lq hL20 cs C s before wireStart G treeA treeM ch tCh hAM false
        (by rw [hReadyCond, hbad]; rfl) rSl hrSl.symm
    have hNone : rSl.2.2.1 = none := by
      rw [hrSl]
      exact jOutcSlotsProg_run_inactive Lq hL20 cs (.inl .outH) C s before treeA.getRoot treeM.getRoot ch tCh G
    rw [hResStep, hNone]
    exact jOutcOpenEndProg_run_none Lq hL20 cs C s before treeA rSl.1 treeM wireStart ch rSl.2.1 rSl.2.2.2 G
  | false =>
    let bga := OutcV.bga ch
    have hSlotsRun : (jOutcSlotsProg Lq hL20 cs (.inl .outH) C s before true treeA.getRoot treeM.getRoot ch tCh).run G =
        (treeH, head,
          ((ownedSlotsFixedProg Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
            ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s) before.owner.sourceSeal.prepared .outC
            bga.1 bga.2.1 bga.2.2 8 true 0
            (slotStart head before.owner.pairs before.joint.census)).run G).1,
          ((ownedSlotsFixedProg Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
            ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s) before.owner.sourceSeal.prepared .outC
            bga.1 bga.2.1 bga.2.2 8 true 0
            (slotStart head before.owner.pairs before.joint.census)).run G).2) :=
      jOutcSlotsProg_run_gen Lq hL20 cs (.inl .outH) C s before treeA.getRoot treeM.getRoot ch tCh htChKey G treeH htreeHDef
    have hLoopRun := ownedSlotsFixedProg_run Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
      ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s) before.owner.sourceSeal.prepared .outC
      bga.1 bga.2.1 bga.2.2 G
      (concreteSlots_fitSc hL20 _ _ _ _ _ _ (outc_slotD_le5 P) G)
      (concreteSlots_fitTerms hL20 _ _ _ _ _ _ (outc_slotTerms_le64 P) G)
      8 0 (slotStart head before.owner.pairs before.joint.census) htHKey
    dsimp only at hLoopRun
    cases hpl : proveLoop (liftH G) C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
        ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s) before.owner.sourceSeal.prepared .outC
        bga.1 bga.2.1 bga.2.2 8 0 (slotStart head before.owner.pairs before.joint.census) with
    | error e =>
      cases e
      rw [hpl] at hLoopRun
      have hplC : proveLoop P.H C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
          ((cfgAlgsRC lrV2 P).outSlot s) before.owner.sourceSeal.prepared .outC
          bga.1 bga.2.1 bga.2.2 8 0 (slotStart head before.owner.pairs before.joint.census) = .error () := by
        rw [proveLoop_outc_cfgEq, hPH]; exact hpl
      have hOutErr : OwnedEndpoints.outc P.H C.output ((cfgAlgsRC lrV2 P).outRoots s)
          ((cfgAlgsRC lrV2 P).outOpen s) ((cfgAlgsRC lrV2 P).outSlot s) before =
          .error "joint OUT-C owned slot failed" :=
        ownedOutc_slotErr_gen P.H C.output ((cfgAlgsRC lrV2 P).outRoots s)
          ((cfgAlgsRC lrV2 P).outOpen s) ((cfgAlgsRC lrV2 P).outSlot s) before head hHeadEq hbad hOns hplC
      rw [hOutErr] at hStep
      dsimp only [Bind.bind, Except.bind, Except.map, Except.mapError] at hStep
      subst hStep
      rcases mkOpaque ((ownedSlotsFixedProg Lq hL20 C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
        ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s) before.owner.sourceSeal.prepared .outC
        bga.1 bga.2.1 bga.2.2 8 true 0
        (slotStart head before.owner.pairs before.joint.census)).run G) with ⟨rLoop, hrLoop⟩
      have hResStep : res = (jOutcOpenEndProg Lq hL20 cs C s before treeA treeH treeM wireStart ch head none rLoop.2).run G :=
        jOutcFixedProg_run_step Lq hL20 cs C s before wireStart G treeA treeM ch tCh hAM true
          (by rw [hReadyCond, hbad]; rfl) (treeH, head, none, rLoop.2) (by rw [hSlotsRun, hLoopRun, ← hrLoop])
      rw [hResStep]
      exact jOutcOpenEndProg_run_none Lq hL20 cs C s before treeA treeH treeM wireStart ch head rLoop.2 G
    | ok sr =>
      obtain ⟨slots, cur1⟩ := sr
      rw [hpl] at hLoopRun
      dsimp only at hLoopRun
      obtain ⟨hLoopEq, hcur1Key⟩ := hLoopRun
      have hHeadEq' : jOutcSlotHead P.H (outInstanceVR lrV2 P) ((cfgAlgsRC lrV2 P).outRoots s) before.transcript = head := hHeadEq
      have hBody := hDet before.transcript before.owner.pairs before.joint.census
        hr.keyed hr.pairsAgrees hr.pairsCount hr.censusLen hr.censusInv
        (by rw [hHeadEq']; exact hbad)
      rw [hHeadEq'] at hBody
      unfold OutBodyQ at hBody
      rcases hBody with ⟨hdDeg, hLoopArith, _, hPostDet⟩
      have hpl' : proveLoop P.H C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
          ((cfgAlgsRC lrV2 P).outSlot s) s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0
          (slotStart head before.owner.pairs before.joint.census) = .ok (slots, cur1) := by
        rw [proveLoop_outc_cfgEq, hPH, ← hr.prepared]; exact hpl
      obtain ⟨hfsLen, hmTrue, hclA, hclH, _, _, hInpNil, hOutNil,
          ⟨gA, _, hogA, _, hsumA0⟩, ⟨gH, _, hogH, _, hsumH0⟩⟩ :=
        hPostDet slots cur1 hpl'
      -- Exact claim counts (29 A, 10 H) from `OutAuditJ.outc_audit`
      obtain ⟨hllo, hldo, hltab, hdb⟩ := ProtocolClassify.shdP_outcPub_logs P.statement P.weightsDigest
      have hAud := OutAuditJ.outc_audit P.H C.output rfl hllo hldo hltab hdb
        ((cfgAlgsRC lrV2 P).outSlot s) s.prepared bga.1 bga.2.1 bga.2.2
        (slotStart head before.owner.pairs before.joint.census) cur1 slots rfl rfl hpl'
      -- Readback: `jOutcSlots` and `readSlots` succeed
      have hjOutSlots : jOutcSlots P.H C.output (head.slotCore slots) (C.output.frame P.H before.transcript) =
          .ok (head.draws, cur1.recs, cur1.acc, cur1.emitted, cur1.tr) := by
        rw [QLOutC.jOutcSlots_head, hPH]
        have hrb := OwnedSchedule.proveLoop_readback P.H C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
          ((cfgAlgsRC lrV2 P).outSlot s) s.prepared .outC bga.1 bga.2.1 bga.2.2 shdP_U shdP_hU
          (fun i hi => hdDeg i (by rw [hSlotsLen] at hi; exact hi))
          8 0 (slotStart head before.owner.pairs before.joint.census) slots cur1
          (by rw [hSlotsLen]) hLoopArith hpl'
        rw [hPH] at hrb
        dsimp only [slotStart] at hrb
        change (match jStSlotsLoop (liftH G) C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
            bga.1 bga.2.1 bga.2.2 [] 0 slots {} [] head.beforeSlots with
          | Except.ok out => Except.ok (head.draws, out) | Except.error e => Except.error e) = _
        rw [hrb]
      -- Set up `bMaskR` / `bOpenR` witnesses matching `openMAHFixedProg_run`
      let fs := cur1.acc.fs ++ cur1.acc.hostFs
      let hs := cur1.acc.claims.h ++ [C.output.lay.logupSumClaim]
      let mR := bMaskR lrV2 P.H jV2StageTag shdP_U shdP_hbij s.output.m 8 fs cur1.tr
      let aR := bOpenR lrV2 P.H jV2StageTag shdP_stgPrm 14 s.output.a cur1.acc.claims.a mR.2
      let hR' := bOpenR lrV2 P.H jV2StageTag shdP_stgPrm 14 (s.output.h ch) hs aR.2
      have hHeadM : head.m = rootOfR lrV2 P.H jV2StageTag 12 (mTab 8 (cosetPt (rootFp 12)) s.output.m) := by
        dsimp only [head]; rw [hTreeM_root, ← hPH]
      have hHeadA : head.a = rootOfR lrV2 P.H jV2StageTag 14 s.output.a := by
        dsimp only [head]; rw [hTreeA_root, ← hPH]
      have hHeadH : head.h = rootOfR lrV2 P.H jV2StageTag 14 (s.output.h ch) := by
        dsimp only [head]; rw [hTreeH_root, ← hPH]
      have hDm : ((cfgAlgsRC lrV2 P).outOpen s).m head.m fs cur1.tr = .ok mR.1 := by
        rw [outOpen_m_eq, hPtag]
        exact maskFromR_fwd lrV2 P.H jV2StageTag 8 s.output.m head.m fs cur1.tr hHeadM
      have hmVer : C.output.maskVerify P.H head.m fs mR.1 cur1.tr = .ok mR.2 := by
        rw [← hOutEq, outVR_maskVerify, hPtag, show head.m = maskRootOfR lrV2 P.H jV2StageTag 8 s.output.m from hHeadM]
        exact OpenRJ.maskFieldR_of_prove lrV2 P.H jV2StageTag shdP_U shdP_hbij shdP_hU
          s.output.m 8 hData.hOutMHonest fs hmTrue cur1.tr
      have hDa : ((cfgAlgsRC lrV2 P).outOpen s).a head.a cur1.acc.claims.a mR.2 = .ok aR.1 := by
        rw [outOpen_a_eq, hPtag]
        exact pcsFromR_ok14 lrV2 P.H jV2StageTag s.output.a head.a cur1.acc.claims.a mR.2 hHeadA
      have haVer : C.output.pcsVerify P.H .a head.a cur1.acc.claims.a aR.1 mR.2 = .ok aR.2 := by
        have hpcs := OpenRJ.pcsAtR_of_prove lrV2 P.H jV2StageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
          s.output.a hData.hOutAHonest cur1.acc.claims.a hclA mR.2
        rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
        rw [← hOutEq, outVR_pcsVerify_a, ← hData.hOutARows, hPtag, hHeadA]
        exact hpcs
      have hDh : ((cfgAlgsRC lrV2 P).outOpen s).h head.draws head.h hs aR.2 = .ok hR'.1 := by
        dsimp only [head]; rw [outOpen_h_eq, hPtag]
        exact pcsFromR_ok14 lrV2 P.H jV2StageTag (s.output.h ch) head.h hs aR.2 hHeadH
      have hhVer : C.output.pcsVerify P.H .h head.h hs hR'.1 aR.2 = .ok hR'.2 := by
        have hclH' := hclH
        rw [hOutEq] at hclH'
        have hpcs := OpenRJ.pcsAtR_of_prove lrV2 P.H jV2StageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
          (s.output.h ch) (hData.hOutHHonest ch) hs hclH' aR.2
        rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
        rw [← hOutEq, outVR_pcsVerify_h, ← hData.hOutHRows ch, hPtag, hHeadH]
        exact hpcs
      -- Evaluate `openMAHFixedProg` (using opaque `gA0`, `gH0`, `nF0`, `logup0` so `whnf` never unfolds `outcLay`)
      rcases mkOpaque (QLOutC.geoA C.output) with ⟨gA0, hgA0⟩
      rcases mkOpaque (QLOutC.geoH C.output) with ⟨gH0, hgH0⟩
      rcases mkOpaque C.output.lay.nFunctionals with ⟨nF0, hnF0⟩
      rcases mkOpaque C.output.lay.logupSumClaim with ⟨logup0, hlogup0⟩
      have hrowsA_eq : (76 : ℕ) = s.output.a.rows.length := by rw [hData.hOutARows, hOutEq, hDims.1]
      have hrowsH_eq : (38 : ℕ) = (s.output.h ch).rows.length := by rw [hData.hOutHRows ch, hOutEq, hDims.2.1]
      have hgrA_eq : gA0.rows = 76 := by rw [hgA0]; exact hDims.1
      have hgrH_eq : gH0.rows = 38 := by rw [hgH0]; exact hDims.2.1
      have hggA_eq : gA0.groups = 16 := by rw [hgA0]; rfl
      have hggH_eq : gH0.groups = 5 := by rw [hgH0]; rfl
      have hfsLenC : (cur1.acc.fs ++ cur1.acc.hostFs).length = nF0 := by
        rw [hnF0, ← hOutEq]; exact hfsLen
      have hLogN : C.output.lay.logN = shdP_stgPrm.logCols := by
        change (outcLay (ProtocolClassify.rcVerdict (ProtocolClassify.shdP_outcPub P.statement P.weightsDigest) P.verdict) 14).logN =
          shdP_stgPrm.logCols
        rw [topOutcLay_eq]; decide
      have hogAC := hogA
      rw [hOutEq, hLogN] at hogAC
      have hogHC : openingGroupsAt (cur1.acc.claims.h ++ [logup0]) shdP_stgPrm.logCols = .ok gH := by
        rw [hlogup0, ← hOutEq]; rw [hOutEq, hLogN] at hogH; exact hogH
      have hnn14 : shdP_stgPrm.nn = 2 ^ 14 := by decide
      have hnQ0 : 0 < shdP_stgPrm.nQ := by decide
      have hprmF : shdP_stgPrm.n + shdP_stgPrm.qPad ≤ 20000 := by decide
      have hSumA : ∀ og, auditClaims cur1.acc.claims.a (2 ^ shdP_stgPrm.logCols) gA0.rows
          gA0.siteRows gA0.sumRows gA0.prox = .ok () →
          openingGroupsAt cur1.acc.claims.a shdP_stgPrm.logCols = .ok og →
          og.length = gA0.groups → (og.map Prod.snd).sum = 29 := fun og _ hog _ => by
        have hEq : og = gA := Except.ok.inj (hog.symm.trans hogAC)
        rw [hEq, hsumA0]; exact hAud.2.2.1
      have hSumH : ∀ og, auditClaims (cur1.acc.claims.h ++ [logup0]) (2 ^ shdP_stgPrm.logCols)
          gH0.rows gH0.siteRows gH0.sumRows gH0.prox = .ok () →
          openingGroupsAt (cur1.acc.claims.h ++ [logup0]) shdP_stgPrm.logCols = .ok og →
          og.length = gH0.groups → (og.map Prod.snd).sum = 10 := fun og _ hog _ => by
        have hEq : og = gH := Except.ok.inj (hog.symm.trans hogHC)
        rw [hEq, hsumH0, List.length_append, hAud.2.2.2]; rfl
      have hOutOk : true = true → cur1.acc.claims.out.isEmpty = true := fun _ => by rw [hOutNil]; rfl
      have hOpenRun := openMAHFixedProg_run Lq hL20 jV2StageTag shdP_stgPrm 14 8 29 76 16 10 38 5
        hnn14 hnQ0 hprmF gA0 gH0
        s.output.m s.output.a (s.output.h ch)
        hrowsA_eq hgrA_eq hggA_eq hrowsH_eq hgrH_eq hggH_eq
        treeM treeA treeH nF0 true logup0 cur1 hcur1Key G
        hSumA hSumH hTreeM.2 hTreeA.2 hTreeH.2 hfsLenC hOutOk
      dsimp only at hOpenRun
      have hplC : proveLoop P.H C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
          ((cfgAlgsRC lrV2 P).outSlot s) before.owner.sourceSeal.prepared .outC bga.1 bga.2.1 bga.2.2 8 0
          (slotStart head before.owner.pairs before.joint.census) = .ok (slots, cur1) := by
        rw [proveLoop_outc_cfgEq, hPH]; exact hpl
      have hOwnedOut := ownedOutcSlots_ok_gen P.H C.output ((cfgAlgsRC lrV2 P).outRoots s)
        ((cfgAlgsRC lrV2 P).outSlot s) before.owner.sourceSeal.prepared before.owner.pairs
        before.joint.census before.transcript head ch rfl slots cur1 hHeadEq hbad hOns hplC
      have hOutStep := ownedOutc_step_gen P.H C.output ((cfgAlgsRC lrV2 P).outRoots s)
        ((cfgAlgsRC lrV2 P).outOpen s) ((cfgAlgsRC lrV2 P).outSlot s) before head slots cur1
        hHeadEq hOwnedOut hjOutSlots
      have hOpenMAH : OwnedEndpoints.openM_A_H ((cfgAlgsRC lrV2 P).outOpen s) (C.output.checkOpening P.H)
          (C.output.maskVerify P.H) (C.output.pcsVerify P.H) head C.output.lay.nFunctionals true
          C.output.lay.logupSumClaim cur1 =
          (do
            let _ ← checkOpeningExec P.H gA0 shdP_stgPrm.logCols cur1.acc.claims.a mR.2
            let _ ← checkOpeningExec P.H gH0 shdP_stgPrm.logCols (cur1.acc.claims.h ++ [logup0]) aR.2
            .ok ⟨mR.1, aR.1, hR'.1, mR.2, aR.2, hR'.2⟩) := by
        have h1 := openMAH_step_gen ((cfgAlgsRC lrV2 P).outOpen s) (C.output.checkOpening P.H)
          (C.output.maskVerify P.H) (C.output.pcsVerify P.H) head C.output.lay.nFunctionals true
          C.output.lay.logupSumClaim cur1 mR.1 mR.2 aR.1 aR.2 hR'.1 hR'.2
          (by rw [← hOutEq]; exact hfsLen) (by rw [hOutNil]; rfl) hDm hmVer hDa haVer hDh hhVer
        have hChkA : C.output.checkOpening P.H .a cur1.acc.claims.a mR.2 =
            checkOpeningExec P.H gA0 shdP_stgPrm.logCols cur1.acc.claims.a mR.2 := by
          rw [hgA0]; dsimp only [C]; exact outVR_checkOpening_a P P.H _ _
        have hChkH : C.output.checkOpening P.H .h (cur1.acc.claims.h ++ [C.output.lay.logupSumClaim]) aR.2 =
            checkOpeningExec P.H gH0 shdP_stgPrm.logCols (cur1.acc.claims.h ++ [logup0]) aR.2 := by
          rw [hgH0, hlogup0]; dsimp only [C]; exact outVR_checkOpening_h P P.H _ _
        rw [hChkA, hChkH] at h1
        exact h1
      have hResSlots : res =
          (jOutcOpenEndProg Lq hL20 cs C s before treeA treeH treeM wireStart ch head
            (some (slots, cur1)) cur1.tr).run G :=
        jOutcFixedProg_run_step Lq hL20 cs C s before wireStart G treeA treeM ch tCh hAM true
          (by rw [hReadyCond, hbad]; rfl) (treeH, head, some (slots, cur1), cur1.tr) (by rw [hSlotsRun, hLoopEq])
      rw [hOutStep, hOpenMAH] at hStep
      rw [← hPH] at hOpenRun
      rcases mkOpaque (checkOpeningExec P.H gA0 shdP_stgPrm.logCols cur1.acc.claims.a mR.2) with ⟨rChkA, hcA⟩
      cases rChkA with
      | error eA =>
        rw [← hcA] at hOpenRun hStep; dsimp only at hOpenRun
        rw [hgA0, hgH0, hnF0, hlogup0] at hOpenRun
        dsimp only [Bind.bind, Except.bind, Except.map, Except.mapError] at hStep
        subst hStep
        rw [hResSlots]
        exact jOutcOpenEndProg_run_noneMAH Lq hL20 cs C s before treeA treeH treeM wireStart ch head slots cur1
          cur1.tr G hOpenRun
      | ok uA =>
        cases uA
        rw [← hcA] at hOpenRun hStep
        dsimp only at hOpenRun
        rcases mkOpaque (checkOpeningExec P.H gH0 shdP_stgPrm.logCols (cur1.acc.claims.h ++ [logup0]) aR.2) with ⟨rChkH, hcH⟩
        cases rChkH with
        | error eH =>
          rw [← hcH] at hOpenRun hStep; dsimp only at hOpenRun
          rw [hgA0, hgH0, hnF0, hlogup0] at hOpenRun
          dsimp only [Bind.bind, Except.bind, Except.map, Except.mapError] at hStep
          subst hStep
          rw [hResSlots]
          exact jOutcOpenEndProg_run_noneMAH Lq hL20 cs C s before treeA treeH treeM wireStart ch head slots cur1
            cur1.tr G hOpenRun
        | ok uH =>
          cases uH
          rw [← hcH] at hOpenRun hStep; dsimp only at hOpenRun
          rw [hgA0, hgH0, hnF0, hlogup0] at hOpenRun
          let opened : OwnedEndpoints.Opened := ⟨mR.1, aR.1, hR'.1, mR.2, aR.2, hR'.2⟩
          have hOpenRun' : (openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
              (QLOutC.geoA C.output) (QLOutC.geoH C.output) s.output.m s.output.a (s.output.h ch)
              treeM treeA treeH C.output.lay.nFunctionals true C.output.lay.logupSumClaim true cur1).run G =
              (some opened, hR'.2) := hOpenRun
          let seg : StageSeg := ⟨none, opened.core head slots, []⟩
          have hOutOk : OwnedEndpoints.outc P.H C.output ((cfgAlgsRC lrV2 P).outRoots s)
              ((cfgAlgsRC lrV2 P).outOpen s) ((cfgAlgsRC lrV2 P).outSlot s) before =
              .ok (seg, cur1.pairs, cur1.census, hR'.2) := by
            rw [hOutStep, hOpenMAH, ← hcA, ← hcH]
            dsimp only [Bind.bind, Except.bind]
            rw [hInpNil]; rfl
          -- Local census & pair counts from `outc_local_props`
          have hLocal := outc_local_props P.H C.output ((cfgAlgsRC lrV2 P).outRoots s)
            ((cfgAlgsRC lrV2 P).outOpen s) ((cfgAlgsRC lrV2 P).outSlot s)
            (fun r fs' m t t' h => by
              rw [← hOutEq, outVR_maskVerify] at h
              exact KeyRJ.maskFieldR_key lrV2 P.H P.stageTag 8 r fs' m t t' h)
            (fun cm r cl o t t' h => by
              rw [← hOutEq] at h
              cases cm <;> exact KeyRJ.pcsAtR_key lrV2 P.H P.stageTag _ _ _ r _ cl o t t' h)
            before seg cur1.pairs cur1.census hR'.2 (by rw [hr.prepared]; exact hr.pairsAgrees)
            hr.censusLen hr.censusInv hOutOk
          have hPairsNext : cur1.pairs.next = sites := by
            have h1 := hLocal.2.2.1
            have h2 := hr.pairsCount
            rw [h2, hOns] at h1
            have h4 : OwnedSchedule.scheduledSlotTakes jOutcSel 8 0 = 1 := by decide
            rw [h4] at h1
            exact h1
          have hCensusLen : cur1.census.length = sites := by rw [← hLocal.2.1, hPairsNext]
          have hCensusInv : CensusInv cur1.census := hLocal.2.2.2.1
          have hhRKey : hR'.2.key = JTrTag.stage.key := hLocal.2.2.2.2.trans htrKey
          obtain ⟨hFinC, hProjW⟩ := RunReadyInv.finishCensus_and_projectWide_total
            cur1.pairs cur1.census hPairsNext hCensusLen hCensusInv
          -- Shape, joint tower attachment, and encoding all succeed via `out_outOk_extractR`!
          obtain ⟨hVal, proof, afterTower, bytes, hAtt, hEnc⟩ :=
            out_outOk_extractR lrV2 P t0 s before hr hData hJCoins hCT hJTC hSrc seg cur1.pairs cur1.census hR'.2 hOutOk
          have hValS := hVal
          rw [outInstanceVR_eq] at hValS
          have hEncS := hEnc
          rw [outInstanceVR_eq] at hEncS
          rw [hOutEq] at hVal hEnc
          have hProd : produceJointTowerR lrV2 (liftH G) jV2TowerTags
              (InstalledProducer.attachmentCfg jJointOpeningTranscript 21)
              before.owner.sourceSeal.source (cur1.census.map WideExec.projectSite) hR'.2 s.joint.switch =
              some (proof, afterTower) := by
            have h1 := (attach_iff_produceR lrV2 P s before.owner.sourceSeal.source
              (cur1.census.map WideExec.projectSite) hR'.2 (proof, afterTower)).mp hAtt
            rw [← hPH, ← hTtags, ← hJkey]; exact h1
          have hTowProgRun : (jointTowerFixedProg Lq hL20 cs before.owner.sourceSeal.source
              (cur1.census.map WideExec.projectSite) hR'.2 s.joint.switch).run G = (proof, afterTower) :=
            jointTowerFixedProg_run Lq hL20 cs before.owner.sourceSeal.source
              (cur1.census.map WideExec.projectSite) hR'.2 s.joint.switch hhRKey
              (fun c hc => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc; exact projectSite_terms_len x)
              (projectSite_points_le64 cur1.census hCensusInv)
              hSaltJW2 hSaltJW3 hSaltJW4 hSaltJBase G proof afterTower hProd
          have hAfterKey : afterTower.key = JTrTag.stage.key := by
            have hAtt' := hAtt
            unfold attachVerifiedR at hAtt'
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hAtt'
            obtain ⟨bytes', _, ended, hJV, he⟩ := hAtt'
            simp only [Option.some.injEq, Prod.mk.injEq] at he
            rw [← he.2]
            exact (KeyRJ.jointVerifyXR_key lrV2 P.H P.towerTags _ hR'.2 ended _ _ bytes' hJV).trans hhRKey
          have hEncPure := encodeInstalledJOut_ok_eq_pure P.H P.stageTag
            (OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) OutWire.shield3bOutJointGeo
            seg proof before.binding (posTag P.H before.transcript) (posTag P.H afterTower) bytes hEnc
          rw [hPH, ← hws] at hEncPure
          -- Evaluate `writeJOutFrameR` on RHS
          have hchkOut : ¬ (before.cursor ≠ .outC ∨ before.root ≠ some before.owner.sourceSeal.root) := by
            push Not; exact ⟨hr.cursor, by simpa using hr.root⟩
          have hWriteOk : writeJOutFrameR lrV2 P.H P.stageTag
              (OutWire.jOutStageGeom (shieldConfigR lrV2 P).output.pub (shieldConfigR lrV2 P).output.geo.bLogN
                (shieldConfigR lrV2 P).output.blk) OutWire.shield3bOutJointGeo
              WideExec.projectWide (attachVerifiedR lrV2 (cfgAlgsRC lrV2 P) P.H P.towerTags P.jointKey 21 s)
              before seg cur1.pairs cur1.census hR'.2 =
              .ok ⟨⟨hR'.2, cur1.census, cur1.census.map WideExec.projectSite, proof, afterTower⟩,
                bytes, stateAfter before .done cur1.pairs cur1.census afterTower⟩ := by
            unfold writeJOutFrameR
            rw [ite_eq_right hchkOut, hValS]
            dsimp only [Bind.bind, Except.bind]
            have hFinJ : Bookends.finishJoint WideExec.projectWide
                (attachVerifiedR lrV2 (cfgAlgsRC lrV2 P) P.H P.towerTags P.jointKey 21 s)
                before.owner.sourceSeal.source cur1.pairs cur1.census hR'.2 =
                some ⟨hR'.2, cur1.census, cur1.census.map WideExec.projectSite, proof, afterTower⟩ := by
              unfold Bookends.finishJoint; rw [hFinC]; dsimp only [Bind.bind, Option.bind]
              rw [hProjW]; dsimp only [Bind.bind, Option.bind]; rw [hAtt]
            rw [hFinJ]; dsimp only; rw [hEncS]
          dsimp only [Bind.bind, Except.bind] at hStep
          rw [hInpNil] at hStep
          simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          change Except.mapError (fun _ => ())
              (Except.map (fun o => (o.state, o.frame))
                (writeJOutFrameR lrV2 P.H P.stageTag
                  (OutWire.jOutStageGeom (shieldConfigR lrV2 P).output.pub (shieldConfigR lrV2 P).output.geo.bLogN
                    (shieldConfigR lrV2 P).output.blk)
                  OutWire.shield3bOutJointGeo WideExec.projectWide
                  (attachVerifiedR lrV2 (cfgAlgsRC lrV2 P) P.H P.towerTags P.jointKey 21 s) before seg cur1.pairs
                  cur1.census hR'.2)) = r at hStep
          rw [hWriteOk] at hStep
          dsimp only [Except.map, Except.mapError] at hStep
          subst hStep
          -- Evaluate `jOutcOpenEndProg` on LHS
          rw [hResSlots]; unfold jOutcOpenEndProg; dsimp only
          rw [hFinC]; dsimp only; rw [hProjW]; dsimp only [Option.getD_some, Option.isSome_some]
          rw [PProg.run_andThen, hOpenRun', PProg.run_andThen, hTowProgRun,
            PProg.run_andThen, posTagKeyed_run Lq (by omega) JTrTag.stage.key afterTower hAfterKey G]
          dsimp only [PProg.run]
          unfold jOutcAssemble; dsimp only
          have hCond : before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root ∧
              cur1.acc.claims.inp.isEmpty = true := ⟨hr.cursor, by simpa using hr.root, by rw [hInpNil]; rfl⟩
          rw [ite_eq_left hCond, hVal]; dsimp only
          rw [hFinC]; dsimp only; rw [hProjW]; dsimp only
          dsimp only [seg] at hEncPure
          rw [hEncPure]; rfl

/-- Exact `.run` of `jOutcFixedProg` at S's objects against `planStepR lrV2 (shieldPlanRC lrV2 P) .outC`:
agrees on BOTH `.ok` and `.error ()` for every oracle `G`. -/
theorem jOutcFixedProg_run {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (dBase : ShieldSample.Draws) (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (before : WireRun.RunState Committed) (wireStart : Dig)
    (hr : StateReady (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).prepared
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).unusedJoint
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .outC before)
    (hws : wireStart = posTag (liftH G) before.transcript)
    (hCT : CensusTrueJ (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) before.joint.census)
    (hSrc : jointCommitR lrV2 (dInstS Lq hL20 R cfg tok v G cs).H (dInstS Lq hL20 R cfg tok v G cs).towerTags
        (dInstS Lq hL20 R cfg tok v G cs).jointKey 21
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).joint
        ((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).prepared.filled
          (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).unusedJoint) =
        some before.owner.sourceSeal.source) :
    let P := dInstS Lq hL20 R cfg tok v G cs
    let C := shieldConfigR lrV2 P
    let s := dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
    let res := (jOutcFixedProg Lq hL20 cs C s true before wireStart).run G
    ∀ r, planStepR lrV2 (shieldPlanRC lrV2 P) .outC s before = r →
      match r with
      | .ok (after, frame) => res.1 = some (after, frame, posTag (liftH G) after.transcript)
      | .error () => res.1 = none := by
  have hSalts := dSampleS_salts_exact Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
  exact jOutcFixedProg_run_core Lq hL20 (dInstS Lq hL20 R cfg tok v G cs)
    (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
    (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) G cs before wireStart
    rfl cfg.hkeys.stageTag cfg.hkeys.towerTags cfg.hkeys.jointKey
    ((dT0R_key Lq R cfg G _).trans cfg.hkeys.key)
    (honestOutDataR_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
    (honestOutDetR_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs _)
    (dSampleS_jointCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
    (dSampleS_jointTowerCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
    hSalts.2.2.2.2.2.2.2.2.2.2.2.1 hSalts.2.2.2.2.2.2.2.2.2.2.2.2.1 hSalts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hSalts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSalts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hSalts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSalts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hr hws hCT hSrc

end OutcRun

/-! ## 6. Owned Non-Vacuity Fixture & Discriminating Failure Control -/

section NonVac

theorem b1StageRun_fixture :
    ResIndepH (PProg.ret (0 : ℕ) : PProg (QB (2 ^ 20)) Dig ℕ) ∧
    (∀ P : ShieldInstance, StgSame ((shieldConfigR lrV2 P).middle ⟨0, by decide⟩) cBlkP) ∧
    (∀ P s st, runBlkSteps P s 0 0 (by decide) st = .ok (st, [])) ∧
    (∀ {rJ : JJointFirstRung} {tJ : JJointTailChain}
        {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
        (cs : JFullSaltedCoins rJ tJ rB tB)
        C bad s k before wireStart G,
      ((jBlkFixedProg (2 ^ 20) le_rfl cs C bad s k false before wireStart).run G).1 = none) ∧
    (∀ {rJ : JJointFirstRung} {tJ : JJointTailChain}
        {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
        (cs : JFullSaltedCoins rJ tJ rB tB)
        C s before wireStart G,
      ((jOutcFixedProg (2 ^ 20) le_rfl cs C s false before wireStart).run G).1 = none) :=
  ⟨resIndepH_ret 0, fun P => shieldConfigR_blk_stgSame P ⟨0, by decide⟩,
   fun _ _ _ => rfl,
   fun cs C bad s k before wireStart G => jBlkFixedProg_run_inactive (2 ^ 20) le_rfl cs C bad s k before wireStart G,
   fun cs C s before wireStart G => jOutcFixedProg_run_inactive (2 ^ 20) le_rfl cs C s before wireStart G⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin blocks
  premises k := k = ⟨0, by decide⟩
  honestAccepts k :=
    ResIndepH (PProg.ret k.val : PProg (QB (2 ^ 20)) Dig ℕ) ∧
    (∀ P s st, runBlkSteps P s k.val 0 (by have := k.isLt; omega) st = .ok (st, [])) ∧
    (∀ P : ShieldInstance, StgSame ((shieldConfigR lrV2 P).middle k) cBlkP) ∧
    (∀ {rJ : JJointFirstRung} {tJ : JJointTailChain}
        {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
        (cs : JFullSaltedCoins rJ tJ rB tB)
        C bad s before wireStart G,
      ((jBlkFixedProg (2 ^ 20) le_rfl cs C bad s k false before wireStart).run G).1 = none) ∧
    (∀ {rJ : JJointFirstRung} {tJ : JJointTailChain}
        {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
        (cs : JFullSaltedCoins rJ tJ rB tB)
        C s before wireStart G,
      ((jOutcFixedProg (2 ^ 20) le_rfl cs C s false before wireStart).run G).1 = none) ∧
    k.val ≠ 25

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨⟨0, by decide⟩, rfl, b1StageRun_fixture.1, b1StageRun_fixture.2.2.1, b1StageRun_fixture.2.1,
    fun cs C bad s before wireStart G => b1StageRun_fixture.2.2.2.1 cs C bad s ⟨0, by decide⟩ before wireStart G,
    fun cs C s before wireStart G => b1StageRun_fixture.2.2.2.2 cs C s before wireStart G,
    by decide⟩

theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts ⟨25, by decide⟩ :=
  fun h => h.2.2.2.2.2 rfl

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1StageRun
