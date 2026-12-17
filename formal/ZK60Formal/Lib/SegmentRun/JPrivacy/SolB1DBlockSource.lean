/-
Actual immutable committed source through the original fixed-answer stage programs.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DClaimsWeights

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DBlockSource

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest
open ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.ProtocolClassify
open ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (NativeConfig NativeSample)
open ProverTower (Committed)
open ProverCommit (OracleData)
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotsFixedProg encodeInJPure encodeBlockJPure)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (mkStartState)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cBlkP)
open private jIncFixedProgGen_res_eq jBlkFixedProgGen_res_eq jBlkEndProg_res_eq
  from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSourceRun (input_assemble_owner block_assemble_owner)

open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows sourceRowsOk sourceRowsOkWith)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape unionWitness)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (gB)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg blkBgaU)
open private blkG_geom_ok from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerShape

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The ORIGINAL union guards at an ABSTRACT first geometry. -/
theorem blockSource_union_shape (G : ZK60.B6b.TowerExec.FirstGeo) (a h : SourceRows)
    (hg : G.a.role = .a ∧ G.h.role = .h ∧ G.a.width = G.h.width ∧ G.a.pads = G.h.pads ∧
      G.a.checks = G.h.checks ∧ G.a.codeLog = G.h.codeLog)
    (ha : sourceRowsOk G.a a = true) (hh : sourceRowsOkWith G.h G.uWords h = true) :
    unionWitness G a h = some ⟨a.data ++ h.data,a.pads ++ h.pads,h.u⟩ := by
  unfold unionWitness
  simp only [Bind.bind,guard,hg,ha,hh,and_self,↓reduceIte,Option.pure_def,Option.bind_some]

/-- The ORIGINAL logical union, with ALL original shape and source predicates retained. -/
theorem blockSource_union (a h : SourceRows) (ha : sourceRowsOk gB.a a = true)
    (hh : sourceRowsOkWith gB.h gB.uWords h = true) :
    unionWitness gB a h = some ⟨a.data ++ h.data,a.pads ++ h.pads,h.u⟩ := by
  have hbg := blkG_geom_ok
  dsimp only at hbg
  exact blockSource_union_shape gB a h
    ⟨hbg.1,hbg.2.1,hbg.2.2.1,hbg.2.2.2.1,hbg.2.2.2.2.1,hbg.2.2.2.2.2.1⟩ ha hh

/-- Pure rows in the ORIGINAL compact A-then-H order, with the SAME full H-owned U witness. -/
def blockSourceRows (ms : NativeWiring.NativeBlockSample) (bga : Fp2 × Fp2 × Fp2) : SourceRows :=
  ⟨(BlockSources.packedWords ms.a ++ BlockSources.packedWords (ms.h bga)).map Fp2.fromBase,
    (ms.aPads ++ ms.hPads).map Fp2.fromBase,ms.firstU⟩

/-- Abstract native sample normalization, before applying any concrete installed sample. -/
theorem blockSource_packed_rows (ms : NativeWiring.NativeBlockSample) (bga : Fp2 × Fp2 × Fp2)
    (ha : BlockSources.packSource BlockSources.shieldA ms.a = some (BlockSources.packedWords ms.a))
    (hh : BlockSources.packSource BlockSources.shieldH (ms.h bga) = some (BlockSources.packedWords (ms.h bga))) :
    (⟨(blkSrcA ms).data ++ (blkSrcH ms bga).data,(blkSrcA ms).pads ++ (blkSrcH ms bga).pads,
      (blkSrcH ms bga).u⟩ : SourceRows) = blockSourceRows ms bga := by
  unfold blkSrcA blkSrcH blockSourceRows
  rw [ha,hh]
  simp only [Option.getD_some]
  rw [List.map_append,List.map_append]

/-- Exact public challenge pin: the SAME native block H draw as the current block parameter reader. -/
theorem blockSource_bga (u : ℕ → Dig) (k : Fin blocks) : blkBgaU u k = ZkSDBDat.blkBgaAt u k := rfl

/-- The actual block mask tree has the ORIGINAL fixed depth. The named theorem keeps transports typed opaquely. -/
theorem blockSource_mask_depth (k : Fin blocks) : jTreeDepth (.inl (.segM (blkSeg k))) = 12 := rfl

/-- Conclusion predicate for the ENTIRE ORIGINAL parent-to-end cut, retaining all internally computed prefixes. -/
noncomputable def blockSourceParentOk {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) : Prop :=
    let rAM := (jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base
    let rH := (jBlkDrawHProg L hL cs tidH s k rAM.2.1.root rAM.2.2.getRoot rAM.1).res H u
      (base + jBlkCommitAMLen tidA tidM)
    let act := active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
      (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
      (BlockSources.packSource BlockSources.shieldH ((s.middle k).h rH.1)).isSome && !bad k rH.1
    let body := (jBlkBodyProg L hL C s k before act rH.1 (cast (congrArg MerkleLevels hdM) rAM.2.2) rH.2.2).res H u
      (base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH)
    (jBlkFixedProgGen L hL cs tidA tidM tidH hdM C bad s k active before ws).res H u base =
      (jBlkEndProg L hL cs C s k act before ws ⟨blkSrcA (s.middle k),rAM.2.1⟩
        ⟨blkSrcH (s.middle k) rH.1,rH.2.1⟩ rAM.2.2.getRoot body.1 body.2.1 body.2.2).res H u
          (base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH + 1373)

/-- EXACT ORIGINAL parent-to-end fixed-answer execution. All prefix/body equalities are constructed internally.
Opaque tree IDs prevent accidental evaluation of commitment arrays while proving the cut. -/
theorem blockSource_parent {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    blockSourceParentOk hL cs tidA tidM tidH hdM C bad s k active before ws H u base := by
  unfold blockSourceParentOk
  generalize hAM : (jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base = rAM
  simp only []
  generalize hH : (jBlkDrawHProg L hL cs tidH s k rAM.2.1.root rAM.2.2.getRoot rAM.1).res H u
    (base + jBlkCommitAMLen tidA tidM) = rH
  generalize hact : (active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
    (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
    (BlockSources.packSource BlockSources.shieldH ((s.middle k).h rH.1)).isSome && !bad k rH.1) = act
  generalize hbody : (jBlkBodyProg L hL C s k before act rH.1
    (cast (congrArg MerkleLevels hdM) rAM.2.2) rH.2.2).res H u
    (base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH) = body
  exact jBlkFixedProgGen_res_eq hL cs tidA tidM tidH hdM C bad hStg s k active before ws H u base
    rAM hAM.symm rH hH.symm act hact.symm body hbody.symm

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic dInstStatic verdictOf jInBase jBlkBase)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (packedWords packSource shieldA shieldH)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays (towerArrayBlock)

/-- One-sided sampler normal form for the SAME ORIGINAL block rows. -/
theorem blockSource_sample_rows {Hdr PB Theta : Type}
    {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2) :
    blockSourceRows ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k) bga =
      towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga := rfl

/-- The SAME ORIGINAL union source at EVERY admissible input/full coin and EVERY H draw is the sampled block source.
Original pack and source validity checks are discharged by the existing static sampler invariant. -/
theorem blockSource_sample {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2) :
    let ms := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k
    unionWitness gB (blkSrcA ms) (blkSrcH ms bga) = some (towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga) := by
  intro ms
  have hi := B1ShapeIndep.dSampleStatic_invariants L hL R hR hW hIn hOut cfg dBase x cs
  have hu := blockSource_union (blkSrcA ms) (blkSrcH ms bga) (hi.blkSrcAOk k) (hi.blkSrcHOk k bga)
  obtain ⟨hA,hH⟩ := SolB1DTowerArrays.towerArray_block_packs hR hW hIn hOut cfg dBase x cs k bga
  have hf := blockSource_packed_rows ms bga hA hH
  have hn := blockSource_sample_rows hR hW hIn hOut cfg dBase x cs k bga
  exact hu.trans (congrArg some (hf.trans hn))

/-- ORIGINAL first preprocessing at the native A/H committed rows has precisely the sampled union source,
for arbitrary emitted oracle metadata, claims and batch draws. -/
theorem blockSource_prep {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2) (odA odH : OracleData) (claims : BlockSrc) (ws : List Fp2) :
    let ms := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k
    (B1TowerBlk.blkPrepTuple gB (unionShape gB) ⟨blkSrcA ms,odA⟩ ⟨blkSrcH ms bga,odH⟩ claims ws).1 =
      towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga := by
  intro ms
  have hs := blockSource_sample hL hR hW hIn hOut cfg dBase x cs k bga
  unfold B1TowerBlk.blkPrepTuple
  dsimp only
  rw [hs,Option.getD_some]

/-- H carries the SAME original full U witness; A contributes no U slice to this union. -/
theorem blockSource_u (ms : NativeWiring.NativeBlockSample) (bga : Fp2 × Fp2 × Fp2) :
    (blkSrcH ms bga).u = ms.firstU := rfl

/-- The ORIGINAL first block fold's conclusion at an abstract source; this is not a model premise. -/
def blockSourceSwitchOk {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (source : SourceRows) (coins : ProverTower.TowerCoins)
    (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (fresh : List Fp2)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) : Prop :=
  let rows := ((B1TowerBlk.blockTowerFoldW2Prog L hL cs tid gB IdealL1DrawsBridge.jBlockSrcShp source coeff
    target sum eps tr coins).res H u base).2.1
  sourceRowsOk IdealL1DrawsBridge.jBlockW2Shp rows = true ∧ rows.u = fresh

/-- The native logical block shape is exactly the existing installed source shape. -/
theorem blockSource_logical : unionShape gB = IdealL1DrawsBridge.jBlockSrcShp := rfl

/-- The ORIGINAL block FoldW2 at its SAME native preprocessing source has original validity and SAME fresh U. -/
theorem blockSource_sample_switch {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2) (odA odH : OracleData) (claims : BlockSrc) (ws : List Fp2)
    (tid : JTreeId) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    let sample := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    blockSourceSwitchOk hL cs tid
      (B1TowerBlk.blkPrepTuple gB (unionShape gB) ⟨blkSrcA (sample.middle k),odA⟩
        ⟨blkSrcH (sample.middle k) bga,odH⟩ claims ws).1 (sample.middle k).tower coeff target sum eps tr
      (SolB1DTowerCoins.towerCoinsU (IdealL1DrawsBridge.headLaterCoins (tB k) (cs.1.1.2.2 k).2.2.2)) H u base := by
  intro sample
  have he := blockSource_prep hL hR hW hIn hOut cfg dBase x cs k bga odA odH claims ws
  dsimp only at he
  have hk := SolB1DTowerArrays.towerArray_block_stage hR hW hIn hOut cfg dBase hL x cs k bga tid
    coeff target sum eps tr H u base
  change blockSourceSwitchOk hL cs tid (towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga)
    (sample.middle k).tower coeff target sum eps tr
    (SolB1DTowerCoins.towerCoinsU (IdealL1DrawsBridge.headLaterCoins (tB k) (cs.1.1.2.2 k).2.2.2)) H u base at hk
  exact (congrArg (fun source : SourceRows => blockSourceSwitchOk hL cs tid source (sample.middle k).tower
    coeff target sum eps tr (SolB1DTowerCoins.towerCoinsU (IdealL1DrawsBridge.headLaterCoins (tB k) (cs.1.1.2.2 k).2.2.2))
    H u base) he).mpr hk

/-- Conclusion predicate at the SAME ORIGINAL A/M and H prefix executions, without supplied source equalities. -/
noncomputable def blockSourceNativeOk {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (vd : ℕ) (k : Fin blocks) (before : WireRun.RunState Committed) (H : QB L → Dig) (u : ℕ → Dig) : Prop :=
  let C := LeafRuleRun.shieldConfigR LeafRuleExec.lrV2 (dInstStatic cfg vd)
  let sample := dSampleStatic R hR hW hIn hOut cfg dBase x cs
  let base := jBlkBase + jBlkLen * k.val
  let rAM := (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) C sample k before).res H u base
  let rH := (jBlkDrawHProg L hL cs (.inr (.blkH k)) sample k rAM.2.1.root rAM.2.2.getRoot rAM.1).res H u
    (base + jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k))))
  let ca : Committed := ⟨blkSrcA (sample.middle k),rAM.2.1⟩
  let ch : Committed := ⟨blkSrcH (sample.middle k) rH.1,rH.2.1⟩
  rH.1 = ZkSDBDat.blkBgaAt u k ∧
    unionWitness gB ca.source ch.source = some (towerArrayBlock hR hW hIn hOut cfg dBase x cs k (ZkSDBDat.blkBgaAt u k)) ∧
    ch.source.u = (sample.middle k).firstU ∧
    (∀ (claims : BlockSrc) (ws : List Fp2),
      (B1TowerBlk.blkPrepTuple gB (unionShape gB) ca ch claims ws).1 =
        towerArrayBlock hR hW hIn hOut cfg dBase x cs k (ZkSDBDat.blkBgaAt u k) ∧
      ∀ (tid : JTreeId) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (foldBase : ℕ),
        blockSourceSwitchOk hL cs tid (B1TowerBlk.blkPrepTuple gB (unionShape gB) ca ch claims ws).1
          (sample.middle k).tower coeff target sum eps tr
          (SolB1DTowerCoins.towerCoinsU (IdealL1DrawsBridge.headLaterCoins (tB k) (cs.1.1.2.2 k).2.2.2)) H u foldBase) ∧
    ∀ (active : Bool) (ws : Dig), blockSourceParentOk hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k)))
      (.inr (.blkH k)) (blockSource_mask_depth k) C (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) sample k active before ws H u base

/-- ALL26 native block tower argument sources equal their SAME sampled union, at the CURRENT public H draws.
A/H pack/source predicates and the whole prefix's challenge pin are discharged internally. -/
theorem blockSource_native {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (vd : ℕ) (k : Fin blocks) (before : WireRun.RunState Committed) (H : QB L → Dig) (u : ℕ → Dig) :
    blockSourceNativeOk hL hR hW hIn hOut cfg dBase x cs vd k before H u := by
  unfold blockSourceNativeOk
  intro C sample base
  generalize hAM : (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) C sample k before).res H u base = rAM
  simp only []
  generalize hH : (jBlkDrawHProg L hL cs (.inr (.blkH k)) sample k rAM.2.1.root rAM.2.2.getRoot rAM.1).res H u
    (base + jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k)))) = rH
  have hb0 : rH.1 = blkBgaU u k := (congrArg Prod.fst hH).symm.trans
    (ZkSD2Stg.jBlkDrawHProg_res_bga hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) sample k
      rAM.2.1.root rAM.2.2.getRoot rAM.1 H u base)
  have hb := hb0.trans (blockSource_bga u k)
  have hn := congrArg (fun bga => towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga) hb
  refine ⟨hb,?_,blockSource_u (sample.middle k) rH.1,?_,?_⟩
  · exact (blockSource_sample hL hR hW hIn hOut cfg dBase x cs k rH.1).trans (congrArg some hn)
  · intro claims ws
    refine ⟨(blockSource_prep hL hR hW hIn hOut cfg dBase x cs k rH.1 rAM.2.1 rH.2.1 claims ws).trans hn,?_⟩
    intro tid coeff target sum eps tr foldBase
    exact blockSource_sample_switch hL hR hW hIn hOut cfg dBase x cs k rH.1 rAM.2.1 rH.2.1 claims ws
      tid coeff target sum eps tr H u foldBase
  · intro active ws
    exact blockSource_parent hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) (blockSource_mask_depth k) C
      (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) (B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd))
      sample k active before ws H u base

open private wantMask from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-- Removing ONLY H's full U witness makes the SAME ORIGINAL union refuse, regardless of all other source fields. -/
theorem blockSource_bad_u (a h : SourceRows) : unionWitness gB a {h with u := []} = none := by
  have hb : sourceRowsOkWith gB.h gB.uWords {h with u := []} = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have hl := (B1TowerShape.sourceWell_of_ok ht).uLen
    have hp : 0 < (if wantMask gB.h then gB.uWords + gB.h.pads else 0) := by decide +kernel
    change 0 = (if wantMask gB.h then gB.uWords + gB.h.pads else 0) at hl
    omega
  unfold unionWitness
  simp only [hb,Bool.false_eq_true,and_false,guard,↓reduceIte,Bind.bind,Option.bind_none,failure]
  split_ifs <;> rfl

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX)

/-- The actual admitted S sample realizes the ORIGINAL A/H prefix and native union identities at EVERY
full installed coin, public answer vector, verdict and block state. Original missing-U refusal is included. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) (cs : JFullSaltedCoins rJ tJ rB tB)
    (vd : ℕ) (k : Fin blocks) (before : WireRun.RunState Committed) (H : QB (2^20) → Dig) (u : ℕ → Dig),
      blockSourceNativeOk le_rfl admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
        (jDeployedConfigS admRunS) dBase x cs vd k before H u) ∧
    ∀ a h : SourceRows, unionWitness gB a {h with u := []} = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨admX,rfl,(fun dBase _rJ _tJ _rB _tB cs vd k before H u => blockSource_native le_rfl admRunS_shieldU1
    admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase admX cs vd k before H u),
    blockSource_bad_u⟩

/-- This failure is the SAME original union and same real geometry, after changing only the U field. -/
theorem nonVacuity_discriminates (a h : SourceRows) : unionWitness gB a {h with u := []} = none :=
  blockSource_bad_u a h

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DBlockSource
