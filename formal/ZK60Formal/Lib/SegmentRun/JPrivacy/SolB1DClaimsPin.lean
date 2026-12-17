/-
Original compact source inputs pinned to the SAME accepted block and its native prefix.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTowerBytes

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsPin

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.Circuit (GF)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (NativeConfig NativeSample)
open ProverTower (Committed)
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (d2At goodAt l2Fix)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic dInstStatic mkStartState jInBase jBlkBase jOutBase)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs
  (proofRetainedL1 proofCoins inputViewProof outputViewProof blockViewProof)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm verdict_asAdm StagesOk)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (incEndAt outEndAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (headAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg incChU incB0)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outChU outB0)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg blkBgaU blkB0)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsRead (claimsReadLoop)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkFixedProg jBlkLen jBlkChainFixedProg jBlkBodyProg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSourceRun (sourceCustody)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMidCode (middleMaskTree)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams
  (astJointRung astJointTail astBlkRung astBlkTail astJoint_coins_eq astBlk_coins_eq astQs)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jInOpenBase jOutOpenBase)

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsRead
  (claimsReadLoop claims_input_prefix claims_output_prefix claims_block_body claims_block_stage_cut claims_opening_map)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock (openingInput)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims)
open ZK60.B6b.TowerExec (BlockSrc canon)

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt
  (ClaimsSourceData claimsRetainedBlock claimsRetainedSource claimsSourceOf)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg
  (JStageOut jBlkFixedProgGen jBlkCommitAMProg jBlkCommitAMLen jBlkDrawHProg jBlkDrawHLen jBlkEndProg jBlkAssemble)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk (blockTowerFixedProg blkTowerLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JTreeId jTreeDepth)
open private jBlkEndProg_res_eq from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Data returned by the SAME original body and openingInput. No proof or desired equality is stored. -/
structure ClaimsPinData where
  sps : List SlotProof
  cur : SlotCursor
  mask : Block.MaskOpening
  tr : Tr
  data : ClaimsSourceData

/-- Original end assembly with an explicit ORIGINAL opening-input source, native tower and final tag. -/
noncomputable def claimsPinEndAt {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (k : Fin blocks) (act : Bool)
    (before : WireRun.RunState Committed) (ws : Dig) (a h : Committed) (mRoot : Dig)
    (p : ClaimsPinData) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) : JStageOut :=
  let tow := (blockTowerFixedProg L hL cs k a h p.data.1 p.tr (s.middle k).tower).res H u base
  let tag := (posTagKeyed L (by omega) JTrTag.stage.key tow.2).res H u (base+blkTowerLen k)
  jBlkAssemble C k act before ws tag a.oracle.root h.oracle.root mRoot
    (some (p.sps,p.cur)) p.mask tow.1 tow.2

/-- The ORIGINAL end calls the compact tower on EXACTLY data.1 from its SAME successful openingInput. -/
theorem claimsPin_end {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (k : Fin blocks) (act : Bool)
    (before : WireRun.RunState Committed) (ws : Dig) (a h : Committed) (mRoot : Dig)
    (p : ClaimsPinData) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ)
    (ho : openingInput mapShieldClaims p.cur.acc.claims.a
      (p.cur.acc.claims.h ++ [(C.middle k).logupSumClaim]) = .ok p.data) :
    (jBlkEndProg L hL cs C s k act before ws a h mRoot (some (p.sps,p.cur)) p.mask p.tr).res H u base =
      claimsPinEndAt hL cs C s k act before ws a h mRoot p H u base := by
  unfold claimsPinEndAt
  exact jBlkEndProg_res_eq hL cs C s k act before ws a h mRoot (some (p.sps,p.cur)) p.mask p.tr H u base
    p.data.1 (by dsimp only; rw [ho]) _ rfl _ rfl

/-- SAME native prefix/body/source and ENTIRE original parent-to-tower/end assembly. -/
noncomputable def claimsPinNativeOk {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : ClaimsPinData) : Prop :=
  let am := (jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base
  let hh := (jBlkDrawHProg L hL cs tidH s k am.2.1.root am.2.2.getRoot am.1).res H u (base+jBlkCommitAMLen tidA tidM)
  let act := active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
    (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
    (BlockSources.packSource BlockSources.shieldH ((s.middle k).h hh.1)).isSome && !bad k hh.1
  (jBlkBodyProg L hL C s k before act hh.1 (cast (congrArg MerkleLevels hdM) am.2.2) hh.2.2).res H u
      (base+jBlkCommitAMLen tidA tidM+jBlkDrawHLen tidH) = (some (p.sps,p.cur),p.mask,p.tr) ∧
    openingInput mapShieldClaims p.cur.acc.claims.a
      (p.cur.acc.claims.h ++ [(C.middle k).logupSumClaim]) = .ok p.data ∧
    (jBlkFixedProgGen L hL cs tidA tidM tidH hdM C bad s k active before ws).res H u base =
      claimsPinEndAt hL cs C s k act before ws ⟨B1StageProg.blkSrcA (s.middle k),am.2.1⟩
        ⟨B1StageProg.blkSrcH (s.middle k) hh.1,hh.2.1⟩ am.2.2.getRoot p H u
        (base+jBlkCommitAMLen tidA tidM+jBlkDrawHLen tidH+1373)

/-- Accepted ORIGINAL block execution constructs native body/source facts at its OWN prefix and before-state. -/
theorem claimsPin_native {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks,StgSame (C.middle j) QLTopB.cBlkP) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (q : WireRun.RunState Committed × Frame × Dig)
    (hq : ((jBlkFixedProgGen L hL cs tidA tidM tidH hdM C bad s k active before ws).res H u base).1 = some q) :
    ∃ p : ClaimsPinData,claimsPinNativeOk hL cs tidA tidM tidH hdM C bad s k active before ws H u base p := by
  have hc := SolB1DBlockSource.blockSource_parent hL cs tidA tidM tidH hdM C bad hStg s k active before ws H u base
  unfold SolB1DBlockSource.blockSourceParentOk at hc
  unfold claimsPinNativeOk
  generalize ham : (jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base = am at hc ⊢
  dsimp only at hc ⊢
  generalize hhh : (jBlkDrawHProg L hL cs tidH s k am.2.1.root am.2.2.getRoot am.1).res H u
    (base+jBlkCommitAMLen tidA tidM) = hh at hc ⊢
  generalize hact : (active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
    (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
    (BlockSources.packSource BlockSources.shieldH ((s.middle k).h hh.1)).isSome && !bad k hh.1) = act at hc ⊢
  generalize hbdy : (jBlkBodyProg L hL C s k before act hh.1
    (cast (congrArg MerkleLevels hdM) am.2.2) hh.2.2).res H u
    (base+jBlkCommitAMLen tidA tidM+jBlkDrawHLen tidH) = bdy at hc ⊢
  rw [hc] at hq
  rw [jBlkEndProg_res_eq hL cs C s k act before ws _ _ _ _ _ _ H u _ _ rfl _ rfl _ rfl] at hq
  rcases bdy with ⟨_ | ⟨sps,cur⟩,mo,tr⟩
  · rw [B1StageRunIn.jBlkAssemble_none] at hq
    cases hq
  · have ho := ZkSDBSel.assemble_srcOk hq
    cases hopen : openingInput mapShieldClaims cur.acc.claims.a
      (cur.acc.claims.h ++ [(C.middle k).logupSumClaim]) with
    | error err => rw [hopen] at ho; cases ho
    | ok data =>
      let p : ClaimsPinData := ⟨sps,cur,mo,tr,data⟩
      refine ⟨p,rfl,hopen,?_⟩
      exact hc.trans (claimsPin_end hL cs C s k act before ws _ _ _ p H u _ hopen)

/-- The SAME native body's public challenge/tree/base normal form; its before-state and returned data stay fixed. -/
theorem claimsPin_normal {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : ClaimsPinData)
    (hp : claimsPinNativeOk hL cs tidA tidM tidH hdM C bad s k active before ws H u base p) :
    ∃ (act : Bool) (t : Tr),
      (jBlkBodyProg L hL C s k before act (ZkSD2Stg.blkBga tidA tidM u base)
        (levelsOfV u 12 (base+2+B1TowerSuffix.treePtLen tidA)) t).res H u
        (ZkSD2Stg.blkSlotBase tidA tidM tidH base) = (some (p.sps,p.cur),p.mask,p.tr) := by
  unfold claimsPinNativeOk at hp
  generalize ham : (jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base = am at hp
  have ht0 : am.2.2 = levelsOfV u (jTreeDepth tidM) (base+2+B1TowerSuffix.treePtLen tidA) := by
    rw [← ham]
    exact SolB1DMidCode.mid_commit_mtree hL cs tidA tidM C s k before H u base
  have ht := (congrArg (cast (congrArg MerkleLevels hdM)) ht0).trans (SolB1DMidCode.mid_levels_cast hdM u _)
  dsimp only at hp
  generalize hhh : (jBlkDrawHProg L hL cs tidH s k am.2.1.root am.2.2.getRoot am.1).res H u
    (base+jBlkCommitAMLen tidA tidM) = hh at hp
  have hb : hh.1 = ZkSD2Stg.blkBga tidA tidM u base := by
    rw [← hhh]
    exact ZkSD2Stg.jBlkDrawHProg_res_bga hL cs tidA tidM tidH s k _ _ _ H u base
  generalize hact : (active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
    (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
    (BlockSources.packSource BlockSources.shieldH ((s.middle k).h hh.1)).isSome && !bad k hh.1) = act at hp
  refine ⟨act,hh.2.2,?_⟩
  rw [← hb,← ht]
  exact hp.1

/-- Original openingInput success is a CONSEQUENCE at every native pinned packet. -/
theorem claimsPin_open {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : ClaimsPinData)
    (hp : claimsPinNativeOk hL cs tidA tidM tidH hdM C bad s k active before ws H u base p) :
    openingInput mapShieldClaims p.cur.acc.claims.a
      (p.cur.acc.claims.h ++ [(C.middle k).logupSumClaim]) = .ok p.data := hp.2.1

/-- Change ONLY one block's original LogUp balance value to one, retaining every other config field. -/
def claimsPinBadConfig (C : NativeConfig) (k : Fin blocks) : NativeConfig :=
  {C with middle := Function.update C.middle k ({(C.middle k) with logupSumClaim := {(C.middle k).logupSumClaim with value := Fp2.one}})}

/-- The SAME original openingInput refuses after that one balance-word change. -/
theorem claimsPin_bad_open (C : NativeConfig) (k : Fin blocks) (p : ClaimsPinData) :
    openingInput mapShieldClaims p.cur.acc.claims.a
      (p.cur.acc.claims.h ++ [((claimsPinBadConfig C k).middle k).logupSumClaim]) =
        .error "joint block nonzero or pointed LogUp balance" := by
  have hb : Blk.balanceOk {(C.middle k).logupSumClaim with value := Fp2.one} = false := by
    unfold Blk.balanceOk
    have hn : Fp2.one ≠ Fp2.zero := by decide +kernel
    simp only [hn,decide_false,Bool.false_and]
  unfold claimsPinBadConfig
  dsimp only
  rw [Function.update_self]
  unfold openingInput
  rw [BlkBalJ.splitLast_snoc]
  dsimp only [Bind.bind,Except.bind]
  rw [hb]
  rfl

/-- ORIGINAL block assembly itself refuses the changed balance, with SAME body/tower/frame metadata. -/
theorem claimsPin_bad_assemble (C : NativeConfig) (k : Fin blocks) (p : ClaimsPinData)
    (act : Bool) (before : WireRun.RunState Committed) (ws tag aRoot hRoot mRoot : Dig)
    (tow : List UInt8) (tr : Tr) :
    (jBlkAssemble (claimsPinBadConfig C k) k act before ws tag aRoot hRoot mRoot
      (some (p.sps,p.cur)) p.mask tow tr).1 = none := by
  have ho := claimsPin_bad_open C k p
  unfold jBlkAssemble
  dsimp only
  rw [ho]
  simp only [Bool.and_false,Bool.false_and]
  rfl

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)

variable (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

/-- SAME source preprocessing using the ORIGINAL binder at the actual source's own A/H values.
Only its .1 weights enter this projection. The .2 transcript is the original native one; the older
claims_weights_native helper's transcript at different absorbed value lists is never substituted. -/
noncomputable def claimsPinPrepOk (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k)))
    (data : ClaimsSourceData) (a h : Committed) (outer : Tr) : Prop :=
  let bound := (B1TowerBlk.blockTowerBindProg L hL a.oracle.root h.oracle.root
    (data.1.a.map Prod.snd) (data.1.h.map Prod.snd) outer).res
      (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k)
  let prep := B1TowerBlk.blkPrepTuple ZkSDRead.gB (ProverBlockTower.unionShape ZkSDRead.gB) a h data.1 bound.1
  prep.2.2.1.length = (ProverBlockTower.unionShape ZkSDRead.gB).rows * (ProverBlockTower.unionShape ZkSDRead.gB).width ∧
    (∀ w ∈ prep.2.2.1,w.Canon) ∧
    SolB1DTowerRows.towerRowsMatrix (ProverBlockTower.unionShape ZkSDRead.gB).rows
      (ProverBlockTower.unionShape ZkSDRead.gB).width prep.2.2.1 =
      (astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)).P.w ∧
    prep.2.1.1 = SolB1DClaimsWeights.claimsBlockTargetRead B hdom hsh hx0 W v vd x1 k x2 ∧
      canon prep.2.1.1 = true

include ha in
/-- The internally pinned source gets SAME original native first target and FULL coefficient matrix. -/
theorem claimsPin_prep (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin blocks) (data : ClaimsSourceData)
    (hs : let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
          let x2 := (d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y
            (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
          claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data)
    (a h : Committed) (outer : Tr) :
    let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
    let x2 := (d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y
      (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
    claimsPinPrepOk B hdom hsh hx0 W v vd x1 k x2 data a h outer := by
  intro x1 x2
  have hr := SolB1DClaimsWeights.claims_weights_native B hdom hsh hx0 hPins W v vd ha y cs e he k a h outer
  unfold SolB1DClaimsWeights.claimsBlockPrepOk at hr
  dsimp only at hr
  obtain ⟨d,hd,hp⟩ := hr
  have heq : d = data := Option.some.inj (hd.symm.trans hs)
  subst d
  unfold claimsPinPrepOk
  dsimp only
  rw [SolB1DClaimsWeights.claims_weights_bind_draws]
  rw [SolB1DClaimsWeights.claims_weights_bind_draws] at hp
  exact hp

/-- SAME original chain entry, emitted frame, native A/M/H/body/end and retained source getter.
Every before-state, openingInput and native source is DERIVED from the SAME accepted execution. -/
noncomputable def claimsPinAt (e : Ends) (k : Fin blocks) : Prop :=
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let C := incCfg cfg vd
  let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
  let x2 := (d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
  ∃ (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (q : WireRun.RunState Committed × Frame × Dig) (p : ClaimsPinData) (act : Bool) (t : Tr),
    sourceCustody s.prepared before ∧
    ((jBlkFixedProg L hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) s k active before ws).res
      (fun _ => zeroDig) u (jBlkBase+jBlkLen*k.val)).1 = some q ∧
    e.stages.block.2.1[k.val]? = some q.2.1 ∧
    claimsPinNativeOk hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl C
      (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) s k active before ws (fun _ => zeroDig) u
      (jBlkBase+jBlkLen*k.val) p ∧
    (jBlkBodyProg L hL C s k before act (blkBgaU u k) (middleMaskTree u k) t).res (fun _ => zeroDig) u
      (blkB0 k) = (some (p.sps,p.cur),p.mask,p.tr) ∧
    claimsRetainedBlock B hdom hsh hx0 W v vd x1 k x2 = some p.cur.acc.claims ∧
    claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some p.data ∧
    (∀ data,claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data → data = p.data) ∧
    mapShieldClaims p.cur.acc.claims.a p.cur.acc.claims.h (C.middle k).logupSumClaim = some p.data.1 ∧
    ZkSDBSel.ClRel p.cur.acc.claims (ZkSDBSel.blkClAt (C.middle k) k u (blkBgaU u k) (blkB0 k)) ∧
    ∀ (a h : Committed) (outer : Tr),claimsPinPrepOk B hdom hsh hx0 W v vd x1 k x2 p.data a h outer

include ha in
/-- The actual whole-run block supplies the SAME prefix/body/end source and current retained getter, universally in k. -/
theorem claimsPin_at (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin blocks) :
    claimsPinAt B hdom hsh hx0 hPins W v vd y cs e k := by
  unfold claimsPinAt
  intro u s C x1 x2
  have hp := SolB1DSourceRun.stages_source_custody hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
    (fun _ => zeroDig) u e.stages he.1
  dsimp only at hp
  rw [verdict_asAdm y] at hp
  obtain ⟨active,before,ws,q,hsrc,hq,hframe⟩ := hp.2.2 k
  have hStg := B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd)
  obtain ⟨p,hpn⟩ := claimsPin_native hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl C
    (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) hStg s k active before ws (fun _ => zeroDig) u
    (jBlkBase+jBlkLen*k.val) q hq
  obtain ⟨act,t,hbody⟩ := claimsPin_normal hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl C
    (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) s k active before ws (fun _ => zeroDig) u
    (jBlkBase+jBlkLen*k.val) p hpn
  have hb : (jBlkBodyProg L hL C s k before act (blkBgaU u k) (middleMaskTree u k) t).res
      (fun _ => zeroDig) u (blkB0 k) = (some (p.sps,p.cur),p.mask,p.tr) := hbody
  have hl := SolB1DSourceRun.block_body_loop hL C hStg s k before act (blkBgaU u k) (middleMaskTree u k) t
    (fun _ => zeroDig) u (blkB0 k) p.sps p.cur p.mask p.tr hb
  unfold SolB1DMidCode.midBodySlots at hl
  rw [hsrc.1] at hl
  let head : EndpointSlotHead := ⟨zeroDig,zeroDig,zeroDig,[],t⟩
  have hn : ((B1StageOps.ownedSlotsFixedProg L hL (C.middle k) (fun _ => (C.middle k).endpointLogN) (Blk.selected k.val)
      ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k) s.prepared (.block k.val)
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 (shdSegNS (blkSeg k)) act 0
      (OwnedSchedule.slotStart head before.owner.pairs before.joint.census)).res (fun _ => zeroDig) u (blkB0 k)).1 =
        some (p.sps,p.cur) := by
    rw [ZkSD2BlkG.segOf_ns]
    exact hl
  have hv := SolB1DProofValues.block_loop_proofs hR hW hIn hOut cfg dBase
    (astJoint_coins_eq rJ (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      tJ (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v)))
    (fun k => astBlk_coins_eq (rB k) (astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB k) (astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
    vd y cs hL hdom hsh hx0 (vJ B W v) ha l2Fix k head before.owner.pairs before.joint.census
    (fun _ => zeroDig) act p.sps p.cur hsrc.2 hn
  have hview := hv.trans (SolB1DViewProofs.block_list_view B hdom hsh hx0 hPins W v vd ha y cs k)
  have hc := claims_block_body hL C hStg s k before act (blkBgaU u k) (middleMaskTree u k) t
    (fun _ => zeroDig) u (blkB0 k) p.sps p.cur p.mask p.tr hb
  rw [hview] at hc
  change claimsRetainedBlock B hdom hsh hx0 W v vd x1 k x2 = some p.cur.acc.claims at hc
  have ho := claimsPin_open hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl C
    (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) s k active before ws (fun _ => zeroDig) u
    (jBlkBase+jBlkLen*k.val) p hpn
  have hs : claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some p.data := by
    unfold claimsRetainedSource
    rw [hc]
    exact SolB1DClaimsAt.claims_source_of_opening (C.middle k) p.cur.acc.claims p.data ho
  exact ⟨active,before,ws,q,p,act,t,hsrc,hq,hframe,hpn,hb,hc,hs,
    fun data hd => Option.some.inj (hd.symm.trans hs),claims_opening_map _ _ _ _ ho,
    SolB1DClaimsAt.claims_block_body_rel hL C hStg s k before act (blkBgaU u k) (middleMaskTree u k) t
      (fun _ => zeroDig) u (blkB0 k) p.sps p.cur p.mask p.tr hb,
    fun a h outer => claimsPin_prep B hdom hsh hx0 hPins W v vd ha y cs e he k p.data hs a h outer⟩

/-- Complete native bytes and SAME original/retained compact source inputs at ONE accepted execution. -/
noncomputable def claimsPinReady (e : Ends) : Prop :=
  SolB1DTowerBytes.towerBytesReady B hdom hsh hx0 hPins W v vd y cs e ∧
  ∀ k : Fin blocks,claimsPinAt B hdom hsh hx0 hPins W v vd y cs e k

include ha in
/-- One original accepted execution realizes all byte equations and every actual compact source pin. -/
theorem claimsPin_ready :
    ∃ e : Ends,EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e ∧ claimsPinReady B hdom hsh hx0 hPins W v vd y cs e := by
  obtain ⟨e,he,hb⟩ := SolB1DTowerBytes.towerBytes_ready B hdom hsh hx0 hPins W v vd ha y cs
  exact ⟨e,he,hb,fun k => claimsPin_at B hdom hsh hx0 hPins W v vd ha y cs e he k⟩

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL accepting deployed vectors realize the SAME original chain entries, body/end and retained-source pins.
The original assembler's one-word balance refusal is INSIDE this component spec; final Dp remains separate. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit),∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB),∃ e : Ends,
        EndsOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e ∧
        claimsPinReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
    ∀ (C : NativeConfig) (k : Fin blocks) (p : ClaimsPinData) (act : Bool)
      (before : WireRun.RunState Committed) (ws tag aRoot hRoot mRoot : Dig) (tow : List UInt8) (tr : Tr),
      (jBlkAssemble (claimsPinBadConfig C k) k act before ws tag aRoot hRoot mRoot
        (some (p.sps,p.cur)) p.mask tow tr).1 = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_,claimsPin_bad_assemble⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd y cs => claimsPin_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs⟩

/-- The same one-word original source/assembly refusal included in the accepting-run specification. -/
theorem nonVacuity_discriminates (C : NativeConfig) (k : Fin blocks) (p : ClaimsPinData)
    (act : Bool) (before : WireRun.RunState Committed) (ws tag aRoot hRoot mRoot : Dig)
    (tow : List UInt8) (tr : Tr) :
    (jBlkAssemble (claimsPinBadConfig C k) k act before ws tag aRoot hRoot mRoot
      (some (p.sps,p.cur)) p.mask tow tr).1 = none :=
  claimsPin_bad_assemble C k p act before ws tag aRoot hRoot mRoot tow tr

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsPin
