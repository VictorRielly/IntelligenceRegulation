/-
Route (b1), D110 (Part 1 of stage `.run` bridge): `ResIndepH` (oracle-independence of `.res`),
`StgSame` witnesses at `shieldConfigR lrV2 P`, shared salt/layout/`ConcreteSlots` fit helpers at S,
and exact `.run` agreement of `jIncFixedProg` with `planStepR lrV2 (shieldPlanRC lrV2 P) .inC`
on BOTH accepting (`.ok`) and refusing (`.error ()`) runs.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageProg
import ZK60Formal.Lib.SegmentRun.JHonest.InCoverGCRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.ZKHonest ZK60.HonestShield
open ZK60.Circuit (GF gP)
open ZK60.HonestClassify (SlotData polySlotData honestW honestWords_length slotN slotD scProve slotC slotT4 slotRho)
open ZK60.HonestOpen (Table MTable mTab mCol_length)
open ZK60.B6b.TowerExec (BlockSrc FirstGeo SiteJ Role)
open ZK60.J (blocks sites Lane Stage)
open ZK60.J.Blk (JFrame jSrcAV2 jSrcHV2 shpAV2 shpHV2 laterV2 jCfgV2 jBga jHdr jBlockSlots jSlotsLoop selected)
open ZK60.J.Run (jBindOps jStageOps jIncSel jOutcSel jBindRootC jBindRootC_ops jStageAbsC jStageAbsC_ops jStSlotsLoop jIncSlots jIncFrame)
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
open ZK60.Lib.SegmentRun.JHonest.InDetSJ (HonestInDetR honestInDetR_S)
open ZK60.Lib.SegmentRun.JHonest.InOpenRJ (HonestInDataR honestInDataR_S inVR_maskVerify inVR_pcsVerify_a
  inVR_pcsVerify_h inVR_epVerify in_head_mR in_head_aR in_head_hR maskFromR_fwd pcsFromR_ok14 pcsFromR_ok11)
open ZK60.Lib.SegmentRun.JHonest.InCoverGCRJ (in_encode_contradictR)
open private stateAfter from ZK60Formal.Lib.SegmentRun.JHonest.Bookends
open private asCore from ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock
open private inEnteredState from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC
open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 towerStepR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (rootOfR pathOfR bMaskR bOpenR maskRootOfR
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

/-! ## 1. `ResIndepH` (Oracle-Independence of `.res`) & `StgSame` Witnesses -/

section ResIndepAndStgSame

/-- A `PProg` whose `.res H v base` value is independent of the oracle `H`. -/
def ResIndepH {Q D α : Type} (p : PProg Q D α) : Prop :=
  ∀ H₁ H₂ v base, p.res H₁ v base = p.res H₂ v base

theorem resIndepH_ret {Q D α : Type} (a : α) : ResIndepH (PProg.ret a : PProg Q D α) :=
  fun _ _ _ _ => rfl

theorem resIndepH_of_depInD_empty {Q D α : Type} {p : PProg Q D α}
    (h : ∀ H, DepInD (fun _ => (∅ : Set Q)) H p) : ResIndepH p := by
  induction p with
  | ret _ => intro _ _ _ _; rfl
  | dep _ _ _ => intro H₁ _ _ _; exact False.elim (h H₁).1
  | pt _ _ ih =>
    intro H₁ H₂ v base
    exact ih (v base) (fun H => (h H) (v base)) H₁ H₂ v (base + 1)

theorem resIndepH_of_purePt {Q D α : Type} {p : PProg Q D α} {n : ℕ} (hp : PurePt p n) : ResIndepH p :=
  resIndepH_of_depInD_empty (fun _ => depInD_of_purePt hp)

theorem resIndepH_andThen {Q D α β : Type} {p : PProg Q D α} {f : α → PProg Q D β} {len : ℕ}
    (hpt : p.PtLen len) (hp : ResIndepH p) (hf : ∀ a, ResIndepH (f a)) : ResIndepH (p.andThen f) := by
  intro H₁ H₂ v base
  rw [PProg.res_andThen H₁ v p f len base hpt, PProg.res_andThen H₂ v p f len base hpt, hp H₁ H₂ v base]
  exact hf (p.res H₂ v base) H₁ H₂ v (base + len)

theorem ptLen_of_sliceSpecJ {α : Type}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} {p : PProg (QB Lq) Dig α}
    {base len nT nL nN : ℕ} {stIn : JTrTag → TrChainState base} {stOut : JTrTag → TrChainState (base + len)}
    {trees : JTreeId → Prop} {sched : ℕ → RawPtSpecJ}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop} {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (h : SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched pre post) :
    p.PtLen len :=
  h.hptLen

theorem resIndepH_of_sliceSpecJ_empty {α : Type}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} {cs : JFullSaltedCoins rJ tJ rB tB} {p : PProg (QB Lq) Dig α}
    {base len nT nL nN : ℕ} {stIn : JTrTag → TrChainState base} {stOut : JTrTag → TrChainState (base + len)}
    {trees : JTreeId → Prop} {sched : ℕ → RawPtSpecJ}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop} {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (h : SliceSpecJ Lq (fun _ => ∅) cs p base len nT nL nN stIn stOut trees sched pre post) :
    ResIndepH p :=
  resIndepH_of_depInD_empty h.hdepInD

theorem resIndepH_andThen_of_sliceSpecJ_empty {α β : Type}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} {cs : JFullSaltedCoins rJ tJ rB tB} {p : PProg (QB Lq) Dig α} {f : α → PProg (QB Lq) Dig β}
    {base len nT nL nN : ℕ} {stIn : JTrTag → TrChainState base} {stOut : JTrTag → TrChainState (base + len)}
    {trees : JTreeId → Prop} {sched : ℕ → RawPtSpecJ}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop} {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (h : SliceSpecJ Lq (fun _ => ∅) cs p base len nT nL nN stIn stOut trees sched pre post)
    (hf : ∀ a, ResIndepH (f a)) :
    ResIndepH (p.andThen f) :=
  resIndepH_andThen h.hptLen (resIndepH_of_depInD_empty h.hdepInD) hf

/-- Non-empty `trAbsOpsFixedProg` overwrites `t.state` and `t.key` on step 0, so its `.res` depends on `t`
only via `t.counter` and is completely independent of `t.state`, `t.key`, and `H`. -/
theorem trAbsOpsFixedProg_res_state_indep {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag)
    (ops : List (List UInt8 × List UInt8)) (hne : ops ≠ []) (hlab : ∀ p ∈ ops, p.1.length ≤ 64)
    (t₁ t₂ : Tr) (hc : t₁.counter = t₂.counter) (H₁ H₂ : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    (trAbsOpsFixedProg Lq hL20 tk t₁ ops hlab).res H₁ v base =
      (trAbsOpsFixedProg Lq hL20 tk t₂ ops hlab).res H₂ v base := by
  cases ops with
  | nil => exact absurd rfl hne
  | cons p rest =>
    obtain ⟨l, d⟩ := p
    unfold trAbsOpsFixedProg
    rw [PProg.res_andThen H₁ v _ _ 1 base (trAbsorbKeyed_ptLen Lq hL20 tk.key t₁ l _ d),
      PProg.res_andThen H₂ v _ _ 1 base (trAbsorbKeyed_ptLen Lq hL20 tk.key t₂ l _ d)]
    have hstep : (trAbsorbKeyed Lq hL20 tk.key t₁ l (hlab _ List.mem_cons_self) d).res H₁ v base =
        (trAbsorbKeyed Lq hL20 tk.key t₂ l (hlab _ List.mem_cons_self) d).res H₂ v base := by
      dsimp only [trAbsorbKeyed, PProg.res]
      rw [hc]
    rw [hstep]
    exact resIndepH_of_purePt (trAbsOpsFixedProg_purePt Lq hL20 tk _ rest _) H₁ H₂ v (base + 1)

theorem jHdrFixedProg_ptLen {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain : List UInt8) (w : ClsHdrW)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + w.shape.length ≤ Lq)
    (inRoot : Dig) (verdict : ℕ) :
    (jHdrFixedProg Lq hL20 domain w hdom hsh inRoot verdict).PtLen 7 :=
  fun _ _ => trAbsOpsFixedProg_ptLen Lq hL20 .stage _ (jHdrTailOps w inRoot verdict) _

theorem jHdrFixedProg_resIndepH {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain : List UInt8) (w : ClsHdrW)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + w.shape.length ≤ Lq)
    (inRoot : Dig) (verdict : ℕ) :
    ResIndepH (jHdrFixedProg Lq hL20 domain w hdom hsh inRoot verdict) := by
  intro H₁ H₂ v base
  exact trAbsOpsFixedProg_res_state_indep hL20 .stage (jHdrTailOps w inRoot verdict) (by simp [jHdrTailOps])
    (jHdrTailOps_lab64 w inRoot verdict) _ _ rfl H₁ H₂ v base

theorem ptLen_congr {Q D α : Type} {p : PProg Q D α} {m n : ℕ}
    (h : p.PtLen m) (heq : m = n) : p.PtLen n := heq ▸ h

theorem ptLen_andThen_ret {Q D α β : Type} {p : PProg Q D α} {f : α → β} {m : ℕ}
    (h : p.PtLen m) : (p.andThen (fun a => .ret (f a))).PtLen m := by
  have h2 : ∀ a, (PProg.ret (f a) : PProg Q D β).PtLen 0 := fun _ => rfl
  simpa only [Nat.add_zero] using PProg.PtLen.andThen h h2

theorem blockTowerPrepProg_ptLen {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (G : FirstGeo) (aRoot hRoot : Dig)
    (trial : Tr) (tgt sum : Fp2) :
    (blockTowerPrepProg Lq hL20 G aRoot hRoot trial tgt sum).PtLen 17 := by
  unfold blockTowerPrepProg
  intro _ _
  dsimp only
  refine PProg.PtLen.andThen (m := 2) (n := 15) (trAbsOpsFixedProg_ptLen Lq hL20 .blkOpen _ (bindBlockAnchorOps trial.state trial.counter) _) ?_
  intro _ _
  dsimp only
  refine PProg.PtLen.andThen (m := 3) (n := 12) (trAbsOpsFixedProg_ptLen Lq hL20 .blkOpen _ (contextTailOps laterV2 _) _) ?_
  intro _ _
  dsimp only
  refine PProg.PtLen.andThen (m := 11) (n := 1) (trAbsOpsFixedProg_ptLen Lq hL20 .blkOpen _ (firstBlkHeadOps G _ aRoot hRoot tgt sum) _) ?_
  intro _
  exact trChallengeFp2Keyed_ptLen Lq (by omega) JTrTag.blkOpen.key _

theorem blockTowerPrepProg_resIndepH {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (G : FirstGeo) (aRoot hRoot : Dig)
    (trial : Tr) (tgt sum : Fp2) :
    ResIndepH (blockTowerPrepProg Lq hL20 G aRoot hRoot trial tgt sum) := by
  intro H₁ H₂ v base
  unfold blockTowerPrepProg
  dsimp only [PProg.res]
  rw [PProg.res_andThen H₁ v _ _ 2 base (trAbsOpsFixedProg_ptLen Lq hL20 .blkOpen _ (bindBlockAnchorOps trial.state trial.counter) _),
    PProg.res_andThen H₂ v _ _ 2 base (trAbsOpsFixedProg_ptLen Lq hL20 .blkOpen _ (bindBlockAnchorOps trial.state trial.counter) _),
    trAbsOpsFixedProg_res_state_indep hL20 .blkOpen (bindBlockAnchorOps trial.state trial.counter) (by simp [bindBlockAnchorOps])
      (bindBlockAnchorOps_lab64 trial.state trial.counter) _ _ rfl H₁ H₂ v base]
  dsimp only [PProg.res]
  rw [PProg.res_andThen H₁ v _ _ 3 (base + 2) (trAbsOpsFixedProg_ptLen Lq hL20 .blkOpen _ (contextTailOps laterV2 _) _),
    PProg.res_andThen H₂ v _ _ 3 (base + 2) (trAbsOpsFixedProg_ptLen Lq hL20 .blkOpen _ (contextTailOps laterV2 _) _),
    trAbsOpsFixedProg_res_state_indep hL20 .blkOpen (contextTailOps laterV2 _) (by simp [contextTailOps])
      (contextTailOps_lab64 laterV2 _) _ _ rfl H₁ H₂ v (base + 2)]
  dsimp only [PProg.res]
  rw [PProg.res_andThen H₁ v _ _ 11 (base + 2 + 3) (trAbsOpsFixedProg_ptLen Lq hL20 .blkOpen _ (firstBlkHeadOps G _ aRoot hRoot tgt sum) _),
    PProg.res_andThen H₂ v _ _ 11 (base + 2 + 3) (trAbsOpsFixedProg_ptLen Lq hL20 .blkOpen _ (firstBlkHeadOps G _ aRoot hRoot tgt sum) _),
    trAbsOpsFixedProg_res_state_indep hL20 .blkOpen (firstBlkHeadOps G _ aRoot hRoot tgt sum) (by simp [firstBlkHeadOps])
      (firstBlkHeadOps_lab64 G _ aRoot hRoot tgt sum) _ _ rfl H₁ H₂ v (base + 2 + 3)]
  exact resIndepH_of_purePt (trChallengeFp2Keyed_purePt Lq (by omega) JTrTag.blkOpen.key _) H₁ H₂ v (base + 2 + 3 + 11)

theorem jointTowerPrepProg_ptLen {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (g : ZK60.B6b.TowerExec.JointGeo)
    (srcRoot : Dig) (trial : Tr) (tgt sum : Fp2) :
    (jointTowerPrepProg Lq hL20 g srcRoot trial tgt sum).PtLen 10 := by
  unfold jointTowerPrepProg
  intro _ _
  dsimp only
  refine PProg.PtLen.andThen (m := 9) (n := 1) (trAbsOpsFixedProg_ptLen Lq hL20 .jointOpen _ (jointChildHeadOps trial.state trial.counter srcRoot g tgt sum) _) ?_
  intro _
  exact trChallengeFp2Keyed_ptLen Lq (by omega) JTrTag.jointOpen.key _

theorem jointTowerPrepProg_resIndepH {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (g : ZK60.B6b.TowerExec.JointGeo)
    (srcRoot : Dig) (trial : Tr) (tgt sum : Fp2) :
    ResIndepH (jointTowerPrepProg Lq hL20 g srcRoot trial tgt sum) := by
  intro H₁ H₂ v base
  unfold jointTowerPrepProg
  dsimp only [PProg.res]
  rw [PProg.res_andThen H₁ v _ _ 9 base (trAbsOpsFixedProg_ptLen Lq hL20 .jointOpen _ (jointChildHeadOps trial.state trial.counter srcRoot g tgt sum) _),
    PProg.res_andThen H₂ v _ _ 9 base (trAbsOpsFixedProg_ptLen Lq hL20 .jointOpen _ (jointChildHeadOps trial.state trial.counter srcRoot g tgt sum) _),
    trAbsOpsFixedProg_res_state_indep hL20 .jointOpen (jointChildHeadOps trial.state trial.counter srcRoot g tgt sum)
      (by simp [jointChildHeadOps]) (jointChildHeadOps_lab64 trial.state trial.counter srcRoot g tgt sum) _ _ rfl H₁ H₂ v base]
  exact resIndepH_of_purePt (trChallengeFp2Keyed_purePt Lq (by omega) JTrTag.jointOpen.key _) H₁ H₂ v (base + 9)

section ResIndepStages

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

private def dummySt1 : JTrTag → TrChainState 1 := fun _ => trChainTip 0 1 Nat.zero_lt_one

private theorem commitTable_pt_indep {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tid : JTreeId) (T : Table) :
    (commitTableFixedProg Lq hL20 cs tid T).PtLen (treePtLen tid) ∧
      ResIndepH (commitTableFixedProg Lq hL20 cs tid T) := by
  have h := commitTableSliceSpecJ hL20 (fun _ => ∅) cs tid T 1 dummySt1 (fun _ _ => True)
  exact ⟨ptLen_of_sliceSpecJ h, resIndepH_of_sliceSpecJ_empty h⟩

private theorem commitTower_pt_indep {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tid : JTreeId) (s : ZK60.B6b.TowerExec.Shp)
    (uWords : ℕ) (source : SourceRows) (salts : ℕ → Dig) :
    (commitTowerTreeFixedProg Lq hL20 cs tid s uWords source salts).PtLen (treePtLen tid) ∧
      ResIndepH (commitTowerTreeFixedProg Lq hL20 cs tid s uWords source salts) := by
  have h := commitTowerTreeSliceSpecJ hL20 (fun _ => ∅) cs tid s uWords source salts 1 dummySt1 (fun _ _ => True)
  exact ⟨ptLen_of_sliceSpecJ h, resIndepH_of_sliceSpecJ_empty h⟩

private theorem foldRounds_pt_indep {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (k : ℕ) (u : List Fp2) (eps : Fp2) (n : ℕ) (s : ProverFold.RoundState) :
    (foldRoundsFixedProg Lq hL20 tk k u eps n s).PtLen (2 * n) ∧
      ResIndepH (foldRoundsFixedProg Lq hL20 tk k u eps n s) := by
  obtain ⟨_, _, h⟩ := foldRoundsFixedSliceSpecJ hL20 (fun _ => ∅) cs tk k u eps n s 1 dummySt1 rfl
  exact ⟨ptLen_of_sliceSpecJ h, resIndepH_of_sliceSpecJ_empty h⟩

private theorem chIdx_pt_indep {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (n bound : ℕ) (t : Tr) :
    (chIdxFixedProg Lq (by omega) tk n bound t).PtLen ((n + 3) / 4) ∧
      ResIndepH (chIdxFixedProg Lq (by omega) tk n bound t) := by
  have h := chIdxFixedSliceSpecJ (Lq := Lq) (by omega) (fun _ => ∅) cs tk n bound t 1 dummySt1 rfl rfl
  exact ⟨ptLen_of_sliceSpecJ h, resIndepH_of_sliceSpecJ_empty h⟩

private theorem draws_pt_indep {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (n : ℕ) (t : Tr) (label : List UInt8) (hlab : label.length ≤ 64)
    (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (drawsFixedProg Lq hL20 tk n t label hlab target gens).PtLen (2 + 2 * n) ∧
      ResIndepH (drawsFixedProg Lq hL20 tk n t label hlab target gens) := by
  obtain ⟨_, h⟩ := drawsFixedSliceSpecJ hL20 (fun _ => ∅) cs tk n t label hlab target gens 1 dummySt1 rfl
  exact ⟨ptLen_of_sliceSpecJ h, resIndepH_of_sliceSpecJ_empty h⟩

private theorem startMsg_nil_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) : (startMsg []).length ≤ Lq := by
  have h1 : (startMsg []).length ≤ 100 := by decide
  omega

private theorem abLabShape_nil_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) : 48 + abLabShape.length + ([] : List UInt8).length ≤ Lq := by
  have h1 : abLabShape.length = 9 := by decide
  simp only [List.length_nil]
  omega

private theorem ownedSlots_pt_indep {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (m : ℕ) (active : Bool) (s : ℕ) (cur : SlotCursor) :
    (ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m active s cur).PtLen (slotsFixedLen P s m) ∧
      ResIndepH (ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m active s cur) := by
  have h := ownedSlotsSliceSpecJ hL20 (fun _ => ∅) cs P elog sel D prepared stage beta gamma alpha m s 1 active cur dummySt1 rfl rfl
  exact ⟨ptLen_of_sliceSpecJ h, resIndepH_of_sliceSpecJ_empty h⟩

theorem blockTowerFixedProg_ptLen_resIndepH {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) (a h : Committed)
    (claims : BlockSrc) (outer : Tr) (coins : ProverTower.TowerCoins) :
    (blockTowerFixedProg Lq hL20 cs k a h claims outer coins).PtLen (blkTowerLen k) ∧
      ResIndepH (blockTowerFixedProg Lq hL20 cs k a h claims outer coins) := by
  have h1 : ∀ t, (blockTowerBindProg Lq hL20 a.oracle.root h.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd) t).PtLen
      (4 + blkTowerClaims) ∧
      ResIndepH (blockTowerBindProg Lq hL20 a.oracle.root h.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd) t) := fun t => by
    unfold blockTowerBindProg
    refine ⟨PProg.PtLen.andThen (trAbsOpsFixedProg_ptLen Lq hL20 .stage t _ _)
        (fun _ => trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key blkTowerClaims _),
      resIndepH_andThen (trAbsOpsFixedProg_ptLen Lq hL20 .stage t _ _)
        (resIndepH_of_purePt (trAbsOpsFixedProg_purePt Lq hL20 .stage t _ _))
        (fun _ => resIndepH_of_purePt (trChallengeFp2VecKeyed_purePt Lq (by omega) JTrTag.stage.key blkTowerClaims _))⟩
  have h3 : ∀ Gf logical src coeff tgt sum eps trEps,
      (blockTowerFoldW2Prog Lq hL20 cs (.inr (.blkW2 k)) Gf logical src coeff tgt sum eps trEps coins).PtLen
        (2 * logical.rowVars + treePtLen (.inr (.blkW2 k))) ∧
      ResIndepH (blockTowerFoldW2Prog Lq hL20 cs (.inr (.blkW2 k)) Gf logical src coeff tgt sum eps trEps coins) :=
    fun Gf logical src coeff tgt sum eps trEps => by
      unfold blockTowerFoldW2Prog
      let st0 : ProverFold.RoundState :=
        ⟨[], sum.add (eps.mul tgt), trEps, ZK60.B6b.TowerExec.padded logical coeff,
          ZK60.B6b.TowerExec.padded logical src.data,
          src.pads ++ List.replicate ((2 ^ logical.rowVars - logical.rows) * logical.pads) Fp2.zero⟩
      have ha := foldRounds_pt_indep hL20 cs .blkOpen logical.rowVars (src.u.take Gf.uWords) eps logical.rowVars st0
      have hb := fun (rFold : List (Fp2 × Fp2) × ProverFold.RoundState) =>
        commitTower_pt_indep hL20 cs (.inr (.blkW2 k)) Gf.w2 Gf.w2.maskWords
          ((ProverCommit.switchPack logical Gf.w2 rFold.2 src.u coins.firstSwitch).getD ⟨[], [], []⟩) coins.firstSwitch.salts
      refine ⟨PProg.PtLen.andThen ha.1 (fun rFold => ptLen_andThen_ret (hb rFold).1),
        resIndepH_andThen ha.1 ha.2 (fun rFold => resIndepH_andThen (hb rFold).1 (hb rFold).2 (fun _ => resIndepH_ret _))⟩
  have h4 : ∀ Gf stFold odW2,
      (blockTowerIdxDrawProg Lq hL20 Gf a h stFold odW2).PtLen (blockTowerIdxDrawLen Gf.a.checks) ∧
      ResIndepH (blockTowerIdxDrawProg Lq hL20 Gf a h stFold odW2) := fun Gf stFold odW2 => by
    unfold blockTowerIdxDrawProg blockTowerIdxDrawLen
    have ha := trAbsorbKeyed_purePt Lq hL20 JTrTag.blkOpen.key stFold.tr (ascii "b6b-bind-w2-before-old-positions") (by decide +kernel) odW2.root.toList
    have haPt := trAbsorbKeyed_ptLen Lq hL20 JTrTag.blkOpen.key stFold.tr (ascii "b6b-bind-w2-before-old-positions") (by decide +kernel) odW2.root.toList
    have hb := fun tW2 => chIdx_pt_indep hL20 cs .blkOpen Gf.a.checks Gf.a.domain tW2
    have hc : ∀ (rIdx : List ℕ × Tr) (ops : List (List UInt8 × List UInt8)) (hl : ∀ p ∈ ops, p.1.length ≤ 64),
        (trAbsOpsFixedProg Lq hL20 .blkOpen rIdx.2 ops hl).PtLen ops.length ∧
          ResIndepH (trAbsOpsFixedProg Lq hL20 .blkOpen rIdx.2 ops hl) :=
      fun rIdx ops hl => ⟨trAbsOpsFixedProg_ptLen Lq hL20 .blkOpen rIdx.2 ops hl,
        resIndepH_of_purePt (trAbsOpsFixedProg_purePt Lq hL20 .blkOpen rIdx.2 ops hl)⟩
    have hd := fun t3 gens => draws_pt_indep hL20 cs .blkOpen Gf.a.checks t3 (ascii "b6b-w2-bat-weights") (by decide +kernel) stFold.sum gens
    have hpt : (blockTowerIdxDrawProg Lq hL20 Gf a h stFold odW2).PtLen
        (1 + ((Gf.a.checks + 3) / 4 + ((1 + 2 * Gf.a.checks) + (2 + 2 * Gf.a.checks)))) := by
      unfold blockTowerIdxDrawProg
      refine PProg.PtLen.andThen haPt fun tW2 => PProg.PtLen.andThen (hb tW2).1 fun rIdx => ?_
      dsimp only
      refine PProg.PtLen.andThen (ptLen_congr (hc rIdx _ _).1 (padAbsOps_length _ _)) fun t3 => ?_
      exact ptLen_andThen_ret (hd t3 _).1
    have hEq : 1 + ((Gf.a.checks + 3) / 4 + ((1 + 2 * Gf.a.checks) + (2 + 2 * Gf.a.checks))) =
        1 + (Gf.a.checks + 3) / 4 + (1 + 2 * Gf.a.checks) + (2 + 2 * Gf.a.checks) := by omega
    refine ⟨hEq ▸ hpt, ?_⟩
    refine resIndepH_andThen haPt (resIndepH_of_purePt ha) fun tW2 =>
      resIndepH_andThen (hb tW2).1 (hb tW2).2 fun rIdx => ?_
    dsimp only
    exact resIndepH_andThen (hc rIdx _ _).1 (hc rIdx _ _).2 fun t3 =>
      resIndepH_andThen (hd t3 _).1 (hd t3 _).2 fun _ => resIndepH_ret _
  have h5 : ∀ Gf w2 b2 firstP trial,
      (blockTowerEndProg Lq hL20 cs (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) Gf w2 b2 coins firstP trial).PtLen
        (suffixLen laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) + 2) ∧
      ResIndepH (blockTowerEndProg Lq hL20 cs (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) Gf w2 b2 coins firstP trial) :=
    fun Gf w2 b2 firstP trial => by
      unfold blockTowerEndProg
      have hs := suffixSliceSpecJ hL20 (fun _ => ∅) cs .blkOpen 21 laterV2
        (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) w2 b2 coins
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) 1 dummySt1 rfl
      refine ⟨PProg.PtLen.andThen (ptLen_of_sliceSpecJ hs) (fun rSuf =>
          ptLen_andThen_ret (trAbsOpsFixedProg_ptLen Lq hL20 .stage trial (absorbTermOps rSuf.2) _)),
        resIndepH_andThen_of_sliceSpecJ_empty hs (fun rSuf =>
          resIndepH_andThen (trAbsOpsFixedProg_ptLen Lq hL20 .stage trial (absorbTermOps rSuf.2) _)
            (resIndepH_of_purePt (trAbsOpsFixedProg_purePt Lq hL20 .stage trial (absorbTermOps rSuf.2) _))
            (fun _ => resIndepH_ret _))⟩
  have hpt : (blockTowerFixedProg Lq hL20 cs k a h claims outer coins).PtLen (blkTowerLen k) :=
    ptLen_of_sliceSpecJ (blockTowerSliceSpecJ hL20 [] [] (startMsg_nil_le hL20) (abLabShape_nil_le hL20) cs k a h claims outer coins 1 dummySt1 rfl)
  refine ⟨hpt, ?_⟩
  unfold blockTowerFixedProg blockTowerFixedProgGen
  refine resIndepH_andThen (h1 outer).1 (h1 outer).2 fun rWs =>
    resIndepH_andThen (blockTowerPrepProg_ptLen hL20 _ _ _ _ _ _) (blockTowerPrepProg_resIndepH hL20 _ _ _ _ _ _) fun rEps =>
      resIndepH_andThen (h3 _ _ _ _ _ _ _ _).1 (h3 _ _ _ _ _ _ _ _).2 fun rFW =>
        resIndepH_andThen (h4 _ _ _).1 (h4 _ _ _).2 fun rID => (h5 _ _ _ _ _).2

theorem jointTowerFixedProg_ptLen_resIndepH {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (source : Committed) (claims : List SiteJ)
    (outer : Tr) (coins : ProverTower.TowerCoins) :
    (jointTowerFixedProg Lq hL20 cs source claims outer coins).PtLen jointTowerLen ∧
      ResIndepH (jointTowerFixedProg Lq hL20 cs source claims outer coins) := by
  have h1 : (jointTowerBindProg Lq hL20 source.oracle.root claims outer).PtLen (jointOuterAbsLen + sites) ∧
      ResIndepH (jointTowerBindProg Lq hL20 source.oracle.root claims outer) := by
    unfold jointTowerBindProg
    have hlen : (padAbsOps jointOuterAbsLen (bindJointOuterOps source.oracle.root claims)).length = jointOuterAbsLen :=
      padAbsOps_length _ _
    have hptAbs : (trAbsOpsFixedProg Lq hL20 .stage outer
        (padAbsOps jointOuterAbsLen (bindJointOuterOps source.oracle.root claims))
        (padAbsOps_lab64 (bindJointOuterOps_lab64 source.oracle.root claims))).PtLen jointOuterAbsLen :=
      ptLen_congr (trAbsOpsFixedProg_ptLen Lq hL20 .stage outer _ _) (padAbsOps_length _ _)
    refine ⟨PProg.PtLen.andThen hptAbs
        (fun _ => trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key sites _),
      resIndepH_andThen hptAbs
        (resIndepH_of_purePt (trAbsOpsFixedProg_purePt Lq hL20 .stage outer _ _))
        (fun _ => resIndepH_of_purePt (trChallengeFp2VecKeyed_purePt Lq (by omega) JTrTag.stage.key sites _))⟩
  have h3 : ∀ coeff uTake tgt sum eps trEps,
      (jointTowerFoldW2Prog Lq hL20 cs (.inr .jointW2) OutWire.shield3bOutJointGeo source coeff uTake tgt sum eps trEps coins).PtLen
        (2 * OutWire.shield3bOutJointGeo.src.rowVars + treePtLen (.inr .jointW2)) ∧
      ResIndepH (jointTowerFoldW2Prog Lq hL20 cs (.inr .jointW2) OutWire.shield3bOutJointGeo source coeff uTake tgt sum eps trEps coins) :=
    fun coeff uTake tgt sum eps trEps => by
      unfold jointTowerFoldW2Prog
      let st0 : ProverFold.RoundState :=
        ⟨[], sum.add (eps.mul tgt), trEps, ZK60.B6b.TowerExec.padded OutWire.shield3bOutJointGeo.src coeff,
          ZK60.B6b.TowerExec.padded OutWire.shield3bOutJointGeo.src source.source.data,
          source.source.pads ++ List.replicate
            ((2 ^ OutWire.shield3bOutJointGeo.src.rowVars - OutWire.shield3bOutJointGeo.src.rows) *
              OutWire.shield3bOutJointGeo.src.pads) Fp2.zero⟩
      have ha := foldRounds_pt_indep hL20 cs .jointOpen OutWire.shield3bOutJointGeo.src.rowVars uTake eps
        OutWire.shield3bOutJointGeo.src.rowVars st0
      have hb := fun (rFold : List (Fp2 × Fp2) × ProverFold.RoundState) =>
        commitTower_pt_indep hL20 cs (.inr .jointW2)
          OutWire.shield3bOutJointGeo.later.w2 OutWire.shield3bOutJointGeo.later.w2.maskWords
          ((ProverCommit.switchPack OutWire.shield3bOutJointGeo.src OutWire.shield3bOutJointGeo.later.w2 rFold.2 source.source.u coins.firstSwitch).getD ⟨[], [], []⟩)
          coins.firstSwitch.salts
      refine ⟨PProg.PtLen.andThen ha.1 (fun rFold => ptLen_andThen_ret (hb rFold).1),
        resIndepH_andThen ha.1 ha.2 (fun rFold => resIndepH_andThen (hb rFold).1 (hb rFold).2 (fun _ => resIndepH_ret _))⟩
  have h4 : ∀ stFold odW2,
      (jointTowerIdxDrawProg Lq hL20 OutWire.shield3bOutJointGeo source stFold odW2).PtLen
        (jointTowerIdxDrawLen OutWire.shield3bOutJointGeo.src.checks) ∧
      ResIndepH (jointTowerIdxDrawProg Lq hL20 OutWire.shield3bOutJointGeo source stFold odW2) := fun stFold odW2 => by
    unfold jointTowerIdxDrawProg jointTowerIdxDrawLen
    have ha := trAbsorbKeyed_purePt Lq hL20 JTrTag.jointOpen.key stFold.tr
      (ascii "joint-classifier-w2-root-before-source-columns") (by decide +kernel) odW2.root.toList
    have haPt := trAbsorbKeyed_ptLen Lq hL20 JTrTag.jointOpen.key stFold.tr
      (ascii "joint-classifier-w2-root-before-source-columns") (by decide +kernel) odW2.root.toList
    have hb := fun tW2 => chIdx_pt_indep hL20 cs .jointOpen OutWire.shield3bOutJointGeo.src.checks OutWire.shield3bOutJointGeo.src.domain tW2
    have hc : ∀ (rIdx : List ℕ × Tr) (ops : List (List UInt8 × List UInt8)) (hl : ∀ p ∈ ops, p.1.length ≤ 64),
        (trAbsOpsFixedProg Lq hL20 .jointOpen rIdx.2 ops hl).PtLen ops.length ∧
          ResIndepH (trAbsOpsFixedProg Lq hL20 .jointOpen rIdx.2 ops hl) :=
      fun rIdx ops hl => ⟨trAbsOpsFixedProg_ptLen Lq hL20 .jointOpen rIdx.2 ops hl,
        resIndepH_of_purePt (trAbsOpsFixedProg_purePt Lq hL20 .jointOpen rIdx.2 ops hl)⟩
    have hd := fun t3 gens => draws_pt_indep hL20 cs .jointOpen OutWire.shield3bOutJointGeo.src.checks t3
      (ascii "joint-classifier-w2-bat-weights") (by decide +kernel) stFold.sum gens
    have hpt : (jointTowerIdxDrawProg Lq hL20 OutWire.shield3bOutJointGeo source stFold odW2).PtLen
        (1 + ((OutWire.shield3bOutJointGeo.src.checks + 3) / 4 +
          ((1 + 2 * OutWire.shield3bOutJointGeo.src.checks) + (2 + 2 * OutWire.shield3bOutJointGeo.src.checks)))) := by
      unfold jointTowerIdxDrawProg
      refine PProg.PtLen.andThen haPt fun tW2 => PProg.PtLen.andThen (hb tW2).1 fun rIdx => ?_
      dsimp only
      refine PProg.PtLen.andThen (ptLen_congr (hc rIdx _ _).1 (padAbsOps_length _ _)) fun t3 => ?_
      exact ptLen_andThen_ret (hd t3 _).1
    have hEq : 1 + ((OutWire.shield3bOutJointGeo.src.checks + 3) / 4 +
          ((1 + 2 * OutWire.shield3bOutJointGeo.src.checks) + (2 + 2 * OutWire.shield3bOutJointGeo.src.checks))) =
        1 + (OutWire.shield3bOutJointGeo.src.checks + 3) / 4 +
          (1 + 2 * OutWire.shield3bOutJointGeo.src.checks) + (2 + 2 * OutWire.shield3bOutJointGeo.src.checks) := by omega
    refine ⟨hEq ▸ hpt, ?_⟩
    refine resIndepH_andThen haPt (resIndepH_of_purePt ha) fun tW2 =>
      resIndepH_andThen (hb tW2).1 (hb tW2).2 fun rIdx => ?_
    dsimp only
    exact resIndepH_andThen (hc rIdx _ _).1 (hc rIdx _ _).2 fun t3 =>
      resIndepH_andThen (hd t3 _).1 (hd t3 _).2 fun _ => resIndepH_ret _
  have h5 : ∀ w2 b2 firstP trial,
      (jointTowerEndProg Lq hL20 cs (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
        OutWire.shield3bOutJointGeo w2 b2 coins firstP trial).PtLen
        (suffixLen OutWire.shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) + 2) ∧
      ResIndepH (jointTowerEndProg Lq hL20 cs (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
        OutWire.shield3bOutJointGeo w2 b2 coins firstP trial) := fun w2 b2 firstP trial => by
    unfold jointTowerEndProg
    have hs := suffixSliceSpecJ hL20 (fun _ => ∅) cs .jointOpen 21 OutWire.shield3bOutJointGeo.later
      (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) w2 b2 coins
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) 1 dummySt1 rfl
    refine ⟨PProg.PtLen.andThen (ptLen_of_sliceSpecJ hs) (fun rSuf =>
        ptLen_andThen_ret (trAbsOpsFixedProg_ptLen Lq hL20 .stage trial (absorbTermOps rSuf.2) _)),
      resIndepH_andThen_of_sliceSpecJ_empty hs (fun rSuf =>
        resIndepH_andThen (trAbsOpsFixedProg_ptLen Lq hL20 .stage trial (absorbTermOps rSuf.2) _)
          (resIndepH_of_purePt (trAbsOpsFixedProg_purePt Lq hL20 .stage trial (absorbTermOps rSuf.2) _))
          (fun _ => resIndepH_ret _))⟩
  have hpt : (jointTowerFixedProg Lq hL20 cs source claims outer coins).PtLen jointTowerLen :=
    ptLen_of_sliceSpecJ (jointTowerSliceSpecJ hL20 [] [] (startMsg_nil_le hL20) (abLabShape_nil_le hL20) cs source claims outer coins 1 dummySt1 rfl)
  refine ⟨hpt, ?_⟩
  unfold jointTowerFixedProg jointTowerFixedProgGen
  refine resIndepH_andThen h1.1 h1.2 fun rWs =>
    resIndepH_andThen (jointTowerPrepProg_ptLen hL20 _ _ _ _ _) (jointTowerPrepProg_resIndepH hL20 _ _ _ _ _) fun rEps =>
      resIndepH_andThen (h3 _ _ _ _ _ _).1 (h3 _ _ _ _ _ _).2 fun rFW =>
        resIndepH_andThen (h4 _ _).1 (h4 _ _).2 fun rID => (h5 _ _ _ _).2

theorem jIncFixedProg_resIndepH {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (s : NativeSample) (treeTok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed) :
    ResIndepH (jIncFixedProg Lq hL20 cs C s treeTok active before) :=
  resIndepH_of_sliceSpecJ_empty
    (jIncSliceSpecJ hL20 (fun _ => ∅) cs C hStg s treeTok active before 1 0 (by decide) dummySt1 rfl rfl (by decide))

theorem jBlkFixedProg_ptLen_resIndepH {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (k : Fin blocks) (active : Bool) (before : WireRun.RunState Committed) (wireStart : Dig) :
    (jBlkFixedProg Lq hL20 cs C bad s k active before wireStart).PtLen jBlkLen ∧
      ResIndepH (jBlkFixedProg Lq hL20 cs C bad s k active before wireStart) := by
  have hsp := jBlkSliceSpecJ hL20 [] [] (startMsg_nil_le hL20) (abLabShape_nil_le hL20) cs C hStg bad s k active before wireStart 1 dummySt1 rfl
  refine ⟨ptLen_of_sliceSpecJ hsp, ?_⟩
  unfold jBlkFixedProg jBlkFixedProgGen
  have h1 := jBlkCommitAMSliceSpecJ hL20 (fun _ => ∅) cs (.inr (.blkA k))
    (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))
    (fun h => by cases h) C s k before 1 dummySt1 rfl
  refine resIndepH_andThen_of_sliceSpecJ_empty h1 fun rAM => ?_
  have h2 := jBlkDrawHSliceSpecJ hL20 (fun _ => ∅) cs (.inr (.blkH k)) s k rAM.2.1.root rAM.2.2.getRoot rAM.1 1 dummySt1 rfl
  refine resIndepH_andThen_of_sliceSpecJ_empty h2 fun rH => ?_
  dsimp only
  refine resIndepH_andThen_of_sliceSpecJ_empty
    (jBlkBodySliceSpecJ hL20 (fun _ => ∅) cs C hStg s k before _ rH.1 _ rH.2.2 1 dummySt1 rfl rfl) fun rB => ?_
  unfold jBlkEndProg
  dsimp only
  refine resIndepH_andThen (blockTowerFixedProg_ptLen_resIndepH hL20 cs k _ _ _ rB.2.2 (s.middle k).tower).1
    (blockTowerFixedProg_ptLen_resIndepH hL20 cs k _ _ _ rB.2.2 (s.middle k).tower).2 fun rTow => ?_
  have h5 := posTagSliceSpecJ (Lq := Lq) (by omega) (fun _ => ∅) cs .stage rTow.2 1 dummySt1 rfl rfl
  exact resIndepH_andThen_of_sliceSpecJ_empty h5 fun _ => resIndepH_ret _

theorem jBlkChainFixedProg_ptLen_resIndepH {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample) :
    ∀ (start count : ℕ) (hbound : start + count ≤ blocks) (active : Bool)
      (before : WireRun.RunState Committed) (prevTag : Dig),
      (jBlkChainFixedProg Lq hL20 cs C bad s start count hbound active before prevTag).PtLen (jBlkLen * count) ∧
        ResIndepH (jBlkChainFixedProg Lq hL20 cs C bad s start count hbound active before prevTag)
  | _, 0, _, _, _, _ => ⟨by rw [Nat.mul_zero]; rfl, resIndepH_ret _⟩
  | start, m + 1, hbound, active, before, prevTag => by
    unfold jBlkChainFixedProg
    have h1 := jBlkFixedProg_ptLen_resIndepH hL20 cs C hStg bad s ⟨start, by omega⟩ active before prevTag
    have hlen : jBlkLen + jBlkLen * m = jBlkLen * (m + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    refine ⟨hlen ▸ PProg.PtLen.andThen h1.1 (fun r => by
        cases r.1 with
        | none =>
          have ih := jBlkChainFixedProg_ptLen_resIndepH hL20 cs C hStg bad s (start + 1) m (by omega) false
            { before with transcript := r.2 } prevTag
          exact ptLen_andThen_ret ih.1
        | some p =>
          obtain ⟨st', f, endTag'⟩ := p
          have ih := jBlkChainFixedProg_ptLen_resIndepH hL20 cs C hStg bad s (start + 1) m (by omega) true st' endTag'
          exact ptLen_andThen_ret ih.1),
      resIndepH_andThen h1.1 h1.2 (fun r => by
        cases r.1 with
        | none =>
          have ih := jBlkChainFixedProg_ptLen_resIndepH hL20 cs C hStg bad s (start + 1) m (by omega) false
            { before with transcript := r.2 } prevTag
          exact resIndepH_andThen ih.1 ih.2 (fun _ => resIndepH_ret _)
        | some p =>
          obtain ⟨st', f, endTag'⟩ := p
          have ih := jBlkChainFixedProg_ptLen_resIndepH hL20 cs C hStg bad s (start + 1) m (by omega) true st' endTag'
          exact resIndepH_andThen ih.1 ih.2 (fun _ => resIndepH_ret _))⟩

theorem jOutcFixedProg_ptLen_resIndepH {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hStg : StgSame C.output.bp cCfg.output.bp)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (wireStart : Dig) :
    (jOutcFixedProg Lq hL20 cs C s active before wireStart).PtLen jOutcLen ∧
      ResIndepH (jOutcFixedProg Lq hL20 cs C s active before wireStart) := by
  have hsp := jOutcSliceSpecJ hL20 [] [] (startMsg_nil_le hL20) (abLabShape_nil_le hL20) cs C hStg s active before wireStart 1 dummySt1 rfl
  refine ⟨ptLen_of_sliceSpecJ hsp, ?_⟩
  unfold jOutcFixedProg jOutcFixedProgGen
  have h1 := jOutcHeadSliceSpecJ hL20 (fun _ => ∅) cs (.inl .outA) (.inl (.segM ⟨27, by decide⟩))
    (fun h => by cases h) C s before 1 dummySt1 rfl
  refine resIndepH_andThen_of_sliceSpecJ_empty h1 fun rAM => ?_
  refine resIndepH_andThen_of_sliceSpecJ_empty
    (jOutcSlotsSliceSpecJ hL20 (fun _ => ∅) cs (.inl .outH) C hStg s before _
      rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2 1 dummySt1 rfl) fun rSl => ?_
  unfold jOutcOpenEndProg
  dsimp only
  refine resIndepH_andThen_of_sliceSpecJ_empty
    (openMAHSliceSpecJ hL20 (fun _ => ∅) cs shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (QLOutC.geoA C.output) (QLOutC.geoH C.output) s.output.m s.output.a (s.output.h rAM.2.2.1)
      rAM.2.1 rAM.1 rSl.1 C.output.lay.nFunctionals true C.output.lay.logupSumClaim rSl.2.2.1.isSome _ 1 dummySt1 rfl rfl)
    fun rMAH => ?_
  refine resIndepH_andThen (jointTowerFixedProg_ptLen_resIndepH hL20 cs before.owner.sourceSeal.source _ rMAH.2 s.joint.switch).1
    (jointTowerFixedProg_ptLen_resIndepH hL20 cs before.owner.sourceSeal.source _ rMAH.2 s.joint.switch).2 fun rTow => ?_
  have h5 := posTagSliceSpecJ (Lq := Lq) (by omega) (fun _ => ∅) cs .stage rTow.2 1 dummySt1 rfl rfl
  exact resIndepH_andThen_of_sliceSpecJ_empty h5 fun _ => resIndepH_ret _

end ResIndepStages

/-! ### `StgSame` Witnesses for `shieldConfigR lrV2 P` -/

theorem shieldConfigR_inc_stgSame (P : ShieldInstance) (cx : IncCtx) :
    StgSame ((shieldConfigR lrV2 P).input.bp cx) jIncP0 := by
  refine ⟨topIncDraws_eq P.statement P.embeddingDigest P.embeddingFold, ?_⟩
  exact congrArg Lay.geomSlots (topIncLay_eq P.statement P.embeddingDigest P.embeddingFold)

theorem shieldConfigR_blk_stgSame (P : ShieldInstance) (k : Fin blocks) :
    StgSame ((shieldConfigR lrV2 P).middle k) cBlkP :=
  ⟨topBlk_draws lrV2 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val,
   congrArg Geom.slots (topBlk_geom lrV2 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val)⟩

theorem shieldConfigR_outc_stgSame (P : ShieldInstance) :
    StgSame (shieldConfigR lrV2 P).output.bp cCfg.output.bp := by
  refine ⟨topOutcDraws_eq P.statement P.weightsDigest P.verdict, ?_⟩
  exact congrArg Lay.geomSlots (topOutcLay_eq P.statement P.weightsDigest P.verdict)

end ResIndepAndStgSame

/-! ## 2. Shared Salt, Layout, & `ConcreteSlots` Fit Helpers at S -/

section HelpersAtS

private theorem patchSelected_length (sel : Option Lane) (plane : Lane → List Fp) (pair : Fp2)
    (tabs : List Tab) (rho es words : List Fp2) :
    (ConcreteSlots.patchSelected sel plane pair tabs rho es words).length = words.length := by
  cases sel with
  | none => rfl
  | some lane =>
    unfold ConcreteSlots.patchSelected
    dsimp only
    cases OwnedSlot.selectedPrivate lane 0 tabs with
    | none => rfl
    | some ip =>
      dsimp only
      cases OwnedSlot.terminalFor (plane lane) ip.2 rho es with
      | none => rfl
      | some _ => exact List.length_set

theorem concreteSlots_fitSc {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (elog : ℕ → ℕ)
    (assign : Hist → Block.Cm → Block.ZClaim → shdP_K) (select : ℕ → Option Lane)
    (plane : Lane → List Fp) (M : MTable) (hd5 : ∀ s, slotD P s ≤ 5) (G : QB Lq → Dig) :
    ∀ (s : ℕ) (pair : Fp2) (hist : Hist) (acc : Acc) (t : Tr) (df : SlotDef),
      (atLog P (elog s)).define s hist (t.challengeFp2Vec (liftH G) ((atLog P (elog s)).draws s)).1 = .ok df →
      ∀ r_list, r_list ∈ (scProve (liftH G) (slotN (atLog P (elog s)) s)
        ((ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog s)) assign select plane M pair).strat
          s hist acc df (slotC (liftH G) (atLog P (elog s)) s t))
        (slotT4 (liftH G) (atLog P (elog s)) s t
          ((ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog s)) assign select plane M pair).scalar
            s hist acc df (slotC (liftH G) (atLog P (elog s)) s t)))).1 →
        48 + scLabel.length + r_list.length * 16 ≤ Lq := by
  intro s pair hist acc t df _ r_list hr
  exact polySlotData_fitSc hL20 (atLog P (elog s)) _ _ _ (fun s' => hd5 s') G s hist acc t df r_list hr

theorem concreteSlots_fitTerms {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (elog : ℕ → ℕ)
    (assign : Hist → Block.Cm → Block.ZClaim → shdP_K) (select : ℕ → Option Lane)
    (plane : Lane → List Fp) (M : MTable) (ht64 : ∀ s, Exec.Block.slotTerms P s ≤ 64) (G : QB Lq → Dig) :
    ∀ (s : ℕ) (pair : Fp2) (hist : Hist) (acc : Acc) (t : Tr) (df : SlotDef),
      (atLog P (elog s)).define s hist (t.challengeFp2Vec (liftH G) ((atLog P (elog s)).draws s)).1 = .ok df →
      Exec.Block.slotDefChecks (atLog P (elog s)) s acc df = .ok () →
      48 + labPbTerm.length +
        ((ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog s)) assign select plane M pair).terms
          s hist acc df (slotC (liftH G) (atLog P (elog s)) s t)
          (slotRho (liftH G) (atLog P (elog s))
            (ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog s)) assign select plane M pair)
            s hist acc t df)).length * 16 ≤ Lq := by
  intro s pair hist acc t df _ hchk
  have hlen : ∀ (c : Fp2) (rho : List Fp2),
      ((ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog s)) assign select plane M pair).terms
        s hist acc df c rho).length = (df.tabs.filter Tab.isPriv).length := by
    intro c rho
    unfold ConcreteSlots.slotData polySlotData ConcreteSlots.privateWords; dsimp only
    rw [patchSelected_length]
    exact stgPrivVals_length shdP_U shdP_hbij _ _ _ _ df.tabs
  have hn := slotDefChecks_nPriv (atLog P (elog s)) s acc df hchk
  have hlab : labPbTerm.length = 7 := by decide
  have hst : Exec.Block.slotTerms (atLog P (elog s)) s ≤ 64 := ht64 s
  rw [hlen, hn, hlab]; omega

theorem inc_slotD_le5 (P : ShieldInstance) (cx : IncCtx) (s : ℕ) :
    slotD ((shieldConfigR lrV2 P).input.bp cx) s ≤ 5 := by
  have hs := (shieldConfigR_inc_stgSame P cx).2
  unfold slotD Exec.Block.slotShape
  rw [hs]
  change ([(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)].getD s (0, 0, 0)).2.2 ≤ 5
  match s with | 0 | 1 | 2 | 3 => decide | _ + 4 => simp

theorem inc_slotTerms_le64 (P : ShieldInstance) (cx : IncCtx) (s : ℕ) :
    Exec.Block.slotTerms ((shieldConfigR lrV2 P).input.bp cx) s ≤ 64 := by
  have hlay := topIncLay_eq P.statement P.embeddingDigest P.embeddingFold
  unfold Exec.Block.slotTerms
  have hgt : ((shieldConfigR lrV2 P).input.bp cx).geom.terms = (incLay QLTopB.cIncPub 14).geomTerms :=
    congrArg Lay.geomTerms hlay
  rw [hgt]
  change ([2, 3, 2, 1].getD s 0) ≤ 64
  match s with | 0 | 1 | 2 | 3 => decide | _ + 4 => simp

theorem blk_slotD_le5 (P : ShieldInstance) (k : Fin blocks) (s : ℕ) :
    slotD ((shieldConfigR lrV2 P).middle k) s ≤ 5 := by
  have hs := (shieldConfigR_blk_stgSame P k).2
  unfold slotD Exec.Block.slotShape
  rw [hs]
  change (ZK60.Exec.Block.W16R2.shieldSlots.getD s (0, 0, 0)).2.2 ≤ 5
  by_cases h : s < 23
  · interval_cases s <;> decide
  · have hge : ZK60.Exec.Block.W16R2.shieldSlots.length ≤ s := by
      change 23 ≤ s; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; simp

theorem blk_slotTerms_le64 (P : ShieldInstance) (k : Fin blocks) (s : ℕ) :
    Exec.Block.slotTerms ((shieldConfigR lrV2 P).middle k) s ≤ 64 := by
  have hg := topBlk_geom lrV2 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val
  unfold Exec.Block.slotTerms
  have hgt : ((shieldConfigR lrV2 P).middle k).geom.terms = ZK60.Exec.Block.W16R2.shieldTerms :=
    congrArg Geom.terms hg
  rw [hgt]
  by_cases h : s < 23
  · interval_cases s <;> decide
  · have hge : ZK60.Exec.Block.W16R2.shieldTerms.length ≤ s := by
      change 23 ≤ s; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; simp

theorem outc_slotD_le5 (P : ShieldInstance) (s : ℕ) :
    slotD (shieldConfigR lrV2 P).output.bp s ≤ 5 := by
  have hs := (shieldConfigR_outc_stgSame P).2
  unfold slotD Exec.Block.slotShape
  rw [hs]
  change ([(12, 1, 2), (12, 1, 4), (1, 1, 3), (12, 1, 2), (12, 1, 4), (12, 1, 5), (12, 1, 3), (12, 1, 2)].getD s (0, 0, 0)).2.2 ≤ 5
  match s with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide | _ + 8 => simp

theorem outc_slotTerms_le64 (P : ShieldInstance) (s : ℕ) :
    Exec.Block.slotTerms (shieldConfigR lrV2 P).output.bp s ≤ 64 := by
  have hlay := topOutcLay_eq P.statement P.weightsDigest P.verdict
  unfold Exec.Block.slotTerms
  have hgt : (shieldConfigR lrV2 P).output.bp.geom.terms = (outcLay QLTopB.cOutcPub 14).geomTerms :=
    congrArg Lay.geomTerms hlay
  rw [hgt]
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | s + 8 =>
    have hlen : (outcLay QLTopB.cOutcPub 14).geomTerms.length = 8 := by decide
    simp [List.getD, List.getElem?_eq_none (by omega : (outcLay QLTopB.cOutcPub 14).geomTerms.length ≤ s + 8)]

/-- All 194 tree leaf-salt equalities for `dSampleS` (`jInstallFullSaltedDrawsS`). -/
theorem dSampleS_salts_exact {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    let s := dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
    (∀ i : Fin (2 ^ 11), s.token.salts i.val = jLeafSalt cs ⟨.inl .te, i⟩) ∧
    (∀ i : Fin (2 ^ 14), s.input.a.salts i.val = jLeafSalt cs ⟨.inl .inA, i⟩) ∧
    (∀ i : Fin (2 ^ 12), s.input.m.salts i.val = jLeafSalt cs ⟨.inl (.segM ⟨0, by decide⟩), i⟩) ∧
    (∀ ch (i : Fin (2 ^ 14)), (s.input.h ch).salts i.val = jLeafSalt cs ⟨.inl .inH, i⟩) ∧
    (∀ (k : Fin blocks) (i : Fin (2 ^ 12)),
      (s.middle k).mask.salts i.val = jLeafSalt cs ⟨.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩), i⟩) ∧
    (∀ (k : Fin blocks) (i : Fin (2 ^ 21)), (s.middle k).aSalt i.val = jLeafSalt cs ⟨.inr (.blkA k), i⟩) ∧
    (∀ (k : Fin blocks) (i : Fin (2 ^ 21)), (s.middle k).hSalt i.val = jLeafSalt cs ⟨.inr (.blkH k), i⟩) ∧
    (∀ (k : Fin blocks) (i : Fin (2 ^ 18)), (s.middle k).tower.firstSwitch.salts i.val = jLeafSalt cs ⟨.inr (.blkW2 k), i⟩) ∧
    (∀ (k : Fin blocks) (i : Fin (2 ^ 15)), (s.middle k).tower.secondSwitch.salts i.val = jLeafSalt cs ⟨.inr (.blkW3 k), i⟩) ∧
    (∀ (k : Fin blocks) (i : Fin (2 ^ 16)), (s.middle k).tower.thirdSwitch.salts i.val = jLeafSalt cs ⟨.inr (.blkW4 k), i⟩) ∧
    (∀ (k : Fin blocks) (i : Fin (2 ^ 16)), (s.middle k).tower.base.salts i.val = jLeafSalt cs ⟨.inr (.blkBaseMask k), i⟩) ∧
    (∀ i : Fin (2 ^ 14), s.output.a.salts i.val = jLeafSalt cs ⟨.inl .outA, i⟩) ∧
    (∀ i : Fin (2 ^ 12), s.output.m.salts i.val = jLeafSalt cs ⟨.inl (.segM ⟨27, by decide⟩), i⟩) ∧
    (∀ ch (i : Fin (2 ^ 14)), (s.output.h ch).salts i.val = jLeafSalt cs ⟨.inl .outH, i⟩) ∧
    (∀ i : Fin (2 ^ 20), s.joint.sourceSalt i.val = jLeafSalt cs ⟨.inr .jointSrc, i⟩) ∧
    (∀ i : Fin (2 ^ 18), s.joint.switch.firstSwitch.salts i.val = jLeafSalt cs ⟨.inr .jointW2, i⟩) ∧
    (∀ i : Fin (2 ^ 14), s.joint.switch.secondSwitch.salts i.val = jLeafSalt cs ⟨.inr .jointW3, i⟩) ∧
    (∀ i : Fin (2 ^ 15), s.joint.switch.thirdSwitch.salts i.val = jLeafSalt cs ⟨.inr .jointW4, i⟩) ∧
    (∀ i : Fin (2 ^ 15), s.joint.switch.base.salts i.val = jLeafSalt cs ⟨.inr .jointBaseMask, i⟩) := by
  have he := jFullSalted_endpointM_salts_exact dBase cs
  have hb := jFullSalted_block_salts_exact dBase cs
  have hj := jFullSalted_joint_salts_exact dBase cs
  refine ⟨fun i => ?_, fun i => he.2.1 i, fun i => he.2.2.2.2.2.1 i, fun _ i => he.2.2.1 i,
    fun k i => he.2.2.2.2.2.2.1 k i, fun k i => (hb k).1 i, fun k i => (hb k).2.1 i,
    fun k i => (hb k).2.2.1 i, fun k i => (hb k).2.2.2.1 i, fun k i => (hb k).2.2.2.2.1 i,
    fun k i => (hb k).2.2.2.2.2 i, fun i => he.2.2.2.1 i, fun i => he.2.2.2.2.2.2.2 i,
    fun _ i => he.2.2.2.2.1 i, fun i => hj.1 i, fun i => hj.2.1 i, fun i => hj.2.2.1 i,
    fun i => hj.2.2.2.1 i, fun i => hj.2.2.2.2 i⟩
  change (if h : i.val < 2 ^ 11 then (jInstallFullSaltedDraws dBase cs).token.salts ⟨i.val, h⟩ else zeroDig) =
    cs.1.1.1.1.2 i
  rw [dite_eq_left i.isLt]
  exact he.1 i

theorem incLay_dims (P : ShieldInstance) :
    (shieldConfigR lrV2 P).input.lay.aRows = 41 ∧
      (shieldConfigR lrV2 P).input.lay.hRows = 76 ∧
      incHeadDraws (shieldConfigR lrV2 P).input.pub = 15 ∧
      (shieldConfigR lrV2 P).input.lay.ns = 4 ∧
      (shieldConfigR lrV2 P).input.geo.epDataRows + epMaskRows = 6 := by
  have hlay := topIncLay_eq P.statement P.embeddingDigest P.embeddingFold
  have hhd := topIncHeadDraws_eq P.statement P.embeddingDigest P.embeddingFold
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (incLay (ProtocolClassify.shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).aRows = 41
    rw [hlay]; decide
  · change (incLay (ProtocolClassify.shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).hRows = 76
    rw [hlay]; decide
  · exact hhd.trans (by decide)
  · change (incLay (ProtocolClassify.shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).ns = 4
    rw [hlay]; decide
  · rfl

theorem outcLay_dims (P : ShieldInstance) :
    (shieldConfigR lrV2 P).output.lay.aRows = 76 ∧
      (shieldConfigR lrV2 P).output.lay.hRows = 38 ∧
      (shieldConfigR lrV2 P).output.lay.ns = 8 := by
  have hlay := topOutcLay_eq P.statement P.weightsDigest P.verdict
  refine ⟨?_, ?_, ?_⟩
  · change (outcLay (ProtocolClassify.rcVerdict (ProtocolClassify.shdP_outcPub P.statement P.weightsDigest) P.verdict) 14).aRows = 76
    rw [hlay]; decide
  · change (outcLay (ProtocolClassify.rcVerdict (ProtocolClassify.shdP_outcPub P.statement P.weightsDigest) P.verdict) 14).hRows = 38
    rw [hlay]; decide
  · change (outcLay (ProtocolClassify.rcVerdict (ProtocolClassify.shdP_outcPub P.statement P.weightsDigest) P.verdict) 14).ns = 8
    rw [hlay]; decide

theorem tr_foldl_absorb_key (H : HIn → Dig) :
    ∀ (ops : List (List UInt8 × List UInt8)) (t : Tr),
      (ops.foldl (fun t p => t.absorb H p.1 p.2) t).key = t.key
  | [], _ => rfl
  | _ :: rest, _ => tr_foldl_absorb_key H rest _

theorem tr_challengeFp2Vec_key' (H : HIn → Dig) :
    ∀ (n : ℕ) (t : Tr), (t.challengeFp2Vec H n).2.key = t.key
  | 0, _ => rfl
  | n + 1, _ => tr_challengeFp2Vec_key' H n _

theorem runOps_key' (H : HIn → Dig) (t : Tr) (ops : List Op) :
    (runOps H t ops).key = t.key :=
  CommitTotal.runOps_key H t ops

theorem mTab_col_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (S : ℕ) (hS : S ≤ 32) (M : MTable)
    (j : Fin (2 ^ 12)) : 8 * ((mTab S (cosetPt (rootFp 12)) M).cols j.val).length ≤ Lq - 32 := by
  change 8 * (HonestOpen.mCol S (cosetPt (rootFp 12)) M j.val).length ≤ Lq - 32
  rw [mCol_length]; omega

theorem tableOk_col_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (d : ℕ) (T : Table)
    (hok : WriterShape.TableOk T) (hr : T.rows.length ≤ 100) (j : Fin (2 ^ d)) :
    8 * (T.cols j.val).length ≤ Lq - 32 := by
  rw [hok.2 j.val]; omega

end HelpersAtS

/-! ## 3. Exact `.run` Agreement for Stage `IN-C` (`jIncFixedProg`) -/

section IncRun

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

theorem jIncAssemble_none (C : NativeConfig) (before : WireRun.RunState Committed) (tBind : Tr)
    (wireStart endTag : Dig) (head : EndpointSlotHead)
    (rMAH : Option OwnedEndpoints.Opened) (rTok : Option Exec.Block.OpeningZk) (trEnd : Tr) :
    (jIncAssemble C before tBind wireStart endTag head none rMAH rTok trEnd).1 = none := rfl

theorem jIncAssemble_noneMAH (C : NativeConfig) (before : WireRun.RunState Committed) (tBind : Tr)
    (wireStart endTag : Dig) (head : EndpointSlotHead) (rSl : Option (List SlotProof × SlotCursor))
    (rTok : Option Exec.Block.OpeningZk) (trEnd : Tr) :
    (jIncAssemble C before tBind wireStart endTag head rSl none rTok trEnd).1 = none := by
  cases rSl <;> rfl

theorem jIncAssemble_noneTok (C : NativeConfig) (before : WireRun.RunState Committed) (tBind : Tr)
    (wireStart endTag : Dig) (head : EndpointSlotHead) (rSl : Option (List SlotProof × SlotCursor))
    (rMAH : Option OwnedEndpoints.Opened) (trEnd : Tr) :
    (jIncAssemble C before tBind wireStart endTag head rSl rMAH none trEnd).1 = none := by
  cases rSl <;> cases rMAH <;> rfl

theorem jBlkAssemble_none (C : NativeConfig) (k : Fin blocks) (blkActive : Bool)
    (before : WireRun.RunState Committed) (wireStart endTag aRoot hRoot mRoot : Dig)
    (maskOpen : Block.MaskOpening) (towBytes : List UInt8) (trEnd : Tr) :
    (jBlkAssemble C k blkActive before wireStart endTag aRoot hRoot mRoot none maskOpen towBytes trEnd).1 = none := rfl

theorem jOutcAssemble_none (C : NativeConfig) (before : WireRun.RunState Committed)
    (wireStart endTag : Dig) (head : EndpointSlotHead)
    (rMAH : Option OwnedEndpoints.Opened) (towBytes : List UInt8) (trEnd : Tr) :
    (jOutcAssemble C before wireStart endTag head none rMAH towBytes trEnd).1 = none := rfl

theorem jOutcAssemble_noneMAH (C : NativeConfig) (before : WireRun.RunState Committed)
    (wireStart endTag : Dig) (head : EndpointSlotHead) (rSl : Option (List SlotProof × SlotCursor))
    (towBytes : List UInt8) (trEnd : Tr) :
    (jOutcAssemble C before wireStart endTag head rSl none towBytes trEnd).1 = none := by
  cases rSl <;> rfl

theorem jIncSlotsProg_run_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidH : JTreeId) (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (rA rM : Dig) (ch : List Fp2) (tCh : Tr) (G : QB Lq → Dig) :
    ((jIncSlotsProg Lq hL20 cs tidH C s before false rA rM ch tCh).run G).2.2.1 = none := by
  unfold jIncSlotsProg
  simp only [PProg.run_andThen, PProg.run]
  exact ownedSlotsFixedProg_run_inactive Lq hL20 _ _ _ _ _ _ _ _ _ G 4 0 _

theorem jIncFixedProgGen_run_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12) (hdH : jTreeDepth tidH = 14)
    (C : NativeConfig) (s : NativeSample) (treeTok : MerkleLevels 11)
    (before : WireRun.RunState Committed) (G : QB Lq → Dig) :
    ((jIncFixedProgGen Lq hL20 cs tidA tidM tidH hdA hdM hdH C s treeTok false before).run G).1 = none := by
  unfold jIncFixedProgGen
  simp only [Bool.false_and, PProg.run_andThen]
  set rBind := (jIncBindProg Lq hL20 C before).run G
  set rAM := (jIncAMHeadProg Lq hL20 cs tidA tidM C s rBind.2).run G
  set rSl := (jIncSlotsProg Lq hL20 cs tidH C s before false rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2).run G
  have hNone : rSl.2.2.1 = none :=
    jIncSlotsProg_run_inactive Lq hL20 cs tidH C s before rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2 G
  unfold jIncOpenEndProg
  simp only [PProg.run_andThen, PProg.run]
  rw [hNone]
  exact jIncAssemble_none C before _ _ _ _ _ _ _

theorem jIncFixedProg_run_inactive (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (treeTok : MerkleLevels 11)
    (before : WireRun.RunState Committed) (G : QB Lq → Dig) :
    ((jIncFixedProg Lq hL20 cs C s treeTok false before).run G).1 = none :=
  jIncFixedProgGen_run_inactive Lq hL20 cs (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) rfl rfl rfl
    C s treeTok before G

private theorem inRoots_a_eq (P : ShieldInstance) (s : NativeSample) :
    ((cfgAlgsRC lrV2 P).inRoots s).a = rootOfR lrV2 P.H P.stageTag 14 s.input.a := rfl

private theorem inRoots_m_eq (P : ShieldInstance) (s : NativeSample) :
    ((cfgAlgsRC lrV2 P).inRoots s).m = rootOfR lrV2 P.H P.stageTag 12 (mTab 4 (cosetPt (rootFp 12)) s.input.m) := rfl

private theorem inRoots_h_eq (P : ShieldInstance) (s : NativeSample) (ch : List Fp2) :
    ((cfgAlgsRC lrV2 P).inRoots s).h ch = rootOfR lrV2 P.H P.stageTag 14 (s.input.h ch) := rfl

theorem outRoots_a_eq (P : ShieldInstance) (s : NativeSample) :
    ((cfgAlgsRC lrV2 P).outRoots s).a = rootOfR lrV2 P.H P.stageTag 14 s.output.a := rfl

theorem outRoots_m_eq (P : ShieldInstance) (s : NativeSample) :
    ((cfgAlgsRC lrV2 P).outRoots s).m = rootOfR lrV2 P.H P.stageTag 12 (mTab 8 (cosetPt (rootFp 12)) s.output.m) := rfl

theorem outRoots_h_eq (P : ShieldInstance) (s : NativeSample) (ch : List Fp2) :
    ((cfgAlgsRC lrV2 P).outRoots s).h ch = rootOfR lrV2 P.H P.stageTag 14 (s.output.h ch) := rfl

private theorem headP_key (H : HIn → Dig) (V : IncV) (a m : Dig) (t : Tr) :
    (QLInC.headP H V a m t).2.key = t.key := by
  unfold QLInC.headP; rw [tr_challengeFp2Vec_key', runOps_key']

private theorem jIncAMHeadProg_run_gen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidA tidM : JTreeId)
    (C : NativeConfig) (hDraws : incHeadDraws C.input.pub = 15) (s : NativeSample)
    (tBind : Tr) (htBindKey : tBind.key = JTrTag.stage.key) (G : QB Lq → Dig)
    (treeA : MerkleLevels (jTreeDepth tidA))
    (htreeA : treeA = (commitTableFixedProg Lq hL20 cs tidA s.input.a).run G)
    (treeM : MerkleLevels (jTreeDepth tidM))
    (htreeM : treeM = (commitTableFixedProg Lq hL20 cs tidM (mTab 4 (cosetPt (rootFp 12)) s.input.m)).run G) :
    (jIncAMHeadProg Lq hL20 cs tidA tidM C s tBind).run G =
      (treeA, treeM,
       (QLInC.headP (liftH G) C.input treeA.getRoot treeM.getRoot tBind).1,
       (QLInC.headP (liftH G) C.input treeA.getRoot treeM.getRoot tBind).2) := by
  unfold jIncAMHeadProg
  rw [PProg.run_andThen, ← htreeA, PProg.run_andThen, ← htreeM, PProg.run_andThen,
    trAbsOpsFixedProg_run Lq hL20 .stage G tBind (incHeadPairs C.input treeA.getRoot treeM.getRoot) _ htBindKey
      (incHeadPairs_fit hL20 C.input _ _),
    incHeadPairs_foldl_eq, PProg.run_andThen,
    trChallengeFp2VecKeyed_run Lq (by omega) JTrTag.stage.key G 15 _ (by rw [runOps_key']; exact htBindKey)]
  dsimp only [PProg.run]
  unfold QLInC.headP
  rw [hDraws]

private theorem jIncSlotsProg_run_gen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tidH : JTreeId)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (rA rM : Dig) (ch : List Fp2) (tCh : Tr) (htChKey : tCh.key = JTrTag.stage.key) (G : QB Lq → Dig)
    (treeH : MerkleLevels (jTreeDepth tidH))
    (htreeH : treeH = (commitTableFixedProg Lq hL20 cs tidH (s.input.h ch)).run G) :
    let tH := runOps (liftH G) tCh (QLInC.rootAbsOps labH treeH.getRoot C.input.lay.hRows C.input.lay.logN)
    let head : EndpointSlotHead := ⟨rA, rM, treeH.getRoot, ch, tH⟩
    let rLoop := (ownedSlotsFixedProg Lq hL20 (C.input.bp (incCtx C.input.pub ch))
      (incElog C.input.pub C.input.geo.bLogN) jIncSel ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s ch)
      before.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 true 0
      (slotStart head before.owner.pairs before.joint.census)).run G
    (jIncSlotsProg Lq hL20 cs tidH C s before true rA rM ch tCh).run G =
      (treeH, head, rLoop.1, rLoop.2) := by
  intro tH head rLoop
  unfold jIncSlotsProg
  rw [PProg.run_andThen, ← htreeH, PProg.run_andThen,
    trAbsOpsFixedProg_run Lq hL20 .stage G tCh (rootAbsPairs labH treeH.getRoot C.input.lay.hRows C.input.lay.logN)
      _ htChKey (rootAbsPairs_fit hL20 labH (by decide) _ _ _),
    rootAbsPairs_foldl_eq, PProg.run_andThen]
  rfl

private theorem jIncFixedProgGen_run_step (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12) (hdH : jTreeDepth tidH = 14)
    (C : NativeConfig) (s : NativeSample) (treeTok : MerkleLevels 11)
    (before : WireRun.RunState Committed) (G : QB Lq → Dig)
    (rBind : Dig × Tr) (hrBind : (jIncBindProg Lq hL20 C before).run G = rBind)
    (treeA : MerkleLevels (jTreeDepth tidA)) (treeM : MerkleLevels (jTreeDepth tidM)) (ch : List Fp2) (tCh : Tr)
    (hrAM : (jIncAMHeadProg Lq hL20 cs tidA tidM C s rBind.2).run G = (treeA, treeM, ch, tCh))
    (act : Bool)
    (hact : (decide (before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true) &&
      !incAlphaBad (incCtx C.input.pub ch)) = act)
    (rSl : MerkleLevels (jTreeDepth tidH) × EndpointSlotHead × Option (List SlotProof × SlotCursor) × Tr)
    (hrSl : (jIncSlotsProg Lq hL20 cs tidH C s before act treeA.getRoot treeM.getRoot ch tCh).run G = rSl) :
    (jIncFixedProgGen Lq hL20 cs tidA tidM tidH hdA hdM hdH C s treeTok true before).run G =
      (jIncOpenEndProg Lq hL20 C s before treeTok
        (cast (congrArg MerkleLevels hdA) treeA)
        (cast (congrArg MerkleLevels hdH) rSl.1)
        (cast (congrArg MerkleLevels hdM) treeM)
        rBind.1 rBind.2 ch rSl.2.1 rSl.2.2.1 rSl.2.2.2).run G := by
  unfold jIncFixedProgGen
  rw [PProg.run_andThen, hrBind, PProg.run_andThen, hrAM]
  dsimp only
  rw [Bool.true_and, hact, PProg.run_andThen, hrSl]

private theorem jIncFixedProg_run_step (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (treeTok : MerkleLevels 11)
    (before : WireRun.RunState Committed) (G : QB Lq → Dig)
    (rBind : Dig × Tr) (hrBind : (jIncBindProg Lq hL20 C before).run G = rBind)
    (treeA : MerkleLevels (jTreeDepth (.inl .inA)))
    (treeM : MerkleLevels (jTreeDepth (.inl (.segM ⟨0, by decide⟩))))
    (ch : List Fp2) (tCh : Tr)
    (hrAM : (jIncAMHeadProg Lq hL20 cs (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s rBind.2).run G = (treeA, treeM, ch, tCh))
    (act : Bool)
    (hact : (decide (before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true) &&
      !incAlphaBad (incCtx C.input.pub ch)) = act)
    (rSl : MerkleLevels (jTreeDepth (.inl .inH)) × EndpointSlotHead × Option (List SlotProof × SlotCursor) × Tr)
    (hrSl : (jIncSlotsProg Lq hL20 cs (.inl .inH) C s before act treeA.getRoot treeM.getRoot ch tCh).run G = rSl) :
    (jIncFixedProg Lq hL20 cs C s treeTok true before).run G =
      (jIncOpenEndProg Lq hL20 C s before treeTok treeA rSl.1 treeM rBind.1 rBind.2 ch rSl.2.1 rSl.2.2.1 rSl.2.2.2).run G :=
  jIncFixedProgGen_run_step Lq hL20 cs (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) rfl rfl rfl
    C s treeTok before G rBind hrBind treeA treeM ch tCh hrAM act hact rSl hrSl

private theorem inOpen_m_eq (P : ShieldInstance) (s : NativeSample) :
    ((cfgAlgsRC lrV2 P).inOpen s).m = LeafRuleProver.maskFromR lrV2 P.H P.stageTag shdP_U shdP_hbij 4 s.input.m := rfl

private theorem inOpen_a_eq (P : ShieldInstance) (s : NativeSample) :
    ((cfgAlgsRC lrV2 P).inOpen s).a = LeafRuleProver.pcsFromR lrV2 P.H P.stageTag ⟨12, 14, 256⟩ s.input.a := rfl

private theorem inOpen_h_eq (P : ShieldInstance) (s : NativeSample) (d : List Fp2) :
    ((cfgAlgsRC lrV2 P).inOpen s).h d = LeafRuleProver.pcsFromR lrV2 P.H P.stageTag ⟨12, 14, 256⟩ (s.input.h d) := rfl

private theorem tokenOpen_eq (P : ShieldInstance) (s : NativeSample) :
    (cfgAlgsRC lrV2 P).tokenOpen s = LeafRuleProver.pcsFromR lrV2 P.H P.stageTag ⟨8, 11, 256⟩ s.token := rfl

theorem outOpen_m_eq (P : ShieldInstance) (s : NativeSample) :
    ((cfgAlgsRC lrV2 P).outOpen s).m = LeafRuleProver.maskFromR lrV2 P.H P.stageTag shdP_U shdP_hbij 8 s.output.m := rfl

theorem outOpen_a_eq (P : ShieldInstance) (s : NativeSample) :
    ((cfgAlgsRC lrV2 P).outOpen s).a = LeafRuleProver.pcsFromR lrV2 P.H P.stageTag ⟨12, 14, 256⟩ s.output.a := rfl

theorem outOpen_h_eq (P : ShieldInstance) (s : NativeSample) (d : List Fp2) :
    ((cfgAlgsRC lrV2 P).outOpen s).h d = LeafRuleProver.pcsFromR lrV2 P.H P.stageTag ⟨12, 14, 256⟩ (s.output.h d) := rfl

theorem inInstanceVR_eq (P : ShieldInstance) :
    inInstanceVR lrV2 P = (shieldConfigR lrV2 P).input := rfl

theorem outInstanceVR_eq (P : ShieldInstance) :
    outInstanceVR lrV2 P = (shieldConfigR lrV2 P).output := rfl

theorem inVR_checkOpening_a (P : ShieldInstance) (H : HIn → Dig) (cl : List Block.ZClaim) (tr : Tr) :
    (shieldConfigR lrV2 P).input.checkOpening H .a cl tr =
      checkOpeningExec H (QLInC.geoA (shieldConfigR lrV2 P).input) shdP_stgPrm.logCols cl tr := by
  have h1 : ∀ (V : IncV), V.checkOpening H .a cl tr = checkOpeningExec H (QLInC.geoA V) V.lay.logN cl tr := fun _ => rfl
  have hlog : (shieldConfigR lrV2 P).input.lay.logN = shdP_stgPrm.logCols := by
    change (incLay (ProtocolClassify.shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).logN = 12
    rw [topIncLay_eq]; decide
  rw [h1, hlog]

theorem inVR_checkOpening_h (P : ShieldInstance) (H : HIn → Dig) (cl : List Block.ZClaim) (tr : Tr) :
    (shieldConfigR lrV2 P).input.checkOpening H .h cl tr =
      checkOpeningExec H (QLInC.geoH (shieldConfigR lrV2 P).input) shdP_stgPrm.logCols cl tr := by
  have h1 : ∀ (V : IncV), V.checkOpening H .h cl tr = checkOpeningExec H (QLInC.geoH V) V.lay.logN cl tr := fun _ => rfl
  have hlog : (shieldConfigR lrV2 P).input.lay.logN = shdP_stgPrm.logCols := by
    change (incLay (ProtocolClassify.shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).logN = 12
    rw [topIncLay_eq]; decide
  rw [h1, hlog]

theorem outVR_checkOpening_a (P : ShieldInstance) (H : HIn → Dig) (cl : List Block.ZClaim) (tr : Tr) :
    (shieldConfigR lrV2 P).output.checkOpening H .a cl tr =
      checkOpeningExec H (QLOutC.geoA (shieldConfigR lrV2 P).output) shdP_stgPrm.logCols cl tr := by
  have h1 : ∀ (V : OutcV), V.checkOpening H .a cl tr = checkOpeningExec H (QLOutC.geoA V) V.lay.logN cl tr := fun _ => rfl
  have hlog : (shieldConfigR lrV2 P).output.lay.logN = shdP_stgPrm.logCols := by
    change (outcLay (ProtocolClassify.rcVerdict (ProtocolClassify.shdP_outcPub P.statement P.weightsDigest) P.verdict) 14).logN = 12
    rw [topOutcLay_eq]; decide
  rw [h1, hlog]

theorem outVR_checkOpening_h (P : ShieldInstance) (H : HIn → Dig) (cl : List Block.ZClaim) (tr : Tr) :
    (shieldConfigR lrV2 P).output.checkOpening H .h cl tr =
      checkOpeningExec H (QLOutC.geoH (shieldConfigR lrV2 P).output) shdP_stgPrm.logCols cl tr := by
  have h1 : ∀ (V : OutcV), V.checkOpening H .h cl tr = checkOpeningExec H (QLOutC.geoH V) V.lay.logN cl tr := fun _ => rfl
  have hlog : (shieldConfigR lrV2 P).output.lay.logN = shdP_stgPrm.logCols := by
    change (outcLay (ProtocolClassify.rcVerdict (ProtocolClassify.shdP_outcPub P.statement P.weightsDigest) P.verdict) 14).logN = 12
    rw [topOutcLay_eq]; decide
  rw [h1, hlog]

theorem openMAH_step_gen (D : OwnedEndpoints.LocalOpenings)
    (check : Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (verifyM : Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (verifyPCS : Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)
    (head : EndpointSlotHead) (nFunctional : ℕ) (outStage : Bool) (logup : Block.ZClaim)
    (st : SlotCursor) (mP : Block.MaskOpening) (mT : Tr) (aP : Block.OpeningZk) (aT : Tr)
    (hP : Block.OpeningZk) (hT : Tr)
    (hfs : (st.acc.fs ++ st.acc.hostFs).length = nFunctional)
    (hout : (outStage && !st.acc.claims.out.isEmpty) = false)
    (hDm : D.m head.m (st.acc.fs ++ st.acc.hostFs) st.tr = .ok mP)
    (hmVer : verifyM head.m (st.acc.fs ++ st.acc.hostFs) mP st.tr = .ok mT)
    (hDa : D.a head.a st.acc.claims.a mT = .ok aP)
    (haVer : verifyPCS .a head.a st.acc.claims.a aP mT = .ok aT)
    (hDh : D.h head.draws head.h (st.acc.claims.h ++ [logup]) aT = .ok hP)
    (hhVer : verifyPCS .h head.h (st.acc.claims.h ++ [logup]) hP aT = .ok hT) :
    OwnedEndpoints.openM_A_H D check verifyM verifyPCS head nFunctional outStage logup st =
      (do
        let _ ← check .a st.acc.claims.a mT
        let _ ← check .h (st.acc.claims.h ++ [logup]) aT
        .ok ⟨mP, aP, hP, mT, aT, hT⟩) := by
  unfold OwnedEndpoints.openM_A_H
  dsimp only
  rw [ite_eq_right (not_not.mpr hfs)]
  dsimp only [Bind.bind, Except.bind]
  rw [hDm]; dsimp only; rw [hmVer]; dsimp only
  rw [hout]; simp only [Bool.false_eq_true, ↓reduceIte]
  cases hca : check .a st.acc.claims.a mT with
  | error e => rfl
  | ok u =>
    cases u; dsimp only; rw [hDa]; dsimp only; rw [haVer]; dsimp only
    cases hch' : check .h (st.acc.claims.h ++ [logup]) aT with
    | error e => rfl
    | ok u' => cases u'; dsimp only; rw [hDh]; dsimp only; rw [hhVer]

private theorem ownedInc_step_gen {Source : Type} (H : HIn → Dig) (V : IncV)
    (roots : EndpointSlotRoots) (openings : OwnedEndpoints.LocalOpenings)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (token : Dig → List Block.ZClaim → Tr → Except String Block.OpeningZk)
    (st : WireRun.RunState Source) (head : EndpointSlotHead) (slots : List SlotProof) (cur1 : SlotCursor)
    (hHead : jIncSlotHead H V roots st.transcript = head)
    (hOwned : OwnedSchedule.ownedIncSlots H V roots D st.owner.sourceSeal.prepared st.owner.pairs
      st.joint.census st.transcript = .ok (slots, cur1))
    (hjSlots : jIncSlots H V (head.slotCore slots) (jIncFrame H V st.transcript) =
      .ok (cur1.recs, cur1.acc, cur1.emitted, cur1.tr)) :
    OwnedEndpoints.inc H V roots openings D epRoot token st =
      (do
        let opened ← OwnedEndpoints.openM_A_H openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H)
          head V.lay.nFunctionals false V.lay.logupSumClaim cur1
        let _ ← StageV.checkTokenEp H cur1.acc.claims.inp V.geo.epDataRows V.pub.epN opened.afterH
        let close ← token epRoot cur1.acc.claims.inp opened.afterH
        let afterEp ← V.epVerify H epRoot cur1.acc.claims.inp close opened.afterH
        if !cur1.acc.claims.out.isEmpty then .error "unexpected pending IN-C boundary claim" else
          .ok (⟨none, opened.core head slots, [close]⟩, cur1.pairs, cur1.census, afterEp)) := by
  unfold OwnedEndpoints.inc
  dsimp only [Bind.bind, Except.bind]
  rw [hHead, hOwned]
  dsimp only [liftLocal]
  rw [hjSlots]
  dsimp only
  have hRead : OwnedEndpoints.readSlots cur1 (cur1.recs, cur1.acc, cur1.emitted, cur1.tr) = .ok cur1 := by
    simp [OwnedEndpoints.readSlots]
  rw [hRead]

theorem cfgAlgsRC_eq (P : ShieldInstance) :
    cfgAlgsRC lrV2 P = algorithmsR lrV2 (shieldConfigR lrV2 P) shdP_U shdP_hbij := rfl

private theorem inEnteredState_fields (P : ShieldInstance) (before : WireRun.RunState Committed) :
    (inEnteredState P before).owner = before.owner ∧
      (inEnteredState P before).joint = before.joint ∧
      (inEnteredState P before).binding = before.binding ∧
      (inEnteredState P before).transcript =
        jBindRootC P.H P.statementDigest before.binding before.owner.sourceSeal.root before.transcript :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem ownedIncSlots_ok_gen (H : HIn → Dig) (V : IncV)
    (roots : EndpointSlotRoots)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (prep : PreparedPairSource) (pairs : LivePairs) (census : ZK60.J.Census) (tr : Tr)
    (head : EndpointSlotHead) (ch : List Fp2) (hch : head.draws = ch) (slots : List SlotProof) (cur1 : SlotCursor)
    (hHead : jIncSlotHead H V roots tr = head)
    (hbad : incAlphaBad (incCtx V.pub ch) = false)
    (hns : V.lay.ns = 4)
    (hpl : proveLoop H (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN) jIncSel
      (D ch) prep .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (slotStart head pairs census) = .ok (slots, cur1)) :
    OwnedSchedule.ownedIncSlots H V roots D prep pairs census tr = .ok (slots, cur1) := by
  unfold OwnedSchedule.ownedIncSlots
  rw [hHead]
  dsimp only
  rw [hch, hbad, ite_eq_right (by decide), hns]
  exact hpl

private theorem planStepR_inC_eq (P : ShieldInstance) (s : NativeSample) (before : WireRun.RunState Committed) :
    planStepR lrV2 (shieldPlanRC lrV2 P) .inC s before =
      (emitJInR lrV2 P.H P.statementDigest P.stageTag (InWire.jInStageGeom (shieldConfigR lrV2 P).input)
        (OwnedEndpoints.inc P.H (shieldConfigR lrV2 P).input ((cfgAlgsRC lrV2 P).inRoots s)
          ((cfgAlgsRC lrV2 P).inOpen s) ((cfgAlgsRC lrV2 P).inSlot s) P.tokenRoot
          ((cfgAlgsRC lrV2 P).tokenOpen s)) before).mapError (fun _ => ()) := rfl

private theorem emitJInR_of_enter (lr : LeafRule) (H : HIn → Dig) (stmtD : Dig → Dig) (tag : MTag)
    (geom : StageGeom) (body : Bookends.LocalEndpoint Committed) (before : WireRun.RunState Committed)
    (ws : Dig) (st : WireRun.RunState Committed)
    (hEnter : Bookends.enterJIn H stmtD before = .ok ⟨ws, st⟩) :
    emitJInR lr H stmtD tag geom body before =
      (do
        let (seg, pairs, claims, ending) ← body st
        let frame ← encodeInstalledJInR lr H tag geom seg st.owner.sourceSeal.root st.binding ws (posTag H ending)
        .ok (stateAfter st Cursor.inC.next pairs claims ending, frame)) := by
  unfold emitJInR; rw [hEnter]; rfl

theorem mkOpaque {α : Type} (x : α) : ∃ y : α, y = x := ⟨x, rfl⟩

theorem commitTable_run_depth {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (d : ℕ) (hd : jTreeDepth tid = d)
    (T : Table) (hfit : ∀ j : Fin (2 ^ d), 8 * (T.cols j.val).length ≤ Lq - 32)
    (hsalt : ∀ j : Fin (2 ^ d), T.salts j.val = jLeafSalt cs ⟨tid, ⟨j.val, by rw [hd]; exact j.isLt⟩⟩)
    (G : QB Lq → Dig)
    (tree : MerkleLevels (jTreeDepth tid))
    (htree : tree = (commitTableFixedProg Lq hL20 cs tid T).run G) :
    (cast (congrArg MerkleLevels hd) tree).getRoot = rootOfR lrV2 (liftH G) jV2StageTag d T ∧
      ∀ (j : ℕ) (hj : j < 2 ^ d),
        (cast (congrArg MerkleLevels hd) tree).path j hj = pathOfR lrV2 (liftH G) jV2StageTag d T j := by
  subst hd
  rw [htree]
  exact commitTableFixedProg_run Lq hL20 cs tid T hfit hsalt G

/-- Exact `.run` of `jIncFixedProg` at S's objects against `planStepR lrV2 (shieldPlanRC lrV2 P) .inC`:
agrees on BOTH `.ok` and `.error ()` for every oracle `G`. -/
theorem jIncFixedProg_run {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (hPins : JConfigPinsS R cfg)
    (dBase : ShieldSample.Draws) (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (treeTok : MerkleLevels 11) (before : WireRun.RunState Committed)
    (hr : StateReady (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).prepared
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).unusedJoint
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .inC before)
    (htreeTok : ∀ (j : ℕ) (hj : j < 2 ^ 11),
      treeTok.path j hj = pathOfR lrV2 (liftH G) jV2StageTag 11
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).token j) :
    let P := dInstS Lq hL20 R cfg tok v G cs
    let C := shieldConfigR lrV2 P
    let s := dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
    let res := (jIncFixedProg Lq hL20 cs C s treeTok true before).run G
    match planStepR lrV2 (shieldPlanRC lrV2 P) .inC s before with
    | .ok (after, frame) => res.1 = some (after, frame, posTag (liftH G) after.transcript)
    | .error () => res.1 = none := by
  intro P C s res
  have hPtag : P.stageTag = jV2StageTag := cfg.hkeys.stageTag
  have hKey0 : (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)).key = JTrTag.stage.key :=
    (dT0R_key Lq R cfg G _).trans cfg.hkeys.key
  have htrKey : before.transcript.key = JTrTag.stage.key := hr.keyed.trans hKey0
  have hData : HonestInDataR lrV2 P s := honestInDataR_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
  have hDet : HonestInDetR lrV2 P (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) s :=
    honestInDetR_S Lq hL20 R hR hWeights hIn hOut cfg dBase hPins tok v hv G cs _
  have hSalts := dSampleS_salts_exact Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
  have hDims := incLay_dims P
  have hPH : P.H = liftH G := rfl
  -- Evaluate `jIncBindProg`
  let wireStart := posTag (liftH G) before.transcript
  let tBind := jBindRootC P.H P.statementDigest before.binding before.owner.sourceSeal.root before.transcript
  have hBind : (jIncBindProg Lq hL20 C before).run G = (wireStart, tBind) := by
    unfold jIncBindProg
    rw [PProg.run_andThen, posTagKeyed_run Lq (by omega) JTrTag.stage.key before.transcript htrKey G,
      PProg.run_andThen, jBindOpsFixedProg_run Lq hL20 before.transcript (C.statementDigest before.binding)
        before.owner.sourceSeal.root htrKey G]
    dsimp only [PProg.run, wireStart, tBind]
    rw [hPH, jBindRootC_ops]
    rfl
  have htBindKey : tBind.key = JTrTag.stage.key := by
    dsimp only [tBind]; rw [jBindRootC_ops, runOps_key']; exact htrKey
  -- Evaluate `jIncAMHeadProg`
  rcases mkOpaque ((commitTableFixedProg Lq hL20 cs (.inl .inA) s.input.a).run G) with ⟨treeA, htreeADef⟩
  rcases mkOpaque ((commitTableFixedProg Lq hL20 cs (.inl (.segM ⟨0, by decide⟩)) (mTab 4 (cosetPt (rootFp 12)) s.input.m)).run G) with ⟨treeM, htreeMDef⟩
  have hTreeA := commitTable_run_depth Lq hL20 cs (.inl .inA) 14 rfl s.input.a
    (tableOk_col_fit hL20 14 s.input.a hData.hInA (by rw [hData.hInARows]; change (shieldConfigR lrV2 P).input.lay.aRows ≤ 100; rw [hDims.1]; omega))
    hSalts.2.1 G treeA htreeADef
  have hTreeM := commitTable_run_depth Lq hL20 cs (.inl (.segM ⟨0, by decide⟩)) 12 rfl
    (mTab 4 (cosetPt (rootFp 12)) s.input.m) (mTab_col_fit hL20 4 (by decide) s.input.m)
    hSalts.2.2.1 G treeM htreeMDef
  let ch := (QLInC.headP (liftH G) C.input treeA.getRoot treeM.getRoot tBind).1
  let tCh := (QLInC.headP (liftH G) C.input treeA.getRoot treeM.getRoot tBind).2
  have hAM : (jIncAMHeadProg Lq hL20 cs (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s tBind).run G =
      (treeA, treeM, ch, tCh) :=
    jIncAMHeadProg_run_gen Lq hL20 cs (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C hDims.2.2.1 s tBind htBindKey G
      treeA htreeADef treeM htreeMDef
  have htChKey : tCh.key = JTrTag.stage.key := (headP_key _ _ _ _ _).trans htBindKey
  -- Connect `head` of `OwnedEndpoints.inc` to `(treeA.getRoot, treeM.getRoot, treeH.getRoot, ch, tH)`
  rcases mkOpaque ((commitTableFixedProg Lq hL20 cs (.inl .inH) (s.input.h ch)).run G) with ⟨treeH, htreeHDef⟩
  have hTreeH := commitTable_run_depth Lq hL20 cs (.inl .inH) 14 rfl (s.input.h ch)
    (tableOk_col_fit hL20 14 (s.input.h ch) (hData.hInH ch) (by rw [hData.hInHRows ch]; change (shieldConfigR lrV2 P).input.lay.hRows ≤ 100; rw [hDims.2.1]; omega))
    (hSalts.2.2.2.1 ch) G treeH htreeHDef
  have hTreeA_root : treeA.getRoot = rootOfR lrV2 (liftH G) jV2StageTag 14 s.input.a := hTreeA.1
  have hTreeM_root : treeM.getRoot = rootOfR lrV2 (liftH G) jV2StageTag 12 (mTab 4 (cosetPt (rootFp 12)) s.input.m) := hTreeM.1
  have hTreeH_root : treeH.getRoot = rootOfR lrV2 (liftH G) jV2StageTag 14 (s.input.h ch) := hTreeH.1
  have hrootA : ((cfgAlgsRC lrV2 P).inRoots s).a = treeA.getRoot := by
    rw [inRoots_a_eq, hTreeA_root, ← hPtag, hPH]
  have hrootM : ((cfgAlgsRC lrV2 P).inRoots s).m = treeM.getRoot := by
    rw [inRoots_m_eq, hTreeM_root, ← hPtag, hPH]
  have hrootH : ((cfgAlgsRC lrV2 P).inRoots s).h ch = treeH.getRoot := by
    rw [inRoots_h_eq, hTreeH_root, ← hPtag, hPH]
  let tH := runOps (liftH G) tCh (QLInC.rootAbsOps labH treeH.getRoot C.input.lay.hRows C.input.lay.logN)
  have htHKey : tH.key = JTrTag.stage.key := (runOps_key' _ _ _).trans htChKey
  let head : EndpointSlotHead := ⟨treeA.getRoot, treeM.getRoot, treeH.getRoot, ch, tH⟩
  have hHeadEq : jIncSlotHead P.H C.input ((cfgAlgsRC lrV2 P).inRoots s) tBind = head := by
    rw [QLInC.jIncSlotHead_eq, hPH, hrootA, hrootM, hrootH]
  have hEnter : Bookends.enterJIn P.H P.statementDigest before =
      .ok ⟨wireStart, inEnteredState P before⟩ :=
    CommitTotal.enterJIn_total P.H P.statementDigest before hr.cursor (by simpa using hr.root) hr.keySome
  have hReadyCond : decide (before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true) = true :=
    decide_eq_true ⟨hr.cursor, by simpa using hr.root, hr.keySome⟩
  -- Unfold `planStepR` on `.inC`
  rw [planStepR_inC_eq]
  have hEmitEq := emitJInR_of_enter lrV2 P.H P.statementDigest P.stageTag (InWire.jInStageGeom C.input)
    (OwnedEndpoints.inc P.H C.input ((cfgAlgsRC lrV2 P).inRoots s) ((cfgAlgsRC lrV2 P).inOpen s)
      ((cfgAlgsRC lrV2 P).inSlot s) P.tokenRoot ((cfgAlgsRC lrV2 P).tokenOpen s))
    before wireStart (inEnteredState P before) hEnter
  rw [hEmitEq]
  have hIns : C.input.lay.ns = 4 := hDims.2.2.2.1
  -- Case split on `incAlphaBad (incCtx C.input.pub ch)`
  cases hbad : incAlphaBad (incCtx C.input.pub ch) with
  | true =>
    have hIncErr : OwnedEndpoints.inc P.H C.input ((cfgAlgsRC lrV2 P).inRoots s)
        ((cfgAlgsRC lrV2 P).inOpen s) ((cfgAlgsRC lrV2 P).inSlot s) P.tokenRoot ((cfgAlgsRC lrV2 P).tokenOpen s)
        (inEnteredState P before) = .error "joint IN-C owned slot failed" := by
      unfold OwnedEndpoints.inc OwnedSchedule.ownedIncSlots
      dsimp only [inEnteredState]
      rw [show jIncSlotHead P.H C.input ((cfgAlgsRC lrV2 P).inRoots s) tBind = head from hHeadEq]
      dsimp only [head]
      rw [hbad]; rfl
    rw [hIncErr]
    dsimp only [Bind.bind, Except.bind, Except.mapError]
    rcases mkOpaque ((jIncSlotsProg Lq hL20 cs (.inl .inH) C s before false treeA.getRoot treeM.getRoot ch tCh).run G)
      with ⟨rSl, hrSl⟩
    have hResStep : res = (jIncOpenEndProg Lq hL20 C s before treeTok treeA rSl.1 treeM wireStart tBind ch rSl.2.1 rSl.2.2.1 rSl.2.2.2).run G :=
      jIncFixedProg_run_step Lq hL20 cs C s treeTok before G (wireStart, tBind) hBind treeA treeM ch tCh hAM false
        (by rw [hReadyCond, hbad]; rfl) rSl hrSl.symm
    have hNone : rSl.2.2.1 = none := by
      rw [hrSl]
      exact jIncSlotsProg_run_inactive Lq hL20 cs (.inl .inH) C s before treeA.getRoot treeM.getRoot ch tCh G
    rw [hResStep]
    unfold jIncOpenEndProg
    simp only [PProg.run_andThen, PProg.run]
    rw [hNone]
    exact jIncAssemble_none C before _ _ _ _ _ _ _
  | false =>
    -- Evaluate `jIncSlotsProg` via `ownedSlotsFixedProg_run`
    have hSlotsRun : (jIncSlotsProg Lq hL20 cs (.inl .inH) C s before true treeA.getRoot treeM.getRoot ch tCh).run G =
        (treeH, head,
          ((ownedSlotsFixedProg Lq hL20 (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN)
            jIncSel ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s ch) before.owner.sourceSeal.prepared .inC
            Fp2.zero Fp2.zero Fp2.zero 4 true 0
            (slotStart head before.owner.pairs before.joint.census)).run G).1,
          ((ownedSlotsFixedProg Lq hL20 (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN)
            jIncSel ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s ch) before.owner.sourceSeal.prepared .inC
            Fp2.zero Fp2.zero Fp2.zero 4 true 0
            (slotStart head before.owner.pairs before.joint.census)).run G).2) :=
      jIncSlotsProg_run_gen Lq hL20 cs (.inl .inH) C s before treeA.getRoot treeM.getRoot ch tCh htChKey G treeH htreeHDef
    have hLoopRun := ownedSlotsFixedProg_run Lq hL20 (C.input.bp (incCtx C.input.pub ch))
      (incElog C.input.pub C.input.geo.bLogN) jIncSel ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s ch)
      before.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero G
      (concreteSlots_fitSc hL20 _ _ _ _ _ _ (inc_slotD_le5 P _) G)
      (concreteSlots_fitTerms hL20 _ _ _ _ _ _ (inc_slotTerms_le64 P _) G)
      4 0 (slotStart head before.owner.pairs before.joint.census) htHKey
    dsimp only at hLoopRun
    cases hpl : proveLoop (liftH G) (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN)
        jIncSel ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s ch) before.owner.sourceSeal.prepared .inC
        Fp2.zero Fp2.zero Fp2.zero 4 0 (slotStart head before.owner.pairs before.joint.census) with
    | error e =>
      cases e
      rw [hpl] at hLoopRun
      have hIncErr : OwnedEndpoints.inc P.H C.input ((cfgAlgsRC lrV2 P).inRoots s)
          ((cfgAlgsRC lrV2 P).inOpen s) ((cfgAlgsRC lrV2 P).inSlot s) P.tokenRoot ((cfgAlgsRC lrV2 P).tokenOpen s)
          (inEnteredState P before) = .error "joint IN-C owned slot failed" := by
        unfold OwnedEndpoints.inc OwnedSchedule.ownedIncSlots
        dsimp only [inEnteredState]
        rw [show jIncSlotHead P.H C.input ((cfgAlgsRC lrV2 P).inRoots s) tBind = head from hHeadEq]
        dsimp only [head]
        rw [hbad, ite_eq_right (by decide), hIns]
        have hplP : proveLoop P.H (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN)
            jIncSel ((cfgAlgsRC lrV2 P).inSlot s ch) before.owner.sourceSeal.prepared .inC
            Fp2.zero Fp2.zero Fp2.zero 4 0 (slotStart head before.owner.pairs before.joint.census) = .error () := hpl
        rw [hplP]; rfl
      rw [hIncErr]
      dsimp only [Bind.bind, Except.bind, Except.mapError]
      rcases mkOpaque ((ownedSlotsFixedProg Lq hL20 (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN)
        jIncSel ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s ch) before.owner.sourceSeal.prepared .inC
        Fp2.zero Fp2.zero Fp2.zero 4 true 0
        (slotStart head before.owner.pairs before.joint.census)).run G) with ⟨rLoop, hrLoop⟩
      have hResStep : res = (jIncOpenEndProg Lq hL20 C s before treeTok treeA treeH treeM wireStart tBind ch head none rLoop.2).run G :=
        jIncFixedProg_run_step Lq hL20 cs C s treeTok before G (wireStart, tBind) hBind treeA treeM ch tCh hAM true
          (by rw [hReadyCond, hbad]; rfl) (treeH, head, none, rLoop.2) (by rw [hSlotsRun, hLoopRun, ← hrLoop])
      rw [hResStep]
      unfold jIncOpenEndProg; simp only [PProg.run_andThen, PProg.run]
      exact jIncAssemble_none C before _ _ _ _ _ _ _
    | ok sr =>
      obtain ⟨slots, cur1⟩ := sr
      rw [hpl] at hLoopRun
      obtain ⟨hLoopEq, hcur1Key⟩ := hLoopRun
      have hBody := hDet before.transcript before.owner.pairs before.joint.census before.binding
        before.owner.sourceSeal.root hr.keyed hr.pairsAgrees hr.pairsCount hr.censusLen hr.censusInv
        (by rw [inInstanceVR_eq, hHeadEq]; exact hbad)
      rw [inInstanceVR_eq, hHeadEq] at hBody
      unfold InSwapRJ.InBodyQ at hBody
      rcases hBody with ⟨hdDeg, hLoopArith, _, hPostDet⟩
      have hpl' : proveLoop P.H (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN)
          jIncSel ((cfgAlgsRC lrV2 P).inSlot s ch) s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0
          (slotStart head before.owner.pairs before.joint.census) = .ok (slots, cur1) := by
        rw [← hr.prepared]; exact hpl
      obtain ⟨hfsLen, hmTrue, hclA, hclH, hclTok, _, _, hOutNil, _,
          ⟨gA, _, hogA, _, hsumA0⟩, ⟨gH, _, hogH, _, hsumH0⟩⟩ :=
        hPostDet slots cur1 hpl'
      -- Exact claim counts (3 A, 4 H) from `InAuditJ.inc_audit`
      obtain ⟨hti, hvoc, hep, -, -⟩ := shdP_incPub_logs P.statement P.embeddingDigest P.embeddingFold
      have hAud := InAuditJ.inc_audit P.H C.input (incCtx C.input.pub ch) hti hvoc rfl
        (by change clog2 (ProtocolClassify.shdP_incPub P.statement P.embeddingDigest P.embeddingFold).inEpWords = 8
            rw [hep, shdP_clog2_256])
        ((cfgAlgsRC lrV2 P).inSlot s ch) s.prepared Fp2.zero Fp2.zero Fp2.zero
        (slotStart head before.owner.pairs before.joint.census) cur1 slots rfl rfl hpl'
      -- Readback: `jIncSlots` returns `(cur1.recs, cur1.acc, cur1.emitted, cur1.tr)` and `readSlots` returns `.ok cur1`
      have hjInSlots : jIncSlots P.H C.input (head.slotCore slots) (jIncFrame P.H C.input tBind) =
          .ok (cur1.recs, cur1.acc, cur1.emitted, cur1.tr) := by
        rw [QLInC.jIncSlots_head, hPH]
        have hrb := OwnedSchedule.proveLoop_readback P.H (C.input.bp (incCtx C.input.pub ch))
          (incElog C.input.pub C.input.geo.bLogN) jIncSel ((cfgAlgsRC lrV2 P).inSlot s ch)
          s.prepared .inC Fp2.zero Fp2.zero Fp2.zero shdP_U shdP_hU
          (fun i hi => hdDeg i (by rw [show ((C.input.bp (incCtx C.input.pub ch)).geom.slots.length) = 4 by
            have := (shieldConfigR_inc_stgSame P (incCtx C.input.pub ch)).2; rw [this]; decide] at hi; exact hi))
          4 0 (slotStart head before.owner.pairs before.joint.census) slots cur1
          (by have := (shieldConfigR_inc_stgSame P (incCtx C.input.pub ch)).2; rw [this]; decide) hLoopArith hpl'
        rw [hPH] at hrb
        exact hrb
      have hReadOk : OwnedEndpoints.readSlots cur1 (cur1.recs, cur1.acc, cur1.emitted, cur1.tr) = .ok cur1 := by
        simp [OwnedEndpoints.readSlots]
      -- Set up `bMaskR` / `bOpenR` witnesses matching `openMAHFixedProg_run`
      let fs := cur1.acc.fs ++ cur1.acc.hostFs
      let hs := cur1.acc.claims.h ++ [C.input.lay.logupSumClaim]
      let mR := bMaskR lrV2 P.H jV2StageTag shdP_U shdP_hbij s.input.m 4 fs cur1.tr
      let aR := bOpenR lrV2 P.H jV2StageTag shdP_stgPrm 14 s.input.a cur1.acc.claims.a mR.2
      let hR' := bOpenR lrV2 P.H jV2StageTag shdP_stgPrm 14 (s.input.h ch) hs aR.2
      have hHeadM : head.m = rootOfR lrV2 P.H jV2StageTag 12 (mTab 4 (cosetPt (rootFp 12)) s.input.m) := by
        dsimp only [head]; rw [hTreeM_root, ← hPH]
      have hHeadA : head.a = rootOfR lrV2 P.H jV2StageTag 14 s.input.a := by
        dsimp only [head]; rw [hTreeA_root, ← hPH]
      have hHeadH : head.h = rootOfR lrV2 P.H jV2StageTag 14 (s.input.h ch) := by
        dsimp only [head]; rw [hTreeH_root, ← hPH]
      have hDm : ((cfgAlgsRC lrV2 P).inOpen s).m head.m fs cur1.tr = .ok mR.1 := by
        rw [inOpen_m_eq, hPtag]
        exact maskFromR_fwd lrV2 P.H jV2StageTag 4 s.input.m head.m fs cur1.tr hHeadM
      have hmVer : C.input.maskVerify P.H head.m fs mR.1 cur1.tr = .ok mR.2 := by
        have h1 : (inInstanceVR lrV2 P).maskVerify P.H head.m fs mR.1 cur1.tr = .ok mR.2 := by
          rw [inVR_maskVerify, hPtag, show head.m = maskRootOfR lrV2 P.H jV2StageTag 4 s.input.m from hHeadM]
          exact OpenRJ.maskFieldR_of_prove lrV2 P.H jV2StageTag shdP_U shdP_hbij shdP_hU
            s.input.m 4 hData.hInMHonest fs hmTrue cur1.tr
        exact h1
      have hDa : ((cfgAlgsRC lrV2 P).inOpen s).a head.a cur1.acc.claims.a mR.2 = .ok aR.1 := by
        rw [inOpen_a_eq, hPtag]
        exact pcsFromR_ok14 lrV2 P.H jV2StageTag s.input.a head.a cur1.acc.claims.a mR.2 hHeadA
      have haVer : C.input.pcsVerify P.H .a head.a cur1.acc.claims.a aR.1 mR.2 = .ok aR.2 := by
        have hpcs := OpenRJ.pcsAtR_of_prove lrV2 P.H jV2StageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
          s.input.a hData.hInAHonest cur1.acc.claims.a hclA mR.2
        rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
        have h1 : (inInstanceVR lrV2 P).pcsVerify P.H .a head.a cur1.acc.claims.a aR.1 mR.2 = .ok aR.2 := by
          rw [inVR_pcsVerify_a, ← hData.hInARows, hPtag, hHeadA]
          exact hpcs
        exact h1
      have hDh : ((cfgAlgsRC lrV2 P).inOpen s).h head.draws head.h hs aR.2 = .ok hR'.1 := by
        dsimp only [head]; rw [inOpen_h_eq, hPtag]
        exact pcsFromR_ok14 lrV2 P.H jV2StageTag (s.input.h ch) head.h hs aR.2 hHeadH
      have hhVer : C.input.pcsVerify P.H .h head.h hs hR'.1 aR.2 = .ok hR'.2 := by
        have hpcs := OpenRJ.pcsAtR_of_prove lrV2 P.H jV2StageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
          (s.input.h ch) (hData.hInHHonest ch) hs hclH aR.2
        rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
        have h1 : (inInstanceVR lrV2 P).pcsVerify P.H .h head.h hs hR'.1 aR.2 = .ok hR'.2 := by
          rw [inVR_pcsVerify_h, ← hData.hInHRows ch, hPtag, hHeadH]
          exact hpcs
        exact h1
      -- Evaluate `openMAHFixedProg` via `openMAHFixedProg_run`
      have hOpenRun := openMAHFixedProg_run Lq hL20 jV2StageTag shdP_stgPrm 14 4 3 41 3 4 76 4
        (by decide) (by decide) (by decide) (QLInC.geoA C.input) (QLInC.geoH C.input)
        s.input.m s.input.a (s.input.h ch)
        (by rw [hData.hInARows, inInstanceVR_eq]; exact hDims.1.symm) (by unfold QLInC.geoA; exact hDims.1) rfl
        (by rw [hData.hInHRows ch, inInstanceVR_eq]; exact hDims.2.1.symm) (by unfold QLInC.geoH; exact hDims.2.1) rfl
        treeM treeA treeH C.input.lay.nFunctionals false C.input.lay.logupSumClaim cur1 hcur1Key G
        (fun og _ hog _ => by
          have hEq : og = gA := Except.ok.inj (hog.symm.trans hogA)
          rw [hEq, hsumA0]; exact hAud.2.2.1)
        (fun og _ hog _ => by
          have hEq : og = gH := Except.ok.inj (hog.symm.trans hogH)
          rw [hEq, hsumH0, List.length_append, hAud.2.2.2]; rfl)
        hTreeM.2 hTreeA.2 hTreeH.2 hfsLen (fun hf => by cases hf)
      dsimp only at hOpenRun
      -- Simplify `OwnedEndpoints.inc` down to `openM_A_H`
      have hEntF := inEnteredState_fields P before
      have hEntTr : (inEnteredState P before).transcript = tBind := hEntF.2.2.2
      have hplC : proveLoop P.H (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN) jIncSel
          ((cfgAlgsRC lrV2 P).inSlot s ch) before.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0
          (slotStart head before.owner.pairs before.joint.census) = .ok (slots, cur1) := hpl
      have hOwnedInc0 : OwnedSchedule.ownedIncSlots P.H C.input ((cfgAlgsRC lrV2 P).inRoots s)
          ((cfgAlgsRC lrV2 P).inSlot s) before.owner.sourceSeal.prepared before.owner.pairs
          before.joint.census tBind = .ok (slots, cur1) :=
        ownedIncSlots_ok_gen P.H C.input ((cfgAlgsRC lrV2 P).inRoots s) ((cfgAlgsRC lrV2 P).inSlot s)
          before.owner.sourceSeal.prepared before.owner.pairs before.joint.census tBind
          head ch rfl slots cur1 hHeadEq hbad hIns hplC
      have hOwnedInc : OwnedSchedule.ownedIncSlots P.H C.input ((cfgAlgsRC lrV2 P).inRoots s)
          ((cfgAlgsRC lrV2 P).inSlot s) (inEnteredState P before).owner.sourceSeal.prepared
          (inEnteredState P before).owner.pairs (inEnteredState P before).joint.census
          (inEnteredState P before).transcript = .ok (slots, cur1) := by
        rw [hEntF.1, hEntF.2.1, hEntTr]; exact hOwnedInc0
      have hIncStep := ownedInc_step_gen P.H C.input ((cfgAlgsRC lrV2 P).inRoots s)
        ((cfgAlgsRC lrV2 P).inOpen s) ((cfgAlgsRC lrV2 P).inSlot s) P.tokenRoot ((cfgAlgsRC lrV2 P).tokenOpen s)
        (inEnteredState P before) head slots cur1 (by rw [hEntTr]; exact hHeadEq) hOwnedInc
        (by rw [hEntTr]; exact hjInSlots)
      rw [hIncStep]
      have hResSlots : res =
          (jIncOpenEndProg Lq hL20 C s before treeTok treeA treeH treeM wireStart tBind ch head
            (some (slots, cur1)) cur1.tr).run G :=
        jIncFixedProg_run_step Lq hL20 cs C s treeTok before G (wireStart, tBind) hBind treeA treeM ch tCh hAM true
          (by rw [hReadyCond, hbad]; rfl) (treeH, head, some (slots, cur1), cur1.tr) (by rw [hSlotsRun, hLoopEq])
      -- Unfold `openM_A_H` step-by-step and case split on `checkOpeningExec` for A, then H
      have hOpenMAH : OwnedEndpoints.openM_A_H ((cfgAlgsRC lrV2 P).inOpen s) (C.input.checkOpening P.H)
          (C.input.maskVerify P.H) (C.input.pcsVerify P.H) head C.input.lay.nFunctionals false
          C.input.lay.logupSumClaim cur1 =
          (do
            let _ ← checkOpeningExec P.H (QLInC.geoA C.input) shdP_stgPrm.logCols cur1.acc.claims.a mR.2
            let _ ← checkOpeningExec P.H (QLInC.geoH C.input) shdP_stgPrm.logCols hs aR.2
            .ok ⟨mR.1, aR.1, hR'.1, mR.2, aR.2, hR'.2⟩) := by
        have h1 := openMAH_step_gen ((cfgAlgsRC lrV2 P).inOpen s) (C.input.checkOpening P.H)
          (C.input.maskVerify P.H) (C.input.pcsVerify P.H) head C.input.lay.nFunctionals false
          C.input.lay.logupSumClaim cur1 mR.1 mR.2 aR.1 aR.2 hR'.1 hR'.2
          (by rw [← inInstanceVR_eq]; exact hfsLen) rfl hDm hmVer hDa haVer hDh hhVer
        rw [inVR_checkOpening_a P P.H, inVR_checkOpening_h P P.H] at h1
        exact h1
      rw [hOpenMAH]
      rw [← hPH] at hOpenRun
      cases hcA : checkOpeningExec P.H (QLInC.geoA C.input) shdP_stgPrm.logCols cur1.acc.claims.a mR.2 with
      | error eA =>
        rw [hcA] at hOpenRun
        dsimp only [Bind.bind, Except.bind, Except.mapError]
        rw [hResSlots]; unfold jIncOpenEndProg
        simp only [PProg.run_andThen, PProg.run, Option.isSome_some]
        rw [show ((openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
            (QLInC.geoA C.input) (QLInC.geoH C.input) s.input.m s.input.a (s.input.h ch)
            treeM treeA treeH C.input.lay.nFunctionals false C.input.lay.logupSumClaim true cur1).run G).1 = none from hOpenRun]
        exact jIncAssemble_noneMAH C before _ _ _ _ _ _ _
      | ok uA =>
        cases uA
        rw [hcA] at hOpenRun
        cases hcH : checkOpeningExec P.H (QLInC.geoH C.input) shdP_stgPrm.logCols hs aR.2 with
        | error eH =>
          rw [hcH] at hOpenRun
          dsimp only [Bind.bind, Except.bind, Except.mapError]
          rw [hResSlots]; unfold jIncOpenEndProg
          simp only [PProg.run_andThen, PProg.run, Option.isSome_some]
          rw [show ((openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
              (QLInC.geoA C.input) (QLInC.geoH C.input) s.input.m s.input.a (s.input.h ch)
              treeM treeA treeH C.input.lay.nFunctionals false C.input.lay.logupSumClaim true cur1).run G).1 = none from hOpenRun]
          exact jIncAssemble_noneMAH C before _ _ _ _ _ _ _
        | ok uH =>
          cases uH
          rw [hcH] at hOpenRun; dsimp only at hOpenRun
          let opened : OwnedEndpoints.Opened := ⟨mR.1, aR.1, hR'.1, mR.2, aR.2, hR'.2⟩
          have hOpenRun' : (openMAHFixedProg Lq hL20 shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
              (QLInC.geoA C.input) (QLInC.geoH C.input) s.input.m s.input.a (s.input.h ch)
              treeM treeA treeH C.input.lay.nFunctionals false C.input.lay.logupSumClaim true cur1).run G =
              (some opened, hR'.2) := hOpenRun
          -- Key preservation through `openMAH`
          have hhRKey : hR'.2.key = JTrTag.stage.key := by
            have hmVer' : (inInstanceVR lrV2 P).maskVerify P.H head.m fs mR.1 cur1.tr = .ok mR.2 := hmVer
            rw [inVR_maskVerify] at hmVer'
            have h1 := KeyRJ.maskFieldR_key lrV2 P.H P.stageTag 4 _ fs mR.1 cur1.tr mR.2 hmVer'
            have haVer' : (inInstanceVR lrV2 P).pcsVerify P.H .a head.a cur1.acc.claims.a aR.1 mR.2 = .ok aR.2 := haVer
            rw [inVR_pcsVerify_a] at haVer'
            have h2 := KeyRJ.pcsAtR_key lrV2 P.H P.stageTag 12 2 256 _ _ cur1.acc.claims.a aR.1 mR.2 aR.2 haVer'
            have hhVer' : (inInstanceVR lrV2 P).pcsVerify P.H .h head.h hs hR'.1 aR.2 = .ok hR'.2 := hhVer
            rw [inVR_pcsVerify_h] at hhVer'
            have h3 := KeyRJ.pcsAtR_key lrV2 P.H P.stageTag 12 2 256 _ _ hs hR'.1 aR.2 hR'.2 hhVer'
            exact h3.trans (h2.trans (h1.trans hcur1Key))
          -- Evaluate token endpoint opening via `openingAuditFixedProg_runR_ep`
          have hfitEp := pcsCombVec_fit hL20 shdP_epPrm (by decide)
          have hTokRun := openingAuditFixedProg_runR_ep Lq hL20 jV2StageTag JTrTag.stage.key shdP_epPrm 11
            (by decide) (by decide) C.input.geo.epDataRows C.input.pub.epN shdP_epOpenGeom
            rfl rfl s.token hData.hTokRows.symm treeTok cur1.acc.claims.inp hR'.2 hhRKey G
            hfitEp.1 hfitEp.2 htreeTok
          have hepRows : C.input.geo.epDataRows + epMaskRows = 6 := hDims.2.2.2.2
          dsimp only at hTokRun
          rw [← hPH, hepRows] at hTokRun
          dsimp only [Bind.bind, Except.bind]
          cases hcT : StageV.checkTokenEp P.H cur1.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN hR'.2 with
          | error eT =>
            rw [hcT] at hTokRun; dsimp only at hTokRun
            dsimp only [Except.mapError]
            rw [hResSlots]; unfold jIncOpenEndProg
            simp only [PProg.run_andThen, PProg.run, Option.isSome_some]
            rw [hOpenRun']; simp only [Option.isSome_some, Bool.and_self]
            rw [hTokRun]; exact jIncAssemble_noneTok C before _ _ _ _ _ _ _
          | ok uT =>
            cases uT
            rw [hcT] at hTokRun; dsimp only at hTokRun
            let tokR := bOpenR lrV2 P.H jV2StageTag shdP_epPrm 11 s.token cur1.acc.claims.inp hR'.2
            have hTokRun' : (openingAuditFixedProg Lq hL20 JTrTag.stage.key shdP_epPrm 11 1 6 1
                shdP_epOpenGeom s.token treeTok true
                (tokenEpHdrOk cur1.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN)
                cur1.acc.claims.inp hR'.2).run G = (some tokR.1, tokR.2) := hTokRun
            have hTokRoot : P.tokenRoot = rootOfR lrV2 P.H jV2StageTag 11 s.token := by
              rw [← hPtag]; exact SampleSJ.tokenRoot_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
            have hTokOpen : (cfgAlgsRC lrV2 P).tokenOpen s P.tokenRoot cur1.acc.claims.inp hR'.2 = .ok tokR.1 := by
              rw [tokenOpen_eq, hPtag]
              exact pcsFromR_ok11 lrV2 P.H jV2StageTag s.token P.tokenRoot cur1.acc.claims.inp hR'.2 hTokRoot
            have hTokVer : C.input.epVerify P.H P.tokenRoot cur1.acc.claims.inp tokR.1 hR'.2 = .ok tokR.2 := by
              have hpcs := OpenRJ.pcsAtR_of_prove lrV2 P.H jV2StageTag shdP_U shdP_hU 8 3 256 (by norm_num) (by norm_num)
                s.token hData.hTokHonest cur1.acc.claims.inp hclTok hR'.2
              rw [show (8 + 3 : ℕ) = 11 from rfl] at hpcs
              have h1 : (inInstanceVR lrV2 P).epVerify P.H P.tokenRoot cur1.acc.claims.inp tokR.1 hR'.2 = .ok tokR.2 := by
                rw [inVR_epVerify, ← hData.hTokRows, hPtag, hTokRoot]
                exact hpcs
              exact h1
            have hTokKey : tokR.2.key = JTrTag.stage.key := by
              have hTokVer' : (inInstanceVR lrV2 P).epVerify P.H P.tokenRoot cur1.acc.claims.inp tokR.1 hR'.2 = .ok tokR.2 := hTokVer
              rw [inVR_epVerify] at hTokVer'
              have h1 := KeyRJ.pcsAtR_key lrV2 P.H P.stageTag 8 3 256 P.tokenRoot _
                cur1.acc.claims.inp tokR.1 hR'.2 tokR.2 hTokVer'
              exact h1.trans hhRKey
            rw [hTokOpen]; dsimp only; rw [hTokVer]; dsimp only
            rw [hOutNil]; dsimp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            let seg : StageSeg := ⟨none, opened.core head slots, [tokR.1]⟩
            have hIncOk : OwnedEndpoints.inc P.H C.input ((cfgAlgsRC lrV2 P).inRoots s)
                ((cfgAlgsRC lrV2 P).inOpen s) ((cfgAlgsRC lrV2 P).inSlot s) P.tokenRoot
                ((cfgAlgsRC lrV2 P).tokenOpen s) (inEnteredState P before) =
                .ok (seg, cur1.pairs, cur1.census, tokR.2) := by
              rw [hIncStep, hOpenMAH, hcA, hcH]; dsimp only [Bind.bind, Except.bind]
              rw [hcT]; dsimp only; rw [hTokOpen]; dsimp only; rw [hTokVer]; dsimp only
              rw [hOutNil]; rfl
            cases hEnc : encodeInstalledJInR lrV2 P.H P.stageTag (InWire.jInStageGeom C.input) seg
                before.owner.sourceSeal.root before.binding wireStart (posTag P.H tokR.2) with
            | error eEnc =>
              exact False.elim (in_encode_contradictR lrV2 P s before eEnc hData seg cur1.pairs cur1.census tokR.2 hIncOk hEnc)
            | ok frame =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.mapError]
              dsimp only [inEnteredState]
              rw [hEnc]; dsimp only
              have hEncPure := encodeInstalledJInR_ok_eq_pure P.H P.stageTag (InWire.jInStageGeom C.input) seg
                before.owner.sourceSeal.root before.binding wireStart (posTag P.H tokR.2) frame hEnc
              rw [hPH] at hEncPure; dsimp only [seg] at hEncPure
              rw [hResSlots]; unfold jIncOpenEndProg
              simp only [PProg.run_andThen, PProg.run, Option.isSome_some]
              rw [hOpenRun']; simp only [Option.isSome_some, Bool.and_self]
              rw [hTokRun']; dsimp only
              rw [posTagKeyed_run Lq (by omega) JTrTag.stage.key tokR.2 hTokKey G]
              unfold jIncAssemble; dsimp only
              rw [hOutNil]; dsimp only [List.isEmpty_nil, ↓reduceIte]
              rw [hEncPure]; rfl

end IncRun


/-! ## 4. Owned Non-Vacuity Fixture & Discriminating Failure Controls -/

section NonVacuity

private theorem fx_resIndepH_fail :
    ¬ ResIndepH (PProg.dep (none, ⟨[], by decide⟩) (fun d => PProg.ret d) : PProg (QB (2 ^ 20)) Dig Dig) := by
  intro h
  have heq := h (fun _ => zeroDig) (fun _ => List.Vector.replicate 32 (1 : UInt8)) (fun _ => zeroDig) 0
  have hne : (zeroDig : Dig) ≠ List.Vector.replicate 32 (1 : UInt8) := by decide
  exact hne heq

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin blocks
  premises k := k = ⟨0, by decide⟩
  honestAccepts k :=
    ResIndepH (PProg.ret k.val : PProg (QB (2 ^ 20)) Dig ℕ) ∧
    (∀ P cx, StgSame ((shieldConfigR lrV2 P).input.bp cx) jIncP0) ∧
    (∀ P : ShieldInstance, StgSame ((shieldConfigR lrV2 P).middle k) cBlkP) ∧
    (∀ P : ShieldInstance, StgSame (shieldConfigR lrV2 P).output.bp cCfg.output.bp) ∧
    (∀ (P : ShieldInstance), (shieldConfigR lrV2 P).input.lay.aRows = 41 ∧
      (shieldConfigR lrV2 P).output.lay.aRows = 76) ∧
    ¬ ResIndepH (PProg.dep (none, ⟨[], by decide⟩) (fun d => PProg.ret d) : PProg (QB (2 ^ 20)) Dig Dig)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨⟨0, by decide⟩, rfl, resIndepH_ret _, shieldConfigR_inc_stgSame,
   fun P => shieldConfigR_blk_stgSame P ⟨0, by decide⟩, shieldConfigR_outc_stgSame,
   fun P => ⟨(incLay_dims P).1, (outcLay_dims P).1⟩, fx_resIndepH_fail⟩

end NonVacuity

end ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn
