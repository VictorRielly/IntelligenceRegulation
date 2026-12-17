/-
Actual immutable committed source through the original fixed-answer stage programs.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DClaimsWeights

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageSource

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

/-- The ORIGINAL joint commitment stored in the fresh native owner. -/
def stageJointSource (s : NativeSample) (od : OracleData) : Committed :=
  ⟨⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase,s.joint.sourcePads.map Fp2.fromBase,s.joint.sourceU⟩,od⟩

/-- Fresh initialization stores precisely the SAME sampled source and SAME original oracle metadata. -/
theorem stageSource_start (s : NativeSample) (t : Tr) (od : OracleData) :
    (mkStartState s t od).owner.sourceSeal.source = stageJointSource s od := rfl

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- A successful ORIGINAL input stage preserves the ENTIRE sealed owner source, not merely pair custody. -/
theorem stageSource_input {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0) (s : NativeSample)
    (tok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jIncFixedProg L hL cs C s tok active before).res H u base).1 = some p) :
    p.1.owner.sourceSeal = before.owner.sourceSeal := by
  obtain ⟨c,hp,sps,o,te,hs,_,_⟩ := inc_stage_witnesses hL cs C hStg s tok active before H u base (by rw [h]; rfl)
  let e := incEndAt hL C s before tok c.am.1 c.slots.1 c.am.2.1 c.am.2.2.1 c.slots.2.1
    c.slots.2.2.1 c.slots.2.2.2 H u (inputEndBase base)
  have hv := jIncFixedProgGen_res_eq hL cs (.inl .inA) (.inl (.segM ⟨0,by decide⟩)) (.inl .inH)
    rfl rfl rfl C hStg s tok active before H u base c.bind hp.1 c.am hp.2.1 c.slots hp.2.2
  change (jIncFixedProg L hL cs C s tok active before).res H u base = _ at hv
  rw [hv,inc_end_value] at h
  change (jIncAssemble C before c.bind.2 c.bind.1 e.tag c.slots.2.1 c.slots.2.2.1 e.mah.1 e.token.1 e.token.2).1 = some p at h
  rw [hs] at h
  exact (input_assemble_owner C before c.bind.2 c.bind.1 e.tag c.slots.2.1 sps e.cur e.mah.1 e.token.1 e.token.2 p h).1

/-- The ORIGINAL generic block preserves the ENTIRE sealed source at its SAME native assembler. -/
theorem stageSource_block_gen {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jBlkFixedProgGen L hL cs tidA tidM tidH hdM C bad s k active before ws).res H u base).1 = some p) :
    p.1.owner.sourceSeal = before.owner.sourceSeal := by
  rw [jBlkFixedProgGen_res_eq hL cs tidA tidM
    tidH hdM C bad hStg s k active before ws H u base _ rfl _ rfl _ rfl _ rfl] at h
  generalize hrAM : (jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base = rAM at h
  generalize hrH : (jBlkDrawHProg L hL cs tidH s k rAM.2.1.root rAM.2.2.getRoot rAM.1).res H u
    (base + jBlkCommitAMLen tidA tidM) = rH at h
  let act := active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
    (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
    (BlockSources.packSource BlockSources.shieldH ((s.middle k).h rH.1)).isSome && !bad k rH.1
  generalize hrB : (jBlkBodyProg L hL C s k before act rH.1 (cast (congrArg MerkleLevels hdM) rAM.2.2) rH.2.2).res H u
    (base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH) = rBdy at h
  rw [jBlkEndProg_res_eq hL cs C s k _ before ws _ _ _ _ _ _ H u _ _ rfl _ rfl _ rfl] at h
  rcases rBdy with ⟨_ | ⟨sps,cur⟩,mo,tr⟩
  · rw [B1StageRunIn.jBlkAssemble_none] at h
    cases h
  · have ho := block_assemble_owner C k _ before ws _ _ _ _ sps cur mo _ _ p h
    exact ho.1

/-- The actual block family preserves the SAME original sealed source with all oracle metadata. -/
theorem stageSource_block {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jBlkFixedProg L hL cs C bad s k active before ws).res H u base).1 = some p) :
    p.1.owner.sourceSeal = before.owner.sourceSeal :=
  stageSource_block_gen hL cs (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))) (.inr (.blkH k)) rfl
    C bad hStg s k active before ws H u base p h

/-- Original chain induction preserves the SAME full commitment at its end and EVERY entered block. -/
theorem stageSource_chain {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample)
    (H : QB L → Dig) (u : ℕ → Dig) (origin : Committed) (m : ℕ) :
    ∀ (start : ℕ) (hb : start + m ≤ blocks) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
      (base : ℕ) (p : WireRun.RunState Committed × List Frame × Dig),
      before.owner.sourceSeal.source = origin →
      ((jBlkChainFixedProg L hL cs C bad s start m hb active before ws).res H u base).1 = some p →
      p.1.owner.sourceSeal.source = origin ∧
      ∀ k : Fin blocks, start ≤ k.val → k.val < start + m →
        ∃ (act : Bool) (bf : WireRun.RunState Committed) (prev : Dig) (q : WireRun.RunState Committed × Frame × Dig),
          bf.owner.sourceSeal.source = origin ∧
          ((jBlkFixedProg L hL cs C bad s k act bf prev).res H u (base + jBlkLen * (k.val - start))).1 = some q ∧
          p.2.1[k.val - start]? = some q.2.1 := by
  induction m with
  | zero =>
    intro start hb active before ws base p hsrc h
    unfold jBlkChainFixedProg at h
    cases active
    · cases h
    · change some (before,[],ws) = some p at h
      cases Option.some.inj h
      refine ⟨hsrc,?_⟩
      intro k hlo hhi
      omega
  | succ m ih =>
    intro start hb active before ws base p hsrc h
    unfold jBlkChainFixedProg at h
    rw [PProg.res_andThen H u _ _ jBlkLen base
      (B1StageRunIn.jBlkFixedProg_ptLen_resIndepH hL cs C hStg bad s ⟨start,by omega⟩ active before ws).1] at h
    generalize hr : (jBlkFixedProg L hL cs C bad s ⟨start,by omega⟩ active before ws).res H u base = r at h
    rcases r with ⟨_ | ⟨st',f,e⟩,t⟩
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (jBlkLen * m) (base + jBlkLen)
        (B1StageRunIn.jBlkChainFixedProg_ptLen_resIndepH hL cs C hStg bad s (start + 1) m (by omega) false _ ws).1] at h
      cases h
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (jBlkLen * m) (base + jBlkLen)
        (B1StageRunIn.jBlkChainFixedProg_ptLen_resIndepH hL cs C hStg bad s (start + 1) m (by omega) true st' e).1] at h
      generalize hrest : (jBlkChainFixedProg L hL cs C bad s (start + 1) m (by omega) true st' e).res H u
        (base + jBlkLen) = rest at h
      rcases rest with ⟨_ | ⟨st'',fs,e''⟩,t'⟩
      · cases h
      · have hf : p.2.1 = f :: fs :=
          (congrArg (fun q : WireRun.RunState Committed × List Frame × Dig => q.2.1) (Option.some.inj h)).symm
        have hkeep := stageSource_block hL cs C bad hStg s ⟨start,by omega⟩ active before ws H u base
          (st',f,e) (by rw [hr])
        have hcur := (congrArg (fun se => se.source) hkeep).trans hsrc
        obtain ⟨hlast,hvisit⟩ := ih (start + 1) (by omega) true st' e (base + jBlkLen) (st'',fs,e'') hcur (by rw [hrest])
        refine ⟨?_,?_⟩
        · have hs : p.1 = st'' :=
            (congrArg (fun q : WireRun.RunState Committed × List Frame × Dig => q.1) (Option.some.inj h)).symm
          rw [hs]
          exact hlast
        · intro k hlo hhi
          by_cases hk0 : k.val = start
          · have hk : k = ⟨start,by omega⟩ := Fin.ext hk0
            refine ⟨active,before,ws,(st',f,e),hsrc,?_,?_⟩
            · rw [hk0,Nat.sub_self,Nat.mul_zero,Nat.add_zero,hk,hr]
            · rw [hf,hk0,Nat.sub_self]
              rfl
          · obtain ⟨act,bf,prev,q,hbf,hq,hframe⟩ := hvisit k (by omega) (by omega)
            refine ⟨act,bf,prev,q,hbf,?_,?_⟩
            · rw [show base + jBlkLen * (k.val - start) = base + jBlkLen + jBlkLen * (k.val - (start + 1)) by
                rw [show k.val - start = (k.val - (start + 1)) + 1 by omega,Nat.mul_succ]; omega]
              exact hq
            · rw [hf,show k.val - start = (k.val - (start + 1)) + 1 by omega]
              exact hframe

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic dInstStatic verdictOf jInBase jBlkBase)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Stages StagesOk)

/-- At the SAME accepted original stages, input output, output input and ALL block inputs
carry the original sampler commitment, including EXACT oracle metadata. -/
theorem stageSource_stages {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (u : ℕ → Dig) (d : Stages)
    (hd : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d) :
    let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    let C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))
    let h := SolB1DRunCuts.headAt hL cfg hdom hsh cs s (verdictOf x) H u
    let origin := stageJointSource s h.source
    d.input.1.owner.sourceSeal.source = origin ∧ d.block.1.owner.sourceSeal.source = origin ∧
      ∀ k : Fin blocks, ∃ (act : Bool) (before : WireRun.RunState Committed) (ws : Dig)
        (q : WireRun.RunState Committed × Frame × Dig),
        before.owner.sourceSeal.source = origin ∧
        ((jBlkFixedProg L hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg (verdictOf x))) s k act before ws).res
          H u (jBlkBase + jBlkLen * k.val)).1 = some q ∧ d.block.2.1[k.val]? = some q.2.1 := by
  intro s C h origin
  have hk := stageSource_input hL cs C
    (B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg (verdictOf x))) s h.token true
    (mkStartState s h.header h.source) H u jInBase d.input hd.1
  have hi := (congrArg (fun se => se.source) hk).trans (stageSource_start s h.header h.source)
  have hc := stageSource_chain hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg (verdictOf x)))
    (B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg (verdictOf x))) s H u origin blocks
    0 (by decide) true d.input.1 d.input.2.2 jBlkBase d.block hi hd.2.1
  refine ⟨hi,hc.1,?_⟩
  intro k
  obtain ⟨act,before,ws,q,hbf,hq,hframe⟩ := hc.2 k (Nat.zero_le _) k.isLt
  exact ⟨act,before,ws,q,hbf,by simpa only [Nat.sub_zero] using hq,by simpa only [Nat.sub_zero] using hframe⟩

/-- One-sided complete sampler commitment: rows AND the SAME original oracle are retained. -/
theorem stageSource_sample_committed {Hdr PB Theta : Type}
    {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (od : OracleData) :
    stageJointSource (dSampleStatic R hR hW hIn hOut cfg dBase x cs) od =
      ⟨SolB1DTowerArrays.towerArrayJoint hR hW hIn hOut cfg dBase x cs,od⟩ := rfl

/-- The ACTUAL original output-input joint commitment equals the sampler commitment, including its oracle.
This is derived from the SAME original accepted stages, without a caller source-equality premise. -/
theorem stageSource_joint {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (u : ℕ → Dig) (d : Stages)
    (hd : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d) :
    let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    let h := SolB1DRunCuts.headAt hL cfg hdom hsh cs s (verdictOf x) H u
    d.block.1.owner.sourceSeal.source = ⟨SolB1DTowerArrays.towerArrayJoint hR hW hIn hOut cfg dBase x cs,h.source⟩ := by
  intro s h
  have hs := stageSource_stages hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d hd
  dsimp only at hs
  exact hs.2.1.trans (stageSource_sample_committed hR hW hIn hOut cfg dBase x cs h.source)

/-- Conclusion predicate for the SAME ORIGINAL first joint FoldW2 source projection. -/
def stageJointSwitchOk {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (source : Committed) (coins : ProverTower.TowerCoins)
    (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (fresh : List Fp2)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) : Prop :=
  let rows := ((B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
    (source.source.u.take IdealL1DrawsBridge.jJointSrcShp.maskWords) target sum eps tr coins).res H u base).2.1
  ProverCommit.sourceRowsOk IdealL1DrawsBridge.jJointW2Shp rows = true ∧ rows.u = fresh

/-- The ORIGINAL first joint FoldW2 at the ACTUAL committed stage source now has its SAME source validity and fresh U.
Only the source identity is transported; coefficients, target, challenges and oracle answers remain original. -/
theorem stageSource_joint_switch {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (u : ℕ → Dig) (d : Stages)
    (hd : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d)
    (tid : JTreeId) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (base : ℕ) :
    stageJointSwitchOk hL cs tid d.block.1.owner.sourceSeal.source
      (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch coeff target sum eps tr
      (SolB1DTowerCoins.towerCoinsU (IdealL1DrawsBridge.headLaterCoins tJ cs.1.1.2.1.2.2.2)) H u base := by
  have he := stageSource_joint hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d hd
  dsimp only at he
  have hk := SolB1DTowerArrays.towerArray_joint_stage hR hW hIn hOut cfg dBase hL x cs tid
    (SolB1DRunCuts.headAt hL cfg hdom hsh cs (dSampleStatic R hR hW hIn hOut cfg dBase x cs) (verdictOf x) H u).source
    coeff target sum eps tr H u base
  change stageJointSwitchOk hL cs tid
    ⟨SolB1DTowerArrays.towerArrayJoint hR hW hIn hOut cfg dBase x cs,
      (SolB1DRunCuts.headAt hL cfg hdom hsh cs (dSampleStatic R hR hW hIn hOut cfg dBase x cs) (verdictOf x) H u).source⟩
    (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch coeff target sum eps tr
    (SolB1DTowerCoins.towerCoinsU (IdealL1DrawsBridge.headLaterCoins tJ cs.1.1.2.1.2.2.2)) H u base at hk
  exact (congrArg (fun source : Committed => stageJointSwitchOk hL cs tid source
    (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch coeff target sum eps tr
    (SolB1DTowerCoins.towerCoinsU (IdealL1DrawsBridge.headLaterCoins tJ cs.1.1.2.1.2.2.2)) H u base) he).mpr hk

/-- One-sided sampler normal form: EXACT original stored rows are the existing sampled joint rows. -/
theorem stageSource_sample {Hdr PB Theta : Type}
    {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (od : OracleData) :
    (stageJointSource (dSampleStatic R hR hW hIn hOut cfg dBase x cs) od).source =
      SolB1DTowerArrays.towerArrayJoint hR hW hIn hOut cfg dBase x cs := rfl

noncomputable def stageSourceReady {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (u : ℕ → Dig) : Prop :=
  ∃ d : Stages, StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d ∧
    let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    let C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))
    let h := SolB1DRunCuts.headAt hL cfg hdom hsh cs s (verdictOf x) H u
    let origin := stageJointSource s h.source
    d.input.1.owner.sourceSeal.source = origin ∧ d.block.1.owner.sourceSeal.source = origin ∧
      ∀ k : Fin blocks, ∃ (act : Bool) (before : WireRun.RunState Committed) (ws : Dig)
        (q : WireRun.RunState Committed × Frame × Dig),
        before.owner.sourceSeal.source = origin ∧
        ((jBlkFixedProg L hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg (verdictOf x))) s k act before ws).res
          H u (jBlkBase + jBlkLen * k.val)).1 = some q ∧ d.block.2.1[k.val]? = some q.2.1

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk accepted_ends asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)

/-- Acceptance constructs the ORIGINAL stage cuts and full-source equalities INTERNALLY, for every installed coin. -/
theorem stageSource_ready {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig)
    (ha : B1ShapeIndep.jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    stageSourceReady hL R hR hW hIn hOut cfg hdom hsh dBase x cs (fun _ => zeroDig) (extend v) := by
  have hok := (B1ShapeIndep.jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 x cs
    (fun _ => zeroDig) v).mp ha
  obtain ⟨e,he⟩ := accepted_ends hL R hR hW hIn hOut cfg hdom hsh dBase x cs (fun _ => zeroDig) (extend v) hok
  exact ⟨e.stages,he.1,stageSource_stages hL R hR hW hIn hOut cfg hdom hsh dBase x cs
    (fun _ => zeroDig) (extend v) e.stages he.1⟩

/-- Changing ONLY original source commitment metadata changes the SAME original initialized sealed source. -/
theorem stageSource_changed_oracle (s : NativeSample) (t : Tr) (od : OracleData) :
    (mkStartState s t {od with root := zeroDig}).owner.sourceSeal.source ≠
      (mkStartState s t {od with root := SolB1DFixedDraws.fixtureOne}).owner.sourceSeal.source := by
  intro he
  have hr := congrArg (fun c : Committed => c.oracle.root) he
  change zeroDig = SolB1DFixedDraws.fixtureOne at hr
  have hn : zeroDig ≠ SolB1DFixedDraws.fixtureOne := by decide +kernel
  exact hn hr

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)

/-- The REAL deployed accepting vector supplies SAME full source commitments and original cuts for every
admitted input, all installed coins and all26 blocks. The ORIGINAL source-metadata failure control is included. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit), ∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB),
        stageSourceReady le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v))) ∧
    ∀ (s : NativeSample) (t : Tr) (od : OracleData),
      (mkStartState s t {od with root := zeroDig}).owner.sourceSeal.source ≠
        (mkStartState s t {od with root := SolB1DFixedDraws.fixtureOne}).owner.sourceSeal.source

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_,stageSource_changed_oracle⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd y cs => stageSource_ready le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid
    admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) admDom admSh dBase ⟨admX⟩ (vJ B W v) ha (asAdm y) cs⟩

/-- The failure control still observes the ORIGINAL native initialized commitment. -/
theorem nonVacuity_discriminates (s : NativeSample) (t : Tr) (od : OracleData) :
    (mkStartState s t {od with root := zeroDig}).owner.sourceSeal.source ≠
      (mkStartState s t {od with root := SolB1DFixedDraws.fixtureOne}).owner.sourceSeal.source :=
  stageSource_changed_oracle s t od

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageSource
