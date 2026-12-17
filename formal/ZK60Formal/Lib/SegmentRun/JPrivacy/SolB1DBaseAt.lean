/-
BASE reconstruction at original stage sources, discharging the named source producer inputs.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DStageSource
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DBlockSource
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXBase2

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DBaseAt

open ZK60 ZK60.Exec ZK60.B6b.TowerExec ZK60.HonestShield ZK60.HonestClassify ZK60.ZKHonest
open ZK60.ProtocolClassify ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (jJointSrcShp jBlockSrcShp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (jJointW4Shp jBlockW4Shp tailBaseCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Stages StagesOk asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (gB)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (blkSrcA blkSrcH)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase2 (ZkdxJointBaseEq ZkdxBlockBaseEq ZkdxBaseJointSourceOpen ZkdxBaseBlockSourceOpen)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- Generic structure eta, proved before any installed commitment is present. -/
theorem baseAt_committed_eta (source : Committed) : (⟨source.source,source.oracle⟩ : Committed) = source := rfl

/-- Joint BASE conclusion at the SAME original first fold and SAME original suffix, with explicit source and coins. -/
def baseAtJointResult {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB) (tid : JTreeId)
    (source : Committed) (coins : TowerCoins) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (base1 : ℕ)
    (b2 : Batch) (c : ZK60.B6b.BaseCoins shdP_K jJointW4Shp.width jJointW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base2 : ℕ) : Prop :=
  let r1 := (B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
    (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res H u base1
  ZkdxJointBaseEq hL cs ⟨r1.2.1,r1.2.2⟩ b2 coins c H u base2

/-- Block BASE conclusion at the SAME original first fold and SAME original suffix. -/
def baseAtBlockResult {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks)
    (tid : JTreeId) (source : SourceRows) (coins : TowerCoins) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (base1 : ℕ) (b2 : Batch) (c : ZK60.B6b.BaseCoins shdP_K jBlockW4Shp.width jBlockW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base2 : ℕ) : Prop :=
  let r1 := (B1TowerBlk.blockTowerFoldW2Prog L hL cs tid gB jBlockSrcShp source coeff
    target sum eps tr coins).res H u base1
  ZkdxBlockBaseEq hL cs k ⟨r1.2.1,r1.2.2⟩ b2 coins c H u base2

variable {Hdr PB Theta : Type} {R : ClassifyRunPublicP shieldS0}
  (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Theta R) (dBase : ShieldSample.Draws)

/-- The named joint source input is DISCHARGED at the SAME original accepted output input state. -/
theorem baseAt_joint_open {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (hdom : (startMsg cfg.domain).length ≤ L) (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (u : ℕ → Dig) (d : Stages)
    (hd : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d) :
    ZkdxBaseJointSourceOpen hR hW hIn hOut cfg dBase x cs d.block.1.owner.sourceSeal.source.source := by
  have hs := SolB1DStageSource.stageSource_joint hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d hd
  dsimp only at hs
  unfold ZkdxBaseJointSourceOpen
  have hr := congrArg (fun source : Committed => source.source) hs
  dsimp only at hr
  exact hr

/-- The named block source input is DISCHARGED at the ORIGINAL preprocessing union, including full H-owned U. -/
theorem baseAt_block_open {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) (odA odH : OracleData) (claims : BlockSrc) (ws : List Fp2) :
    let sample := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    ZkdxBaseBlockSourceOpen hR hW hIn hOut cfg dBase x cs k bga
      (B1TowerBlk.blkPrepTuple gB (unionShape gB) ⟨blkSrcA (sample.middle k),odA⟩
        ⟨blkSrcH (sample.middle k) bga,odH⟩ claims ws).1 := by
  exact SolB1DBlockSource.blockSource_prep hL hR hW hIn hOut cfg dBase x cs k bga odA odH claims ws

/-- BASE at the ACTUAL original joint stage commitment. NO source/coin/BASE reconstruction premise is added. -/
theorem baseAt_joint {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (hdom : (startMsg cfg.domain).length ≤ L) (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (u : ℕ → Dig) (d : Stages)
    (hd : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d)
    (tid : JTreeId) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (base1 : ℕ) (b2 : Batch) (base2 : ℕ) :
    baseAtJointResult hL cs tid d.block.1.owner.sourceSeal.source
      (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch coeff target sum eps tr base1 b2
      (tailBaseCoins tJ cs.1.1.2.1.2.2.2) H u base2 := by
  have ho := baseAt_joint_open hR hW hIn hOut cfg dBase hL hdom hsh x cs H u d hd
  have hp := ZkSDXBase2.zkdx_joint_base_actual hR hW hIn hOut cfg dBase hL x cs
    d.block.1.owner.sourceSeal.source.source ho tid d.block.1.owner.sourceSeal.source.oracle
    coeff target sum eps tr base1 b2 H u base2
  change baseAtJointResult hL cs tid
    ⟨d.block.1.owner.sourceSeal.source.source,d.block.1.owner.sourceSeal.source.oracle⟩
    (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch coeff target sum eps tr base1 b2
    (tailBaseCoins tJ cs.1.1.2.1.2.2.2) H u base2 at hp
  exact (congrArg (fun source : Committed => baseAtJointResult hL cs tid source
    (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch coeff target sum eps tr base1 b2
    (tailBaseCoins tJ cs.1.1.2.1.2.2.2) H u base2) (baseAt_committed_eta d.block.1.owner.sourceSeal.source)).mp hp

/-- BASE at EVERY ORIGINAL native block preprocessing source, for any original emitted oracle metadata and H draw.
Both named source inputs are producer theorems, never final caller assumptions. -/
theorem baseAt_block {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) (odA odH : OracleData) (claims : BlockSrc) (ws : List Fp2)
    (tid : JTreeId) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (base1 : ℕ)
    (b2 : Batch) (H : QB L → Dig) (u : ℕ → Dig) (base2 : ℕ) :
    let sample := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    baseAtBlockResult hL cs k tid (B1TowerBlk.blkPrepTuple gB (unionShape gB) ⟨blkSrcA (sample.middle k),odA⟩
      ⟨blkSrcH (sample.middle k) bga,odH⟩ claims ws).1 (sample.middle k).tower coeff target sum eps tr base1 b2
      (tailBaseCoins (tB k) (cs.1.1.2.2 k).2.2.2) H u base2 := by
  intro sample
  have ho := baseAt_block_open hR hW hIn hOut cfg dBase hL x cs k bga odA odH claims ws
  dsimp only at ho
  exact ZkSDXBase2.zkdx_block_base_actual hR hW hIn hOut cfg dBase hL x cs k bga _ ho tid
    coeff target sum eps tr base1 b2 H u base2

/-- Combined conclusion over the SAME original stage cuts and original joint/all26 block first folds. -/
noncomputable def baseAtReady {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : JAdmInput R)
    (cs : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (u : ℕ → Dig) (d : Stages) : Prop :=
  (∀ (tid : JTreeId) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (base1 : ℕ) (b2 : Batch) (base2 : ℕ),
    baseAtJointResult hL cs tid d.block.1.owner.sourceSeal.source
      (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch coeff target sum eps tr base1 b2
      (tailBaseCoins tJ cs.1.1.2.1.2.2.2) H u base2) ∧
  ∀ (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) (odA odH : OracleData) (claims : BlockSrc) (ws : List Fp2)
    (tid : JTreeId) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (base1 : ℕ) (b2 : Batch) (base2 : ℕ),
    let sample := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    baseAtBlockResult hL cs k tid (B1TowerBlk.blkPrepTuple gB (unionShape gB) ⟨blkSrcA (sample.middle k),odA⟩
      ⟨blkSrcH (sample.middle k) bga,odH⟩ claims ws).1 (sample.middle k).tower coeff target sum eps tr base1 b2
      (tailBaseCoins (tB k) (cs.1.1.2.2 k).2.2.2) H u base2

/-- Actual-source BASE conclusions for the SAME original accepted stages, with BOTH source producer inputs discharged. -/
theorem baseAt_ready {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (hdom : (startMsg cfg.domain).length ≤ L) (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (u : ℕ → Dig) (d : Stages)
    (hd : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d) :
    baseAtReady hR hW hIn hOut cfg dBase hL x cs H u d := by
  refine ⟨?_,?_⟩
  · intro tid coeff target sum eps tr base1 b2 base2
    exact baseAt_joint hR hW hIn hOut cfg dBase hL hdom hsh x cs H u d hd tid coeff target sum eps tr base1 b2 base2
  · intro k bga odA odH claims ws tid coeff target sum eps tr base1 b2 base2
    exact baseAt_block hR hW hIn hOut cfg dBase hL x cs k bga odA odH claims ws tid coeff target sum eps tr base1 b2 H u base2

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords)

/-- Original BASE masked-target sensitivity: changing ONE weight changes the SAME native dot result. -/
theorem baseAt_failure :
    dot ZkSDXBase1.zkdxNVWeights (idealExtWords ZkSDXBase1.zkdxNVMsg) ≠
      dot (idealExtWords (fun _ : Fin 1 => (0 : shdP_K))) (idealExtWords ZkSDXBase1.zkdxNVMsg) :=
  ZkSDXBase1.nonVacuity_discriminates

/-- REAL deployed accepting vectors realize the original accepted stage cuts AND actual-source BASE reconstruction
for every admitted input and installed full coin. Original masked-target failure control is included. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin ZK60.J.blocks → JBlkFirstRung) (tB : Fin ZK60.J.blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit), ∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB), ∃ d : Stages,
        StagesOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) d ∧
        baseAtReady admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS)
          dBase le_rfl (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) d) ∧
    dot ZkSDXBase1.zkdxNVWeights (idealExtWords ZkSDXBase1.zkdxNVMsg) ≠
      dot (idealExtWords (fun _ : Fin 1 => (0 : shdP_K))) (idealExtWords ZkSDXBase1.zkdxNVMsg)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_,baseAt_failure⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  refine ⟨v,ha,?_⟩
  intro vd y cs
  obtain ⟨d,hd,_⟩ := SolB1DStageSource.stageSource_ready le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid
    admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) admDom admSh dBase ⟨admX⟩ (vJ B W v) ha (asAdm y) cs
  exact ⟨d,hd,baseAt_ready admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
    (jDeployedConfigS admRunS) dBase le_rfl admDom admSh (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) d hd⟩

/-- The exact same original BASE masked-target control. -/
theorem nonVacuity_discriminates :
    dot ZkSDXBase1.zkdxNVWeights (idealExtWords ZkSDXBase1.zkdxNVMsg) ≠
      dot (idealExtWords (fun _ : Fin 1 => (0 : shdP_K))) (idealExtWords ZkSDXBase1.zkdxNVMsg) := baseAt_failure

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DBaseAt
