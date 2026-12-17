/-
Outgoing later-rung coefficient words at the deployed tower side: for EVERY answer vector the
public readers `towSideAt .. |>.jdOf` (joint) and `.bdOf .. k` (all 26 blocks) give draws at which
the ORIGINAL generator / outgoing words of all three transitions of each of the 27 towers are the
ideal words of `batWeight` at AstParams' own retained parameters. Coefficient algebra only.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXW2
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDTowAt

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXW3

open scoped BigOperators
open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.Circuit ZK60.J
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hbij abLabShape)
open ZK60.HonestClassify (ofK)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
  (idealExtWords jJointSrcShp jJointW2Shp jBlockSrcShp jBlockW2Shp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (jJointW3Shp jJointW4Shp jBlockW3Shp jBlockW4Shp)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerPack (towerPackMasked towerPackBase towerPack_capacity)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams
  (RungDraws JointTowerDraws BlkTowerDraws rungPub astJointRung jointW2 jointW3 astBlkRung blkW2 blkW3
    matrixLayout baseLayout)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXW2
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt)

/-- The raw coefficient-word statements of the joint tower's three transitions at its draws. -/
def ZkdxwJoint (jd : JointTowerDraws) : Prop :=
  (let P := (astJointRung jd).P
    let pairs := List.ofFn (fun t : Fin ZK60.J.sourceRung.checks =>
      ((jd.first.s t).val, ofK shdP_U shdP_hbij (jd.first.al t), ofK shdP_U shdP_hbij (jd.first.be t)))
    let gen := (generatorWeights 21 jJointSrcShp jJointSrcShp.maskWords jJointW2Shp pairs).getD []
    let out := laterWeights jJointSrcShp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin ZK60.J.sourceRung.foldRounds => jd.first.rho i))
      (ofK shdP_U shdP_hbij jd.first.sig) (ofK shdP_U shdP_hbij jd.first.eps)
    generatorWeights 21 jJointSrcShp jJointSrcShp.maskWords jJointW2Shp pairs = some gen ∧
      gen.length = jJointW2Shp.rows * jJointW2Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jJointW2Shp.rows * jJointW2Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jJointSrcShp jJointW2Shp 15823 (Or.inl zkdxw_mem_jsrc)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jJointW2Shp.rows * jJointW2Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jJointSrcShp jJointW2Shp 15823 (Or.inl zkdxw_mem_jsrc)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jJointW2Shp.rows * jJointW2Shp.width) =>
        (jointW2 jd).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) ∧
  (let P := (jointW2 jd).P
    let pairs := List.ofFn (fun t : Fin ZK60.J.w2.checks =>
      ((jd.w2.s t).val, ofK shdP_U shdP_hbij (jd.w2.al t), ofK shdP_U shdP_hbij (jd.w2.be t)))
    let gen := (generatorWeights 21 jJointW2Shp jJointW2Shp.maskWords jJointW3Shp pairs).getD []
    let out := laterWeights jJointW2Shp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin ZK60.J.w2.foldRounds => jd.w2.rho i))
      (ofK shdP_U shdP_hbij jd.w2.sig) (ofK shdP_U shdP_hbij jd.w2.eps)
    generatorWeights 21 jJointW2Shp jJointW2Shp.maskWords jJointW3Shp pairs = some gen ∧
      gen.length = jJointW3Shp.rows * jJointW3Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jJointW3Shp.rows * jJointW3Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jJointW2Shp jJointW3Shp 771 (Or.inl zkdxw_mem_jw2)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jJointW3Shp.rows * jJointW3Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jJointW2Shp jJointW3Shp 771 (Or.inl zkdxw_mem_jw2)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jJointW3Shp.rows * jJointW3Shp.width) =>
        (jointW3 jd).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) ∧
  (let P := (jointW3 jd).P
    let pairs := List.ofFn (fun t : Fin ZK60.J.w3.checks =>
      ((jd.w3.s t).val, ofK shdP_U shdP_hbij (jd.w3.al t), ofK shdP_U shdP_hbij (jd.w3.be t)))
    let gen := (generatorWeights 21 jJointW3Shp jJointW3Shp.maskWords jJointW4Shp pairs).getD []
    let out := laterWeights jJointW3Shp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin ZK60.J.w3.foldRounds => jd.w3.rho i))
      (ofK shdP_U shdP_hbij jd.w3.sig) (ofK shdP_U shdP_hbij jd.w3.eps)
    generatorWeights 21 jJointW3Shp jJointW3Shp.maskWords jJointW4Shp pairs = some gen ∧
      gen.length = jJointW4Shp.rows * jJointW4Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jJointW4Shp.rows * jJointW4Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jJointW3Shp jJointW4Shp 773 (Or.inr zkdxw_mem_jw3)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jJointW4Shp.rows * jJointW4Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jJointW3Shp jJointW4Shp 773 (Or.inr zkdxw_mem_jw3)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jJointW4Shp.rows * jJointW4Shp.width) =>
        batWeight (jointW3 jd).P ((jointW3 jd).e (Fin.cast 
          (by decide : jJointW4Shp.rows * jJointW4Shp.width = ZK60.J.base.width) j))))

/-- The raw coefficient-word statements of one block tower's three transitions at its draws. -/
def ZkdxwBlk (bd : BlkTowerDraws) : Prop :=
  (let P := (astBlkRung bd).P
    let pairs := List.ofFn (fun t : Fin firstRungV2.checks =>
      ((bd.first.s t).val, ofK shdP_U shdP_hbij (bd.first.al t), ofK shdP_U shdP_hbij (bd.first.be t)))
    let gen := (generatorWeights 21 jBlockSrcShp jBlockSrcShp.maskWords jBlockW2Shp pairs).getD []
    let out := laterWeights jBlockSrcShp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin firstRungV2.foldRounds => bd.first.rho i))
      (ofK shdP_U shdP_hbij bd.first.sig) (ofK shdP_U shdP_hbij bd.first.eps)
    generatorWeights 21 jBlockSrcShp jBlockSrcShp.maskWords jBlockW2Shp pairs = some gen ∧
      gen.length = jBlockW2Shp.rows * jBlockW2Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jBlockW2Shp.rows * jBlockW2Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jBlockSrcShp jBlockW2Shp 32203 (Or.inl zkdxw_mem_bsrc)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jBlockW2Shp.rows * jBlockW2Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jBlockSrcShp jBlockW2Shp 32203 (Or.inl zkdxw_mem_bsrc)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jBlockW2Shp.rows * jBlockW2Shp.width) =>
        (blkW2 bd).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) ∧
  (let P := (blkW2 bd).P
    let pairs := List.ofFn (fun t : Fin w2V2.checks =>
      ((bd.w2.s t).val, ofK shdP_U shdP_hbij (bd.w2.al t), ofK shdP_U shdP_hbij (bd.w2.be t)))
    let gen := (generatorWeights 21 jBlockW2Shp jBlockW2Shp.maskWords jBlockW3Shp pairs).getD []
    let out := laterWeights jBlockW2Shp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin w2V2.foldRounds => bd.w2.rho i))
      (ofK shdP_U shdP_hbij bd.w2.sig) (ofK shdP_U shdP_hbij bd.w2.eps)
    generatorWeights 21 jBlockW2Shp jBlockW2Shp.maskWords jBlockW3Shp pairs = some gen ∧
      gen.length = jBlockW3Shp.rows * jBlockW3Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jBlockW3Shp.rows * jBlockW3Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jBlockW2Shp jBlockW3Shp 735 (Or.inl zkdxw_mem_bw2)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jBlockW3Shp.rows * jBlockW3Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jBlockW2Shp jBlockW3Shp 735 (Or.inl zkdxw_mem_bw2)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jBlockW3Shp.rows * jBlockW3Shp.width) =>
        (blkW3 bd).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) ∧
  (let P := (blkW3 bd).P
    let pairs := List.ofFn (fun t : Fin w3V2.checks =>
      ((bd.w3.s t).val, ofK shdP_U shdP_hbij (bd.w3.al t), ofK shdP_U shdP_hbij (bd.w3.be t)))
    let gen := (generatorWeights 21 jBlockW3Shp jBlockW3Shp.maskWords jBlockW4Shp pairs).getD []
    let out := laterWeights jBlockW3Shp gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin w3V2.foldRounds => bd.w3.rho i))
      (ofK shdP_U shdP_hbij bd.w3.sig) (ofK shdP_U shdP_hbij bd.w3.eps)
    generatorWeights 21 jBlockW3Shp jBlockW3Shp.maskWords jBlockW4Shp pairs = some gen ∧
      gen.length = jBlockW4Shp.rows * jBlockW4Shp.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (jBlockW4Shp.rows * jBlockW4Shp.width) =>
        batWeight { P with sig := 0 } (matrixLayout
          (towerPack_capacity jBlockW3Shp jBlockW4Shp 771 (Or.inr zkdxw_mem_bw3)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jBlockW4Shp.rows * jBlockW4Shp.width) =>
        batWeight P (matrixLayout
          (towerPack_capacity jBlockW3Shp jBlockW4Shp 771 (Or.inr zkdxw_mem_bw3)) (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (jBlockW4Shp.rows * jBlockW4Shp.width) =>
        batWeight (blkW3 bd).P ((blkW3 bd).e (Fin.cast 
          (by decide : jBlockW4Shp.rows * jBlockW4Shp.width = baseV2.width) j))))

theorem zkdxw_joint_all (jd : JointTowerDraws) : ZkdxwJoint jd :=
  ⟨zkdxw_ast_joint_src jd, zkdxw_ast_joint_w2 jd, zkdxw_ast_joint_w3 jd⟩

theorem zkdxw_blk_all (bd : BlkTowerDraws) : ZkdxwBlk bd :=
  ⟨zkdxw_ast_block_src bd, zkdxw_ast_block_w2 bd, zkdxw_ast_block_w3 bd⟩

section At

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **All 27 towers at the deployed public readers.** For every answer vector `v`, the joint
draws `(towSideAt ..).jdOf W v` and every block's draws `(towSideAt ..).bdOf W v k` meet the raw
coefficient-word statements of all three transitions, at AstParams' own retained parameters. -/
theorem zkdxw_towSideAt
    (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R))
    (W : Unit) (v : Fin (B.FM W).k → Dig) :
    ZkdxwJoint ((towSideAt B hdom hsh hx0).jdOf W v) ∧
      ∀ k : Fin blocks, ZkdxwBlk ((towSideAt B hdom hsh hx0).bdOf W v k) :=
  ⟨zkdxw_joint_all _, fun _ => zkdxw_blk_all _⟩

end At

/-! ## Non-vacuity -/

/-- Zero typed joint draws (zero eps / sig / al / be allowed), unit incoming weights. -/
noncomputable def zkdxwNvJoint : JointTowerDraws :=
  ⟨⟨0, fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos _⟩, 0, fun _ => 0, fun _ => 0⟩,
    ⟨0, fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos _⟩, 0, fun _ => 0, fun _ => 0⟩,
    ⟨0, fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos _⟩, 0, fun _ => 0, fun _ => 0⟩,
    fun _ _ => 1, fun _ => 1, 1, fun _ => ⟨0, Nat.two_pow_pos _⟩⟩

/-- The joint source's typed reader pairs at the fixture. -/
noncomputable def zkdxwNvSrcPairs : List (ℕ × Fp2 × Fp2) :=
  List.ofFn (fun t : Fin ZK60.J.sourceRung.checks =>
    ((zkdxwNvJoint.first.s t).val, ofK shdP_U shdP_hbij (zkdxwNvJoint.first.al t),
      ofK shdP_U shdP_hbij (zkdxwNvJoint.first.be t)))

/-- Fixture: the joint statements hold at a concrete draw record and its source generator
succeeds at the installed W2 rung; failure control: the SAME pairs against the too-small W4 rung
are refused by the original capacity guard. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = false
  honestAccepts b := ZkdxwJoint zkdxwNvJoint ∧
    (generatorWeights 21 jJointSrcShp jJointSrcShp.maskWords (if b then jJointW4Shp else jJointW2Shp)
      zkdxwNvSrcPairs).isSome = true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨false, rfl, zkdxw_joint_all _, ?_⟩
  obtain ⟨h1, -⟩ := zkdxw_ast_joint_src zkdxwNvJoint
  show (generatorWeights 21 jJointSrcShp jJointSrcShp.maskWords jJointW2Shp zkdxwNvSrcPairs).isSome = true
  rw [zkdxwNvSrcPairs, h1]
  rfl

theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts true := by
  rintro ⟨-, h⟩
  revert h
  show ¬ (generatorWeights 21 jJointSrcShp jJointSrcShp.maskWords jJointW4Shp zkdxwNvSrcPairs).isSome = true
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXW3
