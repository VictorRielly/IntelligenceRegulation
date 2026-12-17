/-
The 54 ORIGINAL later FoldP packets at the deployed run: the joint tower and every block tower,
W2 -> W3 and W3 -> W4, at the actual suffix bases and tree ids, the SAME original sample and the
SAME retained tail view (`proofCoins`, `towSideAt`). The only remaining inputs are the two named
lower producer predicates per tower kind.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXPkt2

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt3

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows sourceRowsOk OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
  (idealExtWords headLaterCoins jJointSrcShp jJointW2Shp jBlockSrcShp jBlockW2Shp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (jJointW3Shp jJointW4Shp jBlockW3Shp jBlockW4Shp)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams
  (JointTowerDraws BlkTowerDraws astJointRung astJointTail astBlkRung astBlkTail)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (laterRungFixedProg laterRungLen treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (commitTowerTreeFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape (commitTowerTreeFixedProg_ptLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes (foldRoundsFixedProg_ptLen)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsMatrix)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerCoins (towerCoinsU)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays (towerArrayJoint towerArrayBlock)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstFold (firstFoldOfView)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofCoins)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXRung (zkdxMaskedPost)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt1 (zkdxPkt_open zkdxPkt_pairsOf_length)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt2

/-! ## The ORIGINAL first FoldW2 output's oracle opens at every position -/

section Open

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- The ORIGINAL joint FoldW2 output oracle is the original fixed-answer commitment of its own
returned source (any geometry). -/
theorem zkdxPkt_joint_oracle {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (g : JointGeo) (source : Committed) (coeff uT : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (coins : TowerCoins) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((B1TowerJnt.jointTowerFoldW2Prog L hL cs tid g source coeff uT target sum eps tr coins).res H v base).2.2 =
      (commitTowerTreeFixedProg L hL cs tid g.later.w2 g.later.w2.maskWords
        ((B1TowerJnt.jointTowerFoldW2Prog L hL cs tid g source coeff uT target sum eps tr coins).res H v base).2.1
        coins.firstSwitch.salts).res H v (base + 2 * g.src.rowVars) := by
  unfold B1TowerJnt.jointTowerFoldW2Prog
  rw [PProg.res_andThen H v _ _ (2 * g.src.rowVars) base (foldRoundsFixedProg_ptLen L hL .jointOpen _ _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (treePtLen tid) (base + 2 * g.src.rowVars)
    (commitTowerTreeFixedProg_ptLen L hL cs tid _ _ _ _)]
  rfl

/-- The ORIGINAL block FoldW2 output oracle is the original fixed-answer commitment of its own
returned source (any geometry). -/
theorem zkdxPkt_block_oracle {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (G : FirstGeo) (s : Shp) (source : SourceRows) (coeff : List Fp2) (target sum eps : Fp2)
    (tr : Tr) (coins : TowerCoins) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((B1TowerBlk.blockTowerFoldW2Prog L hL cs tid G s source coeff target sum eps tr coins).res H v base).2.2 =
      (commitTowerTreeFixedProg L hL cs tid G.w2 G.w2.maskWords
        ((B1TowerBlk.blockTowerFoldW2Prog L hL cs tid G s source coeff target sum eps tr coins).res H v base).2.1
        coins.firstSwitch.salts).res H v (base + 2 * s.rowVars) := by
  unfold B1TowerBlk.blockTowerFoldW2Prog
  rw [PProg.res_andThen H v _ _ (2 * s.rowVars) base (foldRoundsFixedProg_ptLen L hL .blkOpen _ _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (treePtLen tid) (base + 2 * s.rowVars)
    (commitTowerTreeFixedProg_ptLen L hL cs tid _ _ _ _)]
  rfl

/-- The ORIGINAL joint FoldW2 output oracle, at its own tree `.inr .jointW2`, opens at every
position below the W2 domain, one word per physical row (more pairs than rows). -/
theorem zkdxPkt_joint_open {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (coeff uT : List Fp2) (target sum eps : Fp2) (tr : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ∀ p < 2 ^ jJointW2Shp.codeLog, ∃ c : Col, ProverCommit.opening
      ((B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo source coeff uT
        target sum eps tr coins).res H v base).2.2 p = some c ∧ jJointW2Shp.rows < (pairsOf c.words).length := by
  intro p hp
  rw [zkdxPkt_joint_oracle hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo source coeff uT target sum eps tr
    coins H v base]
  obtain ⟨c, hc, hl⟩ := zkdxPkt_open hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo.later.w2 (by decide) _ _
    H v _ p hp
  exact ⟨c, hc, by rw [zkdxPkt_pairsOf_length, hl]; decide⟩

/-- Every ORIGINAL block FoldW2 output oracle, at its own tree `.inr (.blkW2 k)`, opens at every
position below the W2 domain, one word per physical row (more pairs than rows). -/
theorem zkdxPkt_block_open {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (source : SourceRows) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (coins : TowerCoins) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ∀ p < 2 ^ jBlockW2Shp.codeLog, ∃ c : Col, ProverCommit.opening
      ((B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp source coeff
        target sum eps tr coins).res H v base).2.2 p = some c ∧ jBlockW2Shp.rows < (pairsOf c.words).length := by
  intro p hp
  rw [zkdxPkt_block_oracle hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp source coeff target sum eps tr
    coins H v base]
  have hG : ZkSDRead.gB.w2 = jBlockW2Shp := rfl
  rw [hG]
  obtain ⟨c, hc, hl⟩ := zkdxPkt_open hL cs (.inr (.blkW2 k)) jBlockW2Shp rfl _ _ H v _ p hp
  exact ⟨c, hc, by rw [zkdxPkt_pairsOf_length, hl]; decide⟩

end Open

/-! ## The deployed sites -/

section Sites

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (W : Unit) (v : Fin (B.FM W).k → Dig)

/-- The joint W2 reader of the deployed draw record is the later-rung reader at the actual suffix base. -/
theorem zkdxPkt_jd_w2 : ((towSideAt B hdom hsh hx0).jdOf W v).w2 =
    ZkSDRead.laterAt ZK60.J.w2 jJointW2Shp (.inr .jointW3) (extend (vJ B W v))
      (ZkSDRead.jointSuffixPos ZkSDRead.jointBase) := by
  rw [ZkSDTowAt.towSideAt_jdOf]
  rfl

/-- The joint W3 reader is the later-rung reader one W2 rung later. -/
theorem zkdxPkt_jd_w3 : ((towSideAt B hdom hsh hx0).jdOf W v).w3 =
    ZkSDRead.laterAt ZK60.J.w3 jJointW3Shp (.inr .jointW4) (extend (vJ B W v))
      (ZkSDRead.jointSuffixPos ZkSDRead.jointBase + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)) := by
  rw [ZkSDTowAt.towSideAt_jdOf]
  rfl

/-- Every block's W2 reader is the later-rung reader at its actual suffix base. -/
theorem zkdxPkt_bd_w2 (k : Fin ZK60.J.blocks) : ((towSideAt B hdom hsh hx0).bdOf W v k).w2 =
    ZkSDRead.laterAt w2V2 jBlockW2Shp (.inr (.blkW3 k)) (extend (vJ B W v))
      (ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k)) := by
  rw [ZkSDTowAt.towSideAt_bdOf]
  rfl

/-- Every block's W3 reader is the later-rung reader one W2 rung later. -/
theorem zkdxPkt_bd_w3 (k : Fin ZK60.J.blocks) : ((towSideAt B hdom hsh hx0).bdOf W v k).w3 =
    ZkSDRead.laterAt w3V2 jBlockW3Shp (.inr (.blkW4 k)) (extend (vJ B W v))
      (ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k) + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))) := by
  rw [ZkSDTowAt.towSideAt_bdOf]
  rfl

/-- The ORIGINAL joint FoldW2 output at the SAME sample, read at the retained tail coins of
`proofCoins`: valid at W2, its U is the tail head's U and U pads, its pads the tail head's pads. -/
theorem zkdxPkt_joint_head (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (od : OracleData) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) :
    let om := proofCoins B hdom hsh hx0 W v cs
    let t := astJointTail ((towSideAt B hdom hsh hx0).jdOf W v)
    let coins := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch
    let source : Committed := ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs, od⟩
    let r1 := (B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res H1 v1 base1
    sourceRowsOk jJointW2Shp r1.2.1 = true ∧ r1.2.1.u = towerCoinsU (headLaterCoins t om.2.1.2.2.2) ∧
      towerRowsMatrix jJointW2Shp.rows jJointW2Shp.pads r1.2.1.pads = (headLaterCoins t om.2.1.2.2.2).1 := by
  intro om t coins source r1
  have he := SolB1DTowerArrays.towerArray_joint_projection hL cs tid source coeff target sum eps tr coins H1 v1 base1
  have hf := SolB1DTowerArrays.towerArray_joint hR hW hIn hOut cfg dBase x cs
  have hp := ZkSDXSites.zkdxJointFirst hL t om.2.1.2.2.2 (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
    (jInstallTowerSalts dBase cs.2).joint.switch om.2.1.2.2.1.2 om.2.1.2.2.1.1 _ _ _ coins
    (SolB1DTowerCoins.towerCoins_joint_installed B hdom hsh hx0 W v x cs) hf.1 hf.2 coeff eps
    (sum.add (eps.mul target)) tr H1 v1 base1
  have hout := (congrArg (zkdxMaskedPost jJointSrcShp jJointW2Shp
    (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v)).fl
    (ZkSDXSites.zkdx_joint_src_mem (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))) source.source
    om.2.1.2.2.1.1.2.1 om.2.1.2.2.1.1.2.2 om.2.1.2.2.1.2 (headLaterCoins t om.2.1.2.2.2) v1 base1) he).mpr hp
  exact ⟨hout.1, hout.2.1, hout.2.2.2⟩

/-- Every ORIGINAL block FoldW2 output at the SAME sample (ANY H draw `bga`), read at the retained
tail coins of `proofCoins`. -/
theorem zkdxPkt_block_head (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) (tid : JTreeId) (coeff : List Fp2)
    (target sum eps : Fp2) (tr : Tr) (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) :
    let om := proofCoins B hdom hsh hx0 W v cs
    let t := astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)
    let coins := ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower
    let source := towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga
    let r1 := (B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr coins).res H1 v1 base1
    sourceRowsOk jBlockW2Shp r1.2.1 = true ∧ r1.2.1.u = towerCoinsU (headLaterCoins t (om.2.2 k).2.2.2) ∧
      towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.pads r1.2.1.pads = (headLaterCoins t (om.2.2 k).2.2.2).1 := by
  intro om t coins source r1
  have he := SolB1DTowerArrays.towerArray_block_projection hL cs tid source coeff target sum eps tr coins H1 v1 base1
  have hf := SolB1DTowerArrays.towerArray_block hR hW hIn hOut cfg dBase x cs k bga
  have hp := ZkSDXSites.zkdxBlockFirst hL t (om.2.2 k).2.2.2 (astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
    ((jInstallTowerSalts dBase cs.2).compact k).tower (om.2.2 k).2.2.1.2 (om.2.2 k).2.2.1.1 _ _ _ coins
    (SolB1DTowerCoins.towerCoins_block_installed B hdom hsh hx0 W v x cs k) hf.1 hf.2 coeff eps
    (sum.add (eps.mul target)) tr H1 v1 base1
  have hout := (congrArg (zkdxMaskedPost jBlockSrcShp jBlockW2Shp
    (astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)).fl
    (ZkSDXSites.zkdx_block_src_mem (astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))) source
    (om.2.2 k).2.2.1.1.2.1 (om.2.2 k).2.2.1.1.2.2 (om.2.2 k).2.2.1.2 (headLaterCoins t (om.2.2 k).2.2.2)
    v1 base1) he).mpr hp
  exact ⟨hout.1, hout.2.1, hout.2.2.2⟩

/-- **The joint tower's TWO ORIGINAL later FoldP packets at the deployed run.** `c1` is the
ORIGINAL joint FoldW2 output at its tree `.inr .jointW2` (ANY source oracle metadata, coefficient
array, preprocessing values and answer data); `r2`, `r3` are the ORIGINAL later rungs at the
actual suffix base `jointSuffixPos jointBase`, tree ids `.inr .jointW3` / `.inr .jointW4`, the
SAME sample's `secondSwitch` / `thirdSwitch`, zero H and the public readout `u`. Then
`r2`'s packet is the retained tail view's first packet and `r3`'s its second, `V` being the view
of `astJointTail jd` at `DJ2` and the SAME `proofCoins` tail. Inputs: ONLY the two named
producer predicates. -/
theorem zkdx_joint_packets (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (od : OracleData) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) (b2 : Batch)
    (DJ2 : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K) :
    let jd := (towSideAt B hdom hsh hx0).jdOf W v
    let u := extend (vJ B W v)
    let coins := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch
    let source : Committed := ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs, od⟩
    let r1 := (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res H1 v1 base1
    let c1 : Committed := ⟨r1.2.1, r1.2.2⟩
    let base2 := ZkSDRead.jointSuffixPos ZkSDRead.jointBase
    let r2 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) c1 b2
      coins.secondSwitch).res (fun _ => zeroDig) u base2
    let base3 := base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)
    let r3 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4)
      r2.2.1 r2.2.2 coins.thirdSwitch).res (fun _ => zeroDig) u base3
    let V := (astJointTail jd).view DJ2 (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2
    ZkdxLaterHeadOpenJ c1 DJ2 → ZkdxLaterBatchOpenJ b2 jd →
      r2.1.fold = firstFoldOfView V.1 ∧ r3.1.fold = firstFoldOfView V.2.1 := by
  dsimp only
  intro hH hB
  have hh := zkdxPkt_joint_head B hdom hsh hx0 W v x cs (.inr .jointW2) od coeff target sum eps tr H1 v1 base1
  dsimp only at hh
  have hc := congrArg Prod.snd (SolB1DTowerCoins.towerCoins_joint_installed B hdom hsh hx0 W v x cs)
  dsimp only at hc
  have hop := zkdxPkt_joint_open hL cs ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs, od⟩ coeff
    ((towerArrayJoint hR hW hIn hOut cfg dBase x cs).u.take jJointSrcShp.maskWords) target sum eps tr
    (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch H1 v1 base1
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo
      ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs, od⟩ coeff
      ((towerArrayJoint hR hW hIn hOut cfg dBase x cs).u.take jJointSrcShp.maskWords) target sum eps tr
      (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch).res H1 v1 base1 := ⟨_, rfl⟩
  rw [← hr1] at hh hop hH ⊢
  exact zkdxPktJointCore hL cs ((towSideAt B hdom hsh hx0).jdOf W v)
    (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2 (jInstallTowerSalts dBase cs.2).joint.switch
    (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.2 _ hc ⟨r1.2.1, r1.2.2⟩ b2 hh.1 hh.2.1 hh.2.2 hop
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.jointSuffixPos ZkSDRead.jointBase)
    (zkdxPkt_jd_w2 B hdom hsh hx0 W v) (zkdxPkt_jd_w3 B hdom hsh hx0 W v) DJ2 hH hB

/-- **Every block tower's TWO ORIGINAL later FoldP packets at the deployed run**, for ALL 26
blocks `k` and ANY H draw `bga`: `c1` the ORIGINAL block FoldW2 output at its tree
`.inr (.blkW2 k)`, `r2` / `r3` the ORIGINAL later rungs at `blkSuffixPos k (blkBase k)`, tree
ids `.inr (.blkW3 k)` / `.inr (.blkW4 k)`, the SAME sample's block tower coins. Inputs: ONLY the two
named producer predicates. -/
theorem zkdx_block_packets (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) (b2 : Batch)
    (DB2 : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K) :
    let bd := (towSideAt B hdom hsh hx0).bdOf W v k
    let u := extend (vJ B W v)
    let coins := ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower
    let source := towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga
    let r1 := (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr coins).res H1 v1 base1
    let c1 : Committed := ⟨r1.2.1, r1.2.2⟩
    let base2 := ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k)
    let r2 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 b2
      coins.secondSwitch).res (fun _ => zeroDig) u base2
    let base3 := base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))
    let r3 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k))
      r2.2.1 r2.2.2 coins.thirdSwitch).res (fun _ => zeroDig) u base3
    let V := (astBlkTail bd).view DB2 ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2
    ZkdxLaterHeadOpenB c1 DB2 → ZkdxLaterBatchOpenB b2 bd →
      r2.1.fold = firstFoldOfView V.1 ∧ r3.1.fold = firstFoldOfView V.2.1 := by
  dsimp only
  intro hH hB
  have hh := zkdxPkt_block_head B hdom hsh hx0 W v x cs k bga (.inr (.blkW2 k)) coeff target sum eps tr H1 v1 base1
  dsimp only at hh
  have hc := congrArg Prod.snd (SolB1DTowerCoins.towerCoins_block_installed B hdom hsh hx0 W v x cs k)
  dsimp only at hc
  have hop := zkdxPkt_block_open hL cs k (towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga) coeff target sum eps tr
    ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower H1 v1 base1
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp
      (towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga) coeff target sum eps tr
      ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower).res H1 v1 base1 := ⟨_, rfl⟩
  rw [← hr1] at hh hop hH ⊢
  exact zkdxPktBlockCore hL cs ((towSideAt B hdom hsh hx0).bdOf W v k) k
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2 ((jInstallTowerSalts dBase cs.2).compact k).tower
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.2 _ hc ⟨r1.2.1, r1.2.2⟩ b2 hh.1 hh.2.1 hh.2.2 hop
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k))
    (zkdxPkt_bd_w2 B hdom hsh hx0 W v k) (zkdxPkt_bd_w3 B hdom hsh hx0 W v k) DB2 hH hB


/-! ## Packaged claims: both named inputs and both packets, at one deployed run -/

/-- The joint site's two named inputs and two packet equations, packaged (`zkdx_joint_packets`). -/
def ZkdxPktJointOk (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (od : OracleData) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) (b2 : Batch)
    (DJ2 : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K) : Prop :=
    let jd := (towSideAt B hdom hsh hx0).jdOf W v
    let u := extend (vJ B W v)
    let coins := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch
    let source : Committed := ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs, od⟩
    let r1 := (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res H1 v1 base1
    let c1 : Committed := ⟨r1.2.1, r1.2.2⟩
    let base2 := ZkSDRead.jointSuffixPos ZkSDRead.jointBase
    let r2 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) c1 b2
      coins.secondSwitch).res (fun _ => zeroDig) u base2
    let base3 := base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)
    let r3 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4)
      r2.2.1 r2.2.2 coins.thirdSwitch).res (fun _ => zeroDig) u base3
    let V := (astJointTail jd).view DJ2 (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2
    ZkdxLaterHeadOpenJ c1 DJ2 ∧ ZkdxLaterBatchOpenJ b2 jd ∧
      r2.1.fold = firstFoldOfView V.1 ∧ r3.1.fold = firstFoldOfView V.2.1

/-- One block site's two named inputs and two packet equations, packaged (`zkdx_block_packets`). -/
def ZkdxPktBlockOk (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) (b2 : Batch)
    (DB2 : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K) : Prop :=
    let bd := (towSideAt B hdom hsh hx0).bdOf W v k
    let u := extend (vJ B W v)
    let coins := ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower
    let source := towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga
    let r1 := (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr coins).res H1 v1 base1
    let c1 : Committed := ⟨r1.2.1, r1.2.2⟩
    let base2 := ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k)
    let r2 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 b2
      coins.secondSwitch).res (fun _ => zeroDig) u base2
    let base3 := base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))
    let r3 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k))
      r2.2.1 r2.2.2 coins.thirdSwitch).res (fun _ => zeroDig) u base3
    let V := (astBlkTail bd).view DB2 ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2
    ZkdxLaterHeadOpenB c1 DB2 ∧ ZkdxLaterBatchOpenB b2 bd ∧
      r2.1.fold = firstFoldOfView V.1 ∧ r3.1.fold = firstFoldOfView V.2.1

/-- At EVERY deployed run both named joint inputs are satisfiable (the first output's own data
matrix, the retained W2 matrix's row-major words), and the two packet equations then hold. -/
theorem zkdx_joint_ok (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (od : OracleData) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) :
    ∃ b2 DJ2, ZkdxPktJointOk B hdom hsh hx0 W v x cs od coeff target sum eps tr H1 v1 base1 b2 DJ2 := by
  have hB := zkdxPkt_batchJ_ok ((towSideAt B hdom hsh hx0).jdOf W v)
  refine ⟨zkdxPktIdealBatchJ ((towSideAt B hdom hsh hx0).jdOf W v), ?_⟩
  unfold ZkdxPktJointOk
  exact ⟨_, rfl, hB, zkdx_joint_packets B hdom hsh hx0 W v x cs od coeff target sum eps tr H1 v1 base1 _ _ rfl hB⟩

/-- At EVERY deployed run and EVERY block, both named block inputs are satisfiable and the two
packet equations then hold. -/
theorem zkdx_block_ok (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) :
    ∃ b2 DB2, ZkdxPktBlockOk B hdom hsh hx0 W v x cs k bga coeff target sum eps tr H1 v1 base1 b2 DB2 := by
  have hB := zkdxPkt_batchB_ok ((towSideAt B hdom hsh hx0).bdOf W v k)
  refine ⟨zkdxPktIdealBatchB ((towSideAt B hdom hsh hx0).bdOf W v k), ?_⟩
  unfold ZkdxPktBlockOk
  exact ⟨_, rfl, hB, zkdx_block_packets B hdom hsh hx0 W v x cs k bga coeff target sum eps tr H1 v1 base1 _ _ rfl hB⟩

end Sites

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL deployed run (`admRunS`, admitted input `admTokS`): for every draw, rung choice, `BPartA`,
answer vector, full coins and first-stage data, the joint tower and ALL 26 block towers have
satisfiable named inputs and their two ORIGINAL later packets equal the retained tail view's. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := ∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin ZK60.J.blocks → JBlkFirstRung) (tB : Fin ZK60.J.blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit) (v : Fin (B.FM W).k → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (od : OracleData) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H1 : QB (2^20) → Dig) (v1 : ℕ → Dig) (base1 : ℕ),
    (∃ b2 DJ2, ZkdxPktJointOk B admDom admSh ⟨x⟩ W v x cs od coeff target sum eps tr H1 v1 base1 b2 DJ2) ∧
    ∀ (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2),
      ∃ b2 DB2, ZkdxPktBlockOk B admDom admSh ⟨x⟩ W v x cs k bga coeff target sum eps tr H1 v1 base1 b2 DB2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨admX, rfl, fun _ _ _ _ _ B W v cs od coeff target sum eps tr H1 v1 base1 =>
    ⟨zkdx_joint_ok B admDom admSh ⟨admX⟩ W v admX cs od coeff target sum eps tr H1 v1 base1,
      fun k bga => zkdx_block_ok B admDom admSh ⟨admX⟩ W v admX cs k bga coeff target sum eps tr H1 v1 base1⟩⟩

/-- Failure control: an empty weight list meets neither named batch input, for any draws. -/
theorem nonVacuity_discriminates (jd : JointTowerDraws) (bd : BlkTowerDraws) :
    ¬ ZkdxLaterBatchOpenJ ⟨jJointW2Shp.rows, jJointW2Shp.width, [], Fp2.zero, ⟨zeroDig, 0, none⟩, true⟩ jd ∧
    ¬ ZkdxLaterBatchOpenB ⟨jBlockW2Shp.rows, jBlockW2Shp.width, [], Fp2.zero, ⟨zeroDig, 0, none⟩, true⟩ bd :=
  ⟨fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide)⟩

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt3
