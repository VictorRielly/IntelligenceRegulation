/-
All 54 later tower switches of the installed run (the joint tower and every block tower,
W2 -> W3 masked and W3 -> W4 BASE) at the original deployed sample, plus the 27 first-switch
carried matrices as corollaries. No caller array, source, matrix or native-H premise.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXRung

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXSites

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows sourceRowsOk OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
  (idealExtWords idealSwitchCoins headLaterCoins jJointSrcShp jJointW2Shp jBlockSrcShp jBlockW2Shp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
  (idealTowerCoins idealBaseSwitchCoins tailW2Fl tailW3Fl tailW2Fill tailW3Coins tailW3Fill tailBaseCoins
    jJointW3Shp jJointW4Shp jBlockW3Shp jBlockW4Shp joint_w2_fl_eq joint_w3_fl_eq block_w2_fl_eq block_w3_fl_eq)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerPack
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays (towerArrayJoint towerArrayBlock towerArrayNext)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerCoins (towerCoinsU towerCoins_sample_joint towerCoins_sample_block)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsMatrix)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerProg (towerProgRho)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXRung
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open private fill_joint fill_block from ZK60Formal.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge

/-! ## Installed transitions, with the filler counts of the original finite coin types -/

theorem zkdx_joint_src_mem (r : JJointFirstRung) : (jJointSrcShp,jJointW2Shp,r.fl) ∈ towerPackMasked := by
  rw [fill_joint r]
  simp only [towerPackMasked,List.mem_cons,List.not_mem_nil,or_false]
  exact Or.inl trivial

theorem zkdx_joint_w2_mem (t : JJointTailChain) : (jJointW2Shp,jJointW3Shp,tailW2Fl t) ∈ towerPackMasked := by
  rw [joint_w2_fl_eq t]
  simp only [towerPackMasked,List.mem_cons,List.not_mem_nil,or_false]
  exact Or.inr (Or.inl trivial)

theorem zkdx_joint_w3_mem (t : JJointTailChain) : (jJointW3Shp,jJointW4Shp,tailW3Fl t) ∈ towerPackBase := by
  rw [joint_w3_fl_eq t]
  simp only [towerPackBase,List.mem_cons,List.not_mem_nil,or_false]
  exact Or.inl trivial

theorem zkdx_block_src_mem (r : JBlkFirstRung) : (jBlockSrcShp,jBlockW2Shp,r.fl) ∈ towerPackMasked := by
  rw [fill_block r]
  simp only [towerPackMasked,List.mem_cons,List.not_mem_nil,or_false]
  exact Or.inr (Or.inr (Or.inl trivial))

theorem zkdx_block_w2_mem (t : JBlkTailChain) : (jBlockW2Shp,jBlockW3Shp,tailW2Fl t) ∈ towerPackMasked := by
  rw [block_w2_fl_eq t]
  simp only [towerPackMasked,List.mem_cons,List.not_mem_nil,or_false]
  exact Or.inr (Or.inr (Or.inr trivial))

theorem zkdx_block_w3_mem (t : JBlkTailChain) : (jBlockW3Shp,jBlockW4Shp,tailW3Fl t) ∈ towerPackBase := by
  rw [block_w3_fl_eq t]
  simp only [towerPackBase,List.mem_cons,List.not_mem_nil,or_false]
  exact Or.inr trivial

section Cores

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- Both later joint rungs over an ABSTRACT first-rung output `c1` and coins `idealTowerCoins orig fill1 t z`. -/
theorem zkdxJointTail {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (t : JJointTailChain) (z : t.Coins) (orig : TowerCoins) {fl1 : ℕ} (fill1 : Fin fl1 → shdP_K)
    (coins : TowerCoins) (hc : coins = idealTowerCoins orig fill1 t z)
    (tidW3 tidW4 : JTreeId) (c1 : Committed) (b2 : Batch)
    (hok : sourceRowsOk jJointW2Shp c1.source = true) (hu : c1.source.u = towerCoinsU (headLaterCoins t z))
    (H : QB L → Dig) (v : ℕ → Dig) (base2 : ℕ) :
    let r2 := (B1TowerSuffix.laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp,jJointW3Shp⟩ tidW3 c1 b2
      coins.secondSwitch).res H v base2
    let base3 := base2 + B1TowerSuffix.laterRungLen ⟨jJointW2Shp,jJointW3Shp⟩ tidW3
    let r3 := (B1TowerSuffix.laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW3Shp,jJointW4Shp⟩ tidW4
      r2.2.1 r2.2.2 coins.thirdSwitch).res H v base3
    zkdxMaskedPost jJointW2Shp jJointW3Shp (tailW2Fl t) (zkdx_joint_w2_mem t) c1.source
        (headLaterCoins t z).2.1 (headLaterCoins t z).2.2 (tailW2Fill t z) (tailW3Coins t z) v (base2 + 6)
        r2.2.1.source ∧
      zkdxBasePost jJointW3Shp jJointW4Shp (tailW3Fl t) (zkdx_joint_w3_mem t) r2.2.1.source
        (tailW3Coins t z).2.1 (tailW3Coins t z).2.2 (tailW3Fill t z) (tailBaseCoins t z) v (base3 + 6)
        r3.2.1.source := by
  subst hc
  intro r2 base3 r3
  have h2 := zkdxLaterMasked hL cs .jointOpen 21 jJointW2Shp jJointW3Shp (tailW2Fl t) (zkdx_joint_w2_mem t)
    tidW3 c1 b2 hok (headLaterCoins t z).2.1 (headLaterCoins t z).2.2 hu (tailW2Fill t z) (tailW3Coins t z)
    orig.secondSwitch.salts H v base2
  refine ⟨h2,?_⟩
  exact zkdxLaterBase hL cs .jointOpen 21 jJointW3Shp jJointW4Shp (tailW3Fl t) (zkdx_joint_w3_mem t)
    tidW4 r2.2.1 r2.2.2 h2.1 (tailW3Coins t z).2.1 (tailW3Coins t z).2.2 h2.2.1 (tailW3Fill t z)
    (tailBaseCoins t z) orig.thirdSwitch.salts H v base3

/-- Both later block rungs over an ABSTRACT first-rung output `c1` and coins `idealTowerCoins orig fill1 t z`. -/
theorem zkdxBlockTail {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (t : JBlkTailChain) (z : t.Coins) (orig : TowerCoins) {fl1 : ℕ} (fill1 : Fin fl1 → shdP_K)
    (coins : TowerCoins) (hc : coins = idealTowerCoins orig fill1 t z)
    (tidW3 tidW4 : JTreeId) (c1 : Committed) (b2 : Batch)
    (hok : sourceRowsOk jBlockW2Shp c1.source = true) (hu : c1.source.u = towerCoinsU (headLaterCoins t z))
    (H : QB L → Dig) (v : ℕ → Dig) (base2 : ℕ) :
    let r2 := (B1TowerSuffix.laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp,jBlockW3Shp⟩ tidW3 c1 b2
      coins.secondSwitch).res H v base2
    let base3 := base2 + B1TowerSuffix.laterRungLen ⟨jBlockW2Shp,jBlockW3Shp⟩ tidW3
    let r3 := (B1TowerSuffix.laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW3Shp,jBlockW4Shp⟩ tidW4
      r2.2.1 r2.2.2 coins.thirdSwitch).res H v base3
    zkdxMaskedPost jBlockW2Shp jBlockW3Shp (tailW2Fl t) (zkdx_block_w2_mem t) c1.source
        (headLaterCoins t z).2.1 (headLaterCoins t z).2.2 (tailW2Fill t z) (tailW3Coins t z) v (base2 + 6)
        r2.2.1.source ∧
      zkdxBasePost jBlockW3Shp jBlockW4Shp (tailW3Fl t) (zkdx_block_w3_mem t) r2.2.1.source
        (tailW3Coins t z).2.1 (tailW3Coins t z).2.2 (tailW3Fill t z) (tailBaseCoins t z) v (base3 + 6)
        r3.2.1.source := by
  subst hc
  intro r2 base3 r3
  have h2 := zkdxLaterMasked hL cs .blkOpen 21 jBlockW2Shp jBlockW3Shp (tailW2Fl t) (zkdx_block_w2_mem t)
    tidW3 c1 b2 hok (headLaterCoins t z).2.1 (headLaterCoins t z).2.2 hu (tailW2Fill t z) (tailW3Coins t z)
    orig.secondSwitch.salts H v base2
  refine ⟨h2,?_⟩
  exact zkdxLaterBase hL cs .blkOpen 21 jBlockW3Shp jBlockW4Shp (tailW3Fl t) (zkdx_block_w3_mem t)
    tidW4 r2.2.1 r2.2.2 h2.1 (tailW3Coins t z).2.1 (tailW3Coins t z).2.2 h2.2.1 (tailW3Fill t z)
    (tailBaseCoins t z) orig.thirdSwitch.salts H v base3

/-- The joint FIRST switch's carried matrix over ABSTRACT source rows and coins. -/
theorem zkdxJointFirst {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (t : JJointTailChain) (z : t.Coins) (r : JJointFirstRung) (orig : TowerCoins) (fill : Fin r.fl → shdP_K)
    (c : LaterCoins shdP_K ZK60.J.sourceRung.foldShape.r ZK60.J.sourceRung.foldShape.Q ZK60.J.sourceRung.foldShape.k)
    (data pads u : List Fp2) (coins : TowerCoins)
    (hc : (u,coins) = (towerCoinsU c,idealTowerCoins orig fill t z))
    (hd : data.length = jJointSrcShp.rows * jJointSrcShp.width ∧ ∀ x ∈ data, x.Canon)
    (hp : pads.length = jJointSrcShp.rows * jJointSrcShp.pads ∧ ∀ x ∈ pads, x.Canon)
    (coeff : List Fp2) (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    zkdxMaskedPost jJointSrcShp jJointW2Shp r.fl (zkdx_joint_src_mem r) ⟨data,pads,u⟩ c.2.1 c.2.2 fill
      (headLaterCoins t z) v base
      (towerArrayNext hL .jointOpen jJointSrcShp jJointW2Shp coeff ⟨data,pads,u⟩ coins.firstSwitch eps sum tr H v base) := by
  have hu := congrArg Prod.fst hc
  have ht := congrArg Prod.snd hc
  dsimp only at hu ht
  subst ht
  exact zkdxMaskedNextF hL .jointOpen jJointSrcShp jJointW2Shp r.fl (zkdx_joint_src_mem r) coeff ⟨data,pads,u⟩ hd hp
    c.2.1 c.2.2 hu fill (headLaterCoins t z) orig.firstSwitch.salts eps sum tr H v base

/-- Every block FIRST switch's carried matrix over ABSTRACT source rows and coins. -/
theorem zkdxBlockFirst {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (t : JBlkTailChain) (z : t.Coins) (r : JBlkFirstRung) (orig : TowerCoins) (fill : Fin r.fl → shdP_K)
    (c : LaterCoins shdP_K firstRungV2.foldShape.r firstRungV2.foldShape.Q firstRungV2.foldShape.k)
    (data pads u : List Fp2) (coins : TowerCoins)
    (hc : (u,coins) = (towerCoinsU c,idealTowerCoins orig fill t z))
    (hd : data.length = jBlockSrcShp.rows * jBlockSrcShp.width ∧ ∀ x ∈ data, x.Canon)
    (hp : pads.length = jBlockSrcShp.rows * jBlockSrcShp.pads ∧ ∀ x ∈ pads, x.Canon)
    (coeff : List Fp2) (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    zkdxMaskedPost jBlockSrcShp jBlockW2Shp r.fl (zkdx_block_src_mem r) ⟨data,pads,u⟩ c.2.1 c.2.2 fill
      (headLaterCoins t z) v base
      (towerArrayNext hL .blkOpen jBlockSrcShp jBlockW2Shp coeff ⟨data,pads,u⟩ coins.firstSwitch eps sum tr H v base) := by
  have hu := congrArg Prod.fst hc
  have ht := congrArg Prod.snd hc
  dsimp only at hu ht
  subst ht
  exact zkdxMaskedNextF hL .blkOpen jBlockSrcShp jBlockW2Shp r.fl (zkdx_block_src_mem r) coeff ⟨data,pads,u⟩ hd hp
    c.2.1 c.2.2 hu fill (headLaterCoins t z) orig.firstSwitch.salts eps sum tr H v base

end Cores

section Sites

variable {Hdr PB Theta : Type} {R : ClassifyRunPublicP shieldS0}
  (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Theta R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- The joint tower's TWO later switches at the SAME original sample: `r1` is the ORIGINAL joint
FoldW2 result at the native source, `r2` / `r3` the ORIGINAL later rungs on `c1 = (r1.2.1, r1.2.2)`,
ANY batch `b2`, the sample's own `secondSwitch` / `thirdSwitch`, and the actual suffix address
`base3`. Arbitrary H / v / answer data; no caller premise. -/
theorem zkdx_joint_later {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (od : OracleData) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (base1 : ℕ)
    (tidW3 tidW4 : JTreeId) (b2 : Batch) (H : QB L → Dig) (v : ℕ → Dig) (base2 : ℕ) :
    let coins := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch
    let z := cs.1.1.2.1.2.2.2
    let source : Committed := ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs,od⟩
    let r1 := (B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res H v base1
    let c1 : Committed := ⟨r1.2.1,r1.2.2⟩
    let r2 := (B1TowerSuffix.laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp,jJointW3Shp⟩ tidW3 c1 b2
      coins.secondSwitch).res H v base2
    let base3 := base2 + B1TowerSuffix.laterRungLen ⟨jJointW2Shp,jJointW3Shp⟩ tidW3
    let r3 := (B1TowerSuffix.laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW3Shp,jJointW4Shp⟩ tidW4
      r2.2.1 r2.2.2 coins.thirdSwitch).res H v base3
    (sourceRowsOk jJointW3Shp r2.2.1.source = true ∧ r2.2.1.source.u = towerCoinsU (tailW3Coins tJ z) ∧
      towerRowsMatrix jJointW3Shp.rows jJointW3Shp.width r2.2.1.source.data = (fun i j =>
        towerPackCells (fun i : Fin jJointW2Shp.rows => rowEqWeight jJointW2Shp.rowVars
            (towerProgRho v (base2 + 6)) (rowBits jJointW2Shp.rowVars i.val))
          (towerRowsMatrix jJointW2Shp.rows jJointW2Shp.width r1.2.1.data)
          (towerRowsMatrix jJointW2Shp.rows jJointW2Shp.pads r1.2.1.pads)
          (headLaterCoins tJ z).2.1 (headLaterCoins tJ z).2.2 (tailW2Fill tJ z)
          (AstParams.matrixLayout (towerPack_capacity jJointW2Shp jJointW3Shp (tailW2Fl tJ)
            (Or.inl (zkdx_joint_w2_mem tJ))) (i,j))) ∧
      towerRowsMatrix jJointW3Shp.rows jJointW3Shp.pads r2.2.1.source.pads = (tailW3Coins tJ z).1) ∧
    (sourceRowsOk jJointW4Shp r3.2.1.source = true ∧ r3.2.1.source.u = [] ∧
      towerRowsMatrix jJointW4Shp.rows jJointW4Shp.width r3.2.1.source.data = (fun i j =>
        towerPackCells (fun i : Fin jJointW3Shp.rows => rowEqWeight jJointW3Shp.rowVars
            (towerProgRho v (base3 + 6)) (rowBits jJointW3Shp.rowVars i.val))
          (towerRowsMatrix jJointW3Shp.rows jJointW3Shp.width r2.2.1.source.data)
          (towerRowsMatrix jJointW3Shp.rows jJointW3Shp.pads r2.2.1.source.pads)
          (tailW3Coins tJ z).2.1 (tailW3Coins tJ z).2.2 (tailW3Fill tJ z)
          (AstParams.matrixLayout (towerPack_capacity jJointW3Shp jJointW4Shp (tailW3Fl tJ)
            (Or.inr (zkdx_joint_w3_mem tJ))) (i,j))) ∧
      towerRowsMatrix 1 jJointW4Shp.pads r3.2.1.source.pads = (fun _ => (tailBaseCoins tJ z).2.2)) := by
  intro coins z source r1 c1 r2 base3 r3
  obtain ⟨hok,hu⟩ := SolB1DTowerArrays.towerArray_joint_stage hR hW hIn hOut cfg dBase hL x cs tid od
    coeff target sum eps tr H v base1
  have hc := congrArg Prod.snd (towerCoins_sample_joint (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut)
    (cfg:=cfg) (dBase:=dBase) x cs)
  dsimp only at hc
  obtain ⟨h2,h3⟩ := zkdxJointTail hL cs tJ z (jInstallTowerSalts dBase cs.2).joint.switch
    cs.1.1.2.1.2.2.1.2 coins hc tidW3 tidW4 c1 b2 hok hu H v base2
  exact ⟨h2,h3⟩

/-- Every block tower's TWO later switches at the SAME original sample, for ANY block `k` and
ANY H draw `bga`: the ORIGINAL block FoldW2 result `r1`, then the ORIGINAL later rungs. -/
theorem zkdx_block_later {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2)
    (tid : JTreeId) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (base1 : ℕ)
    (tidW3 tidW4 : JTreeId) (b2 : Batch) (H : QB L → Dig) (v : ℕ → Dig) (base2 : ℕ) :
    let coins := ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower
    let z := (cs.1.1.2.2 k).2.2.2
    let source := towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga
    let r1 := (B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr coins).res H v base1
    let c1 : Committed := ⟨r1.2.1,r1.2.2⟩
    let r2 := (B1TowerSuffix.laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp,jBlockW3Shp⟩ tidW3 c1 b2
      coins.secondSwitch).res H v base2
    let base3 := base2 + B1TowerSuffix.laterRungLen ⟨jBlockW2Shp,jBlockW3Shp⟩ tidW3
    let r3 := (B1TowerSuffix.laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW3Shp,jBlockW4Shp⟩ tidW4
      r2.2.1 r2.2.2 coins.thirdSwitch).res H v base3
    (sourceRowsOk jBlockW3Shp r2.2.1.source = true ∧ r2.2.1.source.u = towerCoinsU (tailW3Coins (tB k) z) ∧
      towerRowsMatrix jBlockW3Shp.rows jBlockW3Shp.width r2.2.1.source.data = (fun i j =>
        towerPackCells (fun i : Fin jBlockW2Shp.rows => rowEqWeight jBlockW2Shp.rowVars
            (towerProgRho v (base2 + 6)) (rowBits jBlockW2Shp.rowVars i.val))
          (towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.width r1.2.1.data)
          (towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.pads r1.2.1.pads)
          (headLaterCoins (tB k) z).2.1 (headLaterCoins (tB k) z).2.2 (tailW2Fill (tB k) z)
          (AstParams.matrixLayout (towerPack_capacity jBlockW2Shp jBlockW3Shp (tailW2Fl (tB k))
            (Or.inl (zkdx_block_w2_mem (tB k)))) (i,j))) ∧
      towerRowsMatrix jBlockW3Shp.rows jBlockW3Shp.pads r2.2.1.source.pads = (tailW3Coins (tB k) z).1) ∧
    (sourceRowsOk jBlockW4Shp r3.2.1.source = true ∧ r3.2.1.source.u = [] ∧
      towerRowsMatrix jBlockW4Shp.rows jBlockW4Shp.width r3.2.1.source.data = (fun i j =>
        towerPackCells (fun i : Fin jBlockW3Shp.rows => rowEqWeight jBlockW3Shp.rowVars
            (towerProgRho v (base3 + 6)) (rowBits jBlockW3Shp.rowVars i.val))
          (towerRowsMatrix jBlockW3Shp.rows jBlockW3Shp.width r2.2.1.source.data)
          (towerRowsMatrix jBlockW3Shp.rows jBlockW3Shp.pads r2.2.1.source.pads)
          (tailW3Coins (tB k) z).2.1 (tailW3Coins (tB k) z).2.2 (tailW3Fill (tB k) z)
          (AstParams.matrixLayout (towerPack_capacity jBlockW3Shp jBlockW4Shp (tailW3Fl (tB k))
            (Or.inr (zkdx_block_w3_mem (tB k)))) (i,j))) ∧
      towerRowsMatrix 1 jBlockW4Shp.pads r3.2.1.source.pads = (fun _ => (tailBaseCoins (tB k) z).2.2)) := by
  intro coins z source r1 c1 r2 base3 r3
  obtain ⟨hok,hu⟩ := SolB1DTowerArrays.towerArray_block_stage hR hW hIn hOut cfg dBase hL x cs k bga tid
    coeff target sum eps tr H v base1
  have hc := congrArg Prod.snd (towerCoins_sample_block (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut)
    (cfg:=cfg) (dBase:=dBase) x cs k)
  dsimp only at hc
  obtain ⟨h2,h3⟩ := zkdxBlockTail hL cs (tB k) z ((jInstallTowerSalts dBase cs.2).compact k).tower
    (cs.1.1.2.2 k).2.2.1.2 coins hc tidW3 tidW4 c1 b2 hok hu H v base2
  exact ⟨h2,h3⟩

/-- Corollary: the joint FIRST switch's actual carried data matrix and fresh pad matrix at the SAME
sample, with the ORIGINAL native source data / pads and the sample's source U / U-pad / filler slices. -/
theorem zkdx_joint_first {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (od : OracleData) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base1 : ℕ) :
    let coins := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch
    let source : Committed := ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs,od⟩
    let r1 := (B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res H v base1
    let c := cs.1.1.2.1.2.2.1.1
    sourceRowsOk jJointW2Shp r1.2.1 = true ∧ r1.2.1.u = towerCoinsU (headLaterCoins tJ cs.1.1.2.1.2.2.2) ∧
      towerRowsMatrix jJointW2Shp.rows jJointW2Shp.width r1.2.1.data = (fun i j =>
        towerPackCells (fun i : Fin jJointSrcShp.rows => rowEqWeight jJointSrcShp.rowVars
            (towerProgRho v base1) (rowBits jJointSrcShp.rowVars i.val))
          (towerRowsMatrix jJointSrcShp.rows jJointSrcShp.width source.source.data)
          (towerRowsMatrix jJointSrcShp.rows jJointSrcShp.pads source.source.pads)
          c.2.1 c.2.2 cs.1.1.2.1.2.2.1.2
          (AstParams.matrixLayout (towerPack_capacity jJointSrcShp jJointW2Shp rJ.fl
            (Or.inl (zkdx_joint_src_mem rJ))) (i,j))) ∧
      towerRowsMatrix jJointW2Shp.rows jJointW2Shp.pads r1.2.1.pads = (headLaterCoins tJ cs.1.1.2.1.2.2.2).1 := by
  intro coins source r1 c
  have he := SolB1DTowerArrays.towerArray_joint_projection hL cs tid source coeff target sum eps tr coins H v base1
  have hf := SolB1DTowerArrays.towerArray_joint hR hW hIn hOut cfg dBase x cs
  have hp := zkdxJointFirst hL tJ cs.1.1.2.1.2.2.2 rJ (jInstallTowerSalts dBase cs.2).joint.switch
    cs.1.1.2.1.2.2.1.2 c _ _ _ coins
    (towerCoins_sample_joint (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase) x cs)
    hf.1 hf.2 coeff eps (sum.add (eps.mul target)) tr H v base1
  have hout := (congrArg (zkdxMaskedPost jJointSrcShp jJointW2Shp rJ.fl (zkdx_joint_src_mem rJ) source.source
    c.2.1 c.2.2 cs.1.1.2.1.2.2.1.2 (headLaterCoins tJ cs.1.1.2.1.2.2.2) v base1) he).mpr hp
  exact hout

/-- Corollary: every block FIRST switch's actual carried data matrix and fresh pad matrix, for ANY
block `k` and ANY H draw `bga`, at the SAME sample. -/
theorem zkdx_block_first {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2)
    (tid : JTreeId) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base1 : ℕ) :
    let coins := ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower
    let source := towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga
    let r1 := (B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr coins).res H v base1
    let c := (cs.1.1.2.2 k).2.2.1.1
    sourceRowsOk jBlockW2Shp r1.2.1 = true ∧ r1.2.1.u = towerCoinsU (headLaterCoins (tB k) (cs.1.1.2.2 k).2.2.2) ∧
      towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.width r1.2.1.data = (fun i j =>
        towerPackCells (fun i : Fin jBlockSrcShp.rows => rowEqWeight jBlockSrcShp.rowVars
            (towerProgRho v base1) (rowBits jBlockSrcShp.rowVars i.val))
          (towerRowsMatrix jBlockSrcShp.rows jBlockSrcShp.width source.data)
          (towerRowsMatrix jBlockSrcShp.rows jBlockSrcShp.pads source.pads)
          c.2.1 c.2.2 (cs.1.1.2.2 k).2.2.1.2
          (AstParams.matrixLayout (towerPack_capacity jBlockSrcShp jBlockW2Shp (rB k).fl
            (Or.inl (zkdx_block_src_mem (rB k)))) (i,j))) ∧
      towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.pads r1.2.1.pads = (headLaterCoins (tB k) (cs.1.1.2.2 k).2.2.2).1 := by
  intro coins source r1 c
  have he := SolB1DTowerArrays.towerArray_block_projection hL cs tid source coeff target sum eps tr coins H v base1
  have hf := SolB1DTowerArrays.towerArray_block hR hW hIn hOut cfg dBase x cs k bga
  have hp := zkdxBlockFirst hL (tB k) (cs.1.1.2.2 k).2.2.2 (rB k) ((jInstallTowerSalts dBase cs.2).compact k).tower
    (cs.1.1.2.2 k).2.2.1.2 c _ _ _ coins
    (towerCoins_sample_block (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase) x cs k)
    hf.1 hf.2 coeff eps (sum.add (eps.mul target)) tr H v base1
  have hout := (congrArg (zkdxMaskedPost jBlockSrcShp jBlockW2Shp (rB k).fl (zkdx_block_src_mem (rB k)) source
    c.2.1 c.2.2 (cs.1.1.2.2 k).2.2.1.2 (headLaterCoins (tB k) (cs.1.1.2.2 k).2.2.2) v base1) he).mpr hp
  exact hout

end Sites

/-- Component fixture (the final honest-S witness is reused unchanged): the installed joint later
switches accept EXACTLY the original finite-type filler counts, 771 words at W2 -> W3 and 773 at
W3 -> BASE. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 771
  honestAccepts n := (jJointW2Shp,jJointW3Shp,n) ∈ towerPackMasked ∧ (jJointW3Shp,jJointW4Shp,n + 2) ∈ towerPackBase

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(771 : ℕ),rfl,?_,?_⟩
  · simp only [towerPackMasked,List.mem_cons,List.not_mem_nil,or_false]
    exact Or.inr (Or.inl trivial)
  · simp only [towerPackBase,List.mem_cons,List.not_mem_nil,or_false]
    exact Or.inl trivial

/-- Failure control: one filler word more at W2 -> W3 breaks the installed capacity equation. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts (772 : ℕ) := by
  rintro ⟨hm,_⟩
  have hc := (towerPack_masked_geometry _ _ _ hm).2.2.1
  exact absurd hc (by decide +kernel)

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXSites
