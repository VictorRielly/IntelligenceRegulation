/-
Original first tower carries at the existing retained tail inputs.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkDecFirstFold
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXSites

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkDecFirstCarry

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield ZK60.ZKHonest
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData sourceRowsOk)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
  (JEndpointPcsSpec JEndpointPcsOpenK JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.B1L1Base (JNativeL1DataB liftB)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JPrivacy.ZkDecTowerRows (towerRowsMatrix)
open ZK60.Lib.SegmentRun.JPrivacy.ZkDecTowerPack (towerPackCells towerPack_cells_native towerPack_capacity)
open ZK60.Lib.SegmentRun.JPrivacy.ZkDecTowerCoins (towerCoinsU)
open ZK60.Lib.SegmentRun.JPrivacy.ZkDecTowerArrays (towerArrayJoint towerArrayBlock)
open ZK60.Lib.SegmentRun.JPrivacy.ZkDecTowerProg (towerProgRho)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords jJointSrcShp jJointW2Shp jBlockSrcShp jBlockW2Shp)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)

/-- The existing first joint carry used as the input of its retained tail view. -/
noncomputable def firstCarryJointHead {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (D : JNativeL1DataB Dt E ks rJ tJ rB tB) (y : Dt) (z : JNativeL1Coins E rJ tJ rB tB) :
    Fin ZK60.J.w2.rows → Fin ZK60.J.w2.width → shdP_K :=
  fun i j => carryCells rJ.P (liftB (D.buildJ y z.2.1.2.1 z.2.1.1))
    (B1BasePad.padsVia B1Shear.basePad z.2.1.2.2.1.1) z.2.1.2.2.1.2 (rJ.e (i,j))

/-- The same existing carry at each block's own first geometry. -/
noncomputable def firstCarryBlockHead {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (D : JNativeL1DataB Dt E ks rJ tJ rB tB) (y : Dt) (z : JNativeL1Coins E rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) : Fin w2V2.rows → Fin w2V2.width → shdP_K :=
  fun i j => carryCells (rB k).P (liftB (D.buildB k y (z.2.2 k).2.1 (z.2.2 k).1))
    (B1BasePad.padsVia B1Shear.basePad (z.2.2 k).2.2.1.1) (z.2.2 k).2.2.1.2 ((rB k).e (i,j))

/-- The tail equation is proved before any concrete geometry or data is present. -/
theorem firstCarry_chain_tail {a : FoldShape} {l : List FoldShape} {b : BaseShape}
    (r : RungAt shdP_K a (NextIdx l b)) (rest : ChainAt shdP_K l b)
    (D : Fin a.r → Fin a.n → shdP_K) (z : (ChainAt.cons r rest).Coins) :
    ((ChainAt.cons r rest).view D z).2 = rest.view
      (toHead l b (fun i => carryCells r.P D z.1.1 z.1.2 (r.e i))) z.2 := rfl

/-- The retained joint tail reads precisely firstCarryJointHead and the unchanged tail coins. -/
theorem firstCarry_joint_view {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (D : JNativeL1DataB Dt E ks rJ tJ rB tB) (y : Dt) (z : JNativeL1Coins E rJ tJ rB tB) :
    (D.view y z).2.1.2.2.2.2 = tJ.view (firstCarryJointHead D y z) z.2.1.2.2.2 := by
  dsimp only [JNativeL1DataB.view,B1L1Base.padsCoinsVia]
  erw [firstCarry_chain_tail]
  rfl

/-- The retained block tail has the same original carry input and unchanged tail coins. -/
theorem firstCarry_block_view {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (D : JNativeL1DataB Dt E ks rJ tJ rB tB) (y : Dt) (z : JNativeL1Coins E rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) :
    ((D.view y z).2.2 k).2.2.2.2 = (tB k).view (firstCarryBlockHead D y z k) (z.2.2 k).2.2.2 := by
  dsimp only [JNativeL1DataB.view,B1L1Base.padsCoinsVia]
  erw [firstCarry_chain_tail]
  rfl

/-- The original packed cells at native base pads are the existing first carryCells. -/
theorem firstCarry_base_cells {r n q N Q k fl : ℕ} (P : LaterPub shdP_K r n q N)
    (D : Fin r → Fin n → shdP_K) (c : LaterCoins shdP_K r Q k) (fill : Fin fl → shdP_K) :
    towerPackCells P.L D (fun i j => B1Shear.basePad (c.1 i j)) c.2.1 c.2.2 fill =
      carryCells P D (B1BasePad.padsVia B1Shear.basePad c) fill := rfl

/-- The existing parameter coefficient fold is the same row-weighted coefficient vector. -/
theorem firstCarry_cf (a : Rung) {I : Type} (fl : ℕ) (d : PrvParams.RungDraws a)
    (w : Fin a.rows → Fin a.width → shdP_K) (e : I ≃ Cells a.width a.pads a.foldRounds fl) :
    (PrvParams.makeRung a fl d w e).P.cf =
      rowFold (PrvParams.makeRung a fl d w e).P.L (PrvParams.makeRung a fl d w e).P.w :=
  ZkDecTowerFold.towerFold_embedded_row _ _ _

/-- Joint layout normalization with an abstract draw record; all capacity proof terms are irrelevant. -/
theorem firstCarry_joint_layout (d : PrvParams.JointTowerDraws) :
    PrvParams.matrixLayout (towerPack_capacity jJointSrcShp jJointW2Shp (PrvParams.prvJointRung d).fl
      (Or.inl (ZkSDXSites.zkdx_joint_src_mem (PrvParams.prvJointRung d)))) = (PrvParams.prvJointRung d).e := rfl

/-- Block layout normalization at its distinct 32,203-word filler geometry. -/
theorem firstCarry_block_layout (d : PrvParams.BlkTowerDraws) :
    PrvParams.matrixLayout (towerPack_capacity jBlockSrcShp jBlockW2Shp (PrvParams.prvBlkRung d).fl
      (Or.inl (ZkSDXSites.zkdx_block_src_mem (PrvParams.prvBlkRung d)))) = (PrvParams.prvBlkRung d).e := rfl

/-- Joint row weights before any deployed provider is present. -/
theorem firstCarry_joint_weights (d : PrvParams.JointTowerDraws) :
    (PrvParams.prvJointRung d).P.L = fun i : Fin jJointSrcShp.rows =>
      rowEqWeight jJointSrcShp.rowVars d.first.rho (rowBits jJointSrcShp.rowVars i.val) := rfl

/-- Block row weights before any deployed provider is present. -/
theorem firstCarry_block_weights (d : PrvParams.BlkTowerDraws) :
    (PrvParams.prvBlkRung d).P.L = fun i : Fin jBlockSrcShp.rows =>
      rowEqWeight jBlockSrcShp.rowVars d.first.rho (rowBits jBlockSrcShp.rowVars i.val) := rfl



/-- Normalize the joint cells with an abstract provider, before any native result is present. -/
theorem firstCarry_joint_normal {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (d : PrvParams.JointTowerDraws) {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (D : JNativeL1DataB Dt E ks (PrvParams.prvJointRung d) tJ rB tB) (y : Dt)
    (z : JNativeL1Coins E (PrvParams.prvJointRung d) tJ rB tB) :
    (fun i j => towerPackCells (PrvParams.prvJointRung d).P.L (liftB (D.buildJ y z.2.1.2.1 z.2.1.1))
      (fun a b => B1Shear.basePad (z.2.1.2.2.1.1.1 a b)) z.2.1.2.2.1.1.2.1 z.2.1.2.2.1.1.2.2 z.2.1.2.2.1.2
      (PrvParams.matrixLayout (towerPack_capacity jJointSrcShp jJointW2Shp (PrvParams.prvJointRung d).fl
        (Or.inl (ZkSDXSites.zkdx_joint_src_mem (PrvParams.prvJointRung d)))) (i,j))) = firstCarryJointHead D y z := by
  rw [firstCarry_joint_layout]
  rfl

/-- Normalize every block's cells before applying a concrete deployed provider. -/
theorem firstCarry_block_normal {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (d : Fin ZK60.J.blocks → PrvParams.BlkTowerDraws) {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (D : JNativeL1DataB Dt E ks rJ tJ (fun k => PrvParams.prvBlkRung (d k)) tB) (y : Dt)
    (z : JNativeL1Coins E rJ tJ (fun k => PrvParams.prvBlkRung (d k)) tB) (k : Fin ZK60.J.blocks) :
    (fun i j => towerPackCells (PrvParams.prvBlkRung (d k)).P.L (liftB (D.buildB k y (z.2.2 k).2.1 (z.2.2 k).1))
      (fun a b => B1Shear.basePad ((z.2.2 k).2.2.1.1.1 a b)) (z.2.2 k).2.2.1.1.2.1 (z.2.2 k).2.2.1.1.2.2 (z.2.2 k).2.2.1.2
      (PrvParams.matrixLayout (towerPack_capacity jBlockSrcShp jBlockW2Shp (PrvParams.prvBlkRung (d k)).fl
        (Or.inl (ZkSDXSites.zkdx_block_src_mem (PrvParams.prvBlkRung (d k))))) (i,j))) = firstCarryBlockHead D y z k := by
  rw [firstCarry_block_layout]
  rfl

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- Exact original first joint output fields, with the actual expected tail input and fresh coins. -/
noncomputable def firstCarryJointResult {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (source : Committed) (coins : TowerCoins) (coeff : List Fp2)
    (target sum eps : Fp2) (tr : Tr) (u : ℕ → Dig) (base : ℕ)
    (D2 : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K)
    (fresh : LaterCoins shdP_K jJointW2Shp.rows jJointW2Shp.pads jJointW2Shp.rowVars) : Prop :=
  let r := (B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
    (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res (fun _ => zeroDig) u base
  sourceRowsOk jJointW2Shp r.2.1 = true ∧ r.2.1.u = towerCoinsU fresh ∧
    towerRowsMatrix jJointW2Shp.rows jJointW2Shp.width r.2.1.data = D2 ∧
    towerRowsMatrix jJointW2Shp.rows jJointW2Shp.pads r.2.1.pads = fresh.1

/-- Exact original first block output fields, with the actual expected tail input and fresh coins. -/
noncomputable def firstCarryBlockResult {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (source : SourceRows) (coins : TowerCoins) (coeff : List Fp2)
    (target sum eps : Fp2) (tr : Tr) (u : ℕ → Dig) (base : ℕ)
    (D2 : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K)
    (fresh : LaterCoins shdP_K jBlockW2Shp.rows jBlockW2Shp.pads jBlockW2Shp.rowVars) : Prop :=
  let r := (B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff target sum eps tr coins).res (fun _ => zeroDig) u base
  sourceRowsOk jBlockW2Shp r.2.1 = true ∧ r.2.1.u = towerCoinsU fresh ∧
    towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.width r.2.1.data = D2 ∧
    towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.pads r.2.1.pads = fresh.1


/-- Original joint final coefficients at the current parameter's cf; lower array facts are producer inputs. -/
theorem firstCarry_joint_cf_core {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (d : PrvParams.JointTowerDraws) (tid : JTreeId) (source : Committed) (coins : TowerCoins) (coeff : List Fp2)
    (hc : coeff.length = jJointSrcShp.rows * jJointSrcShp.width ∧ ∀ w ∈ coeff, w.Canon)
    (hd : source.source.data.length = jJointSrcShp.rows * jJointSrcShp.width ∧ ∀ w ∈ source.source.data, w.Canon)
    (hp : source.source.pads.length = jJointSrcShp.rows * jJointSrcShp.pads ∧ ∀ w ∈ source.source.pads, w.Canon)
    (hC : towerRowsMatrix jJointSrcShp.rows jJointSrcShp.width coeff = (PrvParams.prvJointRung d).P.w)
    (target sum eps : Fp2) (tr : Tr) (u : ℕ → Dig) (base : ℕ) (hrho : d.first.rho = towerProgRho u base) :
    ((B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res (fun _ => zeroDig) u base).1.2.coeff =
      idealExtWords (PrvParams.prvJointRung d).P.cf := by
  rw [ZkDecTowerProg.towerProg_joint_fold]
  have hh := ZkDecTowerProg.towerProg_carry_installed hL .jointOpen jJointSrcShp
    (by simp only [ZkDecTowerRows.towerRowsShapes,List.mem_cons]; tauto)
    coeff source.source.data source.source.pads (source.source.u.take jJointSrcShp.maskWords)
    hc hd hp eps (sum.add (eps.mul target)) tr (fun _ => zeroDig) u base
  dsimp only at hh
  have hv := hh.1
  have hw : (PrvParams.prvJointRung d).P.L = fun i : Fin jJointSrcShp.rows =>
      rowEqWeight jJointSrcShp.rowVars (towerProgRho u base) (rowBits jJointSrcShp.rowVars i.val) := by
    rw [firstCarry_joint_weights,hrho]
  have hf := firstCarry_cf ZK60.J.sourceRung 15823 d.first d.w (PrvParams.prvJointRung d).e
  change (PrvParams.prvJointRung d).P.cf = rowFold (PrvParams.prvJointRung d).P.L (PrvParams.prvJointRung d).P.w at hf
  rw [hC,← hw] at hv
  exact hv.trans (congrArg idealExtWords hf.symm)

/-- The same original final coefficient vector at every block first geometry. -/
theorem firstCarry_block_cf_core {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (d : PrvParams.BlkTowerDraws) (tid : JTreeId) (source : SourceRows) (coins : TowerCoins) (coeff : List Fp2)
    (hc : coeff.length = jBlockSrcShp.rows * jBlockSrcShp.width ∧ ∀ w ∈ coeff, w.Canon)
    (hd : source.data.length = jBlockSrcShp.rows * jBlockSrcShp.width ∧ ∀ w ∈ source.data, w.Canon)
    (hp : source.pads.length = jBlockSrcShp.rows * jBlockSrcShp.pads ∧ ∀ w ∈ source.pads, w.Canon)
    (hC : towerRowsMatrix jBlockSrcShp.rows jBlockSrcShp.width coeff = (PrvParams.prvBlkRung d).P.w)
    (target sum eps : Fp2) (tr : Tr) (u : ℕ → Dig) (base : ℕ) (hrho : d.first.rho = towerProgRho u base) :
    ((B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff target sum eps tr coins).res
      (fun _ => zeroDig) u base).1.2.coeff = idealExtWords (PrvParams.prvBlkRung d).P.cf := by
  rw [ZkDecTowerProg.towerProg_block_fold]
  have hh := ZkDecTowerProg.towerProg_carry_installed hL .blkOpen jBlockSrcShp
    (by simp only [ZkDecTowerRows.towerRowsShapes,List.mem_cons]; tauto)
    coeff source.data source.pads (source.u.take ZkSDRead.gB.uWords)
    hc hd hp eps (sum.add (eps.mul target)) tr (fun _ => zeroDig) u base
  dsimp only at hh
  have hv := hh.1
  have hw : (PrvParams.prvBlkRung d).P.L = fun i : Fin jBlockSrcShp.rows =>
      rowEqWeight jBlockSrcShp.rowVars (towerProgRho u base) (rowBits jBlockSrcShp.rowVars i.val) := by
    rw [firstCarry_block_weights,hrho]
  have hf := firstCarry_cf firstRungV2 32203 d.first d.w (PrvParams.prvBlkRung d).e
  change (PrvParams.prvBlkRung d).P.cf = rowFold (PrvParams.prvBlkRung d).P.L (PrvParams.prvBlkRung d).P.w at hf
  rw [hC,← hw] at hv
  exact hv.trans (congrArg idealExtWords hf.symm)

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.ZkDecViewProofs (proofCoins)
open ZK60.Lib.SegmentRun.JPrivacy.PrvParams (prvJointRung prvJointTail prvBlkRung prvBlkTail)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (jointBase jointFirstFold)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (headLaterCoins)

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)
  (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

include ha in
/-- Original first joint carry equals the existing retained tail input at the SAME sample and proofCoins.
All native data/pad/coin and layout facts are derived internally, with arbitrary incoming coefficients. -/
theorem firstCarry_joint_sample (od : OracleData) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) :
    firstCarryJointResult hL cs (.inr .jointW2)
      ⟨towerArrayJoint hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs,od⟩
      (dSampleStatic R hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs).joint.switch
      coeff target sum eps tr (extend (vJ B W v)) (jointFirstFold jointBase)
      (firstCarryJointHead ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd) y
        (proofCoins B hdom hsh hx0 W v cs))
      (headLaterCoins (prvJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
        (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2) := by
  have hf := ZkDecTowerArrays.towerArray_joint hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs
  have hc := ZkDecTowerCoins.towerCoins_joint_installed B hdom hsh hx0 W v (ZkDecGlobalParts.asAdm y) cs
  have hp := ZkSDXSites.zkdxJointFirst hL (prvJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
    (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2 (prvJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
    (jInstallTowerSalts dBase cs.2).joint.switch (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.2
    (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.1 _ _ _ _ hc hf.1 hf.2
    coeff eps (sum.add (eps.mul target)) tr (fun _ => zeroDig) (extend (vJ B W v)) (jointFirstFold jointBase)
  have he := ZkDecTowerArrays.towerArray_joint_projection hL cs (.inr .jointW2)
    (⟨towerArrayJoint hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs,od⟩ : Committed) coeff
    target sum eps tr (dSampleStatic R hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs).joint.switch
    (fun _ => zeroDig) (extend (vJ B W v)) (jointFirstFold jointBase)
  have hout := (congrArg (ZkSDXRung.zkdxMaskedPost jJointSrcShp jJointW2Shp
    (prvJointRung ((towSideAt B hdom hsh hx0).jdOf W v)).fl
    (ZkSDXSites.zkdx_joint_src_mem (prvJointRung ((towSideAt B hdom hsh hx0).jdOf W v)))
    (towerArrayJoint hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs)
    (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.1.2.1 (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.1.2.2
    (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.2
    (headLaterCoins (prvJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
      (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2)
    (extend (vJ B W v)) (jointFirstFold jointBase)) he).mpr hp
  unfold firstCarryJointResult
  refine ⟨hout.1,hout.2.1,?_,hout.2.2.2⟩
  have hm := hout.2.2.1
  have hD := ZkDecTowerSource.towerSource_joint_matrix B hdom hsh hx0 hPins W v vd ha y cs
  have hP := ZkDecTowerSource.towerSource_joint_pads B hdom hsh hx0 W v (ZkDecGlobalParts.asAdm y) cs
  change towerRowsMatrix jJointSrcShp.rows jJointSrcShp.width _ = _ at hD
  change towerRowsMatrix jJointSrcShp.rows jJointSrcShp.pads _ = _ at hP
  conv at hm =>
    rhs
    dsimp only [towerArrayJoint]
    rw [hD,hP]
  have hw : ZkSDXRung.zkdxW jJointSrcShp (extend (vJ B W v)) (jointFirstFold jointBase) =
      (prvJointRung ((towSideAt B hdom hsh hx0).jdOf W v)).P.L := by
    rw [firstCarry_joint_weights,(ZkDecFirstFold.firstFold_joint_draws B hdom hsh hx0 W v).2]
    rfl
  rw [hw] at hm
  exact hm.trans (firstCarry_joint_normal ((towSideAt B hdom hsh hx0).jdOf W v)
    ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd) y (proofCoins B hdom hsh hx0 W v cs))


/-- Structure replacement is established abstractly before any installed source or oracle is present. -/
theorem firstCarry_replace_source (s : Committed) (rows : SourceRows) (h : s.source = rows) :
    s = (⟨rows,s.oracle⟩ : Committed) := by
  cases s
  cases h
  rfl

include ha in
/-- The SAME original first joint FoldW2 at the ACTUAL accepted sourceSeal has the exact retained carry input.
No caller source, pad, coin, layout or coefficient hypothesis is required. -/
theorem firstCarry_joint_at (e : ZkDecGlobalParts.Ends)
    (he : ZkDecGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (ZkDecGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e)
    (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) :
    firstCarryJointResult hL cs (.inr .jointW2) e.stages.block.1.owner.sourceSeal.source
      (dSampleStatic R hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs).joint.switch
      coeff target sum eps tr (extend (vJ B W v)) (jointFirstFold jointBase)
      (firstCarryJointHead ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd) y
        (proofCoins B hdom hsh hx0 W v cs))
      (headLaterCoins (prvJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
        (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2) := by
  have hs := ZkDecStageSource.stageSource_joint hL R hR hW hIn hOut cfg hdom hsh dBase
    (ZkDecGlobalParts.asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e.stages he.1
  have hr := congrArg (fun c : Committed => c.source) hs
  dsimp only at hr
  have hc := firstCarry_replace_source e.stages.block.1.owner.sourceSeal.source _ hr
  have hp := firstCarry_joint_sample B hdom hsh hx0 hPins W v vd ha y cs
    e.stages.block.1.owner.sourceSeal.source.oracle coeff target sum eps tr
  exact (congrArg (fun source => firstCarryJointResult hL cs (.inr .jointW2) source
    (dSampleStatic R hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs).joint.switch coeff target sum eps tr
    (extend (vJ B W v)) (jointFirstFold jointBase)
    (firstCarryJointHead ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd) y
      (proofCoins B hdom hsh hx0 W v cs))
    (headLaterCoins (prvJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
      (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2)) hc).mpr hp


open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (blkFirstFold)

include ha in
/-- Every original first block carry has precisely the existing retained tail input and fresh current coins. -/
theorem firstCarry_block_sample (k : Fin ZK60.J.blocks) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) :
    firstCarryBlockResult hL cs (.inr (.blkW2 k))
      (towerArrayBlock hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs k (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k))
      ((dSampleStatic R hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs).middle k).tower
      coeff target sum eps tr (extend (vJ B W v)) (blkFirstFold (ZkSDRead.blkBase k))
      (firstCarryBlockHead ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd) y
        (proofCoins B hdom hsh hx0 W v cs) k)
      (headLaterCoins (prvBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
        ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2) := by
  have hf := ZkDecTowerArrays.towerArray_block hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs k
    (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k)
  have hc := ZkDecTowerCoins.towerCoins_block_installed B hdom hsh hx0 W v (ZkDecGlobalParts.asAdm y) cs k
  have hp := ZkSDXSites.zkdxBlockFirst hL (prvBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2 (prvBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
    ((jInstallTowerSalts dBase cs.2).compact k).tower ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.2
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.1 _ _ _ _ hc hf.1 hf.2
    coeff eps (sum.add (eps.mul target)) tr (fun _ => zeroDig) (extend (vJ B W v)) (blkFirstFold (ZkSDRead.blkBase k))
  have he := ZkDecTowerArrays.towerArray_block_projection hL cs (.inr (.blkW2 k))
    (towerArrayBlock hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs k (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k))
    coeff target sum eps tr ((dSampleStatic R hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs).middle k).tower
    (fun _ => zeroDig) (extend (vJ B W v)) (blkFirstFold (ZkSDRead.blkBase k))
  have hout := (congrArg (ZkSDXRung.zkdxMaskedPost jBlockSrcShp jBlockW2Shp
    (prvBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)).fl
    (ZkSDXSites.zkdx_block_src_mem (prvBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)))
    (towerArrayBlock hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs k (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k))
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.1.2.1 ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.1.2.2
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.2
    (headLaterCoins (prvBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
      ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2)
    (extend (vJ B W v)) (blkFirstFold (ZkSDRead.blkBase k))) he).mpr hp
  unfold firstCarryBlockResult
  refine ⟨hout.1,hout.2.1,?_,hout.2.2.2⟩
  have hm := hout.2.2.1
  have hD := ZkDecTowerSource.towerSource_block_matrix B hdom hsh hx0 hPins W v vd ha y cs k
  have hP := ZkDecTowerSource.towerSource_block_pads B hdom hsh hx0 W v (ZkDecGlobalParts.asAdm y) cs k
  change towerRowsMatrix jBlockSrcShp.rows jBlockSrcShp.width _ = _ at hD
  change towerRowsMatrix jBlockSrcShp.rows jBlockSrcShp.pads _ = _ at hP
  dsimp only [ZkSDBCen.unionW] at hD
  conv at hm =>
    rhs
    dsimp only [towerArrayBlock]
    rw [hD,hP]
  have hw : ZkSDXRung.zkdxW jBlockSrcShp (extend (vJ B W v)) (blkFirstFold (ZkSDRead.blkBase k)) =
      (prvBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)).P.L := by
    rw [firstCarry_block_weights,(ZkDecFirstFold.firstFold_block_draws B hdom hsh hx0 W v k).2]
    rfl
  rw [hw] at hm
  exact hm.trans (firstCarry_block_normal ((towSideAt B hdom hsh hx0).bdOf W v)
    ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd) y (proofCoins B hdom hsh hx0 W v cs) k)

open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (blkSrcA blkSrcH)

include ha in
/-- At every ORIGINAL native A/H preprocessing source, the first carry is the retained model's input.
The union's guards, sampled pads and CURRENT H draw are discharged, for all original claims/draws/oracles. -/
theorem firstCarry_block_at (k : Fin ZK60.J.blocks) (odA odH : OracleData) (claims : BlockSrc) (ws coeff : List Fp2)
    (target sum eps : Fp2) (tr : Tr) :
    let ms := (dSampleStatic R hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs).middle k
    firstCarryBlockResult hL cs (.inr (.blkW2 k))
      (B1TowerBlk.blkPrepTuple ZkSDRead.gB (unionShape ZkSDRead.gB) ⟨blkSrcA ms,odA⟩
        ⟨blkSrcH ms (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k),odH⟩ claims ws).1 ms.tower
      coeff target sum eps tr (extend (vJ B W v)) (blkFirstFold (ZkSDRead.blkBase k))
      (firstCarryBlockHead ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd) y
        (proofCoins B hdom hsh hx0 W v cs) k)
      (headLaterCoins (prvBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
        ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2) := by
  dsimp only
  rw [ZkDecBlockSource.blockSource_prep hL hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs k
    (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k) odA odH claims ws]
  exact firstCarry_block_sample B hdom hsh hx0 hPins W v vd ha y cs k coeff target sum eps tr


open private jntPrepTuple from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt

/-- The native original joint coefficient-fold conclusion, using its ORIGINAL binder and claim preprocessing. -/
noncomputable def firstCarryJointCfAtOk (e : ZkDecGlobalParts.Ends) (target sum eps : Fp2) (tr : Tr) : Prop :=
    let u := extend (vJ B W v)
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs
    let before := e.stages.block.1
    let eo := ZkDecStageCuts.outEndAt hL cs (ZkSD2IncF.incCfg cfg vd) s before
      e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
      e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u B1ShapeIndep.jOutOpenBase
    let coeff := (jntPrepTuple OutWire.shield3bOutJointGeo before.owner.sourceSeal.source eo.claims
      ((B1TowerJnt.jointTowerBindProg L hL before.owner.sourceSeal.source.oracle.root eo.claims eo.mah.2).res
        (fun _ => zeroDig) u jointBase).1).2.1
    ((B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo before.owner.sourceSeal.source
      coeff (before.owner.sourceSeal.source.source.u.take jJointSrcShp.maskWords) target sum eps tr s.joint.switch).res
      (fun _ => zeroDig) u (jointFirstFold jointBase)).1.2.coeff =
        idealExtWords (prvJointRung ((towSideAt B hdom hsh hx0).jdOf W v)).P.cf

include ha hPins in
/-- Original accepted joint preprocessing supplies every coefficient input internally, at the actual sourceSeal. -/
theorem firstCarry_joint_cf_at (e : ZkDecGlobalParts.Ends)
    (he : ZkDecGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (ZkDecGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (target sum eps : Fp2) (tr : Tr) :
    firstCarryJointCfAtOk B hdom hsh hx0 W v vd y cs e target sum eps tr := by
  unfold firstCarryJointCfAtOk
  have hw := ZkDecCensusWeights.census_weights_native B hdom hsh hx0 hPins W v vd ha y cs e he
  have hs := ZkDecFirstFold.firstFold_joint_source B hdom hsh hx0 hPins W v vd ha y cs e he
  have hsrc := ZkDecStageSource.stageSource_joint hL R hR hW hIn hOut cfg hdom hsh dBase (ZkDecGlobalParts.asAdm y) cs
    (fun _ => zeroDig) (extend (vJ B W v)) e.stages he.1
  have hr := congrArg (fun c : Committed => c.source) hsrc
  dsimp only at hr hw hs
  have hp : e.stages.block.1.owner.sourceSeal.source.source.pads.length = jJointSrcShp.rows * jJointSrcShp.pads ∧
      ∀ w ∈ e.stages.block.1.owner.sourceSeal.source.source.pads, w.Canon := by
    rw [hr]
    dsimp only [towerArrayJoint]
    exact (ZkDecTowerArrays.towerArray_joint hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs).2
  dsimp only
  exact firstCarry_joint_cf_core hL cs ((towSideAt B hdom hsh hx0).jdOf W v) (.inr .jointW2) _ _ _
    ⟨hw.2.2.1,hw.2.2.2.1⟩ hs.1 hp hw.2.2.2.2 target sum eps tr _ _
    (ZkDecFirstFold.firstFold_joint_draws B hdom hsh hx0 W v).2

/-- Original block union data and pad array facts before the same native first fold. -/
theorem firstCarry_block_rows (k : Fin ZK60.J.blocks) (odA odH : OracleData) (claims : BlockSrc) (ws : List Fp2) :
    let ms := (dSampleStatic R hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs).middle k
    let source := (B1TowerBlk.blkPrepTuple ZkSDRead.gB (unionShape ZkSDRead.gB) ⟨blkSrcA ms,odA⟩
      ⟨blkSrcH ms (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k),odH⟩ claims ws).1
    (source.data.length = jBlockSrcShp.rows * jBlockSrcShp.width ∧ ∀ w ∈ source.data, w.Canon) ∧
    (source.pads.length = jBlockSrcShp.rows * jBlockSrcShp.pads ∧ ∀ w ∈ source.pads, w.Canon) := by
  dsimp only
  rw [ZkDecBlockSource.blockSource_prep hL hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs k
    (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k) odA odH claims ws]
  dsimp only [towerArrayBlock]
  exact ZkDecTowerArrays.towerArray_block hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs k
    (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k)

/-- All original block coefficient-fold fields, from native claim-map/binder/preprocessing data. -/
noncomputable def firstCarryBlockCfAtOk (k : Fin ZK60.J.blocks) (odA odH : OracleData) (outer : Tr)
    (target sum eps : Fp2) (tr : Tr) : Prop :=
  let u := extend (vJ B W v)
  let ms := (dSampleStatic R hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs).middle k
  let a : Committed := ⟨blkSrcA ms,odA⟩
  let h : Committed := ⟨blkSrcH ms (ZkSDBDat.blkBgaAt u k),odH⟩
  let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
  let x2 := (ZkSD2Asm.d2At B hdom hsh hx0 hPins W v vd (ZkSD2BlkG.blkSeg k)).view y
    (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (ZkSD2BlkG.blkSeg k))
  ∃ data : ZkDecClaimsAt.ClaimsSourceData,
    ZkDecClaimsAt.claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data ∧
    let ws := ((B1TowerBlk.blockTowerBindProg L hL a.oracle.root h.oracle.root data.2.1 data.2.2 outer).res
      (fun _ => zeroDig) u (ZkSDRead.blkBase k)).1
    let prep := B1TowerBlk.blkPrepTuple ZkSDRead.gB (unionShape ZkSDRead.gB) a h data.1 ws
    ((B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp prep.1 prep.2.2.1
      target sum eps tr ms.tower).res (fun _ => zeroDig) u (blkFirstFold (ZkSDRead.blkBase k))).1.2.coeff =
      idealExtWords (prvBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)).P.cf

include ha in
/-- Every original accepted block coefficient array folds to its CURRENT parameter cf, with no caller array law. -/
theorem firstCarry_block_cf_at (e : ZkDecGlobalParts.Ends)
    (he : ZkDecGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (ZkDecGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) (odA odH : OracleData) (outer : Tr)
    (target sum eps : Fp2) (tr : Tr) : firstCarryBlockCfAtOk B hdom hsh hx0 hPins W v vd y cs k odA odH outer target sum eps tr := by
  unfold firstCarryBlockCfAtOk
  have hw := ZkDecClaimsWeights.claims_weights_native B hdom hsh hx0 hPins W v vd ha y cs e he k
    (⟨blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs).middle k),odA⟩ : Committed)
    (⟨blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs).middle k)
      (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k),odH⟩ : Committed) outer
  unfold ZkDecClaimsWeights.claimsBlockPrepOk at hw
  dsimp only at hw
  obtain ⟨data,hd,hw⟩ := hw
  refine ⟨data,hd,?_⟩
  have hs := firstCarry_block_rows (B:=B) (W:=W) (v:=v) (vd:=vd) (y:=y) (cs:=cs) k odA odH data.1
    ((B1TowerBlk.blockTowerBindProg L hL odA.root odH.root data.2.1 data.2.2 outer).res
      (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k)).1
  dsimp only at hw hs
  dsimp only
  exact firstCarry_block_cf_core hL cs ((towSideAt B hdom hsh hx0).bdOf W v k) (.inr (.blkW2 k)) _ _ _
    ⟨hw.1,hw.2.1⟩ hs.1 hs.2 hw.2.2.1 target sum eps tr _ _
    (ZkDecFirstFold.firstFold_block_draws B hdom hsh hx0 W v k).2


/-- Original first carries and cf vectors, at one native accepted execution and the SAME retained inputs. -/
noncomputable def firstCarryReady (e : ZkDecGlobalParts.Ends) : Prop :=
  (∀ (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr),
    firstCarryJointResult hL cs (.inr .jointW2) e.stages.block.1.owner.sourceSeal.source
      (dSampleStatic R hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs).joint.switch
      coeff target sum eps tr (extend (vJ B W v)) (jointFirstFold jointBase)
      (firstCarryJointHead ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd) y
        (proofCoins B hdom hsh hx0 W v cs))
      (headLaterCoins (prvJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
        (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2)) ∧
  (∀ (k : Fin ZK60.J.blocks) (odA odH : OracleData) (claims : BlockSrc) (ws coeff : List Fp2)
      (target sum eps : Fp2) (tr : Tr),
    let ms := (dSampleStatic R hR hW hIn hOut cfg dBase (ZkDecGlobalParts.asAdm y) cs).middle k
    firstCarryBlockResult hL cs (.inr (.blkW2 k))
      (B1TowerBlk.blkPrepTuple ZkSDRead.gB (unionShape ZkSDRead.gB) ⟨blkSrcA ms,odA⟩
        ⟨blkSrcH ms (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k),odH⟩ claims ws).1 ms.tower
      coeff target sum eps tr (extend (vJ B W v)) (blkFirstFold (ZkSDRead.blkBase k))
      (firstCarryBlockHead ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd) y
        (proofCoins B hdom hsh hx0 W v cs) k)
      (headLaterCoins (prvBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
        ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2)) ∧
  (∀ (target sum eps : Fp2) (tr : Tr), firstCarryJointCfAtOk B hdom hsh hx0 W v vd y cs e target sum eps tr) ∧
  (∀ (k : Fin ZK60.J.blocks) (odA odH : OracleData) (outer : Tr) (target sum eps : Fp2) (tr : Tr),
    firstCarryBlockCfAtOk B hdom hsh hx0 hPins W v vd y cs k odA odH outer target sum eps tr)

include ha in
/-- All native accepted cuts, first carry inputs, fresh fields and original cf vectors are constructed internally. -/
theorem firstCarry_ready :
    ∃ e : ZkDecGlobalParts.Ends,
      ZkDecGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (ZkDecGlobalParts.asAdm y) cs
        (fun _ => zeroDig) (extend (vJ B W v)) e ∧ firstCarryReady B hdom hsh hx0 hPins W v vd y cs e := by
  have hok := (B1ShapeIndep.jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0
    (ZkDecGlobalParts.asAdm y) cs (fun _ => zeroDig) (vJ B W v)).mp ha
  obtain ⟨e,he⟩ := ZkDecGlobalParts.accepted_ends hL R hR hW hIn hOut cfg hdom hsh dBase
    (ZkDecGlobalParts.asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) hok
  refine ⟨e,he,?_,?_,?_,?_⟩
  · intro coeff target sum eps tr
    exact firstCarry_joint_at B hdom hsh hx0 hPins W v vd ha y cs e he coeff target sum eps tr
  · intro k odA odH claims ws coeff target sum eps tr
    exact firstCarry_block_at B hdom hsh hx0 hPins W v vd ha y cs k odA odH claims ws coeff target sum eps tr
  · intro target sum eps tr
    exact firstCarry_joint_cf_at B hdom hsh hx0 hPins W v vd ha y cs e he target sum eps tr
  · intro k odA odH outer target sum eps tr
    exact firstCarry_block_cf_at B hdom hsh hx0 hPins W v vd ha y cs e he k odA odH outer target sum eps tr

/-- The same original switchPack rejects after dropping only its final filler word. -/
theorem firstCarry_failure :
    ProverCommit.switchPack jJointSrcShp jJointW2Shp ZkDecTowerPack.towerPackFixtureState
      ZkDecTowerPack.towerPackFixtureU (ZkDecTowerPack.towerPackFixtureCoins true) = none :=
  ZkDecTowerPack.towerPack_fixture_reject

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- Real deployed good vectors at every admitted input/full coin realize all first carries and native cf fields.
The ORIGINAL one-filler rejection is part of this component witness, not a final Dp claim. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin ZK60.J.blocks → JBlkFirstRung) (tB : Fin ZK60.J.blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit), ∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB), ∃ e : ZkDecGlobalParts.Ends,
        ZkDecGlobalParts.EndsOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase (ZkDecGlobalParts.asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e ∧
        firstCarryReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
    ProverCommit.switchPack jJointSrcShp jJointW2Shp ZkDecTowerPack.towerPackFixtureState
      ZkDecTowerPack.towerPackFixtureU (ZkDecTowerPack.towerPackFixtureCoins true) = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_,firstCarry_failure⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd y cs => firstCarry_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs⟩

/-- The same native one-word filler control, separately available to consumers. -/
theorem nonVacuity_discriminates :
    ProverCommit.switchPack jJointSrcShp jJointW2Shp ZkDecTowerPack.towerPackFixtureState
      ZkDecTowerPack.towerPackFixtureU (ZkDecTowerPack.towerPackFixtureCoins true) = none := firstCarry_failure

end ZK60.Lib.SegmentRun.JPrivacy.ZkDecFirstCarry
