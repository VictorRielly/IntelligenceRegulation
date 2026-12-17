/-
Actual native first and later tower fold packets from accepted runs and current retained views.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DBatchAt
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXPkt3

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DPacketsAt

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield ZK60.ZKHonest
open ZK60.Lib.SegmentRun.JHonest
open ProverTower (Committed TowerCoins initialWeights)
open ProverCommit (SourceRows OracleData)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
  (idealExtWords jJointSrcShp jBlockSrcShp jJointW2Shp jBlockW2Shp)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstBatch
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsMatrix)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerProg (towerProgPoints towerProgRho)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (JointTowerDraws BlkTowerDraws astJointRung astBlkRung jointW2 blkW2)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt2 (ZkdxLaterBatchOpenJ ZkdxLaterBatchOpenB zkdxPkt_rows_ideal)
open private jntMakeB2 jntPrepTuple from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- Exact original joint child calls and final end program, retaining every actual returned value. -/
noncomputable def packetsAtJointEndAt {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 tid3 tid4 tidM : JTreeId) (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) : List UInt8 × Tr :=
  let g := OutWire.shield3bOutJointGeo
  let ws := (B1TowerJnt.jointTowerBindProg L hL source.oracle.root claims outer).res H u base
  let prep := jntPrepTuple g source claims ws.1
  let b1 := base+(B1TowerJnt.jointOuterAbsLen+ZK60.J.sites)
  let ep := (B1TowerJnt.jointTowerPrepProg L hL g source.oracle.root ws.2 prep.1.1 prep.2.2.2).res H u b1
  let b2 := b1+10
  let fw := (B1TowerJnt.jointTowerFoldW2Prog L hL cs tid2 g source prep.2.1 prep.2.2.1
    prep.1.1 prep.2.2.2 ep.1 ep.2 coins).res H u b2
  let b3 := b2+(2*g.src.rowVars+B1TowerSuffix.treePtLen tid2)
  let idx := (B1TowerJnt.jointTowerIdxDrawProg L hL g source fw.1.2 fw.2.2).res H u b3
  let b4 := b3+B1TowerJnt.jointTowerIdxDrawLen g.src.checks
  (B1TowerJnt.jointTowerEndProg L hL cs tid3 tid4 tidM g ⟨fw.2.1,fw.2.2⟩
    (jntMakeB2 g prep.1.2 fw.1.2.point ep.1 idx.2) coins ⟨fw.2.2.root,⟨prep.2.2.2,fw.1.1⟩,idx.1⟩ ws.2).res H u b4

/-- The entire original joint tower result is the original end call at the exact four prefix offsets. -/
theorem packetsAt_joint_cut {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 tid3 tid4 tidM : JTreeId) (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (B1TowerJnt.jointTowerFixedProgGen L hL cs tid2 tid3 tid4 tidM source claims outer coins).res H u base =
      packetsAtJointEndAt hL cs tid2 tid3 tid4 tidM source claims outer coins H u base := by
  unfold B1TowerJnt.jointTowerFixedProgGen packetsAtJointEndAt
  rw [PProg.res_andThen H u _ _ (B1TowerJnt.jointOuterAbsLen+ZK60.J.sites) base
    (B1TowerShape.jointTowerBindProg_ptLen L hL _ _ _)]
  rw [PProg.res_andThen H u _ _ 10 _ (B1TowerShape.jointTowerPrepProg_ptLen L hL _ _ _ _ _)]
  rw [PProg.res_andThen H u _ _ (2*OutWire.shield3bOutJointGeo.src.rowVars+B1TowerSuffix.treePtLen tid2) _
    (B1TowerShape.jointTowerFoldW2Prog_ptLen L hL cs tid2 _ _ _ _ _ _ _ _ _)]
  rw [PProg.res_andThen H u _ _ (B1TowerJnt.jointTowerIdxDrawLen OutWire.shield3bOutJointGeo.src.checks) _
    (B1TowerShape.jointTowerIdxDrawProg_ptLen L hL _ _ _ _)]

/-- Exact original compact child calls and final end program, without replacing any intermediate result. -/
noncomputable def packetsAtBlockEndAt {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 tid3 tid4 tidM : JTreeId) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) : List UInt8 × Tr :=
  let g := (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)
  let ws := (B1TowerBlk.blockTowerBindProg L hL a.oracle.root h.oracle.root
    (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer).res H u base
  let prep := B1TowerBlk.blkPrepTuple g (ProverBlockTower.unionShape g) a h claims ws.1
  let b1 := base+(4+B1TowerBlk.blkTowerClaims)
  let ep := (B1TowerBlk.blockTowerPrepProg L hL g a.oracle.root h.oracle.root ws.2 prep.2.1.1 prep.2.2.2).res H u b1
  let b2 := b1+17
  let fw := (B1TowerBlk.blockTowerFoldW2Prog L hL cs tid2 g (ProverBlockTower.unionShape g) prep.1 prep.2.2.1
    prep.2.1.1 prep.2.2.2 ep.1 ep.2 coins).res H u b2
  let b3 := b2+(2*(ProverBlockTower.unionShape g).rowVars+B1TowerSuffix.treePtLen tid2)
  let idx := (B1TowerBlk.blockTowerIdxDrawProg L hL g a h fw.1.2 fw.2.2).res H u b3
  let b4 := b3+(1+(g.a.checks+3)/4+(1+2*g.a.checks)+(2+2*g.a.checks))
  (B1TowerBlk.blockTowerEndProg L hL cs tid3 tid4 tidM g ⟨fw.2.1,fw.2.2⟩
    (B1TowerBlk.blkMakeB2 g prep.2.1.2 fw.1.2.point ep.1 idx.2) coins ⟨fw.2.2.root,⟨prep.2.2.2,fw.1.1⟩,idx.1⟩ ws.2).res H u b4

/-- The entire original compact tower result is the same original end call after its four prefix stages. -/
theorem packetsAt_block_cut {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 tid3 tid4 tidM : JTreeId) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (B1TowerBlk.blockTowerFixedProgGen L hL cs tid2 tid3 tid4 tidM a h claims outer coins).res H u base =
      packetsAtBlockEndAt hL cs tid2 tid3 tid4 tidM a h claims outer coins H u base := by
  unfold B1TowerBlk.blockTowerFixedProgGen packetsAtBlockEndAt
  rw [PProg.res_andThen H u _ _ (4+B1TowerBlk.blkTowerClaims) base
    (B1TowerShape.blockTowerBindProg_ptLen L hL _ _ _ _ _)]
  rw [PProg.res_andThen H u _ _ 17 _ (B1TowerShape.blockTowerPrepProg_ptLen L hL _ _ _ _ _ _)]
  rw [PProg.res_andThen H u _ _ (2*(ProverBlockTower.unionShape (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)).rowVars+B1TowerSuffix.treePtLen tid2) _
    (B1TowerShape.blockTowerFoldW2Prog_ptLen L hL cs tid2 _ _ _ _ _ _ _ _ _)]
  rw [PProg.res_andThen H u _ _ (1+((TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21).a.checks+3)/4+(1+2*(TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21).a.checks)+(2+2*(TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21).a.checks)) _
    (B1TowerShape.blockTowerIdxDrawProg_ptLen L hL _ _ _ _ _)]

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2^20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks,b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48+abLabShape.length+(cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)
  (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstFold (firstFoldOfView)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DBatchAt
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays (towerArrayJoint towerArrayBlock)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofCoins)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astJointTail astBlkTail)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (jJointW3Shp jJointW4Shp jBlockW3Shp jBlockW4Shp)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (laterRungFixedProg laterRungLen)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt2 (ZkdxLaterHeadOpenJ ZkdxLaterHeadOpenB)

noncomputable def packetsAtJointNativeOk (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) (b2 : Batch)
    (DJ2 : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K) : Prop :=
    let jd := (towSideAt B hdom hsh hx0).jdOf W v
    let u := extend (vJ B W v)
    let coins := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch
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

noncomputable def packetsAtBlockNativeOk (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (_bga : Fp2 × Fp2 × Fp2) (source : SourceRows) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) (b2 : Batch)
    (DB2 : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K) : Prop :=
    let bd := (towSideAt B hdom hsh hx0).bdOf W v k
    let u := extend (vJ B W v)
    let coins := ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower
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


/-- Original later packets survive replacement of the committed source by its internally proved sampler identity. -/
theorem packetsAt_joint_source (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (hs : source.source = towerArrayJoint hR hW hIn hOut cfg dBase x cs)
    (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ)
    (b2 : Batch) (D2 : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K)
    (hh : let r1 := (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr
      (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch).res H1 v1 base1
      ZkdxLaterHeadOpenJ ⟨r1.2.1,r1.2.2⟩ D2)
    (hb : ZkdxLaterBatchOpenJ b2 ((towSideAt B hdom hsh hx0).jdOf W v)) :
    packetsAtJointNativeOk B hdom hsh hx0 W v x cs source coeff target sum eps tr H1 v1 base1 b2 D2 := by
  have he := SolB1DFirstCarry.firstCarry_replace_source source _ hs
  unfold packetsAtJointNativeOk
  rw [he] at hh ⊢
  exact ⟨hh,hb,ZkSDXPkt3.zkdx_joint_packets B hdom hsh hx0 W v x cs source.oracle coeff target sum eps tr
    H1 v1 base1 b2 D2 hh hb⟩

/-- All compact later packets at the SAME original first input, not at a separately chosen source. -/
theorem packetsAt_block_source (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) (source : SourceRows)
    (hs : source = towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga)
    (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ)
    (b2 : Batch) (D2 : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K)
    (hh : let r1 := (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower).res H1 v1 base1
      ZkdxLaterHeadOpenB ⟨r1.2.1,r1.2.2⟩ D2)
    (hb : ZkdxLaterBatchOpenB b2 ((towSideAt B hdom hsh hx0).bdOf W v k)) :
    packetsAtBlockNativeOk B hdom hsh hx0 W v x cs k bga source coeff target sum eps tr H1 v1 base1 b2 D2 := by
  unfold packetsAtBlockNativeOk
  rw [hs] at hh ⊢
  exact ⟨hh,hb,ZkSDXPkt3.zkdx_block_packets B hdom hsh hx0 W v x cs k bga coeff target sum eps tr
    H1 v1 base1 b2 D2 hh hb⟩

/-- Actual joint native first-batch output feeds BOTH original later rungs at the retained carry input. -/
noncomputable def packetsAtJointOk (e : SolB1DGlobalParts.Ends) (target sum : Fp2) (trial : Tr) : Prop :=
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs
  let before := e.stages.block.1
  let eo := SolB1DStageCuts.outEndAt hL cs (ZkSD2IncF.incCfg cfg vd) s before
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u B1ShapeIndep.jOutOpenBase
  let bound := (B1TowerJnt.jointTowerBindProg L hL before.owner.sourceSeal.source.oracle.root eo.claims eo.mah.2).res
    (fun _ => zeroDig) u ZkSDRead.jointBase
  let prep := jntPrepTuple OutWire.shield3bOutJointGeo before.owner.sourceSeal.source eo.claims bound.1
  let ep := (B1TowerJnt.jointTowerPrepProg L hL OutWire.shield3bOutJointGeo before.owner.sourceSeal.source.oracle.root trial target sum).res
    (fun _ => zeroDig) u (ZkSDRead.jointBase+(B1TowerJnt.jointOuterAbsLen+ZK60.J.sites))
  let rf := (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo before.owner.sourceSeal.source
    prep.2.1 prep.2.2.1 target sum ep.1 ep.2 s.joint.switch).res (fun _ => zeroDig) u (ZkSDRead.jointFirstFold ZkSDRead.jointBase)
  let dr := (B1TowerJnt.jointTowerIdxDrawProg L hL OutWire.shield3bOutJointGeo before.owner.sourceSeal.source rf.1.2 rf.2.2).res
    (fun _ => zeroDig) u (ZkSDRead.jointFirstFold ZkSDRead.jointBase+2*ZkSDRead.gJ.rowVars+B1TowerSuffix.treePtLen (.inr .jointW2))
  packetsAtJointNativeOk B hdom hsh hx0 W v (SolB1DGlobalParts.asAdm y) cs before.owner.sourceSeal.source
    prep.2.1 target sum ep.1 ep.2 (fun _ => zeroDig) u (ZkSDRead.jointFirstFold ZkSDRead.jointBase)
    (jntMakeB2 OutWire.shield3bOutJointGeo prep.1.2 rf.1.2.point ep.1 dr.2)
    (SolB1DFirstCarry.firstCarryJointHead ((towSideAt B hdom hsh hx0).D1 (ZkSD2TIn.epTot B hdom hsh hPins) W v vd)
      y (proofCoins B hdom hsh hx0 W v cs))


include ha in
/-- All original joint later-packet inputs are discharged from the SAME accepted run. -/
theorem packetsAt_joint_at (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (target sum : Fp2) (trial : Tr) :
    packetsAtJointOk B hdom hsh hx0 hPins W v vd y cs e target sum trial := by
  have hb := batchAt_joint_at B hdom hsh hx0 hPins W v vd ha y cs e he target sum trial
  have hs := SolB1DStageSource.stageSource_joint hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
    (fun _ => zeroDig) (extend (vJ B W v)) e.stages he.1
  have hsource := congrArg (fun c : Committed => c.source) hs
  dsimp only at hsource
  unfold batchAtJointOk at hb
  unfold packetsAtJointOk
  dsimp only at hb ⊢
  generalize heo : SolB1DStageCuts.outEndAt hL cs (ZkSD2IncF.incCfg cfg vd)
    (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs) e.stages.block.1
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) (extend (vJ B W v)) B1ShapeIndep.jOutOpenBase = eo at hb ⊢
  generalize hbound : (B1TowerJnt.jointTowerBindProg L hL e.stages.block.1.owner.sourceSeal.source.oracle.root eo.claims eo.mah.2).res
    (fun _ => zeroDig) (extend (vJ B W v)) ZkSDRead.jointBase = bound at hb ⊢
  have hu : (jntPrepTuple OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source eo.claims bound.1).2.2.1 =
      e.stages.block.1.owner.sourceSeal.source.source.u.take jJointSrcShp.maskWords := rfl
  generalize hprep : jntPrepTuple OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source eo.claims bound.1 = prep at hb hu ⊢
  rw [hu] at hb ⊢
  generalize hep : (B1TowerJnt.jointTowerPrepProg L hL OutWire.shield3bOutJointGeo
    e.stages.block.1.owner.sourceSeal.source.oracle.root trial target sum).res (fun _ => zeroDig) (extend (vJ B W v))
    (ZkSDRead.jointBase+(B1TowerJnt.jointOuterAbsLen+ZK60.J.sites)) = ep at hb ⊢
  have hh := batchAt_joint_head B hdom hsh hx0 hPins W v vd ha y cs e he prep.2.1 target sum ep.1 ep.2
  unfold batchAtJointHeadOk at hh
  exact packetsAt_joint_source B hdom hsh hx0 W v (SolB1DGlobalParts.asAdm y) cs
    e.stages.block.1.owner.sourceSeal.source hsource prep.2.1 target sum ep.1 ep.2 (fun _ => zeroDig)
    (extend (vJ B W v)) (ZkSDRead.jointFirstFold ZkSDRead.jointBase) _
    (SolB1DFirstCarry.firstCarryJointHead ((towSideAt B hdom hsh hx0).D1 (ZkSD2TIn.epTot B hdom hsh hPins) W v vd)
      y (proofCoins B hdom hsh hx0 W v cs)) hh hb

/-- SAME original compact native first output and batch feed both later rungs at the retained carry input. -/
noncomputable def packetsAtBlockOk (k : Fin ZK60.J.blocks) (odA odH : OracleData)
    (outer : Tr) (target sum : Fp2) (trial : Tr) : Prop :=
  let u := extend (vJ B W v)
  let ms := (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k
  let a : Committed := ⟨B1StageProg.blkSrcA ms,odA⟩
  let h : Committed := ⟨B1StageProg.blkSrcH ms (ZkSDBDat.blkBgaAt u k),odH⟩
  let x1 := ((towSideAt B hdom hsh hx0).D1 (ZkSD2TIn.epTot B hdom hsh hPins) W v vd).view y
    (SolB1DViewProofs.proofCoins B hdom hsh hx0 W v cs)
  let x2 := (ZkSD2Asm.d2At B hdom hsh hx0 hPins W v vd (ZkSD2BlkG.blkSeg k)).view y
    (SolB1DViewProofs.proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (ZkSD2BlkG.blkSeg k))
  ∃ data : SolB1DClaimsAt.ClaimsSourceData,
    SolB1DClaimsAt.claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data ∧
    let bound := (B1TowerBlk.blockTowerBindProg L hL odA.root odH.root data.2.1 data.2.2 outer).res
      (fun _ => zeroDig) u (ZkSDRead.blkBase k)
    let prep := B1TowerBlk.blkPrepTuple ZkSDRead.gB (ProverBlockTower.unionShape ZkSDRead.gB) a h data.1 bound.1
    let ep := (B1TowerBlk.blockTowerPrepProg L hL ZkSDRead.gB odA.root odH.root trial target sum).res
      (fun _ => zeroDig) u (ZkSDRead.blkBase k+(4+B1TowerBlk.blkTowerClaims))
    let rf := (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp prep.1 prep.2.2.1
      target sum ep.1 ep.2 ms.tower).res (fun _ => zeroDig) u (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k))
    let dr := (B1TowerBlk.blockTowerIdxDrawProg L hL ZkSDRead.gB a h rf.1.2 rf.2.2).res
      (fun _ => zeroDig) u (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k)+2*ZkSDRead.gB.k+B1TowerSuffix.treePtLen (.inr (.blkW2 k)))
    packetsAtBlockNativeOk B hdom hsh hx0 W v (SolB1DGlobalParts.asAdm y) cs k (ZkSDBDat.blkBgaAt u k)
      prep.1 prep.2.2.1 target sum ep.1 ep.2 (fun _ => zeroDig) u (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k))
      (B1TowerBlk.blkMakeB2 ZkSDRead.gB prep.2.1.2 rf.1.2.point ep.1 dr.2)
      (SolB1DFirstCarry.firstCarryBlockHead ((towSideAt B hdom hsh hx0).D1 (ZkSD2TIn.epTot B hdom hsh hPins) W v vd)
        y (proofCoins B hdom hsh hx0 W v cs) k)


include ha in
/-- All compact later-packet producer inputs are discharged internally; original opening facts are lower prefix inputs. -/
theorem packetsAt_block_core (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) (odA odH : OracleData)
    (outer : Tr) (target sum : Fp2) (trial : Tr) (bA bH : ℕ)
    (hOA : B1TowerShape.OracleWell ZkSDRead.gB.a odA (extend (vJ B W v)) bA)
    (hOH : B1TowerShape.OracleWell ZkSDRead.gB.h odH (extend (vJ B W v)) bH) :
    packetsAtBlockOk B hdom hsh hx0 hPins W v vd y cs k odA odH outer target sum trial := by
  have hb := batchAt_block_core B hdom hsh hx0 hPins W v vd ha y cs e he k
    (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k) odA odH outer target sum trial bA bH hOA hOH
  unfold batchAtBlockOk at hb
  dsimp only at hb
  obtain ⟨data,hd,hb⟩ := hb
  unfold packetsAtBlockOk
  dsimp only
  refine ⟨data,hd,?_⟩
  generalize hbound : (B1TowerBlk.blockTowerBindProg L hL odA.root odH.root data.2.1 data.2.2 outer).res
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k) = bound at hb ⊢
  have hsource := SolB1DBlockSource.blockSource_prep hL hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs k
    (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k) odA odH data.1 bound.1
  dsimp only at hsource
  generalize hprep : B1TowerBlk.blkPrepTuple ZkSDRead.gB (ProverBlockTower.unionShape ZkSDRead.gB)
    ⟨B1StageProg.blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k),odA⟩
    ⟨B1StageProg.blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k)
      (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k),odH⟩ data.1 bound.1 = prep at hb hsource ⊢
  generalize hep : (B1TowerBlk.blockTowerPrepProg L hL ZkSDRead.gB odA.root odH.root trial target sum).res
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k+(4+B1TowerBlk.blkTowerClaims)) = ep at hb ⊢
  have hh := batchAt_block_head B hdom hsh hx0 hPins W v vd ha y cs k odA odH data.1 bound.1 prep.2.2.1
    target sum ep.1 ep.2
  unfold batchAtBlockHeadOk at hh
  dsimp only at hh
  rw [hprep] at hh
  exact packetsAt_block_source B hdom hsh hx0 W v (SolB1DGlobalParts.asAdm y) cs k
    (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k) prep.1 hsource prep.2.2.1 target sum ep.1 ep.2 (fun _ => zeroDig)
    (extend (vJ B W v)) (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k)) _
    (SolB1DFirstCarry.firstCarryBlockHead ((towSideAt B hdom hsh hx0).D1 (ZkSD2TIn.epTot B hdom hsh hPins) W v vd)
      y (proofCoins B hdom hsh hx0 W v cs) k) hh hb

open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstBatch

include ha in
/-- Original A/M/H commitments construct BOTH opening inputs internally, at opaque tree identifiers. -/
theorem packetsAt_block_prefix_core (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) (tidA tidM tidH : JTreeId)
    (hDA : B1StageProg.jBlkFirstGeo.a.codeLog = jTreeDepth tidA)
    (hDH : B1StageProg.jBlkFirstGeo.h.codeLog = jTreeDepth tidH)
    (C : NativeConfig) (before : WireRun.RunState Committed) (base : ℕ)
    (outer : Tr) (target sum : Fp2) (trial : Tr) :
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs
    let u := extend (vJ B W v)
    let am := (B1StageProg.jBlkCommitAMProg L hL cs tidA tidM C s k before).res (fun _ => zeroDig) u base
    let hh := (B1StageProg.jBlkDrawHProg L hL cs tidH s k am.2.1.root am.2.2.getRoot am.1).res
      (fun _ => zeroDig) u (base+B1StageProg.jBlkCommitAMLen tidA tidM)
    packetsAtBlockOk B hdom hsh hx0 hPins W v vd y cs k am.2.1 hh.2.1 outer target sum trial := by
  have hOA := firstBatch_prefix_A_oracle hL cs tidA tidM hDA C
    (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs) k before
    (fun _ => zeroDig) (extend (vJ B W v)) base
  dsimp only
  generalize ham : (B1StageProg.jBlkCommitAMProg L hL cs tidA tidM C
    (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs) k before).res
    (fun _ => zeroDig) (extend (vJ B W v)) base = am at hOA ⊢
  have hOH := firstBatch_prefix_H_oracle hL cs tidH hDH
    (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs) k am.2.1.root am.2.2.getRoot am.1
    (fun _ => zeroDig) (extend (vJ B W v)) (base+B1StageProg.jBlkCommitAMLen tidA tidM)
  generalize hhh : (B1StageProg.jBlkDrawHProg L hL cs tidH
    (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs) k am.2.1.root am.2.2.getRoot am.1).res
    (fun _ => zeroDig) (extend (vJ B W v)) (base+B1StageProg.jBlkCommitAMLen tidA tidM) = hh at hOH ⊢
  exact packetsAt_block_core B hdom hsh hx0 hPins W v vd ha y cs e he k am.2.1 hh.2.1 outer target sum trial
    (base+2) (base+B1StageProg.jBlkCommitAMLen tidA tidM+7+3) hOA hOH


/-- The original deployed block prefix pins the H source draw and feeds the SAME native later chain. -/
noncomputable def packetsAtBlockPrefixOk (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (outer : Tr) (target sum : Fp2) (trial : Tr) : Prop :=
  let C := LeafRuleRun.shieldConfigR LeafRuleExec.lrV2 (B1RunProg.dInstStatic cfg vd)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs
  let u := extend (vJ B W v)
  let base := B1RunProg.jBlkBase+B1StageProg.jBlkLen*k.val
  let am := (B1StageProg.jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))) C s k before).res
    (fun _ => zeroDig) u base
  let hh := (B1StageProg.jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res
    (fun _ => zeroDig) u (base+B1StageProg.jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))))
  hh.1 = ZkSDBDat.blkBgaAt u k ∧
    packetsAtBlockOk B hdom hsh hx0 hPins W v vd y cs k am.2.1 hh.2.1 outer target sum trial

include ha in
/-- ALL26 original deployed prefixes discharge native source/opening/head/batch inputs to both later packets. -/
theorem packetsAt_block_at (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (outer : Tr) (target sum : Fp2) (trial : Tr) :
    packetsAtBlockPrefixOk B hdom hsh hx0 hPins W v vd y cs k before outer target sum trial := by
  have hs := SolB1DBlockSource.blockSource_native hL hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs vd k before
    (fun _ => zeroDig) (extend (vJ B W v))
  have hp := packetsAt_block_prefix_core B hdom hsh hx0 hPins W v vd ha y cs e he k (.inr (.blkA k))
    (.inl (.segM (ZkSD2BlkG.blkSeg k))) (.inr (.blkH k)) (firstBatch_block_depth k).1 (firstBatch_block_depth k).2
    (LeafRuleRun.shieldConfigR LeafRuleExec.lrV2 (B1RunProg.dInstStatic cfg vd)) before
    (B1RunProg.jBlkBase+B1StageProg.jBlkLen*k.val) outer target sum trial
  unfold packetsAtBlockPrefixOk
  unfold SolB1DBlockSource.blockSourceNativeOk at hs
  exact ⟨hs.1,hp⟩


/-- The enclosing original installed tower calls keep their own exact child results and end calls. -/
noncomputable def packetsAtParentCuts : Prop :=
  (∀ (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
      (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ),
    (B1TowerJnt.jointTowerFixedProg L hL cs source claims outer coins).res H u base =
      packetsAtJointEndAt hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
        source claims outer coins H u base) ∧
  (∀ (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
      (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ),
    (B1TowerBlk.blockTowerFixedProg L hL cs k a h claims outer coins).res H u base =
      packetsAtBlockEndAt hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
        a h claims outer coins H u base)

/-- Both original installed wrappers are instances of the opaque-ID program cuts. -/
theorem packetsAt_parent_cuts : packetsAtParentCuts (hL:=hL) cs := by
  constructor
  · intro source claims outer coins H u base
    exact packetsAt_joint_cut hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
      source claims outer coins H u base
  · intro k a h claims outer coins H u base
    exact packetsAt_block_cut hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
      a h claims outer coins H u base

/-- The packet consumer's tail arguments are EXACTLY the EXISTING retained view tails and unchanged coins. -/
noncomputable def packetsAtRetainedViews : Prop :=
  let D := (towSideAt B hdom hsh hx0).D1 (ZkSD2TIn.epTot B hdom hsh hPins) W v vd
  let z := proofCoins B hdom hsh hx0 W v cs
  (D.view y z).2.1.2.2.2.2 = (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v)).view
    (SolB1DFirstCarry.firstCarryJointHead D y z) z.2.1.2.2.2 ∧
  ∀ k : Fin ZK60.J.blocks,
    ((D.view y z).2.2 k).2.2.2.2 = (astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)).view
      (SolB1DFirstCarry.firstCarryBlockHead D y z k) (z.2.2 k).2.2.2

/-- Existing head/tail view equations are consumed without replacing any retained provider. -/
theorem packetsAt_retained_views : packetsAtRetainedViews B hdom hsh hx0 hPins W v vd y cs :=
  ⟨SolB1DFirstCarry.firstCarry_joint_view _ y _,fun k => SolB1DFirstCarry.firstCarry_block_view _ y _ k⟩

/-- One accepted run's original first27 and later54 FoldP packets, on the SAME existing retained inputs. -/
noncomputable def packetsAtReady (e : SolB1DGlobalParts.Ends) : Prop :=
  SolB1DFirstFold.firstFoldReady B hdom hsh hx0 hPins W v vd y cs e ∧
  packetsAtRetainedViews B hdom hsh hx0 hPins W v vd y cs ∧
  packetsAtParentCuts (hL:=hL) cs ∧
  (∀ (target sum : Fp2) (trial : Tr), packetsAtJointOk B hdom hsh hx0 hPins W v vd y cs e target sum trial) ∧
  (∀ (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed) (outer : Tr)
    (target sum : Fp2) (trial : Tr), packetsAtBlockPrefixOk B hdom hsh hx0 hPins W v vd y cs k before outer target sum trial)

include ha in
/-- Every native packet producer is inhabited at the SAME accepted execution; no head, batch or source law remains. -/
theorem packetsAt_ready :
    ∃ e : SolB1DGlobalParts.Ends,
      SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
        (fun _ => zeroDig) (extend (vJ B W v)) e ∧ packetsAtReady B hdom hsh hx0 hPins W v vd y cs e := by
  obtain ⟨e,he,hfirst⟩ := SolB1DFirstFold.firstFold_ready B hdom hsh hx0 hPins W v vd ha y cs
  refine ⟨e,he,hfirst,packetsAt_retained_views B hdom hsh hx0 hPins W v vd y cs,packetsAt_parent_cuts (hL:=hL) cs,?_,?_⟩
  · intro target sum trial
    exact packetsAt_joint_at B hdom hsh hx0 hPins W v vd ha y cs e he target sum trial
  · intro k before outer target sum trial
    exact packetsAt_block_at B hdom hsh hx0 hPins W v vd ha y cs e he k before outer target sum trial

/-- The ORIGINAL installed joint preprocessing changes when its public squeeze answer changes. -/
theorem packetsAt_failure :
    ((B1TowerJnt.jointTowerPrepProg (2^20) le_rfl OutWire.shield3bOutJointGeo zeroDig
      ⟨zeroDig,0,none⟩ Fp2.zero Fp2.zero).res (fun _ => zeroDig) (fun _ => SolB1DFixedDraws.fixtureOne) 0).1 ≠
    ((B1TowerJnt.jointTowerPrepProg (2^20) le_rfl OutWire.shield3bOutJointGeo zeroDig
      ⟨zeroDig,0,none⟩ Fp2.zero Fp2.zero).res (fun _ => zeroDig) (fun _ => zeroDig) 0).1 :=
  SolB1DFirstFold.firstFold_failure

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL accepting deployed vectors realize all81 ORIGINAL native FoldP reconstructions at retained carry inputs.
The original public-squeeze change is inside this component specification; final Dp is a separate obligation. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin ZK60.J.blocks → JBlkFirstRung) (tB : Fin ZK60.J.blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit), ∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB), ∃ e : SolB1DGlobalParts.Ends,
        SolB1DGlobalParts.EndsOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase (SolB1DGlobalParts.asAdm y) cs
          (fun _ => zeroDig) (extend (vJ B W v)) e ∧
        packetsAtReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
    ((B1TowerJnt.jointTowerPrepProg (2^20) le_rfl OutWire.shield3bOutJointGeo zeroDig
      ⟨zeroDig,0,none⟩ Fp2.zero Fp2.zero).res (fun _ => zeroDig) (fun _ => SolB1DFixedDraws.fixtureOne) 0).1 ≠
    ((B1TowerJnt.jointTowerPrepProg (2^20) le_rfl OutWire.shield3bOutJointGeo zeroDig
      ⟨zeroDig,0,none⟩ Fp2.zero Fp2.zero).res (fun _ => zeroDig) (fun _ => zeroDig) 0).1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_,packetsAt_failure⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd y cs => packetsAt_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs⟩

/-- The same original preprocessing control is embedded in the actual packet specification. -/
theorem nonVacuity_discriminates :
    ((B1TowerJnt.jointTowerPrepProg (2^20) le_rfl OutWire.shield3bOutJointGeo zeroDig
      ⟨zeroDig,0,none⟩ Fp2.zero Fp2.zero).res (fun _ => zeroDig) (fun _ => SolB1DFixedDraws.fixtureOne) 0).1 ≠
    ((B1TowerJnt.jointTowerPrepProg (2^20) le_rfl OutWire.shield3bOutJointGeo zeroDig
      ⟨zeroDig,0,none⟩ Fp2.zero Fp2.zero).res (fun _ => zeroDig) (fun _ => zeroDig) 0).1 := packetsAt_failure

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DPacketsAt
