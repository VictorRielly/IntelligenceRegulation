/-
Original first-fold packets projected from the existing retained tower views.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DBaseAt
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCensusWeights
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DClaimsWeights

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstFold

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.HonestShield ZK60.ZKHonest
open ZK60.Lib.SegmentRun.JHonest.ProverFold
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
  (JEndpointPcsSpec JEndpointPcsOpenK JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1View JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.B1L1Base (JNativeL1DataB liftB)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerFold (towerFoldProofOfView)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerProg (towerProgRho towerProg_packet_installed)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsShapes towerRowsMatrix towerRowsTable)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)

/-- The original FoldP reads only the retained scalar and ordered coefficient pairs. -/
noncomputable def firstFoldOfView {r q k : ℕ}
    (x : shdP_K × (Fin k → shdP_K × shdP_K) × (Fin r → Fin q → shdP_K) × (Fin q → shdP_K)) : FoldP :=
  towerFoldProofOfView (x.1,x.2.1)

/-- The folded packet written in the parameter library's exact bit-table order. -/
noncomputable def firstFoldModel {r n k : ℕ} (C D : Fin r → Fin n → shdP_K)
    (eps : shdP_K) (rho : ℕ → shdP_K) (U : Fin (2 * k + 1) → shdP_K) : FoldP :=
  towerFoldProofOfView (uTotal k U,fun i : Fin k =>
    let g := tabRounds k (embedRows (fun j => rowBits k j.val) C)
      (embedRows (fun j => rowBits k j.val) D) rho i.val
    let m := uRound k rho U i.val
    (eps * g.1 + m.1,eps * g.2.2 + m.2.2))

/-- The original fixed-answer loop at any installed geometry equals that exact packet.
Matrix equations are intermediate producer facts, consumed at the deployed sites below. -/
theorem firstFold_packet {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : B1SliceCore.JTrTag)
    (s : Shp) (hs : s ∈ towerRowsShapes) (coeff data pads : List Fp2)
    (hc : coeff.length = s.rows * s.width ∧ ∀ x ∈ coeff, x.Canon)
    (hd : data.length = s.rows * s.width ∧ ∀ x ∈ data, x.Canon)
    (C D : Fin s.rows → Fin s.width → shdP_K)
    (hC : towerRowsMatrix s.rows s.width coeff = C)
    (hD : towerRowsMatrix s.rows s.width data = D)
    (U : Fin (2 * s.rowVars + 1) → shdP_K) (eps sum : Fp2) (tr : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    (⟨maskCubeSum s.rowVars (idealExtWords U),
      ((B1TowerOps.foldRoundsFixedProg L hL tk s.rowVars (idealExtWords U) eps s.rowVars
        ⟨[],sum,tr,padded s coeff,padded s data,
          pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero⟩).res H v base).1⟩ : FoldP) =
      firstFoldModel C D (eps.toK shdP_U) (towerProgRho v base) U := by
  rw [towerProg_packet_installed hL tk s hs coeff data pads hc hd U eps sum tr H v base]
  unfold firstFoldModel towerRowsTable
  rw [hC,hD]

/-- Parameter constructors use the same bit tables, without any geometry cast. -/
theorem firstFold_makeRung (a : Rung) {I : Type} (fl : ℕ) (d : AstParams.RungDraws a)
    (w D : Fin a.rows → Fin a.width → shdP_K)
    (e : I ≃ Cells a.width a.pads a.foldRounds fl)
    (c : LaterCoins shdP_K a.rows a.pads a.foldRounds) :
    firstFoldOfView (laterView (AstParams.makeRung a fl d w e).P
      (AstParams.makeRung a fl d w e).G D c) =
      firstFoldModel w D d.eps d.rho c.2.1 := rfl

/-- The head equation is proved with abstract geometry before applying installed indices. -/
theorem firstFold_chain_head {a : FoldShape} {l : List FoldShape} {b : BaseShape}
    (r : RungAt shdP_K a (NextIdx l b)) (rest : ChainAt shdP_K l b)
    (D : Fin a.r → Fin a.n → shdP_K) (z : (ChainAt.cons r rest).Coins) :
    ((ChainAt.cons r rest).view D z).1 = laterView r.P r.G D z.1.1 := rfl

/-- Joint packet getter on the already-existing retained Level-1 type. -/
noncomputable def firstFoldJointView {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {rB : Fin ZK60.J.blocks → JBlkFirstRung}
    (x : JNativeL1View E ks rJ rB) : FoldP := firstFoldOfView x.2.1.2.2.2.1

/-- Block packet getter on the same retained type. -/
noncomputable def firstFoldBlockView {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {rB : Fin ZK60.J.blocks → JBlkFirstRung}
    (x : JNativeL1View E ks rJ rB) (k : Fin ZK60.J.blocks) : FoldP :=
  firstFoldOfView (x.2.2 k).2.2.2.1

/-- The deployed base-pad projection leaves both joint packet fields unchanged. -/
theorem firstFold_joint_view {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (D : JNativeL1DataB Dt E ks rJ tJ rB tB) (y : Dt) (z : JNativeL1Coins E rJ tJ rB tB) :
    firstFoldJointView (D.view y z) =
      firstFoldOfView (laterView rJ.P rJ.G (liftB (D.buildJ y z.2.1.2.1 z.2.1.1)) z.2.1.2.2.1.1) := by
  dsimp only [firstFoldJointView,firstFoldOfView,JNativeL1DataB.view,B1L1Base.padsCoinsVia]
  erw [firstFold_chain_head]
  dsimp only [laterView,B1BasePad.padsVia]
  rfl

/-- The same projection law holds at every block, including all native pads. -/
theorem firstFold_block_view {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (D : JNativeL1DataB Dt E ks rJ tJ rB tB) (y : Dt) (z : JNativeL1Coins E rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) :
    firstFoldBlockView (D.view y z) k =
      firstFoldOfView (laterView (rB k).P (rB k).G
        (liftB (D.buildB k y (z.2.2 k).2.1 (z.2.2 k).1)) (z.2.2 k).2.2.1.1) := by
  dsimp only [firstFoldBlockView,firstFoldOfView,JNativeL1DataB.view,B1L1Base.padsCoinsVia]
  erw [firstFold_chain_head]
  dsimp only [laterView,B1BasePad.padsVia]
  rfl

/-- The existing joint parameter constructor supplies all packet fields. -/
theorem firstFold_joint_param {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (d : AstParams.JointTowerDraws)
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (D : JNativeL1DataB Dt E ks (AstParams.astJointRung d) (AstParams.astJointTail d) rB tB)
    (y : Dt) (z : JNativeL1Coins E (AstParams.astJointRung d) (AstParams.astJointTail d) rB tB) :
    firstFoldJointView (D.view y z) =
      firstFoldModel d.w (liftB (D.buildJ y z.2.1.2.1 z.2.1.1)) d.first.eps d.first.rho z.2.1.2.2.1.1.2.1 := by
  rw [firstFold_joint_view]
  exact firstFold_makeRung ZK60.J.sourceRung 15823 d.first d.w _ _ _

/-- All block parameter constructors supply those same fields at their own geometry. -/
theorem firstFold_block_param {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (d : Fin ZK60.J.blocks → AstParams.BlkTowerDraws) {rJ : JJointFirstRung} {tJ : JJointTailChain}
    (D : JNativeL1DataB Dt E ks rJ tJ (fun k => AstParams.astBlkRung (d k)) (fun k => AstParams.astBlkTail (d k)))
    (y : Dt) (z : JNativeL1Coins E rJ tJ (fun k => AstParams.astBlkRung (d k)) (fun k => AstParams.astBlkTail (d k)))
    (k : Fin ZK60.J.blocks) :
    firstFoldBlockView (D.view y z) k = firstFoldModel (d k).w
      (liftB (D.buildB k y (z.2.2 k).2.1 (z.2.2 k).1)) (d k).first.eps (d k).first.rho (z.2.2 k).2.2.1.1.2.1 := by
  rw [firstFold_block_view]
  exact firstFold_makeRung firstRungV2 32203 (d k).first (d k).w _ _ _

/-- The original joint preprocessing squeezes epsilon at its own public address. -/
theorem firstFold_joint_eps {L : ℕ} (hL : 2 ^ 20 ≤ L) (g : JointGeo)
    (root : Dig) (trial : Tr) (target sum : Fp2) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((B1TowerJnt.jointTowerPrepProg L hL g root trial target sum).res H v base).1 =
      challengeFp2Of (v (base + 9)) := by
  unfold B1TowerJnt.jointTowerPrepProg
  rw [PProg.res,PProg.res]
  rw [PProg.res_andThen H v _ _ 9 base (B1TowerOps.trAbsOpsFixedProg_ptLen L hL .jointOpen _ _ _)]
  rw [B1PackRes.trChallengeFp2Keyed_res]

/-- The original block preprocessing squeezes epsilon after its own 2+3+11 absorbs. -/
theorem firstFold_block_eps {L : ℕ} (hL : 2 ^ 20 ≤ L) (g : FirstGeo)
    (aRoot hRoot : Dig) (trial : Tr) (target sum : Fp2) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((B1TowerBlk.blockTowerPrepProg L hL g aRoot hRoot trial target sum).res H v base).1 =
      challengeFp2Of (v (base + 16)) := by
  unfold B1TowerBlk.blockTowerPrepProg
  rw [PProg.res,PProg.res]
  rw [PProg.res_andThen H v _ _ 2 base (B1TowerOps.trAbsOpsFixedProg_ptLen L hL .blkOpen _ _ _)]
  rw [PProg.res]
  rw [PProg.res_andThen H v _ _ 3 (base + 2) (B1TowerOps.trAbsOpsFixedProg_ptLen L hL .blkOpen _ _ _)]
  rw [PProg.res]
  rw [PProg.res_andThen H v _ _ 11 (base + 2 + 3) (B1TowerOps.trAbsOpsFixedProg_ptLen L hL .blkOpen _ _ _)]
  rw [B1PackRes.trChallengeFp2Keyed_res]

open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (jJointSrcShp jBlockSrcShp)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- The original joint FoldW2 call retains exactly the first packet; its tree is irrelevant to these fields. -/
theorem firstFold_joint_stage {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (source : Committed) (coins : TowerCoins) (coeff : List Fp2)
    (hc : coeff.length = jJointSrcShp.rows * jJointSrcShp.width ∧ ∀ x ∈ coeff, x.Canon)
    (hd : source.source.data.length = jJointSrcShp.rows * jJointSrcShp.width ∧ ∀ x ∈ source.source.data, x.Canon)
    (C D : Fin jJointSrcShp.rows → Fin jJointSrcShp.width → shdP_K)
    (hC : towerRowsMatrix jJointSrcShp.rows jJointSrcShp.width coeff = C)
    (hD : towerRowsMatrix jJointSrcShp.rows jJointSrcShp.width source.source.data = D)
    (U : Fin (2 * jJointSrcShp.rowVars + 1) → shdP_K)
    (hu : source.source.u.take jJointSrcShp.maskWords = idealExtWords U)
    (target sum eps : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    (⟨maskCubeSum jJointSrcShp.rowVars (source.source.u.take jJointSrcShp.maskWords),
      ((B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
        (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res H v base).1.1⟩ : FoldP) =
      firstFoldModel C D (eps.toK shdP_U) (towerProgRho v base) U := by
  rw [SolB1DTowerProg.towerProg_joint_fold,hu]
  exact firstFold_packet hL .jointOpen jJointSrcShp (by simp only [towerRowsShapes,List.mem_cons]; tauto)
    coeff source.source.data source.source.pads hc hd C D hC hD U eps (sum.add (eps.mul target)) tr H v base

/-- The original block FoldW2 call has the same exact packet at its distinct A/H-union geometry. -/
theorem firstFold_block_stage {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (source : SourceRows) (coins : TowerCoins) (coeff : List Fp2)
    (hc : coeff.length = jBlockSrcShp.rows * jBlockSrcShp.width ∧ ∀ x ∈ coeff, x.Canon)
    (hd : source.data.length = jBlockSrcShp.rows * jBlockSrcShp.width ∧ ∀ x ∈ source.data, x.Canon)
    (C D : Fin jBlockSrcShp.rows → Fin jBlockSrcShp.width → shdP_K)
    (hC : towerRowsMatrix jBlockSrcShp.rows jBlockSrcShp.width coeff = C)
    (hD : towerRowsMatrix jBlockSrcShp.rows jBlockSrcShp.width source.data = D)
    (U : Fin (2 * jBlockSrcShp.rowVars + 1) → shdP_K)
    (hu : source.u.take ZkSDRead.gB.uWords = idealExtWords U)
    (target sum eps : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    (⟨maskCubeSum jBlockSrcShp.rowVars (source.u.take ZkSDRead.gB.uWords),
      ((B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff
        target sum eps tr coins).res H v base).1.1⟩ : FoldP) =
      firstFoldModel C D (eps.toK shdP_U) (towerProgRho v base) U := by
  rw [SolB1DTowerProg.towerProg_block_fold,hu]
  exact firstFold_packet hL .blkOpen jBlockSrcShp (by simp only [towerRowsShapes,List.mem_cons]; tauto)
    coeff source.data source.pads hc hd C D hC hD U eps (sum.add (eps.mul target)) tr H v base


open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (jointBase jointFirstEps jointFirstFold gJ)

/-- Native joint first packet, at its original preprocessing and fold addresses.
The coefficient array remains an explicit intermediate input until the accepted-run consumer. -/
noncomputable def firstFoldJointReadOk {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (coins : TowerCoins) (coeff : List Fp2) (target sum : Fp2) (trial : Tr)
    (u : ℕ → Dig) (expected : FoldP) : Prop :=
  let ep := (B1TowerJnt.jointTowerPrepProg L hL OutWire.shield3bOutJointGeo source.oracle.root trial target sum).res
    (fun _ => zeroDig) u (jointBase + (B1TowerJnt.jointOuterAbsLen + ZK60.J.sites))
  (⟨maskCubeSum jJointSrcShp.rowVars (source.source.u.take jJointSrcShp.maskWords),
    ((B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum ep.1 ep.2 coins).res
      (fun _ => zeroDig) u (jointFirstFold jointBase)).1.1⟩ : FoldP) = expected

/-- Original joint preprocessing and FoldW2 consume the exact array and public draw interface. -/
theorem firstFold_joint_read {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (coins : TowerCoins) (coeff : List Fp2)
    (hc : coeff.length = jJointSrcShp.rows * jJointSrcShp.width ∧ ∀ x ∈ coeff, x.Canon)
    (hd : source.source.data.length = jJointSrcShp.rows * jJointSrcShp.width ∧ ∀ x ∈ source.source.data, x.Canon)
    (C D : Fin jJointSrcShp.rows → Fin jJointSrcShp.width → shdP_K)
    (hC : towerRowsMatrix jJointSrcShp.rows jJointSrcShp.width coeff = C)
    (hD : towerRowsMatrix jJointSrcShp.rows jJointSrcShp.width source.source.data = D)
    (U : Fin (2 * jJointSrcShp.rowVars + 1) → shdP_K)
    (hu : source.source.u.take jJointSrcShp.maskWords = idealExtWords U)
    (target sum : Fp2) (trial : Tr) (u : ℕ → Dig) :
    firstFoldJointReadOk hL cs source coins coeff target sum trial u
      (firstFoldModel C D ((challengeFp2Of (u (jointFirstEps jointBase))).toK shdP_U)
        (towerProgRho u (jointFirstFold jointBase)) U) := by
  unfold firstFoldJointReadOk
  exact (firstFold_joint_stage hL cs (.inr .jointW2) source coins coeff hc hd C D hC hD U hu target sum _ _
    (fun _ => zeroDig) u (jointFirstFold jointBase)).trans (by rw [firstFold_joint_eps]; rfl)


/-- Native block preprocessing and first FoldW2 at their original public addresses. -/
noncomputable def firstFoldBlockReadOk {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (source : SourceRows) (coins : TowerCoins) (coeff : List Fp2)
    (aRoot hRoot : Dig) (target sum : Fp2) (trial : Tr) (u : ℕ → Dig) (expected : FoldP) : Prop :=
  let ep := (B1TowerBlk.blockTowerPrepProg L hL ZkSDRead.gB aRoot hRoot trial target sum).res
    (fun _ => zeroDig) u (ZkSDRead.blkBase k + (4 + B1TowerBlk.blkTowerClaims))
  (⟨maskCubeSum jBlockSrcShp.rowVars (source.u.take ZkSDRead.gB.uWords),
    ((B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp source coeff
      target sum ep.1 ep.2 coins).res (fun _ => zeroDig) u (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k))).1.1⟩ : FoldP) = expected

/-- Original block preprocessing and FoldW2 consume the same exact array/public-draw interface. -/
theorem firstFold_block_read {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (source : SourceRows) (coins : TowerCoins) (coeff : List Fp2)
    (hc : coeff.length = jBlockSrcShp.rows * jBlockSrcShp.width ∧ ∀ x ∈ coeff, x.Canon)
    (hd : source.data.length = jBlockSrcShp.rows * jBlockSrcShp.width ∧ ∀ x ∈ source.data, x.Canon)
    (C D : Fin jBlockSrcShp.rows → Fin jBlockSrcShp.width → shdP_K)
    (hC : towerRowsMatrix jBlockSrcShp.rows jBlockSrcShp.width coeff = C)
    (hD : towerRowsMatrix jBlockSrcShp.rows jBlockSrcShp.width source.data = D)
    (U : Fin (2 * jBlockSrcShp.rowVars + 1) → shdP_K)
    (hu : source.u.take ZkSDRead.gB.uWords = idealExtWords U)
    (aRoot hRoot : Dig) (target sum : Fp2) (trial : Tr) (u : ℕ → Dig) :
    firstFoldBlockReadOk hL cs k source coins coeff aRoot hRoot target sum trial u
      (firstFoldModel C D ((challengeFp2Of (u (ZkSDRead.blkFirstEps (ZkSDRead.blkBase k)))).toK shdP_U)
        (towerProgRho u (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k))) U) := by
  unfold firstFoldBlockReadOk
  exact (firstFold_block_stage hL cs (.inr (.blkW2 k)) source coins coeff hc hd C D hC hD U hu target sum _ _
    (fun _ => zeroDig) u (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k))).trans (by rw [firstFold_block_eps]; rfl)

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays (towerArrayJoint towerArrayBlock)
open private jntPrepTuple from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)
  (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

/-- The current joint draw record has the exact original preprocessing epsilon and fold challenges. -/
theorem firstFold_joint_draws :
    ((towSideAt B hdom hsh hx0).jdOf W v).first.eps =
      (challengeFp2Of (extend (vJ B W v) (jointFirstEps jointBase))).toK shdP_U ∧
    ((towSideAt B hdom hsh hx0).jdOf W v).first.rho =
      towerProgRho (extend (vJ B W v)) (jointFirstFold jointBase) := by
  rw [ZkSDTowAt.towSideAt_jdOf]
  exact ⟨rfl,rfl⟩

include ha in
/-- Native joint source arrays, now at the SAME actual accepted sourceSeal. -/
theorem firstFold_joint_source (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    let source := e.stages.block.1.owner.sourceSeal.source
    (source.source.data.length = jJointSrcShp.rows * jJointSrcShp.width ∧ ∀ w ∈ source.source.data, w.Canon) ∧
    towerRowsMatrix jJointSrcShp.rows jJointSrcShp.width source.source.data =
      liftB (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).buildJ y
        (proofCoins B hdom hsh hx0 W v cs).2.1.2.1 (proofCoins B hdom hsh hx0 W v cs).2.1.1) ∧
    source.source.u.take jJointSrcShp.maskWords = idealExtWords (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.1.2.1 := by
  have hs := SolB1DStageSource.stageSource_joint hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
    (fun _ => zeroDig) (extend (vJ B W v)) e.stages he.1
  have hr := congrArg (fun c : Committed => c.source) hs
  dsimp only at hr
  dsimp only
  rw [hr]
  dsimp only [towerArrayJoint]
  exact ⟨(SolB1DTowerArrays.towerArray_joint hR hW hIn hOut cfg dBase (asAdm y) cs).1,
    SolB1DTowerSource.towerSource_joint_matrix B hdom hsh hx0 hPins W v vd ha y cs,
    SolB1DTowerCoins.towerCoins_joint_prefix B hdom hsh hx0 W v (asAdm y) cs⟩

/-- Exact original accepted-call conclusion, with no conclusion-bearing field. -/
noncomputable def firstFoldJointAtOk (e : Ends) (target sum : Fp2) (trial : Tr) : Prop :=
    let u := extend (vJ B W v)
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    let before := e.stages.block.1
    let eo := SolB1DStageCuts.outEndAt hL cs (ZkSD2IncF.incCfg cfg vd) s before
      e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
      e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u B1ShapeIndep.jOutOpenBase
    let coeff := (jntPrepTuple OutWire.shield3bOutJointGeo before.owner.sourceSeal.source eo.claims
      ((B1TowerJnt.jointTowerBindProg L hL before.owner.sourceSeal.source.oracle.root eo.claims eo.mah.2).res
        (fun _ => zeroDig) u jointBase).1).2.1
    firstFoldJointReadOk hL cs before.owner.sourceSeal.source s.joint.switch coeff target sum trial u
      (firstFoldJointView (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y
        (proofCoins B hdom hsh hx0 W v cs)))

include ha in
/-- The ORIGINAL accepted joint coefficient array, source, preprocessing draws and FoldW2 packet
are reconstructed from the EXISTING retained view. No source/matrix/packet identity is a caller premise. -/
theorem firstFold_joint_at (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (target sum : Fp2) (trial : Tr) : firstFoldJointAtOk B hdom hsh hx0 hPins W v vd y cs e target sum trial := by
  unfold firstFoldJointAtOk
  have hw := SolB1DCensusWeights.census_weights_native B hdom hsh hx0 hPins W v vd ha y cs e he
  have hs := firstFold_joint_source B hdom hsh hx0 hPins W v vd ha y cs e he
  have hv := firstFold_joint_param ((towSideAt B hdom hsh hx0).jdOf W v)
    (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd)) y (proofCoins B hdom hsh hx0 W v cs)
  dsimp only at hw hs
  rw [(firstFold_joint_draws B hdom hsh hx0 W v).1,(firstFold_joint_draws B hdom hsh hx0 W v).2] at hv
  dsimp only
  rw [hv]
  exact firstFold_joint_read hL cs _ _ _ ⟨hw.2.2.1,hw.2.2.2.1⟩ hs.1 _ _ hw.2.2.2.2 hs.2.1 _ hs.2.2 target sum trial _


open ZK60.Lib.SegmentRun.JHonest.ProverCommit (OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (blkSrcA blkSrcH)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (gB blkBase blkFirstEps blkFirstFold)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Circuit (GF)

/-- Each current block draw record reads its own original epsilon and ordered fold challenges. -/
theorem firstFold_block_draws (k : Fin ZK60.J.blocks) :
    ((towSideAt B hdom hsh hx0).bdOf W v k).first.eps =
      (challengeFp2Of (extend (vJ B W v) (blkFirstEps (ZkSDRead.blkBase k)))).toK shdP_U ∧
    ((towSideAt B hdom hsh hx0).bdOf W v k).first.rho =
      towerProgRho (extend (vJ B W v)) (blkFirstFold (ZkSDRead.blkBase k)) := by
  rw [ZkSDTowAt.towSideAt_bdOf]
  dsimp only [ZkSDTowAt.bdAt,ZkSDRead.blkDrawsAt,ZkSDRead.rungAt,ZkSDRead.chAt,towerProgRho]
  exact ⟨rfl,rfl⟩

include ha in
/-- Original block preprocessing source fields at every native A/H input and its drawn H challenge. -/
theorem firstFold_block_source (k : Fin ZK60.J.blocks) (odA odH : OracleData)
    (claims : BlockSrc) (ws : List Fp2) :
    let ms := (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k
    let source := (B1TowerBlk.blkPrepTuple gB (unionShape gB) ⟨blkSrcA ms,odA⟩
      ⟨blkSrcH ms (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k),odH⟩ claims ws).1
    (source.data.length = jBlockSrcShp.rows * jBlockSrcShp.width ∧ ∀ w ∈ source.data, w.Canon) ∧
    towerRowsMatrix jBlockSrcShp.rows jBlockSrcShp.width source.data =
      liftB (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).buildB k y
        ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.1 ((proofCoins B hdom hsh hx0 W v cs).2.2 k).1) ∧
    source.u.take gB.uWords = idealExtWords ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.1.2.1 := by
  dsimp only
  rw [SolB1DBlockSource.blockSource_prep hL hR hW hIn hOut cfg dBase (asAdm y) cs k
    (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k) odA odH claims ws]
  dsimp only [towerArrayBlock]
  exact ⟨(SolB1DTowerArrays.towerArray_block hR hW hIn hOut cfg dBase (asAdm y) cs k
      (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k)).1,
    SolB1DTowerSource.towerSource_block_matrix B hdom hsh hx0 hPins W v vd ha y cs k,
    SolB1DTowerCoins.towerCoins_block_prefix B hdom hsh hx0 W v (asAdm y) cs k⟩

/-- Exact original accepted-call conclusion, with no conclusion-bearing field. -/
noncomputable def firstFoldBlockAtOk (k : Fin ZK60.J.blocks) (odA odH : OracleData) (outer : Tr) (target sum : Fp2) (trial : Tr) : Prop :=
    let u := extend (vJ B W v)
    let ms := (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k
    let a : Committed := ⟨blkSrcA ms,odA⟩
    let h : Committed := ⟨blkSrcH ms (ZkSDBDat.blkBgaAt u k),odH⟩
    let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
    let x2 := (ZkSD2Asm.d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y
      (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
    ∃ data : SolB1DClaimsAt.ClaimsSourceData,
      SolB1DClaimsAt.claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data ∧
      let ws := ((B1TowerBlk.blockTowerBindProg L hL a.oracle.root h.oracle.root data.2.1 data.2.2 outer).res
        (fun _ => zeroDig) u (ZkSDRead.blkBase k)).1
      let prep := B1TowerBlk.blkPrepTuple gB (unionShape gB) a h data.1 ws
      firstFoldBlockReadOk hL cs k prep.1 ms.tower prep.2.2.1 a.oracle.root h.oracle.root target sum trial u
        (firstFoldBlockView x1 k)

include ha in
/-- ALL26 original first block packets at native preprocessing sources and native claim batching.
The original successful claim-map data are obtained internally from the SAME accepted run. -/
theorem firstFold_block_at (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks)
    (odA odH : OracleData) (outer : Tr) (target sum : Fp2) (trial : Tr) : firstFoldBlockAtOk B hdom hsh hx0 hPins W v vd y cs k odA odH outer target sum trial := by
  unfold firstFoldBlockAtOk
  have hw := SolB1DClaimsWeights.claims_weights_native B hdom hsh hx0 hPins W v vd ha y cs e he k
    (⟨blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k),odA⟩ : Committed)
    (⟨blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k)
      (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k),odH⟩ : Committed) outer
  unfold SolB1DClaimsWeights.claimsBlockPrepOk at hw
  dsimp only at hw
  obtain ⟨data,hd,hw⟩ := hw
  refine ⟨data,hd,?_⟩
  have hs := firstFold_block_source B hdom hsh hx0 hPins W v vd ha y cs k odA odH data.1
    ((B1TowerBlk.blockTowerBindProg L hL odA.root odH.root data.2.1 data.2.2 outer).res
      (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k)).1
  have hv := firstFold_block_param ((towSideAt B hdom hsh hx0).bdOf W v)
    (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd)) y (proofCoins B hdom hsh hx0 W v cs) k
  dsimp only at hw hs
  rw [(firstFold_block_draws B hdom hsh hx0 W v k).1,(firstFold_block_draws B hdom hsh hx0 W v k).2] at hv
  dsimp only
  rw [hv]
  exact firstFold_block_read hL cs k _ _ _ ⟨hw.1,hw.2.1⟩ hs.1 _ _ hw.2.2.1 hs.2.1 _ hs.2.2 _ _ target sum trial _


/-- One accepted run's joint and ALL26 block first packets, on the SAME retained views and coins. -/
noncomputable def firstFoldReady (e : Ends) : Prop :=
  (∀ (target sum : Fp2) (trial : Tr), firstFoldJointAtOk B hdom hsh hx0 hPins W v vd y cs e target sum trial) ∧
  (∀ (k : Fin ZK60.J.blocks) (odA odH : OracleData) (outer : Tr) (target sum : Fp2) (trial : Tr),
    firstFoldBlockAtOk B hdom hsh hx0 hPins W v vd y cs k odA odH outer target sum trial)

include ha in
/-- Accepted native cuts and all first-packet reconstruction inputs are constructed internally. -/
theorem firstFold_ready :
    ∃ e : Ends, EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e ∧ firstFoldReady B hdom hsh hx0 hPins W v vd y cs e := by
  have hok := (B1ShapeIndep.jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0
    (asAdm y) cs (fun _ => zeroDig) (vJ B W v)).mp ha
  obtain ⟨e,he⟩ := SolB1DGlobalParts.accepted_ends hL R hR hW hIn hOut cfg hdom hsh dBase
    (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) hok
  exact ⟨e,he,fun target sum trial => firstFold_joint_at B hdom hsh hx0 hPins W v vd ha y cs e he target sum trial,
    fun k odA odH outer target sum trial => firstFold_block_at B hdom hsh hx0 hPins W v vd ha y cs e he
      k odA odH outer target sum trial⟩

/-- Changing the public squeeze answer changes the ORIGINAL installed joint preprocessing result. -/
theorem firstFold_failure :
    ((B1TowerJnt.jointTowerPrepProg (2^20) le_rfl OutWire.shield3bOutJointGeo zeroDig
      ⟨zeroDig,0,none⟩ Fp2.zero Fp2.zero).res (fun _ => zeroDig) (fun _ => SolB1DFixedDraws.fixtureOne) 0).1 ≠
    ((B1TowerJnt.jointTowerPrepProg (2^20) le_rfl OutWire.shield3bOutJointGeo zeroDig
      ⟨zeroDig,0,none⟩ Fp2.zero Fp2.zero).res (fun _ => zeroDig) (fun _ => zeroDig) 0).1 := by
  rw [firstFold_joint_eps,firstFold_joint_eps,SolB1DFixedDraws.fixture_one_decode]
  decide +kernel

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- Real deployed accepting vectors realize all first native packets, universally in admitted input and full coins.
The original preprocessing answer-change control is part of honestAccepts. This is a component witness. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin ZK60.J.blocks → JBlkFirstRung) (tB : Fin ZK60.J.blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit), ∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB), ∃ e : Ends,
        EndsOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e ∧
        firstFoldReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
    ((B1TowerJnt.jointTowerPrepProg (2^20) le_rfl OutWire.shield3bOutJointGeo zeroDig
      ⟨zeroDig,0,none⟩ Fp2.zero Fp2.zero).res (fun _ => zeroDig) (fun _ => SolB1DFixedDraws.fixtureOne) 0).1 ≠
    ((B1TowerJnt.jointTowerPrepProg (2^20) le_rfl OutWire.shield3bOutJointGeo zeroDig
      ⟨zeroDig,0,none⟩ Fp2.zero Fp2.zero).res (fun _ => zeroDig) (fun _ => zeroDig) 0).1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_,firstFold_failure⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd y cs => firstFold_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs⟩

/-- The same original preprocessing control, separately usable by audit consumers. -/
theorem nonVacuity_discriminates :
    ((B1TowerJnt.jointTowerPrepProg (2^20) le_rfl OutWire.shield3bOutJointGeo zeroDig
      ⟨zeroDig,0,none⟩ Fp2.zero Fp2.zero).res (fun _ => zeroDig) (fun _ => SolB1DFixedDraws.fixtureOne) 0).1 ≠
    ((B1TowerJnt.jointTowerPrepProg (2^20) le_rfl OutWire.shield3bOutJointGeo zeroDig
      ⟨zeroDig,0,none⟩ Fp2.zero Fp2.zero).res (fun _ => zeroDig) (fun _ => zeroDig) 0).1 := firstFold_failure

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstFold
