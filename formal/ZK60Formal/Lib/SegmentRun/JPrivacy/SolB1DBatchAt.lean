/-
Actual native first outgoing batches from accepted preprocessing and current public draws.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DFirstBatch
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXPkt3

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DBatchAt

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

/-- A full nonempty original coefficient array rules out the original initialWeights refusal. -/
theorem batchAt_initial (s : Shp) (terms : List WTerm) (hpos : 0 < s.rows*s.width)
    (hl : ((initialWeights s terms).getD []).length = s.rows*s.width) :
    initialWeights s terms = some ((initialWeights s terms).getD []) := by
  cases hi : initialWeights s terms with
  | none => simp only [hi,Option.getD_none,List.length_nil] at hl; omega
  | some coeff => rfl

/-- Every original weighted term is canonical, including total refusal/default cases. -/
theorem batchAt_terms_canon (k w : ℕ) (az : Bool) (groups : List (ℕ × List (List TermJ × Fp2))) (ws : List Fp2) :
    ∀ t ∈ ((claimBatch k w az groups ws).getD (Fp2.zero,[])).2, t.2.2.2.2.Canon := by
  cases hb : claimBatch k w az groups ws with
  | none => simp only [Option.getD_none,List.not_mem_nil,false_implies,implies_true]
  | some cb =>
    rw [Option.getD_some,ZkSDRead.claimBatch_snd hb]
    intro t ht
    obtain ⟨p,_,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp ht
    exact Fp2.canon_mul _ _

/-- Original joint preprocessing supplies its own successful dense initializer once the accepted native length is known. -/
theorem batchAt_joint_init (g : JointGeo) (source : Committed) (claims : List SiteJ) (ws : List Fp2)
    (hpos : 0 < g.src.rows*g.src.width)
    (hl : (jntPrepTuple g source claims ws).2.1.length = g.src.rows*g.src.width) :
    initialWeights g.src (jntPrepTuple g source claims ws).1.2 = some (jntPrepTuple g source claims ws).2.1 ∧
      ∀ t ∈ (jntPrepTuple g source claims ws).1.2, t.2.2.2.2.Canon :=
  ⟨batchAt_initial g.src _ hpos hl,batchAt_terms_canon _ _ _ _ _⟩

/-- The same original initializer and canonical weighted terms for the compact A/H union. -/
theorem batchAt_block_init (g : FirstGeo) (logical : Shp) (a h : Committed) (claims : BlockSrc) (ws : List Fp2)
    (hpos : 0 < logical.rows*logical.width)
    (hl : (B1TowerBlk.blkPrepTuple g logical a h claims ws).2.2.1.length = logical.rows*logical.width) :
    initialWeights logical (B1TowerBlk.blkPrepTuple g logical a h claims ws).2.1.2 =
      some (B1TowerBlk.blkPrepTuple g logical a h claims ws).2.2.1 ∧
      ∀ t ∈ (B1TowerBlk.blkPrepTuple g logical a h claims ws).2.1.2, t.2.2.2.2.Canon :=
  ⟨batchAt_initial logical _ hpos hl,batchAt_terms_canon _ _ _ _ _⟩

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- Nominal head extraction is proved at an abstract native call before concrete provider terms are present. -/
theorem batchAt_joint_head_core {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (source : Committed) (coins : TowerCoins) (coeff : List Fp2)
    (target sum eps : Fp2) (tr : Tr) (u : ℕ → Dig) (base : ℕ)
    (D : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K)
    (fresh : LaterCoins shdP_K jJointW2Shp.rows jJointW2Shp.pads jJointW2Shp.rowVars)
    (h : SolB1DFirstCarry.firstCarryJointResult hL cs tid source coins coeff target sum eps tr u base D fresh) :
    let rf := (B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res (fun _ => zeroDig) u base
    ZkSDXPkt2.ZkdxLaterHeadOpenJ ⟨rf.2.1,rf.2.2⟩ D := by
  unfold SolB1DFirstCarry.firstCarryJointResult at h
  dsimp only
  generalize hr : (B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
    (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res (fun _ => zeroDig) u base = rf at h ⊢
  exact h.2.2.1

/-- The compact head extraction uses the same abstract native-call boundary. -/
theorem batchAt_block_head_core {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (source : SourceRows) (coins : TowerCoins) (coeff : List Fp2)
    (target sum eps : Fp2) (tr : Tr) (u : ℕ → Dig) (base : ℕ)
    (D : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K)
    (fresh : LaterCoins shdP_K jBlockW2Shp.rows jBlockW2Shp.pads jBlockW2Shp.rowVars)
    (h : SolB1DFirstCarry.firstCarryBlockResult hL cs tid source coins coeff target sum eps tr u base D fresh) :
    let rf := (B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr coins).res (fun _ => zeroDig) u base
    ZkSDXPkt2.ZkdxLaterHeadOpenB ⟨rf.2.1,rf.2.2⟩ D := by
  unfold SolB1DFirstCarry.firstCarryBlockResult at h
  dsimp only
  generalize hr : (B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff
    target sum eps tr coins).res (fun _ => zeroDig) u base = rf at h ⊢
  exact h.2.2.1

/-- Complete original joint outgoing weight words from the native coefficient, point and public draw producers. -/
theorem batchAt_joint_words {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (d : JointTowerDraws) (tid : JTreeId) (source : Committed) (coins : TowerCoins) (coeff : List Fp2)
    (ts : List WTerm)
    (hi : initialWeights jJointSrcShp ts = some coeff) (ht : ∀ t ∈ ts,t.2.2.2.2.Canon)
    (hc : coeff.length = jJointSrcShp.rows*jJointSrcShp.width ∧ ∀ x ∈ coeff,x.Canon)
    (hd : source.source.data.length = jJointSrcShp.rows*jJointSrcShp.width ∧ ∀ x ∈ source.source.data,x.Canon)
    (hp : source.source.pads.length = jJointSrcShp.rows*jJointSrcShp.pads ∧ ∀ x ∈ source.source.pads,x.Canon)
    (hC : towerRowsMatrix jJointSrcShp.rows jJointSrcShp.width coeff = (astJointRung d).P.w)
    (target sum eps : Fp2) (tr : Tr) (u : ℕ → Dig) (base : ℕ)
    (heps : eps = ofK shdP_U shdP_hbij d.first.eps) (hrho : d.first.rho = towerProgRho u base)
    (dr : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr) (hdr : firstBatchJointWordsOk d dr) :
    let rf := (B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res (fun _ => zeroDig) u base
    (jntMakeB2 OutWire.shield3bOutJointGeo ts rf.1.2.point eps dr).weights =
      idealExtWords (fun j : Fin (jJointW2Shp.rows*jJointW2Shp.width) =>
        (jointW2 d).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) := by
  dsimp only
  have hcf := SolB1DFirstCarry.firstCarry_joint_cf_core hL cs d tid source coins coeff hc hd hp hC target sum eps tr u base hrho
  have hs : ((B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res (fun _ => zeroDig) u base).1.2.coeff =
      ((B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res (fun _ => zeroDig) u base).1.2.point.foldl shrink
        (padded jJointSrcShp coeff) := by
    rw [SolB1DTowerProg.towerProg_joint_fold]
    exact firstBatch_fold_coeff hL .jointOpen jJointSrcShp coeff source.source.data source.source.pads _ target sum eps tr _ u base
  have hpt : ((B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res (fun _ => zeroDig) u base).1.2.point =
      idealExtWords (fun i : Fin ZK60.J.sourceRung.foldRounds => d.first.rho i.val) := by
    rw [SolB1DTowerProg.towerProg_joint_fold,SolB1DTowerProg.towerProg_points,List.nil_append,firstBatch_points_words]
    rw [← hrho]
    rfl
  exact firstBatch_joint_param d ts coeff _ eps dr hi ht hpt (hs.symm.trans hcf) heps hdr

/-- Complete original block outgoing weight words from the native coefficient, point and public draw producers. -/
theorem batchAt_block_words {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (d : BlkTowerDraws) (tid : JTreeId) (source : SourceRows) (coins : TowerCoins) (coeff : List Fp2)
    (ts : List WTerm)
    (hi : initialWeights jBlockSrcShp ts = some coeff) (ht : ∀ t ∈ ts,t.2.2.2.2.Canon)
    (hc : coeff.length = jBlockSrcShp.rows*jBlockSrcShp.width ∧ ∀ x ∈ coeff,x.Canon)
    (hd : source.data.length = jBlockSrcShp.rows*jBlockSrcShp.width ∧ ∀ x ∈ source.data,x.Canon)
    (hp : source.pads.length = jBlockSrcShp.rows*jBlockSrcShp.pads ∧ ∀ x ∈ source.pads,x.Canon)
    (hC : towerRowsMatrix jBlockSrcShp.rows jBlockSrcShp.width coeff = (astBlkRung d).P.w)
    (target sum eps : Fp2) (tr : Tr) (u : ℕ → Dig) (base : ℕ)
    (heps : eps = ofK shdP_U shdP_hbij d.first.eps) (hrho : d.first.rho = towerProgRho u base)
    (dr : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr) (hdr : firstBatchBlockWordsOk d dr) :
    let rf := (B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr coins).res (fun _ => zeroDig) u base
    (B1TowerBlk.blkMakeB2 ZkSDRead.gB ts rf.1.2.point eps dr).weights =
      idealExtWords (fun j : Fin (jBlockW2Shp.rows*jBlockW2Shp.width) =>
        (blkW2 d).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) := by
  dsimp only
  have hcf := SolB1DFirstCarry.firstCarry_block_cf_core hL cs d tid source coins coeff hc hd hp hC target sum eps tr u base hrho
  have hs : ((B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr coins).res (fun _ => zeroDig) u base).1.2.coeff =
      ((B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr coins).res (fun _ => zeroDig) u base).1.2.point.foldl shrink
        (padded jBlockSrcShp coeff) := by
    rw [SolB1DTowerProg.towerProg_block_fold]
    exact firstBatch_fold_coeff hL .blkOpen jBlockSrcShp coeff source.data source.pads _ target sum eps tr _ u base
  have hpt : ((B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr coins).res (fun _ => zeroDig) u base).1.2.point =
      idealExtWords (fun i : Fin firstRungV2.foldRounds => d.first.rho i.val) := by
    rw [SolB1DTowerProg.towerProg_block_fold,SolB1DTowerProg.towerProg_points,List.nil_append,firstBatch_points_words]
    rw [← hrho]
    rfl
  exact firstBatch_block_param d ts coeff _ eps dr hi ht hpt (hs.symm.trans hcf) heps hdr


/-- Exact joint words give the named lower batch predicate in full, including length and canonicity. -/
theorem batchAt_joint_open (d : JointTowerDraws) (b : Batch)
    (h : b.weights = idealExtWords (fun j : Fin (jJointW2Shp.rows*jJointW2Shp.width) =>
      (jointW2 d).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) : ZkdxLaterBatchOpenJ b d := by
  unfold ZkdxLaterBatchOpenJ
  rw [h]
  exact ⟨ZkSDXW1.zkdxw_ideal_length _,ZkSDXW1.zkdxw_ideal_canon _,zkdxPkt_rows_ideal _⟩

/-- Exact block words give the same named predicate at the distinct compact W2 shape. -/
theorem batchAt_block_open (d : BlkTowerDraws) (b : Batch)
    (h : b.weights = idealExtWords (fun j : Fin (jBlockW2Shp.rows*jBlockW2Shp.width) =>
      (blkW2 d).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) : ZkdxLaterBatchOpenB b d := by
  unfold ZkdxLaterBatchOpenB
  rw [h]
  exact ⟨ZkSDXW1.zkdxw_ideal_length _,ZkSDXW1.zkdxw_ideal_canon _,zkdxPkt_rows_ideal _⟩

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

/-- The SAME original accepted census, binder, initializer, first fold and draw stage produce the joint W2 batch.
Preprocessing's transcript-only inputs remain arbitrary and may be the original stage outputs. -/
noncomputable def batchAtJointOk (e : SolB1DGlobalParts.Ends) (target sum : Fp2) (trial : Tr) : Prop :=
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
  ZkdxLaterBatchOpenJ (jntMakeB2 OutWire.shield3bOutJointGeo prep.1.2 rf.1.2.point ep.1 dr.2)
    ((towSideAt B hdom hsh hx0).jdOf W v)

include ha hPins in
/-- The actual accepted joint outgoing batch satisfies the named lower producer predicate, with no caller batch law. -/
theorem batchAt_joint_at (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (target sum : Fp2) (trial : Tr) :
    batchAtJointOk B hdom hsh hx0 W v vd y cs e target sum trial := by
  have hw := SolB1DCensusWeights.census_weights_native B hdom hsh hx0 hPins W v vd ha y cs e he
  have hs := SolB1DFirstFold.firstFold_joint_source B hdom hsh hx0 hPins W v vd ha y cs e he
  have hsrc := SolB1DStageSource.stageSource_joint hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
    (fun _ => zeroDig) (extend (vJ B W v)) e.stages he.1
  have hsource := congrArg (fun c : Committed => c.source) hsrc
  dsimp only at hw hs hsource
  have hpad : e.stages.block.1.owner.sourceSeal.source.source.pads.length = jJointSrcShp.rows*jJointSrcShp.pads ∧
      ∀ w ∈ e.stages.block.1.owner.sourceSeal.source.source.pads,w.Canon := by
    rw [hsource]
    dsimp only [SolB1DTowerArrays.towerArrayJoint]
    exact (SolB1DTowerArrays.towerArray_joint hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).2
  unfold batchAtJointOk
  dsimp only
  generalize heo : SolB1DStageCuts.outEndAt hL cs (ZkSD2IncF.incCfg cfg vd)
    (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs) e.stages.block.1
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) (extend (vJ B W v)) B1ShapeIndep.jOutOpenBase = eo at hw ⊢
  generalize hb : (B1TowerJnt.jointTowerBindProg L hL e.stages.block.1.owner.sourceSeal.source.oracle.root eo.claims eo.mah.2).res
    (fun _ => zeroDig) (extend (vJ B W v)) ZkSDRead.jointBase = bound at hw ⊢
  have hi := batchAt_joint_init OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source eo.claims bound.1
    (by decide +kernel) hw.2.2.1
  have hu : (jntPrepTuple OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source eo.claims bound.1).2.2.1 =
      e.stages.block.1.owner.sourceSeal.source.source.u.take jJointSrcShp.maskWords := rfl
  generalize hpr : jntPrepTuple OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source eo.claims bound.1 = prep at hw hi hu ⊢
  rw [hu]
  have heps0 := SolB1DFirstFold.firstFold_joint_eps hL OutWire.shield3bOutJointGeo
    e.stages.block.1.owner.sourceSeal.source.oracle.root trial target sum (fun _ => zeroDig) (extend (vJ B W v))
    (ZkSDRead.jointBase+(B1TowerJnt.jointOuterAbsLen+ZK60.J.sites))
  have heps : ((B1TowerJnt.jointTowerPrepProg L hL OutWire.shield3bOutJointGeo
    e.stages.block.1.owner.sourceSeal.source.oracle.root trial target sum).res (fun _ => zeroDig) (extend (vJ B W v))
    (ZkSDRead.jointBase+(B1TowerJnt.jointOuterAbsLen+ZK60.J.sites))).1 =
      ofK shdP_U shdP_hbij ((towSideAt B hdom hsh hx0).jdOf W v).first.eps :=
    heps0.trans ((firstBatch_challenge_word _).trans (congrArg (ofK shdP_U shdP_hbij)
      (SolB1DFirstFold.firstFold_joint_draws B hdom hsh hx0 W v).1.symm))
  generalize hep : (B1TowerJnt.jointTowerPrepProg L hL OutWire.shield3bOutJointGeo
    e.stages.block.1.owner.sourceSeal.source.oracle.root trial target sum).res (fun _ => zeroDig) (extend (vJ B W v))
    (ZkSDRead.jointBase+(B1TowerJnt.jointOuterAbsLen+ZK60.J.sites)) = ep at heps ⊢
  apply batchAt_joint_open
  exact batchAt_joint_words hL cs ((towSideAt B hdom hsh hx0).jdOf W v) (.inr .jointW2)
    e.stages.block.1.owner.sourceSeal.source (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).joint.switch
    prep.2.1 prep.1.2 hi.1 hi.2 ⟨hw.2.2.1,hw.2.2.2.1⟩ hs.1 hpad hw.2.2.2.2 target sum ep.1 ep.2
    (extend (vJ B W v)) (ZkSDRead.jointFirstFold ZkSDRead.jointBase) heps
    (SolB1DFirstFold.firstFold_joint_draws B hdom hsh hx0 W v).2 _
    (firstBatch_joint_draws_at B hdom hsh W v vd y cs hx0 e he _ _)


/-- Native compact preprocessing, first fold, and draw output, with arbitrary original committed oracles.
All claimed coefficient facts are conclusions from the SAME accepted run and existing retained source. -/
noncomputable def batchAtBlockOk (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) (odA odH : OracleData)
    (outer : Tr) (target sum : Fp2) (trial : Tr) : Prop :=
  let u := extend (vJ B W v)
  let ms := (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k
  let a : Committed := ⟨B1StageProg.blkSrcA ms,odA⟩
  let h : Committed := ⟨B1StageProg.blkSrcH ms bga,odH⟩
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
    ZkdxLaterBatchOpenB (B1TowerBlk.blkMakeB2 ZkSDRead.gB prep.2.1.2 rf.1.2.point ep.1 dr.2)
      ((towSideAt B hdom hsh hx0).bdOf W v k)

include ha in
/-- The original compact initializer and fold discharge every batch producer input.
Only the two original opening facts remain lower inputs; original prefix consumers construct them. -/
theorem batchAt_block_core (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) (odA odH : OracleData) (outer : Tr)
    (target sum : Fp2) (trial : Tr) (bA bH : ℕ)
    (hOA : B1TowerShape.OracleWell ZkSDRead.gB.a odA (extend (vJ B W v)) bA)
    (hOH : B1TowerShape.OracleWell ZkSDRead.gB.h odH (extend (vJ B W v)) bH) :
    batchAtBlockOk B hdom hsh hx0 hPins W v vd y cs k bga odA odH outer target sum trial := by
  have hw := SolB1DClaimsWeights.claims_weights_native B hdom hsh hx0 hPins W v vd ha y cs e he k
    (⟨B1StageProg.blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k),odA⟩ : Committed)
    (⟨B1StageProg.blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k) bga,odH⟩ : Committed) outer
  unfold SolB1DClaimsWeights.claimsBlockPrepOk at hw
  dsimp only at hw
  obtain ⟨data,hd,hw⟩ := hw
  unfold batchAtBlockOk
  dsimp only
  refine ⟨data,hd,?_⟩
  generalize hb : (B1TowerBlk.blockTowerBindProg L hL odA.root odH.root data.2.1 data.2.2 outer).res
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k) = bound at hw ⊢
  have hi := batchAt_block_init ZkSDRead.gB (ProverBlockTower.unionShape ZkSDRead.gB)
    ⟨B1StageProg.blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k),odA⟩
    ⟨B1StageProg.blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k) bga,odH⟩
    data.1 bound.1 (by decide +kernel) hw.1
  have hrows :
      let source := (B1TowerBlk.blkPrepTuple ZkSDRead.gB (ProverBlockTower.unionShape ZkSDRead.gB)
        ⟨B1StageProg.blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k),odA⟩
        ⟨B1StageProg.blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k) bga,odH⟩
        data.1 bound.1).1
      (source.data.length = jBlockSrcShp.rows*jBlockSrcShp.width ∧ ∀ w ∈ source.data,w.Canon) ∧
        (source.pads.length = jBlockSrcShp.rows*jBlockSrcShp.pads ∧ ∀ w ∈ source.pads,w.Canon) := by
    dsimp only
    rw [SolB1DBlockSource.blockSource_prep hL hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs k bga odA odH data.1 bound.1]
    dsimp only [SolB1DTowerArrays.towerArrayBlock]
    exact SolB1DTowerArrays.towerArray_block hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs k bga
  dsimp only at hrows
  generalize hpr : B1TowerBlk.blkPrepTuple ZkSDRead.gB (ProverBlockTower.unionShape ZkSDRead.gB)
    ⟨B1StageProg.blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k),odA⟩
    ⟨B1StageProg.blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k) bga,odH⟩
    data.1 bound.1 = prep at hw hi hrows ⊢
  have heps0 := SolB1DFirstFold.firstFold_block_eps hL ZkSDRead.gB odA.root odH.root trial target sum
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k+(4+B1TowerBlk.blkTowerClaims))
  have heps : ((B1TowerBlk.blockTowerPrepProg L hL ZkSDRead.gB odA.root odH.root trial target sum).res
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k+(4+B1TowerBlk.blkTowerClaims))).1 =
      ofK shdP_U shdP_hbij ((towSideAt B hdom hsh hx0).bdOf W v k).first.eps :=
    heps0.trans ((firstBatch_challenge_word _).trans (congrArg (ofK shdP_U shdP_hbij)
      (SolB1DFirstFold.firstFold_block_draws B hdom hsh hx0 W v k).1.symm))
  generalize hep : (B1TowerBlk.blockTowerPrepProg L hL ZkSDRead.gB odA.root odH.root trial target sum).res
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k+(4+B1TowerBlk.blkTowerClaims)) = ep at heps ⊢
  apply batchAt_block_open
  apply batchAt_block_words hL cs ((towSideAt B hdom hsh hx0).bdOf W v k) (.inr (.blkW2 k)) prep.1
    ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k).tower
    prep.2.2.1 prep.2.1.2 hi.1 hi.2 ⟨hw.1,hw.2.1⟩ hrows.1 hrows.2 hw.2.2.1 target sum ep.1 ep.2
    (extend (vJ B W v)) (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k)) heps
    (SolB1DFirstFold.firstFold_block_draws B hdom hsh hx0 W v k).2
  rw [ZkSDTowAt.towSideAt_bdOf]
  apply firstBatch_block_read k (extend (vJ B W v)) (ZkSDRead.blkBase k) _ _
  exact firstBatch_block_idx hL ZkSDRead.gB firstBatch_block_geometry.1 firstBatch_block_geometry.2
    ⟨B1StageProg.blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k),odA⟩
    ⟨B1StageProg.blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k) bga,odH⟩
    _ _ (fun _ => zeroDig) (extend (vJ B W v))
    (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k)+2*ZkSDRead.gB.k+B1TowerSuffix.treePtLen (.inr (.blkW2 k))) bA bH hOA hOH


open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (jTreeDepth)

include ha in
/-- Original A/M/H commitments construct BOTH opening inputs internally, at opaque tree identifiers. -/
theorem batchAt_block_prefix_core (e : SolB1DGlobalParts.Ends)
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
    batchAtBlockOk B hdom hsh hx0 hPins W v vd y cs k hh.1 am.2.1 hh.2.1 outer target sum trial := by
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
  exact batchAt_block_core B hdom hsh hx0 hPins W v vd ha y cs e he k hh.1 am.2.1 hh.2.1 outer target sum trial
    (base+2) (base+B1StageProg.jBlkCommitAMLen tidA tidM+7+3) hOA hOH

/-- The actual first outgoing batch at every original block prefix; no opening or batch premise remains. -/
noncomputable def batchAtBlockPrefixOk (k : Fin ZK60.J.blocks) (C : NativeConfig)
    (before : WireRun.RunState Committed) (base : ℕ) (outer : Tr) (target sum : Fp2) (trial : Tr) : Prop :=
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs
    let u := extend (vJ B W v)
    let am := (B1StageProg.jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))) C s k before).res
      (fun _ => zeroDig) u base
    let hh := (B1StageProg.jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res
      (fun _ => zeroDig) u (base+B1StageProg.jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))))
    batchAtBlockOk B hdom hsh hx0 hPins W v vd y cs k hh.1 am.2.1 hh.2.1 outer target sum trial

include ha in
/-- All original block commitment/opening/initializer/fold/draw laws close the named batch input. -/
theorem batchAt_block_at (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) (C : NativeConfig)
    (before : WireRun.RunState Committed) (base : ℕ) (outer : Tr) (target sum : Fp2) (trial : Tr) :
    batchAtBlockPrefixOk B hdom hsh hx0 hPins W v vd y cs k C before base outer target sum trial :=
  batchAt_block_prefix_core B hdom hsh hx0 hPins W v vd ha y cs e he k (.inr (.blkA k))
    (.inl (.segM (ZkSD2BlkG.blkSeg k))) (.inr (.blkH k)) (firstBatch_block_depth k).1 (firstBatch_block_depth k).2
    C before base outer target sum trial


/-- The SAME accepted first joint output supplies the nominal tail-head producer input. -/
noncomputable def batchAtJointHeadOk (e : SolB1DGlobalParts.Ends) (coeff : List Fp2)
    (target sum eps : Fp2) (tr : Tr) : Prop :=
  let rf := (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source
    coeff (e.stages.block.1.owner.sourceSeal.source.source.u.take jJointSrcShp.maskWords) target sum eps tr
    (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).joint.switch).res
      (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.jointFirstFold ZkSDRead.jointBase)
  ZkSDXPkt2.ZkdxLaterHeadOpenJ ⟨rf.2.1,rf.2.2⟩
    (SolB1DFirstCarry.firstCarryJointHead ((towSideAt B hdom hsh hx0).D1 (ZkSD2TIn.epTot B hdom hsh hPins) W v vd)
      y (SolB1DViewProofs.proofCoins B hdom hsh hx0 W v cs))

include ha in
/-- Original joint carry theorem discharges the reviewed nominal head input; no data matrix law is supplied. -/
theorem batchAt_joint_head (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) :
    batchAtJointHeadOk B hdom hsh hx0 hPins W v vd y cs e coeff target sum eps tr := by
  unfold batchAtJointHeadOk
  exact batchAt_joint_head_core hL cs (.inr .jointW2) e.stages.block.1.owner.sourceSeal.source
    (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).joint.switch
    coeff target sum eps tr (extend (vJ B W v)) (ZkSDRead.jointFirstFold ZkSDRead.jointBase)
    (SolB1DFirstCarry.firstCarryJointHead ((towSideAt B hdom hsh hx0).D1 (ZkSD2TIn.epTot B hdom hsh hPins) W v vd)
      y (SolB1DViewProofs.proofCoins B hdom hsh hx0 W v cs))
    (IdealL1DrawsBridge.headLaterCoins (AstParams.astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
      (SolB1DViewProofs.proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2)
    (SolB1DFirstCarry.firstCarry_joint_at B hdom hsh hx0 hPins W v vd ha y cs e he coeff target sum eps tr)


/-- Original compact first output supplies the same nominal tail-head input at the current H draw. -/
noncomputable def batchAtBlockHeadOk (k : Fin ZK60.J.blocks) (odA odH : OracleData) (claims : BlockSrc)
    (ws coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) : Prop :=
  let ms := (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k
  let source := (B1TowerBlk.blkPrepTuple ZkSDRead.gB (ProverBlockTower.unionShape ZkSDRead.gB)
    ⟨B1StageProg.blkSrcA ms,odA⟩ ⟨B1StageProg.blkSrcH ms (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k),odH⟩ claims ws).1
  let rf := (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp source coeff
    target sum eps tr ms.tower).res (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k))
  ZkSDXPkt2.ZkdxLaterHeadOpenB ⟨rf.2.1,rf.2.2⟩
    (SolB1DFirstCarry.firstCarryBlockHead ((towSideAt B hdom hsh hx0).D1 (ZkSD2TIn.epTot B hdom hsh hPins) W v vd)
      y (SolB1DViewProofs.proofCoins B hdom hsh hx0 W v cs) k)

include ha in
/-- Every original compact carry discharges the reviewed nominal head input internally. -/
theorem batchAt_block_head (k : Fin ZK60.J.blocks) (odA odH : OracleData) (claims : BlockSrc)
    (ws coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) :
    batchAtBlockHeadOk B hdom hsh hx0 hPins W v vd y cs k odA odH claims ws coeff target sum eps tr := by
  unfold batchAtBlockHeadOk
  exact batchAt_block_head_core hL cs (.inr (.blkW2 k))
    (B1TowerBlk.blkPrepTuple ZkSDRead.gB (ProverBlockTower.unionShape ZkSDRead.gB)
      ⟨B1StageProg.blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k),odA⟩
      ⟨B1StageProg.blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k)
        (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k),odH⟩ claims ws).1
    ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k).tower
    coeff target sum eps tr (extend (vJ B W v)) (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k))
    (SolB1DFirstCarry.firstCarryBlockHead ((towSideAt B hdom hsh hx0).D1 (ZkSD2TIn.epTot B hdom hsh hPins) W v vd)
      y (SolB1DViewProofs.proofCoins B hdom hsh hx0 W v cs) k)
    (IdealL1DrawsBridge.headLaterCoins (AstParams.astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
      ((SolB1DViewProofs.proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2)
    (SolB1DFirstCarry.firstCarry_block_at B hdom hsh hx0 hPins W v vd ha y cs k odA odH claims ws coeff target sum eps tr)


/-- All original first outgoing batches, at one accepted execution and every original block prefix. -/
noncomputable def batchAtReady (e : SolB1DGlobalParts.Ends) : Prop :=
  (∀ (target sum : Fp2) (trial : Tr), batchAtJointOk B hdom hsh hx0 W v vd y cs e target sum trial) ∧
  (∀ (k : Fin ZK60.J.blocks) (C : NativeConfig) (before : WireRun.RunState Committed) (base : ℕ)
    (outer : Tr) (target sum : Fp2) (trial : Tr),
    batchAtBlockPrefixOk B hdom hsh hx0 hPins W v vd y cs k C before base outer target sum trial) ∧
  (∀ (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr),
    batchAtJointHeadOk B hdom hsh hx0 hPins W v vd y cs e coeff target sum eps tr) ∧
  (∀ (k : Fin ZK60.J.blocks) (odA odH : OracleData) (claims : BlockSrc) (ws coeff : List Fp2)
    (target sum eps : Fp2) (tr : Tr),
    batchAtBlockHeadOk B hdom hsh hx0 hPins W v vd y cs k odA odH claims ws coeff target sum eps tr)

include ha in
/-- Accepted native execution cuts and both named batch-input families are constructed internally. -/
theorem batchAt_ready :
    ∃ e : SolB1DGlobalParts.Ends,
      SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
        (fun _ => zeroDig) (extend (vJ B W v)) e ∧ batchAtReady B hdom hsh hx0 hPins W v vd y cs e := by
  have hok := (B1ShapeIndep.jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0
    (SolB1DGlobalParts.asAdm y) cs (fun _ => zeroDig) (vJ B W v)).mp ha
  obtain ⟨e,he⟩ := SolB1DGlobalParts.accepted_ends hL R hR hW hIn hOut cfg hdom hsh dBase
    (SolB1DGlobalParts.asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) hok
  refine ⟨e,he,?_,?_,?_,?_⟩
  · intro target sum trial
    exact batchAt_joint_at B hdom hsh hx0 hPins W v vd ha y cs e he target sum trial
  · intro k C before base outer target sum trial
    exact batchAt_block_at B hdom hsh hx0 hPins W v vd ha y cs e he k C before base outer target sum trial

  · intro coeff target sum eps tr
    exact batchAt_joint_head B hdom hsh hx0 hPins W v vd ha y cs e he coeff target sum eps tr
  · intro k odA odH claims ws coeff target sum eps tr
    exact batchAt_block_head B hdom hsh hx0 hPins W v vd ha y cs k odA odH claims ws coeff target sum eps tr

/-- Empty words meet neither named batch input, at any current draw record. -/
theorem batchAt_failure (jd : JointTowerDraws) (bd : BlkTowerDraws) :
    ¬ ZkdxLaterBatchOpenJ ⟨jJointW2Shp.rows,jJointW2Shp.width,[],Fp2.zero,⟨zeroDig,0,none⟩,true⟩ jd ∧
    ¬ ZkdxLaterBatchOpenB ⟨jBlockW2Shp.rows,jBlockW2Shp.width,[],Fp2.zero,⟨zeroDig,0,none⟩,true⟩ bd :=
  ZkSDXPkt3.nonVacuity_discriminates jd bd

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL accepting deployed vectors realize all ORIGINAL native outgoing batches, for every admitted input,
verdict and full coin. The empty-batch refusal control is included; this is not the final Dp witness. -/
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
        batchAtReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
    ∀ (jd : JointTowerDraws) (bd : BlkTowerDraws),
      ¬ ZkdxLaterBatchOpenJ ⟨jJointW2Shp.rows,jJointW2Shp.width,[],Fp2.zero,⟨zeroDig,0,none⟩,true⟩ jd ∧
      ¬ ZkdxLaterBatchOpenB ⟨jBlockW2Shp.rows,jBlockW2Shp.width,[],Fp2.zero,⟨zeroDig,0,none⟩,true⟩ bd

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_,batchAt_failure⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd y cs => batchAt_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs⟩

/-- The same universal empty-native-batch control is part of the actual producer specification. -/
theorem nonVacuity_discriminates (jd : JointTowerDraws) (bd : BlkTowerDraws) :
    ¬ ZkdxLaterBatchOpenJ ⟨jJointW2Shp.rows,jJointW2Shp.width,[],Fp2.zero,⟨zeroDig,0,none⟩,true⟩ jd ∧
    ¬ ZkdxLaterBatchOpenB ⟨jBlockW2Shp.rows,jBlockW2Shp.width,[],Fp2.zero,⟨zeroDig,0,none⟩,true⟩ bd := batchAt_failure jd bd

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DBatchAt
