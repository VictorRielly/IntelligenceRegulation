/-
Original native tower byte assembly and first-encoder acceptance.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DPacketsAt

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBytes

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield ZK60.ZKHonest
open ZK60.Lib.SegmentRun.JHonest
open ProverTower (Committed TowerCoins encodeSuffix encodeJointTower)
open ProverCommit (SourceRows OracleData)
open ProverFold (RoundState maskCubeSum)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (suffixFixedProg suffixLen laterRungFixedProg laterRungLen baseLineFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (trAbsOpsFixedProg firstEncodePure)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk (absorbTermOps absorbTermOps_lab64)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape (OracleWell)
open private wellSized from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire
open private blockTowerIdxDrawProg_unpack from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerDet

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- Pure ORIGINAL block serialization, including the first encoder's original refusal/default behavior. -/
def towerBytesBlockPack (g : FirstGeo) (first : FirstRungP) (tail : LaterTail) : List UInt8 :=
  let bytes := (firstEncodePure g first).getD []
  towerMagic ++ leBytes 4 bytes.length ++ bytes ++ encodeSuffix tail

/-- Original joint end call, including its SAME terminal transcript operations. -/
theorem towerBytes_joint_end {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid3 tid4 tidM : JTreeId) (g : JointGeo) (w2 : Committed) (b2 : Batch) (coins : TowerCoins)
    (first : LaterP) (trial : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    let tail := (suffixFixedProg L hL cs .jointOpen 21 g.later tid3 tid4 tidM w2 b2 coins).res H u base
    (B1TowerJnt.jointTowerEndProg L hL cs tid3 tid4 tidM g w2 b2 coins first trial).res H u base =
      (encodeJointTower first tail.1,
        (trAbsOpsFixedProg L hL .stage trial (absorbTermOps tail.2) (absorbTermOps_lab64 tail.2)).res H u
          (base+suffixLen g.later tid3 tid4 tidM)) := by
  unfold B1TowerJnt.jointTowerEndProg
  rw [PProg.res_andThen H u _ _ (suffixLen g.later tid3 tid4 tidM) base
    (B1TowerShape.suffixFixedProg_ptLen L hL cs .jointOpen 21 g.later tid3 tid4 tidM _ _ coins)]
  rw [PProg.res_andThen H u _ _ 2 _ (B1TowerOps.trAbsOpsFixedProg_ptLen L hL .stage _ _ _)]
  rfl

/-- Original compact end call, preserving firstEncodePure and SAME terminal transcript operations. -/
theorem towerBytes_block_end {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid3 tid4 tidM : JTreeId) (g : FirstGeo) (w2 : Committed) (b2 : Batch) (coins : TowerCoins)
    (first : FirstRungP) (trial : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    let tail := (suffixFixedProg L hL cs .blkOpen 21 ZK60.J.Blk.laterV2 tid3 tid4 tidM w2 b2 coins).res H u base
    (B1TowerBlk.blockTowerEndProg L hL cs tid3 tid4 tidM g w2 b2 coins first trial).res H u base =
      (towerBytesBlockPack g first tail.1,
        (trAbsOpsFixedProg L hL .stage trial (absorbTermOps tail.2) (absorbTermOps_lab64 tail.2)).res H u
          (base+suffixLen ZK60.J.Blk.laterV2 tid3 tid4 tidM)) := by
  unfold B1TowerBlk.blockTowerEndProg
  rw [PProg.res_andThen H u _ _ (suffixLen ZK60.J.Blk.laterV2 tid3 tid4 tidM) base
    (B1TowerShape.suffixFixedProg_ptLen L hL cs .blkOpen 21 ZK60.J.Blk.laterV2 tid3 tid4 tidM _ _ coins)]
  rw [PProg.res_andThen H u _ _ 2 _ (B1TowerOps.trAbsOpsFixedProg_ptLen L hL .stage _ _ _)]
  rfl

/-- Both later packets and BASE of the SAME original suffix, with exact native inputs and offsets. -/
noncomputable def towerBytesSuffixAt {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (g : LaterGeo) (tid3 tid4 tidM : JTreeId)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) : LaterTail × Tr :=
  let r2 := (laterRungFixedProg L hL cs tk nttLog ⟨g.w2,g.w3⟩ tid3 w2 b2 coins.secondSwitch).res H u base
  let b3 := base+laterRungLen ⟨g.w2,g.w3⟩ tid3
  let r3 := (laterRungFixedProg L hL cs tk nttLog ⟨g.w3,g.w4⟩ tid4 r2.2.1 r2.2.2 coins.thirdSwitch).res H u b3
  let r4 := (baseLineFixedProg L hL cs tk g.w4 tidM r3.2.1 r3.2.2 coins.base).res H u
    (b3+laterRungLen ⟨g.w3,g.w4⟩ tid4)
  (⟨r2.1,r3.1,r4.1⟩,r4.2)

/-- The existing whole-suffix address theorem is consumed without duplicating its native phase proof. -/
theorem towerBytes_suffix {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (g : LaterGeo) (tid3 tid4 tidM : JTreeId)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (suffixFixedProg L hL cs tk nttLog g tid3 tid4 tidM w2 b2 coins).res H u base =
      towerBytesSuffixAt hL cs tk nttLog g tid3 tid4 tidM w2 b2 coins H u base :=
  ZkSDXRung.zkdxSuffixAddress hL cs tk nttLog g tid3 tid4 tidM w2 b2 coins H u base

/-- Every original paired source opening has the sizes/canonicality demanded by the ORIGINAL first encoder. -/
theorem towerBytes_block_cols {L : ℕ} (hL : 2^20 ≤ L) (g : FirstGeo) (hlog : g.h.codeLog = g.a.codeLog)
    (a h : Committed) (st : RoundState) (odW2 : OracleData) (H : QB L → Dig) (u : ℕ → Dig) (base bA bH : ℕ)
    (hA : OracleWell g.a a.oracle u bA) (hH : OracleWell g.h h.oracle u bH) :
    let cols := ((B1TowerBlk.blockTowerIdxDrawProg L hL g a h st odW2).res H u base).1
    cols.length = g.a.checks ∧ ∀ o ∈ cols,wellSized g.a o.pos o.a = true ∧ wellSized g.h o.pos o.h = true := by
  dsimp only
  generalize hid : (B1TowerBlk.blockTowerIdxDrawProg L hL g a h st odW2).res H u base = out
  obtain ⟨idx,t3,hidx,hcols,_,_⟩ := blockTowerIdxDrawProg_unpack L hL g a h st odW2 H u base (by exact hid)
  have hi := congrArg Prod.fst hidx
  rw [B1PackRes.chIdxFixedProg_res] at hi
  dsimp only at hi
  have hlen : idx.1.length = g.a.checks := by
    rw [← hi]
    exact B1TowerSuffix.decodeChIdx_length _ _ _ (by rw [List.length_map,List.length_range])
  have hposA : ∀ p ∈ idx.1,p < 2^g.a.codeLog := by
    rw [← hi]
    exact B1TowerShape.decodeChIdx_lt g.a.codeLog g.a.checks _
  have hposH : ∀ p ∈ idx.1,p < 2^g.h.codeLog := by rw [hlog]; exact hposA
  obtain ⟨cols,hc,hcl,_,hall⟩ := B1TowerShape.pairOpen_levelsOfV OldCol.mk OldCol.pos (fun _ _ _ => rfl) hA hH idx.1 hposA hposH
  rw [hcols,hc,Option.getD_some]
  refine ⟨hcl.trans hlen,?_⟩
  intro o ho
  obtain ⟨pos,ca,ch,rfl,hpa,hph,hwa,hpatha,hwca,hwh,hpathh,hwch⟩ := hall o ho
  constructor <;> unfold wellSized <;> simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  · exact ⟨⟨hpa,hwa,hpatha⟩,hwca⟩
  · exact ⟨⟨hph,hwh,hpathh⟩,hwch⟩


/-- Native first-fold output rounds always have the ORIGINAL encoder count and canonical words. -/
theorem towerBytes_block_fold {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 : JTreeId) (g : FirstGeo) (source : SourceRows) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    let fw := (B1TowerBlk.blockTowerFoldW2Prog L hL cs tid2 g (ProverBlockTower.unionShape g) source coeff
      target sum eps tr coins).res H u base
    fw.1.1.length = g.k ∧ ∀ w ∈ fw.1.1,canon w.1 = true ∧ canon w.2 = true := by
  dsimp only
  rw [SolB1DTowerProg.towerProg_block_fold]
  have h := B1PackRes.foldRoundsFixedProg_res_shape L hL .blkOpen (ProverBlockTower.unionShape g).rowVars
    (source.u.take g.uWords) eps H u (ProverBlockTower.unionShape g).rowVars
    ⟨[],sum.add (eps.mul target),tr,padded (ProverBlockTower.unionShape g) coeff,padded (ProverBlockTower.unionShape g) source.data,
      source.pads ++ List.replicate ((2^(ProverBlockTower.unionShape g).rowVars-(ProverBlockTower.unionShape g).rows)*
        (ProverBlockTower.unionShape g).pads) Fp2.zero⟩ base
  exact ⟨h.1,h.2.1⟩

/-- ORIGINAL firstEncodePure accepts the actual native fold and paired opening packet.
Every structural guard is proved; no desired encoding equality is an input. -/
theorem towerBytes_block_first {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 : JTreeId) (g : FirstGeo) (hchk : g.a.checks = g.h.checks) (hlog : g.h.codeLog = g.a.codeLog)
    (sizeA sizeH : ℕ) (hlimA : OutWire.jOutColumnsLimit g.a.checks g.a.lanes g.a.codeLog = .ok sizeA)
    (hlimH : OutWire.jOutColumnsLimit g.h.checks g.h.lanes g.h.codeLog = .ok sizeH)
    (a h : Committed) (source : SourceRows) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (hsum : canon sum = true) (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) (bFold bIdx bA bH : ℕ)
    (hA : OracleWell g.a a.oracle u bA) (hH : OracleWell g.h h.oracle u bH) :
    let fw := (B1TowerBlk.blockTowerFoldW2Prog L hL cs tid2 g (ProverBlockTower.unionShape g) source coeff
      target sum eps tr coins).res H u bFold
    let idx := (B1TowerBlk.blockTowerIdxDrawProg L hL g a h fw.1.2 fw.2.2).res H u bIdx
    ∃ bytes,firstEncodePure g ⟨fw.2.2.root,⟨sum,fw.1.1⟩,idx.1⟩ = some bytes ∧
      bytes.length = B1TowerShape.firstWireLen g (idx.1.map OldCol.pos) := by
  have hf := towerBytes_block_fold hL cs tid2 g source coeff target sum eps tr coins H u bFold
  dsimp only at hf ⊢
  generalize hfw : (B1TowerBlk.blockTowerFoldW2Prog L hL cs tid2 g (ProverBlockTower.unionShape g) source coeff
    target sum eps tr coins).res H u bFold = fw at hf ⊢
  have hc := towerBytes_block_cols hL g hlog a h fw.1.2 fw.2.2 H u bIdx bA bH hA hH
  dsimp only at hc
  generalize hid : (B1TowerBlk.blockTowerIdxDrawProg L hL g a h fw.1.2 fw.2.2).res H u bIdx = idx at hc ⊢
  exact B1TowerShape.firstEncodePure_ok_len g sizeA sizeH hchk hlimA hlimH ⟨fw.2.2.root,⟨sum,fw.1.1⟩,idx.1⟩
    hc.1 hf.1 hsum hf.2 hc.2

/-- The ORIGINAL prep mask sum is canonical, even before any acceptance or source premise. -/
theorem towerBytes_prep_sum (g : FirstGeo) (logical : Shp) (a h : Committed) (claims : BlockSrc) (ws : List Fp2) :
    canon (B1TowerBlk.blkPrepTuple g logical a h claims ws).2.2.2 = true := by
  unfold B1TowerBlk.blkPrepTuple
  dsimp only
  unfold maskCubeSum
  exact B1PackRes.fp2_add_canon _ _

/-- Both native compact column packers fit their ORIGINAL public limits. -/
theorem towerBytes_block_limits : ∃ sizeA sizeH,
    OutWire.jOutColumnsLimit ZkSDRead.gB.a.checks ZkSDRead.gB.a.lanes ZkSDRead.gB.a.codeLog = .ok sizeA ∧
    OutWire.jOutColumnsLimit ZkSDRead.gB.h.checks ZkSDRead.gB.h.lanes ZkSDRead.gB.h.codeLog = .ok sizeH := by
  exact ⟨_,_,rfl,rfl⟩

/-- Serialize a joint packet tuple and its original terminal operations at an ABSTRACT suffix value. -/
noncomputable def towerBytesJointFinish {L : ℕ} (hL : 2^20 ≤ L) (first : LaterP) (trial : Tr)
    (tail : LaterTail × Tr) (H : QB L → Dig) (u : ℕ → Dig) (terminalBase : ℕ) : List UInt8 × Tr :=
  (encodeJointTower first tail.1,
    (trAbsOpsFixedProg L hL .stage trial (absorbTermOps tail.2) (absorbTermOps_lab64 tail.2)).res H u terminalBase)

/-- Serialize a compact packet tuple at an abstract suffix, retaining original first-encoder defaults. -/
noncomputable def towerBytesBlockFinish {L : ℕ} (hL : 2^20 ≤ L) (g : FirstGeo) (first : FirstRungP) (trial : Tr)
    (tail : LaterTail × Tr) (H : QB L → Dig) (u : ℕ → Dig) (terminalBase : ℕ) : List UInt8 × Tr :=
  (towerBytesBlockPack g first tail.1,
    (trAbsOpsFixedProg L hL .stage trial (absorbTermOps tail.2) (absorbTermOps_lab64 tail.2)).res H u terminalBase)

/-- Original joint end byte assembly at the SAME complete original suffix. -/
theorem towerBytes_joint_finish {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid3 tid4 tidM : JTreeId) (g : JointGeo) (w2 : Committed) (b2 : Batch) (coins : TowerCoins)
    (first : LaterP) (trial : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (B1TowerJnt.jointTowerEndProg L hL cs tid3 tid4 tidM g w2 b2 coins first trial).res H u base =
      towerBytesJointFinish hL first trial (towerBytesSuffixAt hL cs .jointOpen 21 g.later tid3 tid4 tidM w2 b2 coins H u base)
        H u (base+suffixLen g.later tid3 tid4 tidM) := by
  rw [towerBytes_joint_end,towerBytes_suffix]
  rfl

/-- Original compact end byte assembly at the SAME complete original suffix. -/
theorem towerBytes_block_finish {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid3 tid4 tidM : JTreeId) (g : FirstGeo) (w2 : Committed) (b2 : Batch) (coins : TowerCoins)
    (first : FirstRungP) (trial : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (B1TowerBlk.blockTowerEndProg L hL cs tid3 tid4 tidM g w2 b2 coins first trial).res H u base =
      towerBytesBlockFinish hL g first trial
        (towerBytesSuffixAt hL cs .blkOpen 21 ZK60.J.Blk.laterV2 tid3 tid4 tidM w2 b2 coins H u base)
        H u (base+suffixLen ZK60.J.Blk.laterV2 tid3 tid4 tidM) := by
  rw [towerBytes_block_end,towerBytes_suffix]
  rfl

open private jntPrepTuple jntMakeB2 from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt

/-- Full ORIGINAL joint bytes and transcript from its SAME first packet, later packets and BASE. -/
noncomputable def towerBytesJointAt {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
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
  let first : LaterP := ⟨fw.2.2.root,⟨prep.2.2.2,fw.1.1⟩,idx.1⟩
  towerBytesJointFinish hL first ws.2
    (towerBytesSuffixAt hL cs .jointOpen 21 g.later tid3 tid4 tidM ⟨fw.2.1,fw.2.2⟩
      (jntMakeB2 g prep.1.2 fw.1.2.point ep.1 idx.2) coins H u b4)
    H u (b4+suffixLen g.later tid3 tid4 tidM)


/-- Both original joint parent and suffix cuts assemble the exact emitted bytes. -/
theorem towerBytes_joint_all {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 tid3 tid4 tidM : JTreeId) (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (B1TowerJnt.jointTowerFixedProgGen L hL cs tid2 tid3 tid4 tidM source claims outer coins).res H u base =
      towerBytesJointAt hL cs tid2 tid3 tid4 tidM source claims outer coins H u base := by
  rw [SolB1DPacketsAt.packetsAt_joint_cut]
  unfold SolB1DPacketsAt.packetsAtJointEndAt towerBytesJointAt
  rw [towerBytes_joint_finish]

/-- Full ORIGINAL compact bytes and transcript, including original firstEncodePure refusal/default. -/
noncomputable def towerBytesBlockAt {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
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
  let first : FirstRungP := ⟨fw.2.2.root,⟨prep.2.2.2,fw.1.1⟩,idx.1⟩
  towerBytesBlockFinish hL g first ws.2
    (towerBytesSuffixAt hL cs .blkOpen 21 ZK60.J.Blk.laterV2 tid3 tid4 tidM ⟨fw.2.1,fw.2.2⟩
      (B1TowerBlk.blkMakeB2 g prep.2.1.2 fw.1.2.point ep.1 idx.2) coins H u b4)
    H u (b4+suffixLen ZK60.J.Blk.laterV2 tid3 tid4 tidM)


/-- Both original compact parent and suffix cuts assemble the exact emitted bytes. -/
theorem towerBytes_block_all {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 tid3 tid4 tidM : JTreeId) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (B1TowerBlk.blockTowerFixedProgGen L hL cs tid2 tid3 tid4 tidM a h claims outer coins).res H u base =
      towerBytesBlockAt hL cs tid2 tid3 tid4 tidM a h claims outer coins H u base := by
  rw [SolB1DPacketsAt.packetsAt_block_cut]
  unfold SolB1DPacketsAt.packetsAtBlockEndAt towerBytesBlockAt
  rw [towerBytes_block_finish]

/-- Original native first packet at its actual four-stage prefix, accepted by the ORIGINAL encoder. -/
noncomputable def towerBytesBlockFirstAt {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 : JTreeId) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) : Prop :=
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
  ∃ bytes,firstEncodePure g ⟨fw.2.2.root,⟨prep.2.2.2,fw.1.1⟩,idx.1⟩ = some bytes ∧
    bytes.length = B1TowerShape.firstWireLen g (idx.1.map OldCol.pos)

/-- Every original compact first call satisfies all encoder guards internally from its source opening facts. -/
theorem towerBytes_block_first_call {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 : JTreeId) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base bA bH : ℕ)
    (hA : OracleWell ZkSDRead.gB.a a.oracle u bA) (hH : OracleWell ZkSDRead.gB.h h.oracle u bH) :
    towerBytesBlockFirstAt hL cs tid2 a h claims outer coins H u base := by
  obtain ⟨sizeA,sizeH,hlimA,hlimH⟩ := towerBytes_block_limits
  dsimp only [ZkSDRead.gB] at hlimA hlimH
  unfold towerBytesBlockFirstAt
  dsimp only
  generalize hws : (B1TowerBlk.blockTowerBindProg L hL a.oracle.root h.oracle.root
    (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer).res H u base = ws
  have hsum := towerBytes_prep_sum (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)
    (ProverBlockTower.unionShape (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)) a h claims ws.1
  generalize hprep : B1TowerBlk.blkPrepTuple (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)
    (ProverBlockTower.unionShape (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)) a h claims ws.1 = prep at hsum ⊢
  generalize hep : (B1TowerBlk.blockTowerPrepProg L hL (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)
    a.oracle.root h.oracle.root ws.2 prep.2.1.1 prep.2.2.2).res H u (base+(4+B1TowerBlk.blkTowerClaims)) = ep
  exact towerBytes_block_first hL cs tid2 (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)
    (by decide +kernel) (by decide +kernel) sizeA sizeH hlimA hlimH a h prep.1 prep.2.2.1 prep.2.1.1 prep.2.2.2 ep.1 ep.2
    hsum coins H u (base+(4+B1TowerBlk.blkTowerClaims)+17)
    (base+(4+B1TowerBlk.blkTowerClaims)+17+
      (2*(ProverBlockTower.unionShape (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)).rowVars+
        B1TowerSuffix.treePtLen tid2)) bA bH hA hH


open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (jTreeDepth)

/-- Original source-prefix commitments supply BOTH first-encoder opening facts internally. -/
theorem towerBytes_block_prefix_core {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (tidA tidM tidH tid2 : JTreeId)
    (hDA : B1StageProg.jBlkFirstGeo.a.codeLog = jTreeDepth tidA)
    (hDH : B1StageProg.jBlkFirstGeo.h.codeLog = jTreeDepth tidH)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed) (prefixBase towerBase : ℕ)
    (claims : BlockSrc) (outer : Tr) (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) :
    let am := (B1StageProg.jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u prefixBase
    let hh := (B1StageProg.jBlkDrawHProg L hL cs tidH s k am.2.1.root am.2.2.getRoot am.1).res H u
      (prefixBase+B1StageProg.jBlkCommitAMLen tidA tidM)
    towerBytesBlockFirstAt hL cs tid2 ⟨B1StageProg.blkSrcA (s.middle k),am.2.1⟩
      ⟨B1StageProg.blkSrcH (s.middle k) hh.1,hh.2.1⟩ claims outer coins H u towerBase := by
  have hA := SolB1DFirstBatch.firstBatch_prefix_A_oracle hL cs tidA tidM hDA C s k before H u prefixBase
  dsimp only
  generalize ham : (B1StageProg.jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u prefixBase = am at hA ⊢
  have hH := SolB1DFirstBatch.firstBatch_prefix_H_oracle hL cs tidH hDH s k am.2.1.root am.2.2.getRoot am.1 H u
    (prefixBase+B1StageProg.jBlkCommitAMLen tidA tidM)
  generalize hhh : (B1StageProg.jBlkDrawHProg L hL cs tidH s k am.2.1.root am.2.2.getRoot am.1).res H u
    (prefixBase+B1StageProg.jBlkCommitAMLen tidA tidM) = hh at hH ⊢
  exact towerBytes_block_first_call hL cs tid2 ⟨B1StageProg.blkSrcA (s.middle k),am.2.1⟩
    ⟨B1StageProg.blkSrcH (s.middle k) hh.1,hh.2.1⟩ claims outer coins H u towerBase
    (prefixBase+2) (prefixBase+B1StageProg.jBlkCommitAMLen tidA tidM+7+3) hA hH

/-- ORIGINAL firstEncodePure accepts the SAME actual first packet at every installed block prefix. -/
noncomputable def towerBytesBlockPrefixFirst {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (prefixBase towerBase : ℕ) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) : Prop :=
  let am := (B1StageProg.jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))) C s k before).res H u prefixBase
  let hh := (B1StageProg.jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res H u
    (prefixBase+B1StageProg.jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))))
  towerBytesBlockFirstAt hL cs (.inr (.blkW2 k)) ⟨B1StageProg.blkSrcA (s.middle k),am.2.1⟩
    ⟨B1StageProg.blkSrcH (s.middle k) hh.1,hh.2.1⟩ claims outer coins H u towerBase

/-- Every installed prefix and original native first call discharge the encoder's guards, for all original metadata. -/
theorem towerBytes_block_prefix {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (prefixBase towerBase : ℕ) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) :
    towerBytesBlockPrefixFirst hL cs k C s before prefixBase towerBase claims outer coins H u :=
  towerBytes_block_prefix_core hL cs k (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))) (.inr (.blkH k))
    (.inr (.blkW2 k)) (SolB1DFirstBatch.firstBatch_block_depth k).1 (SolB1DFirstBatch.firstBatch_block_depth k).2
    C s before prefixBase towerBase claims outer coins H u

/-- Original byte assembly for every installed joint and compact call; no source/packet equation is supplied. -/
noncomputable def towerBytesNativeAt {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB) : Prop :=
  (∀ (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ),
    (B1TowerJnt.jointTowerFixedProg L hL cs source claims outer coins).res H u base =
      towerBytesJointAt hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) source claims outer coins H u base) ∧
  (∀ (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ),
    (B1TowerBlk.blockTowerFixedProg L hL cs k a h claims outer coins).res H u base =
      towerBytesBlockAt hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) a h claims outer coins H u base)

/-- Generic original program byte assembly applies to both actual installed wrappers. -/
theorem towerBytes_native {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB) : towerBytesNativeAt hL cs :=
  ⟨fun _ _ _ _ _ _ _ => towerBytes_joint_all hL cs _ _ _ _ _ _ _ _ _ _ _,
    fun _ _ _ _ _ _ _ _ _ => towerBytes_block_all hL cs _ _ _ _ _ _ _ _ _ _ _ _⟩

/-- Adding only one extra round refuses at the ORIGINAL first guard, for every initially correct round count. -/
theorem towerBytes_failure (g : FirstGeo) (p : FirstRungP) (hlen : p.fold.rounds.length = g.k) :
    firstEncodePure g {p with fold := {p.fold with rounds := p.fold.rounds ++ [(Fp2.zero,Fp2.zero)]}} = none := by
  have hbad : ¬ (g.a.checks = g.h.checks ∧ p.cols.length = g.a.checks ∧
      (p.fold.rounds ++ [(Fp2.zero,Fp2.zero)]).length = g.k) := by
    simp only [List.length_append,List.length_cons,List.length_nil,hlen]
    omega
  unfold firstEncodePure
  simp only [hbad,guard,↓reduceIte]
  rfl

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



/-- SAME accepted native packets and their complete original byte assembly; first-encoder success is internal. -/
noncomputable def towerBytesReady (e : SolB1DGlobalParts.Ends) : Prop :=
  SolB1DPacketsAt.packetsAtReady B hdom hsh hx0 hPins W v vd y cs e ∧
  towerBytesNativeAt hL cs ∧
  ∀ (k : Fin ZK60.J.blocks) (C : NativeConfig) (before : WireRun.RunState Committed) (prefixBase : ℕ)
      (claims : BlockSrc) (outer : Tr),
    towerBytesBlockPrefixFirst hL cs k C
      (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs) before prefixBase (ZkSDRead.blkBase k)
      claims outer ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k).tower
      (fun _ => zeroDig) (extend (vJ B W v))

include ha in
/-- The original accepted branch supplies all packets, full native byte equations and all26 native first encoders. -/
theorem towerBytes_ready :
    ∃ e : SolB1DGlobalParts.Ends,
      SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
        (fun _ => zeroDig) (extend (vJ B W v)) e ∧ towerBytesReady B hdom hsh hx0 hPins W v vd y cs e := by
  obtain ⟨e,he,hp⟩ := SolB1DPacketsAt.packetsAt_ready B hdom hsh hx0 hPins W v vd ha y cs
  exact ⟨e,he,hp,towerBytes_native hL cs,fun k C before prefixBase claims outer =>
    towerBytes_block_prefix hL cs k C _ before prefixBase (ZkSDRead.blkBase k) claims outer _ _ _⟩

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL accepting deployed vectors realize complete ORIGINAL byte assembly and successful ORIGINAL first encoding.
The original extra-round refusal is inside this component specification; final Dp is separate. -/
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
        towerBytesReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
    ∀ p : FirstRungP,p.fold.rounds.length = ZkSDRead.gB.k →
      firstEncodePure ZkSDRead.gB {p with fold := {p.fold with rounds := p.fold.rounds ++ [(Fp2.zero,Fp2.zero)]}} = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_,towerBytes_failure ZkSDRead.gB⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd y cs => towerBytes_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs⟩

/-- The same extra-round change refused by ORIGINAL firstEncodePure is included in the real-run specification. -/
theorem nonVacuity_discriminates (p : FirstRungP) (hlen : p.fold.rounds.length = ZkSDRead.gB.k) :
    firstEncodePure ZkSDRead.gB {p with fold := {p.fold with rounds := p.fold.rounds ++ [(Fp2.zero,Fp2.zero)]}} = none :=
  towerBytes_failure ZkSDRead.gB p hlen

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBytes
