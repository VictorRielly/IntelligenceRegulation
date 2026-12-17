/-
Original full FIRST tower packets from current retained views.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DColView
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXEnd2

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstPacket

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield ZK60.ZKHonest
open ZK60.Lib.SegmentRun.JHonest
open ProverTower (Committed TowerCoins)
open ProverCommit (SourceRows OracleData)
open ProverFold (RoundState maskCubeSum)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (merkleLevelsToArrays)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofRetainedL1 proofCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstFold (firstFoldJointView firstFoldBlockView)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DColView (colViewJointFirst colViewBlockFirst)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (gB)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open private jntPrepTuple jntMakeB2 from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- The original joint first record at its original bind/prep/fold/index calls.
The supplied target/sum/trial are the original metadata when instantiated at the enclosing native head. -/
noncomputable def firstPacketJointRead {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (target sum : Fp2) (trial : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) : LaterP :=
  let g := OutWire.shield3bOutJointGeo
  let ws := (B1TowerJnt.jointTowerBindProg L hL source.oracle.root claims outer).res H u base
  let prep := jntPrepTuple g source claims ws.1
  let ep := (B1TowerJnt.jointTowerPrepProg L hL g source.oracle.root trial target sum).res H u
    (base+(B1TowerJnt.jointOuterAbsLen+ZK60.J.sites))
  let fw := (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) g source prep.2.1
    (source.source.u.take g.src.maskWords) target sum ep.1 ep.2 coins).res H u (ZkSDRead.jointFirstFold base)
  let idx := (B1TowerJnt.jointTowerIdxDrawProg L hL g source fw.1.2 fw.2.2).res H u
    (ZkSDRead.jointFirstFold base+2*ZkSDRead.gJ.rowVars+B1TowerSuffix.treePtLen (.inr .jointW2))
  ⟨fw.2.2.root,⟨maskCubeSum g.src.rowVars (source.source.u.take g.src.maskWords),fw.1.1⟩,idx.1⟩

/-- Original compact first record on its SAME source/bind/prep/fold/index inputs and metadata. -/
noncomputable def firstPacketBlockRead {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (target sum : Fp2) (trial : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) : FirstRungP :=
  let ws := (B1TowerBlk.blockTowerBindProg L hL a.oracle.root h.oracle.root
    (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer).res H u base
  let prep := B1TowerBlk.blkPrepTuple gB (ProverBlockTower.unionShape gB) a h claims ws.1
  let ep := (B1TowerBlk.blockTowerPrepProg L hL gB a.oracle.root h.oracle.root trial target sum).res H u
    (base+(4+B1TowerBlk.blkTowerClaims))
  let fw := (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) gB (ProverBlockTower.unionShape gB)
    prep.1 prep.2.2.1 target sum ep.1 ep.2 coins).res H u (ZkSDRead.blkFirstFold base)
  let idx := (B1TowerBlk.blockTowerIdxDrawProg L hL gB a h fw.1.2 fw.2.2).res H u
    (ZkSDRead.blkFirstFold base+2*gB.k+B1TowerSuffix.treePtLen (.inr (.blkW2 k)))
  ⟨fw.2.2.root,⟨maskCubeSum (ProverBlockTower.unionShape gB).rowVars (prep.1.u.take gB.uWords),fw.1.1⟩,idx.1⟩

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBytes (towerBytesSuffixAt)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (suffixLen)

/-- Original first packet and SAME original tail/transcript continuation data; no proof fields. -/
structure FirstPacketParts (α : Type) where
  first : α
  trial : Tr
  tail : LaterTail × Tr
  terminalBase : ℕ

noncomputable def firstPacketJointParts {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 tid3 tid4 tidM : JTreeId) (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) : FirstPacketParts LaterP :=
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
  FirstPacketParts.mk first ws.2
    (towerBytesSuffixAt hL cs .jointOpen 21 g.later tid3 tid4 tidM ⟨fw.2.1,fw.2.2⟩
      (jntMakeB2 g prep.1.2 fw.1.2.point ep.1 idx.2) coins H u b4)
    (b4+suffixLen g.later tid3 tid4 tidM)

noncomputable def firstPacketBlockParts {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 tid3 tid4 tidM : JTreeId) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) : FirstPacketParts FirstRungP :=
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
  FirstPacketParts.mk first ws.2
    (towerBytesSuffixAt hL cs .blkOpen 21 ZK60.J.Blk.laterV2 tid3 tid4 tidM ⟨fw.2.1,fw.2.2⟩
      (B1TowerBlk.blkMakeB2 g prep.2.1.2 fw.1.2.point ep.1 idx.2) coins H u b4)
    (b4+suffixLen ZK60.J.Blk.laterV2 tid3 tid4 tidM)

/-- Original joint encoding after replacing ONLY the first packet; native continuation is kept explicit. -/
noncomputable def firstPacketJointFinish {L : ℕ} (hL : 2^20 ≤ L) (p : FirstPacketParts LaterP)
    (first : LaterP) (H : QB L → Dig) (u : ℕ → Dig) : List UInt8 × Tr :=
  SolB1DTowerBytes.towerBytesJointFinish hL first p.trial p.tail H u p.terminalBase

/-- Original compact encoding, including the original firstEncodePure refusal/default, with explicit continuation. -/
noncomputable def firstPacketBlockFinish {L : ℕ} (hL : 2^20 ≤ L) (p : FirstPacketParts FirstRungP)
    (first : FirstRungP) (H : QB L → Dig) (u : ℕ → Dig) : List UInt8 × Tr :=
  SolB1DTowerBytes.towerBytesBlockFinish hL (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)
    first p.trial p.tail H u p.terminalBase

/-- The WHOLE original joint call uses the SAME original first and continuation, at generic native inputs. -/
theorem firstPacket_joint_cut {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    let p := firstPacketJointParts hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) source claims outer coins H u base
    (B1TowerJnt.jointTowerFixedProg L hL cs source claims outer coins).res H u base =
      firstPacketJointFinish hL p p.first H u := by
  rw [(SolB1DTowerBytes.towerBytes_native hL cs).1 source claims outer coins H u base]
  rfl

/-- The WHOLE original compact call uses the SAME first/continuation and ORIGINAL encoder behavior. -/
theorem firstPacket_block_cut {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    let p := firstPacketBlockParts hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) a h claims outer coins H u base
    (B1TowerBlk.blockTowerFixedProg L hL cs k a h claims outer coins).res H u base =
      firstPacketBlockFinish hL p p.first H u := by
  rw [(SolB1DTowerBytes.towerBytes_native hL cs).2 k a h claims outer coins H u base]
  unfold firstPacketBlockFinish firstPacketBlockParts SolB1DTowerBytes.towerBytesBlockAt
  dsimp only

/-- SAME logical first fold round count, before any concrete source or config is present. -/
theorem firstPacket_block_rows (G : FirstGeo) : (ProverBlockTower.unionShape G).rowVars = G.k := rfl

/-- The logical block source shape in the exact spelling used by the full packet. -/
theorem firstPacket_block_shape : IdealL1DrawsBridge.jBlockSrcShp = ProverBlockTower.unionShape gB := rfl

/-- The original joint preprocessing keeps the source mask words verbatim. -/
theorem firstPacket_joint_u (G : JointGeo) (source : Committed) (claims : List SiteJ) (ws : List Fp2) :
    (jntPrepTuple G source claims ws).2.2.1 = source.source.u.take G.src.maskWords := rfl

/-- Original first mask sum, before concrete claims or tower results enter a unification. -/
theorem firstPacket_joint_sum (G : JointGeo) (source : Committed) (claims : List SiteJ) (ws : List Fp2) :
    (jntPrepTuple G source claims ws).2.2.2 = maskCubeSum G.src.rowVars (source.source.u.take G.src.maskWords) := rfl

/-- The compact preprocessing mask sum uses the SAME union source. -/
theorem firstPacket_block_sum (G : FirstGeo) (a h : Committed) (claims : BlockSrc) (ws : List Fp2) :
    (B1TowerBlk.blkPrepTuple G (ProverBlockTower.unionShape G) a h claims ws).2.2.2 =
      maskCubeSum (ProverBlockTower.unionShape G).rowVars
        ((B1TowerBlk.blkPrepTuple G (ProverBlockTower.unionShape G) a h claims ws).1.u.take G.uWords) := rfl

/-- Native first joint record is the original read record at its OWN target, sum and transcript. -/
theorem firstPacket_joint_parts_read {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    let ws := (B1TowerJnt.jointTowerBindProg L hL source.oracle.root claims outer).res H u base
    let prep := jntPrepTuple OutWire.shield3bOutJointGeo source claims ws.1
    (firstPacketJointParts hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
      source claims outer coins H u base).first =
      firstPacketJointRead hL cs source claims outer coins prep.1.1 prep.2.2.2 ws.2 H u base := by
  unfold firstPacketJointParts firstPacketJointRead
  dsimp only
  simp only [ZkSDRead.jointFirstFold,ZkSDRead.gJ,Nat.add_assoc]
  generalize (B1TowerJnt.jointTowerBindProg L hL source.oracle.root claims outer).res H u base = ws
  have hu := firstPacket_joint_u OutWire.shield3bOutJointGeo source claims ws.1
  have hs := firstPacket_joint_sum OutWire.shield3bOutJointGeo source claims ws.1
  generalize jntPrepTuple OutWire.shield3bOutJointGeo source claims ws.1 = prep at hu hs ⊢
  rw [hu]
  generalize (B1TowerJnt.jointTowerPrepProg L hL OutWire.shield3bOutJointGeo source.oracle.root
    ws.2 prep.1.1 prep.2.2.2).res H u (base+(B1TowerJnt.jointOuterAbsLen+ZK60.J.sites)) = ep
  generalize (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo source prep.2.1
    (source.source.u.take OutWire.shield3bOutJointGeo.src.maskWords) prep.1.1 prep.2.2.2 ep.1 ep.2 coins).res H u
    (base+(B1TowerJnt.jointOuterAbsLen+(ZK60.J.sites+10))) = fw
  rw [hs]


/-- Native compact first record is the original read record at its OWN metadata; no binder transcript is replaced. -/
theorem firstPacket_block_parts_read {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    let ws := (B1TowerBlk.blockTowerBindProg L hL a.oracle.root h.oracle.root
      (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer).res H u base
    let prep := B1TowerBlk.blkPrepTuple gB (ProverBlockTower.unionShape gB) a h claims ws.1
    (firstPacketBlockParts hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
      a h claims outer coins H u base).first =
      firstPacketBlockRead hL cs k a h claims outer coins prep.2.1.1 prep.2.2.2 ws.2 H u base := by
  unfold firstPacketBlockParts firstPacketBlockRead
  dsimp only
  rw [← ZkSDXEnd2.zkdxEnd_gB]
  simp only [ZkSDRead.blkFirstFold,firstPacket_block_rows,Nat.add_assoc]
  generalize (B1TowerBlk.blockTowerBindProg L hL a.oracle.root h.oracle.root
    (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer).res H u base = ws
  have hs := firstPacket_block_sum gB a h claims ws.1
  generalize B1TowerBlk.blkPrepTuple gB (ProverBlockTower.unionShape gB) a h claims ws.1 = prep at hs ⊢
  generalize (B1TowerBlk.blockTowerPrepProg L hL gB a.oracle.root h.oracle.root ws.2 prep.2.1.1 prep.2.2.2).res
    H u (base+(4+B1TowerBlk.blkTowerClaims)) = ep
  generalize (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) gB (ProverBlockTower.unionShape gB)
    prep.1 prep.2.2.1 prep.2.1.1 prep.2.2.2 ep.1 ep.2 coins).res H u (base+(4+(B1TowerBlk.blkTowerClaims+17))) = fw
  rw [firstPacket_block_rows] at hs
  rw [hs]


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

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)
  (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (jJointSrcShp)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (merkleLevelsToArrays)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (jTreeDepth)

/-- Complete joint FIRST packet, using ONLY CURRENT retained fields and original public cache/salts. -/
noncomputable def firstPacketJoint (x1 : proofRetainedL1 B hdom hsh hx0 W v) (salt : ℕ → Dig) : LaterP :=
  let u := extend (vJ B W v)
  ⟨(levelsOfV u (jTreeDepth (.inr .jointW2))
      (ZkSDRead.jointFirstFold ZkSDRead.jointBase+2*ZkSDRead.gJ.rowVars)).getRoot,
    firstFoldJointView x1,
    colViewJointFirst B hdom hsh hx0 W v x1
      (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr .jointSrc)) B1RunProg.jSrcBase)) salt⟩

/-- Complete compact FIRST packet, using ONLY CURRENT retained fields and original public metadata. -/
noncomputable def firstPacketBlock (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks)
    (saltA saltH : ℕ → Dig) : FirstRungP :=
  let u := extend (vJ B W v)
  let base := B1RunProg.jBlkBase+B1StageProg.jBlkLen*k.val
  ⟨(levelsOfV u (jTreeDepth (.inr (.blkW2 k))) (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k)+2*gB.k)).getRoot,
    firstFoldBlockView x1 k,
    colViewBlockFirst B hdom hsh hx0 W v x1 k
      (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkA k))) (base+2)))
      (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkH k)))
        (base+B1StageProg.jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k)))+7+3))) saltA saltH⟩

/-- The SAME accepted original joint source, output claims/outer and native first calls. -/
noncomputable def firstPacketJointAt (e : Ends) (target sum : Fp2) (trial : Tr) : Prop :=
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let before := e.stages.block.1
  let eo := SolB1DStageCuts.outEndAt hL cs (ZkSD2IncF.incCfg cfg vd) s before
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u B1ShapeIndep.jOutOpenBase
  firstPacketJointRead hL cs before.owner.sourceSeal.source eo.claims eo.mah.2 s.joint.switch target sum trial
    (fun _ => zeroDig) u ZkSDRead.jointBase =
    firstPacketJoint B hdom hsh hx0 W v
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      s.joint.sourceSalt

include ha in
/-- The ENTIRE original first joint record is reconstructed at CURRENT retained fields, for all original metadata. -/
theorem firstPacket_joint_at (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (target sum : Fp2) (trial : Tr) :
    firstPacketJointAt B hdom hsh hx0 hPins W v vd y cs e target sum trial := by
  have hf := SolB1DFirstFold.firstFold_joint_at B hdom hsh hx0 hPins W v vd ha y cs e he target sum trial
  unfold SolB1DFirstFold.firstFoldJointAtOk SolB1DFirstFold.firstFoldJointReadOk at hf
  unfold firstPacketJointAt firstPacketJointRead firstPacketJoint
  dsimp only at hf ⊢
  generalize heo : SolB1DStageCuts.outEndAt hL cs (ZkSD2IncF.incCfg cfg vd)
    (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) e.stages.block.1
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) (extend (vJ B W v))
    B1ShapeIndep.jOutOpenBase = eo at hf ⊢
  generalize hws : (B1TowerJnt.jointTowerBindProg L hL e.stages.block.1.owner.sourceSeal.source.oracle.root
    eo.claims eo.mah.2).res (fun _ => zeroDig) (extend (vJ B W v)) ZkSDRead.jointBase = ws at hf ⊢
  generalize hprep : jntPrepTuple OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source eo.claims ws.1 = prep at hf ⊢
  generalize hep : (B1TowerJnt.jointTowerPrepProg L hL OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source.oracle.root
    trial target sum).res (fun _ => zeroDig) (extend (vJ B W v))
    (ZkSDRead.jointBase+(B1TowerJnt.jointOuterAbsLen+ZK60.J.sites)) = ep at hf ⊢
  have hr := ZkSDXCol2.zkdxCol_joint_w2_root hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo
    e.stages.block.1.owner.sourceSeal.source prep.2.1
    (e.stages.block.1.owner.sourceSeal.source.source.u.take OutWire.shield3bOutJointGeo.src.maskWords)
    target sum ep.1 ep.2 (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).joint.switch
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.jointFirstFold ZkSDRead.jointBase)
  generalize hfw : (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo
    e.stages.block.1.owner.sourceSeal.source prep.2.1
    (e.stages.block.1.owner.sourceSeal.source.source.u.take OutWire.shield3bOutJointGeo.src.maskWords)
    target sum ep.1 ep.2 (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).joint.switch).res
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.jointFirstFold ZkSDRead.jointBase) = fw at hf hr ⊢
  have hc := SolB1DColView.colView_joint_first B hdom hsh hx0 hPins W v vd ha y cs e he fw.1.2 fw.2.2
  generalize hidx : (B1TowerJnt.jointTowerIdxDrawProg L hL OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source
    fw.1.2 fw.2.2).res (fun _ => zeroDig) (extend (vJ B W v))
    (ZkSDRead.jointFirstFold ZkSDRead.jointBase+2*ZkSDRead.gJ.rowVars+B1TowerSuffix.treePtLen (.inr .jointW2)) = idx at hc ⊢
  rw [hr,hf,hc]
  dsimp only [ZkSDRead.gJ]

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt (ClaimsSourceData claimsRetainedSource)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (blkSrcA blkSrcH)

/-- SAME original compact first-fold projection at the ACTUAL source getter's returned data.
The named parser-success input is discharged from ClaimsPin at the final same-run consumer. -/
noncomputable def firstPacketBlockFold (k : Fin ZK60.J.blocks) (data : ClaimsSourceData) (odA odH : OracleData)
    (outer : Tr) (target sum : Fp2) (trial : Tr) : Prop :=
  let u := extend (vJ B W v)
  let ms := (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k
  let a : Committed := ⟨blkSrcA ms,odA⟩
  let h : Committed := ⟨blkSrcH ms (ZkSDBDat.blkBgaAt u k),odH⟩
  let ws := ((B1TowerBlk.blockTowerBindProg L hL a.oracle.root h.oracle.root
    (data.1.a.map Prod.snd) (data.1.h.map Prod.snd) outer).res (fun _ => zeroDig) u (ZkSDRead.blkBase k)).1
  let prep := B1TowerBlk.blkPrepTuple gB (ProverBlockTower.unionShape gB) a h data.1 ws
  SolB1DFirstFold.firstFoldBlockReadOk hL cs k prep.1 ms.tower prep.2.2.1 a.oracle.root h.oracle.root
    target sum trial u (firstFoldBlockView
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)) k)

include ha in
/-- Existing complete first-fold reconstruction is transported to THIS exact successful native source data. -/
theorem firstPacket_block_fold (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) (data : ClaimsSourceData)
    (hs : let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
          let x2 := (ZkSD2Asm.d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y
            (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
          claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data)
    (odA odH : OracleData) (outer : Tr) (target sum : Fp2) (trial : Tr) :
    firstPacketBlockFold B hdom hsh hx0 hPins W v vd y cs k data odA odH outer target sum trial := by
  have hf := SolB1DFirstFold.firstFold_block_at B hdom hsh hx0 hPins W v vd ha y cs e he k odA odH outer target sum trial
  unfold SolB1DFirstFold.firstFoldBlockAtOk at hf
  dsimp only at hf
  obtain ⟨d,hd,hf⟩ := hf
  have heq : d = data := Option.some.inj (hd.symm.trans hs)
  subst d
  unfold firstPacketBlockFold
  dsimp only
  rw [SolB1DClaimsWeights.claims_weights_bind_draws]
  rw [SolB1DClaimsWeights.claims_weights_bind_draws] at hf
  exact hf

open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkCommitAMProg jBlkCommitAMLen jBlkDrawHProg jBlkLen)

/-- ENTIRE original compact first record at its SAME installed A/M/H prefix and actual source data. -/
noncomputable def firstPacketBlockCore (k : Fin ZK60.J.blocks) (C : NativeConfig)
    (before : WireRun.RunState Committed) (data : ClaimsSourceData)
    (outer : Tr) (target sum : Fp2) (trial : Tr) : Prop :=
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let u := extend (vJ B W v)
  let base := B1RunProg.jBlkBase+jBlkLen*k.val
  let am := (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) C s k before).res
    (fun _ => zeroDig) u base
  let hh := (jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res (fun _ => zeroDig) u
    (base+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k))))
  firstPacketBlockRead hL cs k ⟨blkSrcA (s.middle k),am.2.1⟩ ⟨blkSrcH (s.middle k) hh.1,hh.2.1⟩ data.1 outer
    (s.middle k).tower target sum trial (fun _ => zeroDig) u (ZkSDRead.blkBase k) =
    firstPacketBlock B hdom hsh hx0 W v
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)) k
      (s.middle k).aSalt (s.middle k).hSalt

/-- First query positions depend on their original fixed public cache, not on batching claim terms. -/
theorem firstPacket_block_pos (k : Fin ZK60.J.blocks) (t : Fin firstRungV2.checks) :
    ((ZkSDRead.blkDrawsAt k (extend (vJ B W v)) (ZkSDRead.blkBase k) [] []).first.s t).val =
      (((towSideAt B hdom hsh hx0).bdOf W v k).first.s t).val := by
  rw [ZkSDTowAt.towSideAt_bdOf]
  rfl

include ha in
/-- Original paired columns with prefix results passed as DATA and their original computation equations.
The installed packet consumer constructs both equations; no native-program rewrite is needed. -/
theorem firstPacket_block_cols (k : Fin ZK60.J.blocks) (C : NativeConfig) (before : WireRun.RunState Committed)
    (am : Tr × OracleData × MerkleLevels (jTreeDepth (.inl (.segM (blkSeg k)))))
    (ham : am = (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) C
      (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) k before).res (fun _ => zeroDig)
        (extend (vJ B W v)) (B1RunProg.jBlkBase+jBlkLen*k.val))
    (hh : (Fp2 × Fp2 × Fp2) × OracleData × Tr)
    (hhh : hh = (jBlkDrawHProg L hL cs (.inr (.blkH k))
      (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) k am.2.1.root am.2.2.getRoot am.1).res
      (fun _ => zeroDig) (extend (vJ B W v))
      (B1RunProg.jBlkBase+jBlkLen*k.val+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k)))))
    (st : RoundState) (odW2 : OracleData) :
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    let u := extend (vJ B W v)
    let base := B1RunProg.jBlkBase+jBlkLen*k.val
    ((B1TowerBlk.blockTowerIdxDrawProg L hL gB ⟨blkSrcA (s.middle k),am.2.1⟩
      ⟨blkSrcH (s.middle k) hh.1,hh.2.1⟩ st odW2).res (fun _ => zeroDig) u
      (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k)+2*gB.k+B1TowerSuffix.treePtLen (.inr (.blkW2 k)))).1 =
      colViewBlockFirst B hdom hsh hx0 W v
        (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)) k
        (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkA k))) (base+2)))
        (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkH k)))
          (base+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k)))+7+3))) (s.middle k).aSalt (s.middle k).hSalt := by
  intro s u base
  have hi := B1ShapeIndep.dSampleStatic_invariants L hL R hR hW hIn hOut cfg dBase (asAdm y) cs
  have hc := ZkSDXCol2.zkdxColBlockFirstCore (hL:=hL) cs s k (hi.blkSrcAOk k) (hi.blkSrcHOk k) C before base
    (base+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k)))) st odW2 (fun _ => zeroDig) u [] [] am ham hh hhh
  have hb0 : hh.1 = ZkSD2BlkG.blkBgaU u k := (congrArg Prod.fst hhh).trans
    (ZkSD2Stg.jBlkDrawHProg_res_bga hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) s k
      am.2.1.root am.2.2.getRoot am.1 (fun _ => zeroDig) u base)
  have hb := hb0.trans (SolB1DBlockSource.blockSource_bga u k)
  rw [hb] at hc ⊢
  exact hc.trans (SolB1DColView.colView_block_read B hdom hsh hx0 hPins W v vd ha y cs k
    (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkA k))) (base+2)))
    (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkH k)))
      (base+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k)))+7+3))))

include ha in
/-- The COMPLETE compact first packet at THIS original source output; all prefix, root, fold and column laws internal. -/
theorem firstPacket_block_core_data (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) (C : NativeConfig)
    (before : WireRun.RunState Committed)
    (am : Tr × OracleData × MerkleLevels (jTreeDepth (.inl (.segM (blkSeg k)))))
    (ham : am = (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) C
      (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) k before).res (fun _ => zeroDig)
        (extend (vJ B W v)) (B1RunProg.jBlkBase+jBlkLen*k.val))
    (hh : (Fp2 × Fp2 × Fp2) × OracleData × Tr)
    (hhh : hh = (jBlkDrawHProg L hL cs (.inr (.blkH k))
      (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) k am.2.1.root am.2.2.getRoot am.1).res
      (fun _ => zeroDig) (extend (vJ B W v))
      (B1RunProg.jBlkBase+jBlkLen*k.val+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k)))))
    (data : ClaimsSourceData)
    (hs : let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
          let x2 := (ZkSD2Asm.d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y
            (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
          claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data)
    (outer : Tr) (target sum : Fp2) (trial : Tr) :
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    let u := extend (vJ B W v)
    firstPacketBlockRead hL cs k ⟨blkSrcA (s.middle k),am.2.1⟩ ⟨blkSrcH (s.middle k) hh.1,hh.2.1⟩ data.1 outer
      (s.middle k).tower target sum trial (fun _ => zeroDig) u (ZkSDRead.blkBase k) =
      firstPacketBlock B hdom hsh hx0 W v
        (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)) k
        (s.middle k).aSalt (s.middle k).hSalt := by
  intro s u
  let base := B1RunProg.jBlkBase+jBlkLen*k.val
  have hb0 : hh.1 = ZkSD2BlkG.blkBgaU u k := (congrArg Prod.fst hhh).trans
    (ZkSD2Stg.jBlkDrawHProg_res_bga hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) s k
      am.2.1.root am.2.2.getRoot am.1 (fun _ => zeroDig) u base)
  have hb := hb0.trans (SolB1DBlockSource.blockSource_bga u k)
  rw [hb]
  have hf := firstPacket_block_fold B hdom hsh hx0 hPins W v vd ha y cs e he k data hs am.2.1 hh.2.1 outer target sum trial
  unfold firstPacketBlockFold SolB1DFirstFold.firstFoldBlockReadOk at hf
  rw [firstPacket_block_shape] at hf
  unfold firstPacketBlockRead firstPacketBlock
  dsimp only at hf ⊢
  generalize hws : (B1TowerBlk.blockTowerBindProg L hL am.2.1.root hh.2.1.root
    (data.1.a.map Prod.snd) (data.1.h.map Prod.snd) outer).res (fun _ => zeroDig) u (ZkSDRead.blkBase k) = ws at hf ⊢
  generalize hprep : B1TowerBlk.blkPrepTuple gB (ProverBlockTower.unionShape gB)
    ⟨blkSrcA (s.middle k),am.2.1⟩ ⟨blkSrcH (s.middle k) (ZkSDBDat.blkBgaAt u k),hh.2.1⟩ data.1 ws.1 = prep at hf ⊢
  generalize hep : (B1TowerBlk.blockTowerPrepProg L hL gB am.2.1.root hh.2.1.root trial target sum).res
    (fun _ => zeroDig) u (ZkSDRead.blkBase k+(4+B1TowerBlk.blkTowerClaims)) = ep at hf ⊢
  have hr := ZkSDXCol2.zkdxCol_block_w2_root hL cs (.inr (.blkW2 k)) gB (ProverBlockTower.unionShape gB)
    prep.1 prep.2.2.1 target sum ep.1 ep.2 (s.middle k).tower (fun _ => zeroDig) u (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k))
  rw [firstPacket_block_rows] at hr
  generalize hfw : (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) gB (ProverBlockTower.unionShape gB)
    prep.1 prep.2.2.1 target sum ep.1 ep.2 (s.middle k).tower).res (fun _ => zeroDig) u
    (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k)) = fw at hf hr ⊢
  have hc := firstPacket_block_cols B hdom hsh hx0 hPins W v vd ha y cs k C before am ham hh hhh fw.1.2 fw.2.2
  rw [hb] at hc
  dsimp only at hc
  generalize hidx : (B1TowerBlk.blockTowerIdxDrawProg L hL gB
    ⟨blkSrcA (s.middle k),am.2.1⟩ ⟨blkSrcH (s.middle k) (ZkSDBDat.blkBgaAt u k),hh.2.1⟩ fw.1.2 fw.2.2).res
    (fun _ => zeroDig) u (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k)+2*gB.k+B1TowerSuffix.treePtLen (.inr (.blkW2 k))) = idx
  have hcol := (congrArg Prod.fst hidx).symm.trans hc
  rw [hr,hf]
  exact congrArg (FirstRungP.mk _ _) hcol

include ha in
/-- The COMPLETE compact first packet at THIS original source output; all prefix, root, fold and column laws internal. -/
theorem firstPacket_block_core (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) (C : NativeConfig)
    (before : WireRun.RunState Committed) (data : ClaimsSourceData)
    (hs : let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
          let x2 := (ZkSD2Asm.d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y
            (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
          claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data)
    (outer : Tr) (target sum : Fp2) (trial : Tr) :
    firstPacketBlockCore B hdom hsh hx0 hPins W v vd y cs k C before data outer target sum trial := by
  unfold firstPacketBlockCore
  dsimp only
  exact firstPacket_block_core_data B hdom hsh hx0 hPins W v vd ha y cs e he k C before
    _ rfl _ rfl data hs outer target sum trial

/-- Complete native joint first record AND original whole encoding with that CURRENT first.
The original native tail and terminal transcript stay explicit. -/
noncomputable def firstPacketJointCurrentAt (e : Ends) : Prop :=
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let before := e.stages.block.1
  let eo := SolB1DStageCuts.outEndAt hL cs (ZkSD2IncF.incCfg cfg vd) s before
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u B1ShapeIndep.jOutOpenBase
  let p := firstPacketJointParts hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
    before.owner.sourceSeal.source eo.claims eo.mah.2 s.joint.switch (fun _ => zeroDig) u ZkSDRead.jointBase
  let expected := firstPacketJoint B hdom hsh hx0 W v
    (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
    s.joint.sourceSalt
  p.first = expected ∧
    (B1TowerJnt.jointTowerFixedProg L hL cs before.owner.sourceSeal.source eo.claims eo.mah.2 s.joint.switch).res
      (fun _ => zeroDig) u ZkSDRead.jointBase = firstPacketJointFinish hL p expected (fun _ => zeroDig) u

include ha in
/-- Original joint encoder consumes the entire CURRENT first packet, at its original target and transcript. -/
theorem firstPacket_joint_current (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    firstPacketJointCurrentAt B hdom hsh hx0 hPins W v vd y cs e := by
  have hf0 := fun target sum trial => firstPacket_joint_at B hdom hsh hx0 hPins W v vd ha y cs e he target sum trial
  unfold firstPacketJointAt at hf0
  unfold firstPacketJointCurrentAt
  dsimp only at hf0 ⊢
  generalize heo : SolB1DStageCuts.outEndAt hL cs (ZkSD2IncF.incCfg cfg vd)
    (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) e.stages.block.1
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) (extend (vJ B W v))
    B1ShapeIndep.jOutOpenBase = eo at hf0 ⊢
  let source := e.stages.block.1.owner.sourceSeal.source
  let coins := (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).joint.switch
  let u := extend (vJ B W v)
  let ws := (B1TowerJnt.jointTowerBindProg L hL source.oracle.root eo.claims eo.mah.2).res (fun _ => zeroDig) u ZkSDRead.jointBase
  let prep := jntPrepTuple OutWire.shield3bOutJointGeo source eo.claims ws.1
  have hf := (firstPacket_joint_parts_read hL cs source eo.claims eo.mah.2 coins (fun _ => zeroDig) u ZkSDRead.jointBase).trans
    (hf0 prep.1.1 prep.2.2.2 ws.2)
  refine ⟨hf,?_⟩
  exact (firstPacket_joint_cut hL cs source eo.claims eo.mah.2 coins (fun _ => zeroDig) u ZkSDRead.jointBase).trans
    (congrArg (fun f => firstPacketJointFinish hL
      (firstPacketJointParts hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
        source eo.claims eo.mah.2 coins (fun _ => zeroDig) u ZkSDRead.jointBase) f (fun _ => zeroDig) u) hf)

/-- Whole original compact call with its entire CURRENT first packet; SAME native continuation is explicit. -/
noncomputable def firstPacketBlockCurrentCore (k : Fin ZK60.J.blocks) (C : NativeConfig)
    (before : WireRun.RunState Committed) (data : ClaimsSourceData) (outer : Tr) : Prop :=
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let u := extend (vJ B W v)
  let base := B1RunProg.jBlkBase+jBlkLen*k.val
  let am := (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) C s k before).res
    (fun _ => zeroDig) u base
  let hh := (jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res (fun _ => zeroDig) u
    (base+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k))))
  let a : Committed := ⟨blkSrcA (s.middle k),am.2.1⟩
  let h : Committed := ⟨blkSrcH (s.middle k) hh.1,hh.2.1⟩
  let p := firstPacketBlockParts hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
    a h data.1 outer (s.middle k).tower (fun _ => zeroDig) u (ZkSDRead.blkBase k)
  let expected := firstPacketBlock B hdom hsh hx0 W v
    (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)) k
    (s.middle k).aSalt (s.middle k).hSalt
  p.first = expected ∧ (B1TowerBlk.blockTowerFixedProg L hL cs k a h data.1 outer (s.middle k).tower).res
    (fun _ => zeroDig) u (ZkSDRead.blkBase k) = firstPacketBlockFinish hL p expected (fun _ => zeroDig) u

include ha in
/-- The actual compact source getter supplies the full CURRENT first packet and original encoder call. -/
theorem firstPacket_block_current_core (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) (C : NativeConfig)
    (before : WireRun.RunState Committed) (data : ClaimsSourceData)
    (hs : let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
          let x2 := (ZkSD2Asm.d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y
            (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
          claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data)
    (outer : Tr) : firstPacketBlockCurrentCore B hdom hsh hx0 hPins W v vd y cs k C before data outer := by
  have hf0 := fun target sum trial => firstPacket_block_core B hdom hsh hx0 hPins W v vd ha y cs e he k C before data hs outer target sum trial
  unfold firstPacketBlockCore at hf0
  unfold firstPacketBlockCurrentCore
  dsimp only at hf0 ⊢
  generalize ham : (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) C
    (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) k before).res
    (fun _ => zeroDig) (extend (vJ B W v)) (B1RunProg.jBlkBase+jBlkLen*k.val) = am at hf0 ⊢
  generalize hhh : (jBlkDrawHProg L hL cs (.inr (.blkH k))
    (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) k am.2.1.root am.2.2.getRoot am.1).res
    (fun _ => zeroDig) (extend (vJ B W v))
    (B1RunProg.jBlkBase+jBlkLen*k.val+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k)))) = hh at hf0 ⊢
  let ms := (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k
  let a : Committed := ⟨blkSrcA ms,am.2.1⟩
  let h : Committed := ⟨blkSrcH ms hh.1,hh.2.1⟩
  let u := extend (vJ B W v)
  let ws := (B1TowerBlk.blockTowerBindProg L hL a.oracle.root h.oracle.root
    (data.1.a.map Prod.snd) (data.1.h.map Prod.snd) outer).res (fun _ => zeroDig) u (ZkSDRead.blkBase k)
  let prep := B1TowerBlk.blkPrepTuple gB (ProverBlockTower.unionShape gB) a h data.1 ws.1
  have hf := (firstPacket_block_parts_read hL cs k a h data.1 outer ms.tower (fun _ => zeroDig) u (ZkSDRead.blkBase k)).trans
    (hf0 prep.2.1.1 prep.2.2.2 ws.2)
  refine ⟨hf,?_⟩
  exact (firstPacket_block_cut hL cs k a h data.1 outer ms.tower (fun _ => zeroDig) u (ZkSDRead.blkBase k)).trans
    (congrArg (fun f => firstPacketBlockFinish hL
      (firstPacketBlockParts hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
        a h data.1 outer ms.tower (fun _ => zeroDig) u (ZkSDRead.blkBase k)) f (fun _ => zeroDig) u) hf)

open ZK60.Exec.StageV
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims)
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dInstStatic jBlkBase)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (d2At)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkBgaU blkB0)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkFixedProg jBlkBodyProg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSourceRun (sourceCustody)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMidCode (middleMaskTree)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt (claimsRetainedBlock)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsPin (ClaimsPinData claimsPinNativeOk claimsPinPrepOk)

/-- The SAME actual before-state, body source, emitted frame, getter and native end now include the
COMPLETE CURRENT first packet and its original whole encoder call; no caller source premise remains. -/
noncomputable def firstPacketPinned (e : Ends) (k : Fin ZK60.J.blocks) : Prop :=
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let C := incCfg cfg vd
  let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
  let x2 := (d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
  ∃ (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (q : WireRun.RunState Committed × Frame × Dig) (p : ClaimsPinData) (act : Bool) (t : Tr),
    sourceCustody s.prepared before ∧
    ((jBlkFixedProg L hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) s k active before ws).res
      (fun _ => zeroDig) u (jBlkBase+jBlkLen*k.val)).1 = some q ∧
    e.stages.block.2.1[k.val]? = some q.2.1 ∧
    claimsPinNativeOk hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl C
      (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) s k active before ws (fun _ => zeroDig) u
      (jBlkBase+jBlkLen*k.val) p ∧
    (jBlkBodyProg L hL C s k before act (blkBgaU u k) (middleMaskTree u k) t).res (fun _ => zeroDig) u
      (blkB0 k) = (some (p.sps,p.cur),p.mask,p.tr) ∧
    claimsRetainedBlock B hdom hsh hx0 W v vd x1 k x2 = some p.cur.acc.claims ∧
    claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some p.data ∧
    (∀ data,claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data → data = p.data) ∧
    mapShieldClaims p.cur.acc.claims.a p.cur.acc.claims.h (C.middle k).logupSumClaim = some p.data.1 ∧
    ZkSDBSel.ClRel p.cur.acc.claims (ZkSDBSel.blkClAt (C.middle k) k u (blkBgaU u k) (blkB0 k)) ∧
    (∀ (a h : Committed) (outer : Tr),claimsPinPrepOk B hdom hsh hx0 W v vd x1 k x2 p.data a h outer) ∧
    firstPacketBlockCurrentCore B hdom hsh hx0 hPins W v vd y cs k C before p.data p.tr

include ha in
/-- Every original block supplies its exact claims/outer/before and full first record internally. -/
theorem firstPacket_pinned (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) :
    firstPacketPinned B hdom hsh hx0 hPins W v vd y cs e k := by
  have hp := SolB1DClaimsPin.claimsPin_at B hdom hsh hx0 hPins W v vd ha y cs e he k
  unfold SolB1DClaimsPin.claimsPinAt at hp
  unfold firstPacketPinned
  intro u s C x1 x2
  dsimp only at hp
  obtain ⟨active,before,ws,q,p,act,t,hsrc,hq,hframe,hpn,hbody,hcur,hs,huni,hm,hrel,hprep⟩ := hp
  exact ⟨active,before,ws,q,p,act,t,hsrc,hq,hframe,hpn,hbody,hcur,hs,huni,hm,hrel,hprep,
    firstPacket_block_current_core B hdom hsh hx0 hPins W v vd ha y cs e he k C before p.data hs p.tr⟩

/-- SAME accepted execution, all 27 full CURRENT first packets, original encoder calls and source pins. -/
noncomputable def firstPacketReady (e : Ends) : Prop :=
  SolB1DColView.colViewReady B hdom hsh hx0 hPins W v vd y cs e ∧
    firstPacketJointCurrentAt B hdom hsh hx0 hPins W v vd y cs e ∧
    ∀ k : Fin ZK60.J.blocks,firstPacketPinned B hdom hsh hx0 hPins W v vd y cs e k

include ha in
/-- No new producer law: all first packets and their SAME original assembly coexist at the current views. -/
theorem firstPacket_ready :
    ∃ e : Ends,EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e ∧ firstPacketReady B hdom hsh hx0 hPins W v vd y cs e := by
  obtain ⟨e,he,hc⟩ := SolB1DColView.colView_ready B hdom hsh hx0 hPins W v vd ha y cs
  exact ⟨e,he,hc,firstPacket_joint_current B hdom hsh hx0 hPins W v vd ha y cs e he,
    fun k => firstPacket_pinned B hdom hsh hx0 hPins W v vd ha y cs e he k⟩

/-- Change only the scalar mask sum in the CURRENT joint first view, retaining every other field. -/
noncomputable def firstPacketShift (x : proofRetainedL1 B hdom hsh hx0 W v) : proofRetainedL1 B hdom hsh hx0 W v :=
  (x.1,((x.2.1.1,x.2.1.2.1,x.2.1.2.2.1,
    (x.2.1.2.2.2.1.1+1,x.2.1.2.2.2.1.2),x.2.1.2.2.2.2),x.2.2))

/-- The SAME full deployed getter detects that single retained scalar change. -/
theorem firstPacket_failure (x : proofRetainedL1 B hdom hsh hx0 W v) (salt : ℕ → Dig) :
    firstPacketJoint B hdom hsh hx0 W v (firstPacketShift B hdom hsh hx0 W v x) salt ≠
      firstPacketJoint B hdom hsh hx0 W v x salt := by
  intro h
  have hm := congrArg (fun p : LaterP => p.fold.maskSum.toK shdP_U) h
  simp only [firstPacketJoint,firstPacketShift,firstFoldJointView,SolB1DFirstFold.firstFoldOfView,
    SolB1DTowerFold.towerFoldProofOfView,toK_ofK] at hm
  exact one_ne_zero (add_left_cancel (hm.trans (add_zero _).symm))

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL deployed accepting sample, universally in admitted inputs/full coins. The control changes only
one CURRENT retained first mask sum. Native tails remain explicit; this is not final decomposition NV. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin ZK60.J.blocks → JBlkFirstRung) (tB : Fin ZK60.J.blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit),∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      (∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB),∃ e : Ends,
        EndsOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e ∧
        firstPacketReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
      ∀ (x1 : proofRetainedL1 B admDom admSh ⟨x⟩ W v) (salt : ℕ → Dig),
        firstPacketJoint B admDom admSh ⟨x⟩ W v (firstPacketShift B admDom admSh ⟨x⟩ W v x1) salt ≠
          firstPacketJoint B admDom admSh ⟨x⟩ W v x1 salt)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd y cs => firstPacket_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs,
    fun x1 salt => firstPacket_failure B admDom admSh ⟨admX⟩ W v x1 salt⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstPacket
