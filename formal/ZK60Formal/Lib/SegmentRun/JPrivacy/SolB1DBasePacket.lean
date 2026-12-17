/-
Complete CURRENT first and BASE packets in the original tower continuation.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DFirstPacket
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXBV2

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DBasePacket

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield ZK60.ZKHonest
open ZK60.Lib.SegmentRun.JHonest
open ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstPacket
  (FirstPacketParts firstPacketJointParts firstPacketBlockParts firstPacketJointFinish firstPacketBlockFinish)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- Replace ONLY BASE; both original later packets and the SAME tail transcript remain data. -/
def basePacketTail (t : LaterTail × Tr) (b : BaseP) : LaterTail × Tr :=
  (⟨t.1.second,t.1.third,b⟩,t.2)

/-- Reusing the actual BASE leaves the entire original continuation unchanged. -/
theorem basePacket_tail_self (t : LaterTail × Tr) : basePacketTail t t.1.base = t := by
  rcases t with ⟨⟨second,third,base⟩,tr⟩
  rfl

/-- Original joint encoder, explicit original later packets/trial/terminal base, CURRENT first/BASE. -/
noncomputable def basePacketJointFinish {L : ℕ} (hL : 2^20 ≤ L) (p : FirstPacketParts LaterP)
    (first : LaterP) (base : BaseP) (H : QB L → Dig) (u : ℕ → Dig) : List UInt8 × Tr :=
  SolB1DTowerBytes.towerBytesJointFinish hL first p.trial (basePacketTail p.tail base) H u p.terminalBase

/-- Original compact encoder including firstEncodePure/getD[], with CURRENT first/BASE. -/
noncomputable def basePacketBlockFinish {L : ℕ} (hL : 2^20 ≤ L) (p : FirstPacketParts FirstRungP)
    (first : FirstRungP) (base : BaseP) (H : QB L → Dig) (u : ℕ → Dig) : List UInt8 × Tr :=
  SolB1DTowerBytes.towerBytesBlockFinish hL
    (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)
    first p.trial (basePacketTail p.tail base) H u p.terminalBase

/-- Normalization on plain data, before actual native sources enter a type comparison. -/
theorem basePacket_joint_self {L : ℕ} (hL : 2^20 ≤ L) (p : FirstPacketParts LaterP)
    (first : LaterP) (H : QB L → Dig) (u : ℕ → Dig) :
    basePacketJointFinish hL p first p.tail.1.base H u = firstPacketJointFinish hL p first H u := by
  unfold basePacketJointFinish firstPacketJointFinish
  rw [basePacket_tail_self]

/-- Same normalization for the original compact encoder. -/
theorem basePacket_block_self {L : ℕ} (hL : 2^20 ≤ L) (p : FirstPacketParts FirstRungP)
    (first : FirstRungP) (H : QB L → Dig) (u : ℕ → Dig) :
    basePacketBlockFinish hL p first p.tail.1.base H u = firstPacketBlockFinish hL p first H u := by
  unfold basePacketBlockFinish firstPacketBlockFinish
  rw [basePacket_tail_self]

/-- The reviewed BASE predicate names EXACTLY the tail stored in the original joint encoder parts. -/
theorem basePacket_joint_native {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (c : BaseCoins shdP_K IdealFullTowerDrawsBridge.jJointW4Shp.width IdealFullTowerDrawsBridge.jJointW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (expected : BaseP) :
    ZkSDXBV1.bvJointAt hL cs source claims outer coins c H u base expected ↔
      ZkSDXEnd1.zkdxEndJointAt hL cs source claims outer coins c H u base ∧
      (firstPacketJointParts hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
        source claims outer coins H u base).tail.1.base = expected := by
  unfold ZkSDXBV1.bvJointAt firstPacketJointParts
  dsimp only
  rw [ZkSDXEnd1.zkdxEnd_joint_pos]

/-- The reviewed compact BASE predicate names the SAME original encoder parts and source/metadata. -/
theorem basePacket_block_native {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (c : BaseCoins shdP_K IdealFullTowerDrawsBridge.jBlockW4Shp.width IdealFullTowerDrawsBridge.jBlockW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (expected : BaseP) :
    ZkSDXBV2.bvBlockAt hL cs k a h claims outer coins c H u base expected ↔
      ZkSDXEnd2.zkdxEndBlockAt hL cs k a h claims outer coins c H u base ∧
      (firstPacketBlockParts hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
        a h claims outer coins H u base).tail.1.base = expected := by
  unfold ZkSDXBV2.bvBlockAt firstPacketBlockParts
  dsimp only
  rw [ZkSDXEnd1.zkdxEnd_block_pos]

/-- Complete original joint result with CURRENT first/BASE and explicit original later continuation. -/
noncomputable def basePacketJointNative {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (first : LaterP) (b : BaseP) : Prop :=
  let p := firstPacketJointParts hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
    source claims outer coins H u base
  p.first = first ∧ p.tail.1.base = b ∧
    (B1TowerJnt.jointTowerFixedProg L hL cs source claims outer coins).res H u base =
      basePacketJointFinish hL p first b H u

/-- The original compact whole call with CURRENT first/BASE; original later packets remain explicit. -/
noncomputable def basePacketBlockNative {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (first : FirstRungP) (b : BaseP) : Prop :=
  let p := firstPacketBlockParts hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
    a h claims outer coins H u base
  p.first = first ∧ p.tail.1.base = b ∧
    (B1TowerBlk.blockTowerFixedProg L hL cs k a h claims outer coins).res H u base =
      basePacketBlockFinish hL p first b H u

/-- Plain native-data composition. Actual consumers below construct both established inputs internally. -/
theorem basePacket_joint_combine {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (c : BaseCoins shdP_K IdealFullTowerDrawsBridge.jJointW4Shp.width IdealFullTowerDrawsBridge.jJointW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (first : LaterP) (b : BaseP) :
    let p := firstPacketJointParts hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
      source claims outer coins H u base
    (p.first = first ∧ (B1TowerJnt.jointTowerFixedProg L hL cs source claims outer coins).res H u base =
      firstPacketJointFinish hL p first H u) →
    ZkSDXBV1.bvJointAt hL cs source claims outer coins c H u base b →
      basePacketJointNative hL cs source claims outer coins H u base first b := by
  dsimp only
  intro hf hb
  have hbase := ((basePacket_joint_native hL cs source claims outer coins c H u base b).mp hb).2
  refine ⟨hf.1,hbase,hf.2.trans ?_⟩
  exact ((congrArg (fun b => basePacketJointFinish hL
    (firstPacketJointParts hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
      source claims outer coins H u base) first b H u) hbase).symm.trans
      (basePacket_joint_self hL _ first H u)).symm

/-- Plain compact-data composition; no new identity is a final consumer premise. -/
theorem basePacket_block_combine {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (c : BaseCoins shdP_K IdealFullTowerDrawsBridge.jBlockW4Shp.width IdealFullTowerDrawsBridge.jBlockW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (first : FirstRungP) (b : BaseP) :
    let p := firstPacketBlockParts hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
      a h claims outer coins H u base
    (p.first = first ∧ (B1TowerBlk.blockTowerFixedProg L hL cs k a h claims outer coins).res H u base =
      firstPacketBlockFinish hL p first H u) →
    ZkSDXBV2.bvBlockAt hL cs k a h claims outer coins c H u base b →
      basePacketBlockNative hL cs k a h claims outer coins H u base first b := by
  dsimp only
  intro hf hb
  have hbase := ((basePacket_block_native hL cs k a h claims outer coins c H u base b).mp hb).2
  refine ⟨hf.1,hbase,hf.2.trans ?_⟩
  exact ((congrArg (fun b => basePacketBlockFinish hL
    (firstPacketBlockParts hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
      a h claims outer coins H u base) first b H u) hbase).symm.trans
      (basePacket_block_self hL _ first H u)).symm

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

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstPacket
  (firstPacketJoint firstPacketBlock firstPacketBlockCurrentCore)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (tailBaseCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt (ClaimsSourceData claimsRetainedSource)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkCommitAMProg jBlkCommitAMLen jBlkDrawHProg jBlkLen blkSrcA blkSrcH)

/-- CURRENT first AND BASE in the original joint whole call, at its actual accepted source/claims/outer. -/
noncomputable def basePacketJointCurrentAt (e : Ends) : Prop :=
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let before := e.stages.block.1
  let eo := SolB1DStageCuts.outEndAt hL cs (incCfg cfg vd) s before
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u B1ShapeIndep.jOutOpenBase
  let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
  basePacketJointNative hL cs before.owner.sourceSeal.source eo.claims eo.mah.2 s.joint.switch
    (fun _ => zeroDig) u ZkSDRead.jointBase
    (firstPacketJoint B hdom hsh hx0 W v x1 s.joint.sourceSalt)
    (ZkSDXBV1.bvJointGet B hdom hsh hx0 W v x1
      (jInstallTowerSalts dBase cs.2).joint.switch.thirdSwitch.salts
      (jInstallTowerSalts dBase cs.2).joint.switch.base.salts)

include ha in
/-- Both established native/current reconstructions are consumed at the SAME actual joint inputs. -/
theorem basePacket_joint_current (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    basePacketJointCurrentAt B hdom hsh hx0 hPins W v vd y cs e := by
  have hf := SolB1DFirstPacket.firstPacket_joint_current B hdom hsh hx0 hPins W v vd ha y cs e he
  have hb := ZkSDXBV1.bv_joint B hdom hsh hx0 hPins W v vd ha y cs e he
  unfold SolB1DFirstPacket.firstPacketJointCurrentAt at hf
  unfold ZkSDXBV1.bvJointOk at hb
  unfold basePacketJointCurrentAt
  dsimp only at hf hb ⊢
  apply basePacket_joint_combine (c := tailBaseCoins tJ cs.1.1.2.1.2.2.2)
  · exact hf
  · exact hb

/-- CURRENT first/BASE at the exact original compact AM/H prefix; native later packets stay explicit. -/
noncomputable def basePacketBlockCurrentCore (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (data : ClaimsSourceData) (outer : Tr) : Prop :=
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let u := extend (vJ B W v)
  let base := B1RunProg.jBlkBase+jBlkLen*k.val
  let am := (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (incCfg cfg vd) s k before).res
    (fun _ => zeroDig) u base
  let hh := (jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res (fun _ => zeroDig) u
    (base+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k))))
  let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
  basePacketBlockNative hL cs k ⟨blkSrcA (s.middle k),am.2.1⟩ ⟨blkSrcH (s.middle k) hh.1,hh.2.1⟩ data.1 outer
    (s.middle k).tower (fun _ => zeroDig) u (ZkSDRead.blkBase k)
    (firstPacketBlock B hdom hsh hx0 W v x1 k (s.middle k).aSalt (s.middle k).hSalt)
    (ZkSDXBV2.bvBlockGet B hdom hsh hx0 W v x1 k
      ((jInstallTowerSalts dBase cs.2).compact k).tower.thirdSwitch.salts
      ((jInstallTowerSalts dBase cs.2).compact k).tower.base.salts)

include ha in
/-- The ONLY lower source-success input is discharged by the same-run consumer below. -/
theorem basePacket_block_current_core (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (data : ClaimsSourceData) (outer : Tr)
    (hs : claimsRetainedSource B hdom hsh hx0 W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)) k
      ((ZkSD2Asm.d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs)
        (cs.1.2 (blkSeg k))) = some data) :
    basePacketBlockCurrentCore B hdom hsh hx0 hPins W v vd y cs k before data outer := by
  have hf := SolB1DFirstPacket.firstPacket_block_current_core B hdom hsh hx0 hPins W v vd ha y cs e he k
    (incCfg cfg vd) before data hs outer
  have hb := ZkSDXBV2.bv_block_lower B hdom hsh hx0 hPins W v vd ha y cs e he k before data outer hs
  unfold SolB1DFirstPacket.firstPacketBlockCurrentCore at hf
  unfold ZkSDXBV2.bvBlockLowerOk at hb
  unfold basePacketBlockCurrentCore
  dsimp only [incCfg,ZkSDXBV1.bvView] at hf hb ⊢
  apply basePacket_block_combine (c := tailBaseCoins (tB k) (cs.1.1.2.2 k).2.2.2)
  · exact hf
  · exact hb

open ZK60.Exec.StageV
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims)
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dInstStatic jBlkBase)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (d2At)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkBgaU blkB0)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkFixedProg jBlkBodyProg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSourceRun (sourceCustody)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMidCode (middleMaskTree)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt (claimsRetainedBlock)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsPin (ClaimsPinData claimsPinNativeOk claimsPinPrepOk)

/-- SAME actual before/body/openingInput/claims/encoder with BOTH current packets. -/
noncomputable def basePacketPinned (e : Ends) (k : Fin ZK60.J.blocks) : Prop :=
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
    firstPacketBlockCurrentCore B hdom hsh hx0 hPins W v vd y cs k C before p.data p.tr ∧
    basePacketBlockCurrentCore B hdom hsh hx0 hPins W v vd y cs k before p.data p.tr

include ha in
/-- The actual pinned native source constructs all first/BASE composition inputs internally. -/
theorem basePacket_pinned (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) :
    basePacketPinned B hdom hsh hx0 hPins W v vd y cs e k := by
  have hp := SolB1DFirstPacket.firstPacket_pinned B hdom hsh hx0 hPins W v vd ha y cs e he k
  unfold SolB1DFirstPacket.firstPacketPinned at hp
  unfold basePacketPinned
  intro u s C x1 x2
  dsimp only at hp
  obtain ⟨active,before,ws,q,p,act,t,hsrc,hq,hframe,hpn,hbody,hcur,hs,huni,hm,hrel,hprep,hfirst⟩ := hp
  exact ⟨active,before,ws,q,p,act,t,hsrc,hq,hframe,hpn,hbody,hcur,hs,huni,hm,hrel,hprep,hfirst,
    basePacket_block_current_core B hdom hsh hx0 hPins W v vd ha y cs e he k before p.data p.tr hs⟩

/-- SAME accepted execution and source pins, all27 CURRENT first/BASE pairs in ORIGINAL whole encoders. -/
noncomputable def basePacketReady (e : Ends) : Prop :=
  SolB1DFirstPacket.firstPacketReady B hdom hsh hx0 hPins W v vd y cs e ∧
    ZkSDXBV2.bvReady B hdom hsh hx0 hPins W v vd y cs e ∧
    basePacketJointCurrentAt B hdom hsh hx0 hPins W v vd y cs e ∧
    ∀ k : Fin ZK60.J.blocks,basePacketPinned B hdom hsh hx0 hPins W v vd y cs e k

include ha in
/-- One accepted run supplies both current-packet replacements and every exact original caller input. -/
theorem basePacket_ready :
    ∃ e : Ends,EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e ∧ basePacketReady B hdom hsh hx0 hPins W v vd y cs e := by
  obtain ⟨e,he,hb⟩ := ZkSDXBV2.bv_ready B hdom hsh hx0 hPins W v vd ha y cs
  have hc : SolB1DColView.colViewReady B hdom hsh hx0 hPins W v vd y cs e :=
    ⟨hb.2.1,SolB1DColView.colView_joint_first B hdom hsh hx0 hPins W v vd ha y cs e he,
      SolB1DColView.colView_block_first B hdom hsh hx0 hPins W v vd ha y cs⟩
  have hf : SolB1DFirstPacket.firstPacketReady B hdom hsh hx0 hPins W v vd y cs e :=
    ⟨hc,SolB1DFirstPacket.firstPacket_joint_current B hdom hsh hx0 hPins W v vd ha y cs e he,
      SolB1DFirstPacket.firstPacket_pinned B hdom hsh hx0 hPins W v vd ha y cs e he⟩
  exact ⟨e,he,hf,hb,basePacket_joint_current B hdom hsh hx0 hPins W v vd ha y cs e he,
    basePacket_pinned B hdom hsh hx0 hPins W v vd ha y cs e he⟩

/-- The full original-tail composition distinguishes changing ONLY the current BASE masked target. -/
def basePacketControl : Prop :=
  ∀ (t : LaterTail × Tr) (k : Fin ZK60.J.blocks) (u : ℕ → Dig) (b3 b4 : ℕ) (sD sM : ℕ → Dig),
    basePacketTail t (ZkSDXBV2.bvBlockGetAt k u b3 b4 sD sM (ZkSDXBV2.bvBlockNVView false)) ≠
      basePacketTail t (ZkSDXBV2.bvBlockGetAt k u b3 b4 sD sM (ZkSDXBV2.bvBlockNVView true))

theorem basePacket_failure : basePacketControl := by
  intro t k u b3 b4 sD sM h
  have hb := congrArg (fun t : LaterTail × Tr => t.1.base) h
  exact ZkSDXBV2.bv_block_control k u b3 b4 sD sM hb

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL deployed accepting good vectors universally in admitted inputs/full coins; own complete-tail
replacement discrimination is INSIDE the spec. Later packets stay native; final Dp NV is separate. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin ZK60.J.blocks → JBlkFirstRung) (tB : Fin ZK60.J.blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit),∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB),∃ e : Ends,
        EndsOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e ∧
        basePacketReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧ basePacketControl

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_,basePacket_failure⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd y cs => basePacket_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DBasePacket
