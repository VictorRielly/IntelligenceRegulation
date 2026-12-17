/-
Entire original frames with CURRENT tower bytes and canonical installed salts.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DWholeTower
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXCC2

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DFrameTower
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.B6b ZK60.B6b.TowerExec
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestShield ZK60.ZKHonest
open ZK60.J (blocks)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (NativeConfig NativeSample)
open ProverTower (Committed)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTowerSaltCoins jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (outEndAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt d2At)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofRetainedL1 proofCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DWholeTower (wholeJointGet wholeBlockGet)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt (ClaimsSourceData claimsRetainedSource)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkCommitAMProg jBlkDrawHProg jBlkLen jBlkCommitAMLen blkSrcA blkSrcH)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- Exact original joint call stored by the output cut, at generic native inputs. -/
theorem frameTower_out_cut {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (a h : MerkleLevels 14) (m : MerkleLevels 12) (ch : List Fp2) (head : EndpointSlotHead)
    (slots : Option (List SlotProof × OwnedSchedule.SlotCursor)) (tr : Tr)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (outEndAt hL cs C s before a h m ch head slots tr H u base).tower =
      (B1TowerJnt.jointTowerFixedProg L hL cs before.owner.sourceSeal.source
        (outEndAt hL cs C s before a h m ch head slots tr H u base).claims
        (outEndAt hL cs C s before a h m ch head slots tr H u base).mah.2 s.joint.switch).res H u (base+389) := by
  dsimp only [outEndAt]

/-- Canonical source salts are determined by the installed salt coins alone. -/
theorem frameTower_inst_source (d : ShieldSample.Draws) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (jInstallFullSaltedDrawsS d cs).joint.sourceSalt = extSalt (cs.2 .jointSrc) := by
  rfl

/-- Both compact source salt functions are the corresponding canonical installed vectors. -/
theorem frameTower_inst_block (d : ShieldSample.Draws) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks) :
    ((jInstallFullSaltedDrawsS d cs).compact k).aSalt = extSalt (cs.2 (.blkA k)) ∧
    ((jInstallFullSaltedDrawsS d cs).compact k).hSalt = extSalt (cs.2 (.blkH k)) := by
  exact ⟨rfl,rfl⟩

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)
  (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

/-- Original sample joint source salt, with no input or base-draw dependence on the right. -/
theorem frameTower_sample_source (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.sourceSalt = extSalt (cs.2 .jointSrc) := by
  unfold dSampleStatic
  dsimp only [ShieldSample.fromAdmissible]
  exact frameTower_inst_source dBase cs

/-- The original compact sample's A/H salt fields contain exactly the installed public salt coins. -/
theorem frameTower_sample_block (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks) :
    ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).aSalt = extSalt (cs.2 (.blkA k)) ∧
    ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).hSalt = extSalt (cs.2 (.blkH k)) := by
  unfold dSampleStatic
  dsimp only
  rw [ZkSDBRaw.fromAdm_middle]
  dsimp only [NativeWiring.blockOfWitness]
  exact frameTower_inst_block dBase cs k

/-- Entire original joint tower bytes from CURRENT x1 and ONLY canonical public salt coins. -/
noncomputable def frameTowerJointGet (x1 : proofRetainedL1 B hdom hsh hx0 W v) (salts : JTowerSaltCoins) : List UInt8 :=
  wholeJointGet B hdom hsh hx0 W v x1 (extSalt (salts .jointSrc)) (extSalt (salts .jointW2))
    (extSalt (salts .jointW3)) (extSalt (salts .jointW4)) (extSalt (salts .jointBaseMask))

/-- Entire original compact tower bytes from CURRENT x1, k and canonical public salt coins. -/
noncomputable def frameTowerBlockGet (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks)
    (salts : JTowerSaltCoins) : List UInt8 :=
  wholeBlockGet B hdom hsh hx0 W v x1 k (extSalt (salts (.blkA k))) (extSalt (salts (.blkH k)))
    (extSalt (salts (.blkW2 k))) (extSalt (salts (.blkW3 k))) (extSalt (salts (.blkW4 k))) (extSalt (salts (.blkBaseMask k)))

/-- Joint salt-field normalization before actual program data enters. -/
theorem frameTower_joint_inst (d : ShieldSample.Draws) (x1 : proofRetainedL1 B hdom hsh hx0 W v) (salts : JTowerSaltCoins) :
    wholeJointGet B hdom hsh hx0 W v x1 (extSalt (salts .jointSrc))
      (jInstallTowerSalts d salts).joint.switch.firstSwitch.salts
      (jInstallTowerSalts d salts).joint.switch.secondSwitch.salts
      (jInstallTowerSalts d salts).joint.switch.thirdSwitch.salts
      (jInstallTowerSalts d salts).joint.switch.base.salts = frameTowerJointGet B hdom hsh hx0 W v x1 salts := by
  dsimp only [jInstallTowerSalts,frameTowerJointGet]

/-- Compact salt-field normalization, preserving the original zero-default installer. -/
theorem frameTower_block_inst (d : ShieldSample.Draws) (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (k : Fin ZK60.J.blocks) (salts : JTowerSaltCoins) :
    wholeBlockGet B hdom hsh hx0 W v x1 k (extSalt (salts (.blkA k))) (extSalt (salts (.blkH k)))
      ((jInstallTowerSalts d salts).compact k).tower.firstSwitch.salts
      ((jInstallTowerSalts d salts).compact k).tower.secondSwitch.salts
      ((jInstallTowerSalts d salts).compact k).tower.thirdSwitch.salts
      ((jInstallTowerSalts d salts).compact k).tower.base.salts = frameTowerBlockGet B hdom hsh hx0 W v x1 k salts := by
  dsimp only [jInstallTowerSalts,frameTowerBlockGet]

/-- The output end cut's entire original tower bytes equal the pure canonical current getter. -/
noncomputable def frameTowerJointCurrent (e : Ends) : Prop :=
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let eo := outEndAt hL cs (incCfg cfg vd) s e.stages.block.1
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u B1ShapeIndep.jOutOpenBase
  eo.tower.1 = frameTowerJointGet B hdom hsh hx0 W v (ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs) cs.2

include ha in
/-- Accepted joint bytes are exactly the tower bytes attached to the SAME original output cut. -/
theorem frameTower_joint_current (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e) :
    frameTowerJointCurrent B hdom hsh hx0 hPins W v vd y cs e := by
  have hw := SolB1DWholeTower.whole_joint_current B hdom hsh hx0 hPins W v vd ha y cs e he
  have ht := frameTower_out_cut hL cs (incCfg cfg vd) (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs)
    e.stages.block.1 e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) (extend (vJ B W v)) B1ShapeIndep.jOutOpenBase
  rw [show B1ShapeIndep.jOutOpenBase+389=ZkSDRead.jointBase from rfl] at ht
  unfold SolB1DWholeTower.wholeJointCurrent at hw
  unfold frameTowerJointCurrent
  dsimp only [ZkSDXBV1.bvView] at hw ⊢
  rw [frameTower_sample_source (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase)] at hw
  exact (congrArg Prod.fst ht).trans (hw.trans (frameTower_joint_inst B hdom hsh hx0 W v dBase _ cs.2))



/-- Canonical current compact tower bytes at the actual original prefix and source datum. -/
noncomputable def frameTowerBlockCurrentCore (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (data : ClaimsSourceData) (outer : Tr) : Prop :=
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let u := extend (vJ B W v)
  let base := B1RunProg.jBlkBase+jBlkLen*k.val
  let am := (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (incCfg cfg vd) s k before).res
    (fun _ => zeroDig) u base
  let hh := (jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res (fun _ => zeroDig) u
    (base+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k))))
  ((B1TowerBlk.blockTowerFixedProg L hL cs k ⟨blkSrcA (s.middle k),am.2.1⟩ ⟨blkSrcH (s.middle k) hh.1,hh.2.1⟩
    data.1 outer (s.middle k).tower).res (fun _ => zeroDig) u (ZkSDRead.blkBase k)).1 =
    frameTowerBlockGet B hdom hsh hx0 W v (ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs) k cs.2

include ha in
/-- Canonical salts remove every native-input dependence from the compact byte getter. -/
theorem frameTower_block_current_core (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e)
    (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed) (data : ClaimsSourceData) (outer : Tr)
    (hs : claimsRetainedSource B hdom hsh hx0 W v vd
      (ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs) k
      ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))) = some data) :
    frameTowerBlockCurrentCore B hdom hsh hx0 hPins W v vd y cs k before data outer := by
  have hw := SolB1DWholeTower.whole_block_current_core B hdom hsh hx0 hPins W v vd ha y cs e he k before data outer hs
  unfold SolB1DWholeTower.wholeBlockCurrentCore at hw
  unfold frameTowerBlockCurrentCore
  dsimp only [ZkSDXBV1.bvView] at hw ⊢
  obtain ⟨hA,hH⟩ := frameTower_sample_block (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase) (asAdm y) cs k
  rw [hA,hH] at hw
  exact hw.trans (frameTower_block_inst B hdom hsh hx0 W v dBase _ k cs.2)

open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astQs)

/-- Complete middle payload from CURRENT views and canonical tower salt coins. -/
noncomputable def frameTowerMiddleFrame (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) (salts : JTowerSaltCoins) : ZK60.J.Blk.JFrame :=
  ZkSDXMF1.mfFrame B hdom hsh hx0 W v vd x1 k x2 (frameTowerBlockGet B hdom hsh hx0 W v x1 k salts)

/-- ORIGINAL complete middle encoder with only CURRENT views, canonical salts and enclosing framing DATA. -/
noncomputable def frameTowerMiddleGet (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) (binding ws et : Dig)
    (salts : JTowerSaltCoins) : Except String (List UInt8) :=
  ZkSDXMF1.mfBlockGet B hdom hsh hx0 W v vd x1 k x2 binding ws et (frameTowerBlockGet B hdom hsh hx0 W v x1 k salts)

/-- Byte substitution under the SAME original middle encoder, stated on plain byte DATA. -/
theorem frameTower_middle_replace (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) (binding ws et : Dig)
    (salts : JTowerSaltCoins) (tower frame : List UInt8)
    (ht : tower=frameTowerBlockGet B hdom hsh hx0 W v x1 k salts)
    (hf : ZkSDXMF1.mfBlockGet B hdom hsh hx0 W v vd x1 k x2 binding ws et tower=.ok frame) :
    frameTowerMiddleGet B hdom hsh hx0 W v vd x1 k x2 binding ws et salts=.ok frame := by
  exact (congrArg (fun t => ZkSDXMF1.mfBlockGet B hdom hsh hx0 W v vd x1 k x2 binding ws et t) ht).symm.trans hf

variable (hc : Nonempty (AdmissibleFor R vd))

/-- Entire ORIGINAL output encoder, with every endpoint field and joint tower from CURRENT views. -/
noncomputable def frameTowerOutputGet (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (xo : SegL2View GF shdP_K (shdP_L2Spec ⟨27,by decide⟩) (astQs ⟨27,by decide⟩)) (salts : JTowerSaltCoins) :=
  SolB1DEndPayloads.outputFrameWithTower B hdom hsh hx0 hPins W v vd ha hc x1 xo
    (frameTowerJointGet B hdom hsh hx0 W v x1 salts)

/-- Endpoint getters on the exact CURRENT views and ONLY canonical salt coins. -/
noncomputable def frameTowerEndpointsAt (e : Ends) : Prop :=
  let x1 := ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs
  let xi := (d2At B hdom hsh hx0 hPins W v vd ⟨0,by decide⟩).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨0,by decide⟩)
  let xo := (d2At B hdom hsh hx0 hPins W v vd ⟨27,by decide⟩).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨27,by decide⟩)
  SolB1DEndPayloads.inputFrameFromViews B hdom hsh hx0 hPins W v vd ha hc x1 xi = .ok e.stages.input.2.1 ∧
    frameTowerOutputGet B hdom hsh hx0 hPins W v vd ha hc x1 xo cs.2 = .ok e.stages.output.2.1

/-- The SAME accepted endpoint packet supports complete CURRENT input AND output frames. -/
theorem frameTower_endpoint_ready :
    ∃ e : Ends, EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e ∧ frameTowerEndpointsAt B hdom hsh hx0 hPins W v vd ha y cs hc e := by
  obtain ⟨e,he,hi,ho⟩ := SolB1DEndPayloads.endpoint_frames_from_views B hdom hsh hx0 hPins W v vd ha hc y cs
  have ht := frameTower_joint_current B hdom hsh hx0 hPins W v vd ha y cs e he
  unfold frameTowerJointCurrent at ht
  unfold frameTowerEndpointsAt frameTowerOutputGet
  dsimp only [ZkSDXBV1.bvView] at hi ho ht ⊢
  exact ⟨e,he,hi,(congrArg (fun t => SolB1DEndPayloads.outputFrameWithTower B hdom hsh hx0 hPins W v vd ha hc _ _ t) ht).symm.trans ho⟩



/-- Direct success interface for BOTH complete endpoint getters on the SAME actual accepted packet. -/
theorem frameTower_endpoints_get_ok :
    ∃ e : Ends,EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e ∧
      SolB1DEndPayloads.inputFrameFromViews B hdom hsh hx0 hPins W v vd ha hc
        (ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs)
        ((d2At B hdom hsh hx0 hPins W v vd ⟨0,by decide⟩).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨0,by decide⟩)) = .ok e.stages.input.2.1 ∧
      frameTowerOutputGet B hdom hsh hx0 hPins W v vd ha hc
        (ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs)
        ((d2At B hdom hsh hx0 hPins W v vd ⟨27,by decide⟩).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨27,by decide⟩))
        cs.2 = .ok e.stages.output.2.1 := by
  obtain ⟨e,he,hEnds⟩ := frameTower_endpoint_ready B hdom hsh hx0 hPins W v vd ha y cs hc
  exact ⟨e,he,hEnds.1,hEnds.2⟩

open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (d2At goodAt l2Fix)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic dInstStatic jBlkBase)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofRetainedL1 proofCoins blockViewProof)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg blkBgaU blkB0)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMidCode (middleMaskTree)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams
  (astJointRung astJointTail astBlkRung astBlkTail astJoint_coins_eq astBlk_coins_eq astQs)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg
  (jBlkFixedProg jBlkBodyProg jBlkCommitAMProg jBlkCommitAMLen jBlkDrawHProg jBlkDrawHLen jBlkLen blkSrcA blkSrcH
    posTagOfVJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk (blockTowerFixedProg blkTowerLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsPin (ClaimsPinData claimsPinNativeOk claimsPinPrepOk)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt (claimsRetainedBlock claimsRetainedSource)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSourceRun (sourceCustody)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFramePublic (frameContext)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstPacket (firstPacketBlockCurrentCore)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DBasePacket (basePacketBlockCurrentCore)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)



open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFramePublic (contextAt publicContext)

/-- Entire original middle frame: only CURRENT views, canonical salts and public framing words. -/
noncomputable def frameTowerPublicMiddleGet (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) (salts : JTowerSaltCoins) :=
  frameTowerMiddleGet B hdom hsh hx0 W v vd x1 k x2 (publicContext (extend (vJ B W v))).1
    (ZkSDXCC1.ccInTag (extend (vJ B W v)) k.val) (ZkSDXCC1.ccInTag (extend (vJ B W v)) (k.val+1)) salts

/-- SAME complete combined-chain witness, every old fact, and the entire pure CURRENT frame. -/
noncomputable def frameTowerPinned (e : Ends) (k : Fin blocks) : Prop :=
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
    (∀ data, claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data → data = p.data) ∧
    mapShieldClaims p.cur.acc.claims.a p.cur.acc.claims.h (C.middle k).logupSumClaim = some p.data.1 ∧
    ZkSDBSel.ClRel p.cur.acc.claims (ZkSDBSel.blkClAt (C.middle k) k u (blkBgaU u k) (blkB0 k)) ∧
    (∀ (a h : Committed) (outer : Tr), claimsPinPrepOk B hdom hsh hx0 W v vd x1 k x2 p.data a h outer) ∧
    firstPacketBlockCurrentCore B hdom hsh hx0 hPins W v vd y cs k C before p.data p.tr ∧
    basePacketBlockCurrentCore B hdom hsh hx0 hPins W v vd y cs k before p.data p.tr ∧
    (let am := (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) C s k before).res
        (fun _ => zeroDig) u (jBlkBase+jBlkLen*k.val)
      let hh := (jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res (fun _ => zeroDig) u
        (jBlkBase+jBlkLen*k.val+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k))))
      let tow := (blockTowerFixedProg L hL cs k ⟨blkSrcA (s.middle k), am.2.1⟩ ⟨blkSrcH (s.middle k) hh.1, hh.2.1⟩
        p.data.1 p.tr (s.middle k).tower).res (fun _ => zeroDig) u (ZkSDRead.blkBase k)
      (am.2.1.root, hh.2.1.root, am.2.2.getRoot) = ZkSDXMF1.mfRoots u k ∧
      hh.1 = blkBgaU u k ∧
      p.sps = List.ofFn (fun t => blockViewProof B hdom hsh hx0 W v vd x1 k x2 t) ∧
      p.mask = ZkSDXMF1.mfMaskOf B W v k x2 ∧
      q.2.2 = posTagOfVJ u (ZkSDRead.blkBase k + blkTowerLen k) ∧
      frameContext q.1 = frameContext before ∧
      ZkSDXMF1.mfBlockGet B hdom hsh hx0 W v vd x1 k x2 before.binding ws q.2.2 tow.1 = .ok q.2.1 ∧
      frameTowerMiddleGet B hdom hsh hx0 W v vd x1 k x2 before.binding ws q.2.2 cs.2 = .ok q.2.1) ∧
    contextAt (publicContext u) before ∧
    before.binding = (publicContext u).1 ∧
    ws = ZkSDXCC1.ccInTag u k.val ∧
    q.2.2 = ZkSDXCC1.ccInTag u (k.val + 1) ∧
    frameTowerPublicMiddleGet B hdom hsh hx0 W v vd x1 k x2 cs.2 = .ok q.2.1


include ha in
/-- Public framing and canonical CURRENT tower bytes compose at ONE shared native source witness. -/
theorem frameTower_pinned (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin blocks) :
    frameTowerPinned B hdom hsh hx0 hPins W v vd y cs e k := by
  have hp := ZkSDXCC2.cc_block B hdom hsh hx0 hPins W v vd ha y cs e he k
  unfold ZkSDXCC2.ccBlockOk at hp
  obtain ⟨active,before,ws,q,p,act,t,hsrc,hq,hframe,hpn,hbody,hcur,hs,huni,hm,hrel,hprep,hfirst,hbase,hPayload,hCtx,hBind,hStart,hNext⟩ := hp
  have hT := frameTower_block_current_core B hdom hsh hx0 hPins W v vd ha y cs e he k before p.data p.tr hs
  unfold frameTowerBlockCurrentCore at hT
  dsimp only [ZkSDXBV1.bvView] at hT hPayload
  obtain ⟨hR,hB,hS,hM,hE,hC,hF⟩ := hPayload
  have hNew := frameTower_middle_replace B hdom hsh hx0 W v vd _ k _ before.binding ws q.2.2 cs.2 _ _ hT hF
  have hPublic := hNew
  rw [hBind,hStart,hNext] at hPublic
  unfold frameTowerPinned
  refine ⟨active,before,ws,q,p,act,t,hsrc,hq,hframe,hpn,hbody,hcur,hs,huni,hm,hrel,hprep,hfirst,hbase,?_,hCtx,hBind,hStart,hNext,hPublic⟩
  dsimp only [ZkSDXBV1.bvView]
  exact ⟨hR,hB,hS,hM,hE,hC,hF,hNew⟩

/-- Original incoming-tag discrimination after the COMPLETE current tower bytes have been attached. -/
theorem frameTower_start_control (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) (salts : JTowerSaltCoins)
    (bytes : List UInt8) (ws' : Dig) (hne : ws' ≠ ZkSDXCC1.ccInTag (extend (vJ B W v)) k.val)
    (h : frameTowerPublicMiddleGet B hdom hsh hx0 W v vd x1 k x2 salts = .ok bytes) :
    frameTowerMiddleGet B hdom hsh hx0 W v vd x1 k x2 (publicContext (extend (vJ B W v))).1 ws'
      (ZkSDXCC1.ccInTag (extend (vJ B W v)) (k.val+1)) salts ≠ .ok bytes := by
  exact ZkSDXCC1.cc_start_control B hdom hsh hx0 W v vd x1 k x2 _ _ _ _ ws' hne h

/-- A pure complete middle getter returns the exact original frame at its original list position. -/
noncomputable def frameTowerPublicAt (e : Ends) (k : Fin blocks) : Prop :=
  let u := extend (vJ B W v)
  let x1 := ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs
  let x2 := (d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
  ∃ fr : List UInt8,e.stages.block.2.1[k.val]?=some fr ∧
    frameTowerPublicMiddleGet B hdom hsh hx0 W v vd x1 k x2 cs.2=.ok fr ∧
    ∀ ws' : Dig,ws' ≠ ZkSDXCC1.ccInTag u k.val →
      frameTowerMiddleGet B hdom hsh hx0 W v vd x1 k x2 (publicContext u).1 ws'
        (ZkSDXCC1.ccInTag u (k.val+1)) cs.2 ≠ .ok fr

include ha in
/-- The actual public complete getter and its incoming-tag control hold at every original frame. -/
theorem frameTower_public_at (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin blocks) :
    frameTowerPublicAt B hdom hsh hx0 hPins W v vd y cs e k := by
  have hp := frameTower_pinned B hdom hsh hx0 hPins W v vd ha y cs e he k
  unfold frameTowerPinned at hp
  obtain ⟨_,_,_,q,_,_,_,_,_,hframe,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hPub⟩ := hp
  exact ⟨q.2.1,hframe,hPub.2,fun ws' hne => frameTower_start_control B hdom hsh hx0 W v vd _ k _ cs.2 _ ws' hne hPub.2⟩

/-- One accepted packet: COMPLETE original IN/OUT and all26 middle bytes on CURRENT retained views. -/
noncomputable def frameTowerReady (e : Ends) : Prop :=
  frameTowerEndpointsAt B hdom hsh hx0 hPins W v vd ha y cs hc e ∧
    ∀ k : Fin ZK60.J.blocks,frameTowerPinned B hdom hsh hx0 hPins W v vd y cs e k ∧
      frameTowerPublicAt B hdom hsh hx0 hPins W v vd y cs e k

/-- Endpoint acceptance selects ONE original packet and all middle statements hold on that SAME packet. -/
theorem frameTower_ready :
    ∃ e : Ends,EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e ∧ frameTowerReady B hdom hsh hx0 hPins W v vd ha y cs hc e := by
  obtain ⟨e,he,hEnds⟩ := frameTower_endpoint_ready B hdom hsh hx0 hPins W v vd ha y cs hc
  exact ⟨e,he,hEnds,fun k => ⟨frameTower_pinned B hdom hsh hx0 hPins W v vd ha y cs e he k,
    frameTower_public_at B hdom hsh hx0 hPins W v vd ha y cs e he k⟩⟩

/-- Clearing ONLY the tower of the newly assembled complete payload yields an empty tower. -/
theorem frameTower_clear_tower (f : ZK60.J.Blk.JFrame) : ({f with tower:=[]} : ZK60.J.Blk.JFrame).tower=[] := rfl

/-- Own composition control: the ORIGINAL encoder refuses clearing the tower of the complete CURRENT payload. -/
def frameTowerControl : Prop :=
  ∀ (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k)))
    (salts : JTowerSaltCoins) (b ws et : Dig) (bytes : List UInt8),
    B1StageOps.encodeBlockJPure ((incCfg cfg vd).middle k).geom true k
      {frameTowerMiddleFrame B hdom hsh hx0 W v vd x1 k x2 salts with tower:=[]} b ws et ≠ .ok bytes

theorem frameTower_failure : frameTowerControl B hdom hsh hx0 W v vd := by
  intro x1 k x2 salts b ws et bytes
  exact ZkSDXMF1.mf_encode_empty_tower _ true k _ b ws et bytes
    (frameTower_clear_tower (frameTowerMiddleFrame B hdom hsh hx0 W v vd x1 k x2 salts))

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL admRunS accepting sample, universal admitted input/verdict/full coins, complete original frames.
Own full-payload tower-clearing refusal and actual public-frame incoming-tag discrimination are INSIDE honestAccepts. Final Dp NV is separate. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1=admTokS
  honestAccepts x := ∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin ZK60.J.blocks → JBlkFirstRung) (tB : Fin ZK60.J.blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit),∃ (v : Fin (B.FM W).k → Dig) (ha : goodAt B admDom admSh ⟨x⟩ W v),
      ∀ (vd : ℕ) (hc : Nonempty (AdmissibleFor admRunS vd)) (y : AdmissibleFor admRunS vd)
        (cs : JFullSaltedCoins rJ tJ rB tB),
        (∃ e : Ends,EndsOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e ∧
          frameTowerReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs hc e) ∧
        frameTowerControl B admDom admSh ⟨x⟩ W v vd

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd hc y cs =>
    ⟨frameTower_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs hc,
      frameTower_failure B admDom admSh ⟨admX⟩ W v vd⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DFrameTower
