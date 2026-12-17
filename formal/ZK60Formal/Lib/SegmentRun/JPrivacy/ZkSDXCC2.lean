/-
Combined chain, part 2: the SAME ClaimsPin / middle frame existential, rebuilt at the ONE combined
chain witness, for ALL 26 blocks.

`ccBlockOk e k` is EXACTLY the single `mfBlockOk` existential (`active` / `before` / `ws` / `q` / `p` /
`act` / `t` with every original custody, chain, frame-position, native prefix / body / end, retained
source, uniqueness, map, ClRel, prep, first packet, BASE packet and middle frame fact) extended INSIDE
THE SAME existential by: the public immutable context `contextAt (publicContext u) before`, the public
binding `before.binding = (publicContext u).1`, the public incoming tag `ws = ccInTag u k` and the
public outgoing tag `q.2.2 = ccInTag u (k + 1)`.

`cc_block` constructs it from `EndsOk` alone: the witness comes from the ONE combined chain induction
`ZkSDXCC1.cc_stages` (custody, context and incoming tag together); the SAME `ClaimsPinData` is then
rebuilt at that witness with the existing `claimsPin_native` / `claimsPin_normal` / `claimsPin_open` /
`claimsPin_prep` and current getter laws (`cc_claims_of`), the first and BASE packet facts with the
existing same-source lemmas, and the middle frame facts with the generic native cut `mf_native_frame`.
No paired witnesses, no before-state equality from frame equality, no new final premise.

`cc_get_public_ok`: the emitted frame of block `k` is the ORIGINAL `encodeBlockJPure` getter
`mfBlockGet` on the CURRENT views with the PUBLIC binding, PUBLIC incoming tag and PUBLIC outgoing tag;
tower bytes stay explicit native data; and no other incoming tag yields the same bytes.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXCC1
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXMF2

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXCC2

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.Circuit (GF)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (NativeConfig NativeSample)
open ProverTower (Committed)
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
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm verdict_asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg blkBgaU blkB0)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMidCode (middleMaskTree)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams
  (astJointRung astJointTail astBlkRung astBlkTail astJoint_coins_eq astBlk_coins_eq astQs)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg
  (jBlkFixedProg jBlkBodyProg jBlkCommitAMProg jBlkCommitAMLen jBlkDrawHProg jBlkDrawHLen jBlkLen blkSrcA blkSrcH
    posTagOfVJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk (blockTowerFixedProg blkTowerLen)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsPin (ClaimsPinData claimsPinNativeOk claimsPinPrepOk)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt (claimsRetainedBlock claimsRetainedSource)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSourceRun (sourceCustody)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFramePublic (frameContext contextAt publicContext)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstPacket (firstPacketBlockCurrentCore)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DBasePacket (basePacketBlockCurrentCore)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXMF1 (mfRoots mfMaskOf mfFrame mfBlockGet)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXCC1 (ccInTag ccInv)

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)
  (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

/-! ## 1. The SAME ClaimsPin data at a GIVEN chain witness -/

/-- The ClaimsPin facts after the chain entry, at a GIVEN `active` / `before` / `ws` / `q`: the SAME
`ClaimsPinData` and body normal form as `claimsPinAt`, with every retained-getter fact. -/
noncomputable def ccClaimsAt (k : Fin blocks) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig) :
    Prop :=
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let C := incCfg cfg vd
  let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
  let x2 := (d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
  ∃ (p : ClaimsPinData) (act : Bool) (t : Tr),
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
    ∀ (a h : Committed) (outer : Tr),claimsPinPrepOk B hdom hsh hx0 W v vd x1 k x2 p.data a h outer

include ha in
/-- At ANY accepted original chain entry with original source custody, the SAME `ClaimsPinData` and
all retained-getter facts are rebuilt by the existing `claimsPin_native` / `claimsPin_normal` /
`claimsPin_open` / `claimsPin_prep` and current getter laws (the argument of `claimsPin_at`, at the
GIVEN witness instead of a separately extracted one). -/
theorem cc_claims_of (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig) (q : WireRun.RunState Committed × Frame × Dig)
    (hsrc : sourceCustody (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).prepared before)
    (hq : ((jBlkFixedProg L hL cs (incCfg cfg vd) (LeafRuleRunC.shieldBad (dInstStatic cfg vd))
      (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) k active before ws).res
      (fun _ => zeroDig) (extend (vJ B W v)) (jBlkBase+jBlkLen*k.val)).1 = some q) :
    ccClaimsAt B hdom hsh hx0 hPins W v vd y cs k active before ws := by
  unfold ccClaimsAt
  intro u s C x1 x2
  have hStg := B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd)
  obtain ⟨p,hpn⟩ := SolB1DClaimsPin.claimsPin_native hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k)))
    (.inr (.blkH k)) rfl C (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) hStg s k active before ws
    (fun _ => zeroDig) u (jBlkBase+jBlkLen*k.val) q hq
  obtain ⟨act,t,hbody⟩ := SolB1DClaimsPin.claimsPin_normal hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k)))
    (.inr (.blkH k)) rfl C (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) s k active before ws (fun _ => zeroDig) u
    (jBlkBase+jBlkLen*k.val) p hpn
  have hb : (jBlkBodyProg L hL C s k before act (blkBgaU u k) (middleMaskTree u k) t).res
      (fun _ => zeroDig) u (blkB0 k) = (some (p.sps,p.cur),p.mask,p.tr) := hbody
  have hl := SolB1DSourceRun.block_body_loop hL C hStg s k before act (blkBgaU u k) (middleMaskTree u k) t
    (fun _ => zeroDig) u (blkB0 k) p.sps p.cur p.mask p.tr hb
  unfold SolB1DMidCode.midBodySlots at hl
  rw [hsrc.1] at hl
  let head : EndpointSlotHead := ⟨zeroDig,zeroDig,zeroDig,[],t⟩
  have hn : ((B1StageOps.ownedSlotsFixedProg L hL (C.middle k) (fun _ => (C.middle k).endpointLogN)
      (Blk.selected k.val) ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k) s.prepared (.block k.val)
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 (shdSegNS (blkSeg k)) act 0
      (OwnedSchedule.slotStart head before.owner.pairs before.joint.census)).res (fun _ => zeroDig) u (blkB0 k)).1 =
        some (p.sps,p.cur) := by
    rw [ZkSD2BlkG.segOf_ns]
    exact hl
  have hv := SolB1DProofValues.block_loop_proofs hR hW hIn hOut cfg dBase
    (astJoint_coins_eq rJ (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      tJ (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v)))
    (fun k => astBlk_coins_eq (rB k) (astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB k) (astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
    vd y cs hL hdom hsh hx0 (vJ B W v) ha l2Fix k head before.owner.pairs before.joint.census
    (fun _ => zeroDig) act p.sps p.cur hsrc.2 hn
  have hview := hv.trans (SolB1DViewProofs.block_list_view B hdom hsh hx0 hPins W v vd ha y cs k)
  have hc := SolB1DClaimsRead.claims_block_body hL C hStg s k before act (blkBgaU u k) (middleMaskTree u k) t
    (fun _ => zeroDig) u (blkB0 k) p.sps p.cur p.mask p.tr hb
  rw [hview] at hc
  change claimsRetainedBlock B hdom hsh hx0 W v vd x1 k x2 = some p.cur.acc.claims at hc
  have ho := SolB1DClaimsPin.claimsPin_open hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl C
    (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) s k active before ws (fun _ => zeroDig) u
    (jBlkBase+jBlkLen*k.val) p hpn
  have hs : claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some p.data := by
    unfold claimsRetainedSource
    rw [hc]
    exact SolB1DClaimsAt.claims_source_of_opening (C.middle k) p.cur.acc.claims p.data ho
  exact ⟨p,act,t,hpn,hb,hc,hs,
    fun data hd => Option.some.inj (hd.symm.trans hs),SolB1DClaimsRead.claims_opening_map _ _ _ _ ho,
    SolB1DClaimsAt.claims_block_body_rel hL C hStg s k before act (blkBgaU u k) (middleMaskTree u k) t
      (fun _ => zeroDig) u (blkB0 k) p.sps p.cur p.mask p.tr hb,
    fun a h outer => SolB1DClaimsPin.claimsPin_prep B hdom hsh hx0 hPins W v vd ha y cs e he k p.data hs a h outer⟩

/-! ## 2. The combined block statement -/

/-- **Block `k` at the ONE combined chain witness.** EXACTLY the single `mfBlockOk` existential with
ALL its facts, extended INSIDE THE SAME existential by the public immutable context of `before`, the
public binding, the public incoming tag `ws = ccInTag u k` and the public outgoing tag
`q.2.2 = ccInTag u (k + 1)`. -/
noncomputable def ccBlockOk (e : Ends) (k : Fin blocks) : Prop :=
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
      (am.2.1.root, hh.2.1.root, am.2.2.getRoot) = mfRoots u k ∧
      hh.1 = blkBgaU u k ∧
      p.sps = List.ofFn (fun t => blockViewProof B hdom hsh hx0 W v vd x1 k x2 t) ∧
      p.mask = mfMaskOf B W v k x2 ∧
      q.2.2 = posTagOfVJ u (ZkSDRead.blkBase k + blkTowerLen k) ∧
      frameContext q.1 = frameContext before ∧
      mfBlockGet B hdom hsh hx0 W v vd x1 k x2 before.binding ws q.2.2 tow.1 = .ok q.2.1) ∧
    contextAt (publicContext u) before ∧
    before.binding = (publicContext u).1 ∧
    ws = ccInTag u k.val ∧
    q.2.2 = ccInTag u (k.val + 1)

include ha in
/-- **Combined chain theorem, every block.** From the accepted branch's `EndsOk` alone: ONE witness
from the combined chain induction `cc_stages` (custody + public context + public incoming tag), the
SAME ClaimsPin data rebuilt at it (`cc_claims_of`), the first / BASE packet facts and the middle frame
facts at that same witness. -/
theorem cc_block (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin blocks) :
    ccBlockOk B hdom hsh hx0 hPins W v vd y cs e k := by
  have hp := ZkSDXCC1.cc_stages hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig)
    (extend (vJ B W v)) e.stages he.1
  dsimp only at hp
  rw [verdict_asAdm y] at hp
  obtain ⟨active, before, ws, q, hI, hq, hframe⟩ := hp.2.2 k
  have hStg := B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd)
  have hnext := ZkSDXCC1.cc_step hL cs (incCfg cfg vd) (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) hStg
    (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) (fun _ => zeroDig) (extend (vJ B W v))
    k active before ws q hI hq
  have hcl := cc_claims_of B hdom hsh hx0 hPins W v vd ha y cs e he k active before ws q hI.1 hq
  unfold ccClaimsAt at hcl
  dsimp only at hcl
  obtain ⟨p, act, t, hpn, hb, hcur, hs, huni, hm, hrel, hprep⟩ := hcl
  have hfirst := SolB1DFirstPacket.firstPacket_block_current_core B hdom hsh hx0 hPins W v vd ha y cs e he k
    (incCfg cfg vd) before p.data hs p.tr
  have hbase := SolB1DBasePacket.basePacket_block_current_core B hdom hsh hx0 hPins W v vd ha y cs e he k
    before p.data p.tr hs
  -- the CURRENT ordered slot list
  have hl := SolB1DSourceRun.block_body_loop hL (incCfg cfg vd) hStg
    (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) k before act (blkBgaU (extend (vJ B W v)) k)
    (middleMaskTree (extend (vJ B W v)) k) t (fun _ => zeroDig) (extend (vJ B W v)) (blkB0 k)
    p.sps p.cur p.mask p.tr hb
  unfold SolB1DMidCode.midBodySlots at hl
  rw [hI.1.1] at hl
  let head : EndpointSlotHead := ⟨zeroDig, zeroDig, zeroDig, [], t⟩
  have hv := SolB1DProofValues.block_loop_proofs hR hW hIn hOut cfg dBase
    (astJoint_coins_eq rJ (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      tJ (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v)))
    (fun k => astBlk_coins_eq (rB k) (astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB k) (astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
    vd y cs hL hdom hsh hx0 (vJ B W v) ha l2Fix k head before.owner.pairs before.joint.census
    (fun _ => zeroDig) act p.sps p.cur hI.1.2 (by rw [ZkSD2BlkG.segOf_ns]; exact hl)
  have hsps := hv.trans (SolB1DViewProofs.block_list_view B hdom hsh hx0 hPins W v vd ha y cs k)
  -- the CURRENT D2 M-opening
  have hmo := SolB1DMidCode.middle_body_nativeOpening cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 (vJ B W v) ha
    y cs k before act (middleMaskTree (extend (vJ B W v)) k) t p.sps p.cur p.mask p.tr hb
  have hmask : p.mask = mfMaskOf B W v k
      ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs)
        (cs.1.2 (blkSeg k))) := by
    unfold mfMaskOf
    rw [SolB1DEndPayloads.payload_mask_view B hdom hsh hx0 hPins W v vd ha y (proofCoins B hdom hsh hx0 W v cs)
        cs.1.2 (blkSeg k),
      SolB1DEndPayloads.payload_mask_salts B hdom hsh hx0 hPins W v vd y (proofCoins B hdom hsh hx0 W v cs)
        cs.1.2 (blkSeg k)]
    exact hmo
  -- the generic native frame cut at the SAME witness
  have hN := ZkSDXMF1.mf_native_frame hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl
    (incCfg cfg vd) (LeafRuleRunC.shieldBad (dInstStatic cfg vd))
    (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) k active before ws (fun _ => zeroDig)
    (extend (vJ B W v)) (jBlkBase + jBlkLen * k.val) p q hpn hq
  unfold ZkSDXMF1.mfNativeFrameOk at hN
  unfold ccBlockOk
  refine ⟨active, before, ws, q, p, act, t, hI.1, hq, hframe, hpn, hb, hcur, hs, huni, hm, hrel, hprep,
    hfirst, hbase, ?_, hI.2.1, ZkSDXCC1.cc_binding _ _ _ _ _ hI, hI.2.2, hnext.2.2⟩
  dsimp only at hN ⊢
  rw [ZkSDXBV2.bv_blk_base k] at hN
  generalize ham : (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (incCfg cfg vd)
    (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) k before).res (fun _ => zeroDig)
    (extend (vJ B W v)) (jBlkBase + jBlkLen * k.val) = am at hN ⊢
  generalize hhh : (jBlkDrawHProg L hL cs (.inr (.blkH k)) (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs)
    k am.2.1.root am.2.2.getRoot am.1).res (fun _ => zeroDig) (extend (vJ B W v))
    (jBlkBase + jBlkLen * k.val + jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k)))) = hh at hN ⊢
  obtain ⟨hA, hH, hM, hB, hE, hT, hC⟩ := hN
  rw [ZkSDXMF2.mf_mroot] at hM hE
  obtain ⟨r1, r2, r3⟩ := ZkSDXMF1.mf_roots_spec (extend (vJ B W v)) k
  refine ⟨?_, hB, hsps, hmask, hT, hC, ?_⟩
  · rw [hA, hH, hM, ← r1, ← r2, ← r3]
  · unfold mfBlockGet mfFrame
    rw [r1, r2, r3, ← hsps, ← hmask]
    exact hE

/-- The combined statement refines the MF9 statement: forgetting the four public facts gives EXACTLY
`mfBlockOk` at the SAME witness. -/
theorem cc_to_mf (e : Ends) (k : Fin blocks) (h : ccBlockOk B hdom hsh hx0 hPins W v vd y cs e k) :
    ZkSDXMF2.mfBlockOk B hdom hsh hx0 hPins W v vd y cs e k := by
  unfold ccBlockOk at h
  unfold ZkSDXMF2.mfBlockOk
  obtain ⟨active, before, ws, q, p, act, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩ := h
  exact ⟨active, before, ws, q, p, act, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-! ## 3. Getter with public binding and tags -/

include ha in
/-- **Public getter.** At the actual accepted run, block `k`'s emitted frame is the ORIGINAL
`encodeBlockJPure` getter `mfBlockGet` on the CURRENT views with the PUBLIC binding
`(publicContext u).1`, the PUBLIC incoming tag `ccInTag u k` and the PUBLIC outgoing tag
`posTagOfVJ u (blkBase k + blkTowerLen k)` (also `= ccInTag u (k + 1)`); the tower bytes are explicit
native data; and ANY other incoming tag gives different bytes or a refusal. -/
theorem cc_get_public_ok (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin blocks) :
    let u := extend (vJ B W v)
    let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
    let x2 := (d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
    ∃ (tow : List UInt8) (fr : List UInt8),
      e.stages.block.2.1[k.val]? = some fr ∧
      posTagOfVJ u (ZkSDRead.blkBase k + blkTowerLen k) = ccInTag u (k.val + 1) ∧
      mfBlockGet B hdom hsh hx0 W v vd x1 k x2 (publicContext u).1 (ccInTag u k.val)
        (posTagOfVJ u (ZkSDRead.blkBase k + blkTowerLen k)) tow = .ok fr ∧
      ∀ ws' : Dig, ws' ≠ ccInTag u k.val →
        mfBlockGet B hdom hsh hx0 W v vd x1 k x2 (publicContext u).1 ws'
          (posTagOfVJ u (ZkSDRead.blkBase k + blkTowerLen k)) tow ≠ .ok fr := by
  intro u x1 x2
  have h := cc_block B hdom hsh hx0 hPins W v vd ha y cs e he k
  unfold ccBlockOk at h
  obtain ⟨_, before, ws, q, _, _, _, _, _, hframe, _, _, _, _, _, _, _, _, _, _, hmf, _, hbind, hws, hnext⟩ := h
  dsimp only at hmf
  obtain ⟨_, _, _, _, hT, _, hE⟩ := hmf
  rw [hbind, hws, hT] at hE
  refine ⟨_, q.2.1, hframe, hT.symm.trans hnext, hE, ?_⟩
  intro ws' hne
  exact ZkSDXCC1.cc_start_control B hdom hsh hx0 W v vd x1 k x2 _ _ _ _ ws' hne hE

/-- The public getter statement as a predicate (for the specification). -/
noncomputable def ccPublicGet (e : Ends) (k : Fin blocks) : Prop :=
  let u := extend (vJ B W v)
  let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
  let x2 := (d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
  ∃ (tow : List UInt8) (fr : List UInt8),
    e.stages.block.2.1[k.val]? = some fr ∧
    posTagOfVJ u (ZkSDRead.blkBase k + blkTowerLen k) = ccInTag u (k.val + 1) ∧
    mfBlockGet B hdom hsh hx0 W v vd x1 k x2 (publicContext u).1 (ccInTag u k.val)
      (posTagOfVJ u (ZkSDRead.blkBase k + blkTowerLen k)) tow = .ok fr ∧
    ∀ ws' : Dig, ws' ≠ ccInTag u k.val →
      mfBlockGet B hdom hsh hx0 W v vd x1 k x2 (publicContext u).1 ws'
        (posTagOfVJ u (ZkSDRead.blkBase k + blkTowerLen k)) tow ≠ .ok fr

/-! ## 4. One accepted run, all 26 blocks -/

/-- **COMBINED CHAIN, ready.** One `Ends` of the accepted run carries the complete MF9 statement and,
for EVERY block, the combined statement at ONE witness and the public getter. -/
noncomputable def ccReady (e : Ends) : Prop :=
  ZkSDXMF2.mfReady B hdom hsh hx0 hPins W v vd y cs e ∧
  ∀ k : Fin blocks, ccBlockOk B hdom hsh hx0 hPins W v vd y cs e k ∧ ccPublicGet B hdom hsh hx0 hPins W v vd y cs e k

include ha in
theorem cc_ready :
    ∃ e : Ends, EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e ∧ ccReady B hdom hsh hx0 hPins W v vd y cs e := by
  obtain ⟨e, he, hm⟩ := ZkSDXMF2.mf_ready B hdom hsh hx0 hPins W v vd ha y cs
  exact ⟨e, he, hm, fun k => ⟨cc_block B hdom hsh hx0 hPins W v vd ha y cs e he k,
    cc_get_public_ok B hdom hsh hx0 hPins W v vd ha y cs e he k⟩⟩

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL accepting deployed vectors realize the combined chain statement (all 26 blocks, ONE witness
each, public context / binding / incoming / outgoing tag) at one `Ends`, for every admitted input,
verdict and installed full coin. The control is INSIDE: at that SAME run and every block, the actual
emitted frame is NOT produced by the original getter with ANY incoming tag other than the public one
(`ccPublicGet`, built from `cc_block`), and the generic wire-start getter control holds at the actual
geometry. Component witness; the final Dp NV is separate. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := ∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit), ∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB), (∃ e : Ends,
        EndsOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e ∧
        ccReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
        ZkSDXCC1.ccStartControl B admDom admSh ⟨x⟩ W v vd

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX, rfl, ?_⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v, ha, _⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v, ha, fun vd y cs =>
    ⟨cc_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs,
      ZkSDXCC1.cc_start_control B admDom admSh ⟨admX⟩ W v vd⟩⟩

/-- The wire-start getter control, as a standalone statement at the actual instance types. -/
theorem nonVacuity_discriminates {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
    {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
    {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R}
    {dBase : ShieldSample.Draws} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
    (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ) :
    ZkSDXCC1.ccStartControl B hdom hsh hx0 W v vd :=
  ZkSDXCC1.cc_start_control B hdom hsh hx0 W v vd

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXCC2
