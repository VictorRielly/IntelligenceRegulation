/-
CURRENT middle frames, part 2: ALL 26 middle frames at the SAME accepted run.

For every block `k`, at EXACTLY the `basePacketPinned e k` witness (the original chain entry `before`,
its emitted frame `q`, the native A / M / H prefix, body, end and retained source `p`, and every older
fact): the native A / H / M roots are the public roots `mfRoots`, the native draw is `blkBgaU`, the
native slot list is the CURRENT ordered retained list `List.ofFn (blockViewProof .. x1 k x2)`, the native
mask opening is the pure CURRENT D2 M-opening `mfMaskOf .. x2`, the end tag is the public position tag,
the binding / sealed-root context is preserved, and the emitted frame bytes are the pure getter
`mfBlockGet` at the CURRENT views `x1` / `x2`, with the enclosing `before.binding`, the original wire
start `ws`, the original end tag `q.2.2` and the native compact tower bytes on `p.data.1` / `p.tr` as
explicit data. No premise beyond `EndsOk` (and `goodAt`).
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXMF1

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXMF2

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
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXMF1 (mfRoots mfMaskOf mfFrame mfBlockGet)

/-- The ACTUAL middle M tree root, at the installed M tree id, is the public `middleMaskTree` root. -/
theorem mf_mroot (u : ℕ → Dig) (k : Fin blocks) :
    (levelsOfV u (jTreeDepth (.inl (.segM (blkSeg k)))) (jBlkBase + jBlkLen * k.val + 2 +
      treePtLen (.inr (.blkA k)))).getRoot = (middleMaskTree u k).getRoot := by
  unfold middleMaskTree
  rfl

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)
  (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

/-- **Block `k` CURRENT middle frame at the SAME accepted run.** EXACTLY the witness and every fact of
`basePacketPinned e k`, and at THAT `before` / `ws` / `q` / `p`: the native roots are the public roots,
the native draw is public, the native slot list and mask opening are the CURRENT retained getters, the
end tag is the public position tag, the binding / sealed-root context is preserved, and the emitted
frame bytes are `mfBlockGet` at the CURRENT `x1` / `x2` with `before.binding`, `ws`, `q.2.2` and the
native compact tower bytes on `p.data.1` / `p.tr` as data. -/
noncomputable def mfBlockOk (e : Ends) (k : Fin blocks) : Prop :=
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
      mfBlockGet B hdom hsh hx0 W v vd x1 k x2 before.binding ws q.2.2 tow.1 = .ok q.2.1)

include ha in
/-- **CURRENT middle frame theorem, every block.** From the accepted branch's `EndsOk` alone: the
`basePacketPinned` witness is constructed by `basePacket_pinned`; the slot list, mask opening, roots,
draw, end tag and encoder equation are derived at that SAME witness. -/
theorem mf_block (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin blocks) :
    mfBlockOk B hdom hsh hx0 hPins W v vd y cs e k := by
  have hc := SolB1DBasePacket.basePacket_pinned B hdom hsh hx0 hPins W v vd ha y cs e he k
  unfold SolB1DBasePacket.basePacketPinned at hc
  obtain ⟨active, before, ws, q, p, act, t, hsrc, hq, hframe, hpn, hb, hcur, hs, huni, hm, hrel, hprep,
    hfirst, hbase⟩ := hc
  have hStg := B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd)
  -- the CURRENT ordered slot list
  have hl := SolB1DSourceRun.block_body_loop hL (incCfg cfg vd) hStg
    (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) k before act (blkBgaU (extend (vJ B W v)) k)
    (middleMaskTree (extend (vJ B W v)) k) t (fun _ => zeroDig) (extend (vJ B W v)) (blkB0 k)
    p.sps p.cur p.mask p.tr hb
  unfold SolB1DMidCode.midBodySlots at hl
  rw [hsrc.1] at hl
  let head : EndpointSlotHead := ⟨zeroDig, zeroDig, zeroDig, [], t⟩
  have hv := SolB1DProofValues.block_loop_proofs hR hW hIn hOut cfg dBase
    (astJoint_coins_eq rJ (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      tJ (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v)))
    (fun k => astBlk_coins_eq (rB k) (astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB k) (astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
    vd y cs hL hdom hsh hx0 (vJ B W v) ha l2Fix k head before.owner.pairs before.joint.census
    (fun _ => zeroDig) act p.sps p.cur hsrc.2 (by rw [ZkSD2BlkG.segOf_ns]; exact hl)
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
  unfold mfBlockOk
  refine ⟨active, before, ws, q, p, act, t, hsrc, hq, hframe, hpn, hb, hcur, hs, huni, hm, hrel, hprep,
    hfirst, hbase, ?_⟩
  dsimp only at hN ⊢
  rw [ZkSDXBV2.bv_blk_base k] at hN
  generalize ham : (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (incCfg cfg vd)
    (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) k before).res (fun _ => zeroDig)
    (extend (vJ B W v)) (jBlkBase + jBlkLen * k.val) = am at hN ⊢
  generalize hhh : (jBlkDrawHProg L hL cs (.inr (.blkH k)) (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs)
    k am.2.1.root am.2.2.getRoot am.1).res (fun _ => zeroDig) (extend (vJ B W v))
    (jBlkBase + jBlkLen * k.val + jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k)))) = hh at hN ⊢
  obtain ⟨hA, hH, hM, hB, hE, hT, hC⟩ := hN
  rw [mf_mroot] at hM hE
  obtain ⟨r1, r2, r3⟩ := ZkSDXMF1.mf_roots_spec (extend (vJ B W v)) k
  refine ⟨?_, hB, hsps, hmask, hT, hC, ?_⟩
  · rw [hA, hH, hM, ← r1, ← r2, ← r3]
  · unfold mfBlockGet mfFrame
    rw [r1, r2, r3, ← hsps, ← hmask]
    exact hE

include ha in
/-- The getter's success, exposed: at the actual accepted run, block `k`'s emitted frame is `mfBlockGet`
at the CURRENT views, with some enclosing binding, wire start, end tag and tower bytes (those of `mf_block`). -/
theorem mf_get_ok (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin blocks) :
    ∃ (binding ws et : Dig) (tow : List UInt8) (fr : List UInt8),
      e.stages.block.2.1[k.val]? = some fr ∧
      mfBlockGet B hdom hsh hx0 W v vd
        (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)) k
        ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k)))
        binding ws et tow = .ok fr := by
  have h := mf_block B hdom hsh hx0 hPins W v vd ha y cs e he k
  unfold mfBlockOk at h
  obtain ⟨_, before, ws, q, _, _, _, _, _, hframe, _, _, _, _, _, _, _, _, _, _, hmf⟩ := h
  dsimp only at hmf
  exact ⟨before.binding, ws, q.2.2, _, q.2.1, hframe, hmf.2.2.2.2.2.2⟩

/-- **MIDDLE FRAMES, combined.** One `Ends` of the accepted run carries the complete CURRENT first and
BASE packet statement and, for EVERY block, the CURRENT middle frame equations at the SAME pinned witness. -/
noncomputable def mfReady (e : Ends) : Prop :=
  SolB1DBasePacket.basePacketReady B hdom hsh hx0 hPins W v vd y cs e ∧
  ∀ k : Fin blocks, mfBlockOk B hdom hsh hx0 hPins W v vd y cs e k

include ha in
/-- The accepted branch supplies one `Ends` with `EndsOk` and the combined middle frame statement. -/
theorem mf_ready :
    ∃ e : Ends, EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e ∧ mfReady B hdom hsh hx0 hPins W v vd y cs e := by
  obtain ⟨e, he, hb⟩ := SolB1DBasePacket.basePacket_ready B hdom hsh hx0 hPins W v vd ha y cs
  exact ⟨e, he, hb, fun k => mf_block B hdom hsh hx0 hPins W v vd ha y cs e he k⟩

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL accepting deployed vectors realize the combined middle frame statement (all 26 blocks) at one
`Ends`, for every admitted input, verdict and installed full coin; the getter's own controls (empty
tower refused by the original encoder; a changed A root word changes or refuses the encoded bytes)
are inside the specification, at the same instance. Component witness; the final Dp NV is separate. -/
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
        mfReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
        ZkSDXMF1.mfTowerControl B admDom admSh ⟨x⟩ W v vd ∧ ZkSDXMF1.mfRootControl B admDom admSh ⟨x⟩ W v vd

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX, rfl, ?_⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v, ha, _⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v, ha, fun vd y cs =>
    ⟨mf_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs,
      ZkSDXMF1.mf_tower_control B admDom admSh ⟨admX⟩ W v vd,
      ZkSDXMF1.mf_root_control B admDom admSh ⟨admX⟩ W v vd⟩⟩

/-- The getter's encoder-refusal control, as a standalone statement at the actual instance types. -/
theorem nonVacuity_discriminates {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
    {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
    {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R}
    {dBase : ShieldSample.Draws} {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
    (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ) :
    ZkSDXMF1.mfTowerControl B hdom hsh hx0 W v vd :=
  ZkSDXMF1.mf_tower_control B hdom hsh hx0 W v vd

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXMF2
