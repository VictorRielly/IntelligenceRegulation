/-
CURRENT middle frames, part 1: the pure middle frame getter and the generic native frame cut.

`mfBlockGet` is the ORIGINAL block encoder `encodeBlockJPure` at the actual middle geometry
`((incCfg cfg vd).middle k).geom`, revision flag `true` and index `k`, applied to the frame whose
three roots are the public fixed-answer roots at the original block prefix (A tree at `base + 2`,
M tree `middleMaskTree` at `base + 2 + treePtLen (blkA k)`, H tree at `base + jBlkCommitAMLen + 7 + 3`,
`base = jBlkBase + jBlkLen * k`), whose slot list is the CURRENT ordered retained list
`List.ofFn (blockViewProof .. x1 k x2)`, whose mask opening is the pure CURRENT D2 M-opening of `x2`
at the public mask tree and sample, and whose tower bytes are an explicit argument. The enclosing
binding, wire start, end tag and tower bytes are explicit data.

The generic native cut `mf_native_frame`: at ANY prefix state, every successful original block whose
prefix / body / end satisfies `claimsPinNativeOk` emits exactly the original encoder's bytes at those
public roots, its own slot list and mask opening and the native compact tower bytes on `data.1` /
`tr`, with end tag the public position tag. Its only inputs are the original computation equations.

Controls: the original encoder refuses an empty tower, and changing the A root word of an encoded
frame changes or refuses the encoding.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DBasePacket
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DEndPayloads
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXCol2

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXMF1

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.Circuit (GF)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (NativeConfig NativeSample)
open ProverTower (Committed)
open ProverCommit (OracleData)
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (d2At goodAt)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput jBlkBase)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofRetainedL1 blockViewProof)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMidCode (middleMaskTree)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astQs)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg
  (jBlkFixedProgGen jBlkCommitAMProg jBlkCommitAMLen jBlkDrawHProg jBlkDrawHLen jBlkLen blkSrcA blkSrcH posTagOfVJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (encodeBlockJPure)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk (blockTowerFixedProg blkTowerLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsPin (ClaimsPinData claimsPinEndAt claimsPinNativeOk)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFramePublic (frameContext)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMProof (openMask256)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (segIdx)
open ZK60.J.Blk (JFrame jValidates jLimit)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (blockTowerCap)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (packMaskPure)

/-! ## 1. Generic native frame cut -/

section Generic

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The ORIGINAL end assembly, at abstract committed A / H, encodes its frame with the SAME slot list,
mask opening and native compact tower bytes; the end tag is the public position tag, and the binding /
sealed root context is preserved. -/
theorem mf_end_encoded {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (k : Fin blocks) (act : Bool)
    (before : WireRun.RunState Committed) (ws : Dig) (a h : Committed) (mRoot : Dig)
    (p : ClaimsPinData) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ)
    (q : WireRun.RunState Committed × Frame × Dig)
    (hq : (claimsPinEndAt hL cs C s k act before ws a h mRoot p H u base).1 = some q) :
    encodeBlockJPure (C.middle k).geom true k
      ⟨a.oracle.root, h.oracle.root, mRoot, p.sps, p.mask,
        ((blockTowerFixedProg L hL cs k a h p.data.1 p.tr (s.middle k).tower).res H u base).1⟩
      before.binding ws q.2.2 = .ok q.2.1 ∧
    q.2.2 = posTagOfVJ u (base + blkTowerLen k) ∧ frameContext q.1 = frameContext before := by
  unfold claimsPinEndAt at hq
  dsimp only at hq
  generalize htow : (blockTowerFixedProg L hL cs k a h p.data.1 p.tr (s.middle k).tower).res H u base = tow at hq ⊢
  have hc := SolB1DFramePublic.block_assemble_context C k act before ws _ a.oracle.root h.oracle.root mRoot
    p.sps p.cur p.mask tow.1 tow.2 q hq
  have he := SolB1DMidCode.mid_assemble_encoded C k act before ws _ a.oracle.root h.oracle.root mRoot
    p.sps p.cur p.mask tow.1 tow.2 q hq
  rw [← hc.2] at he
  refine ⟨he, ?_, hc.1⟩
  rw [hc.2, B1PackRes.posTagKeyed_res]

/-- The generic native frame facts at one prefix state: public fixed-answer A / H / M roots, the
public draw `blkBga`, and the ORIGINAL encoder's frame at those roots, the slot list and mask opening of
`p` and the native compact tower bytes on `p.data.1` / `p.tr`; the end tag is the public position tag
and the binding / sealed-root context is preserved. -/
noncomputable def mfNativeFrameOk {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (C : NativeConfig) (s : NativeSample) (k : Fin blocks)
    (before : WireRun.RunState Committed) (ws : Dig) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ)
    (p : ClaimsPinData) (q : WireRun.RunState Committed × Frame × Dig) : Prop :=
  let am := (jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base
  let hh := (jBlkDrawHProg L hL cs tidH s k am.2.1.root am.2.2.getRoot am.1).res H u
    (base + jBlkCommitAMLen tidA tidM)
  let tow := (blockTowerFixedProg L hL cs k ⟨blkSrcA (s.middle k), am.2.1⟩ ⟨blkSrcH (s.middle k) hh.1, hh.2.1⟩
    p.data.1 p.tr (s.middle k).tower).res H u (base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH + 1373)
  am.2.1.root = (levelsOfV u (jTreeDepth tidA) (base + 2)).getRoot ∧
  hh.2.1.root = (levelsOfV u (jTreeDepth tidH) (base + jBlkCommitAMLen tidA tidM + 7 + 3)).getRoot ∧
  am.2.2.getRoot = (levelsOfV u (jTreeDepth tidM) (base + 2 + treePtLen tidA)).getRoot ∧
  hh.1 = ZkSD2Stg.blkBga tidA tidM u base ∧
  encodeBlockJPure (C.middle k).geom true k
    ⟨(levelsOfV u (jTreeDepth tidA) (base + 2)).getRoot,
      (levelsOfV u (jTreeDepth tidH) (base + jBlkCommitAMLen tidA tidM + 7 + 3)).getRoot,
      (levelsOfV u (jTreeDepth tidM) (base + 2 + treePtLen tidA)).getRoot, p.sps, p.mask, tow.1⟩
    before.binding ws q.2.2 = .ok q.2.1 ∧
  q.2.2 = posTagOfVJ u (base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH + 1373 + blkTowerLen k) ∧
  frameContext q.1 = frameContext before

/-- **Generic native middle frame cut.** At ANY prefix state, the original block whose prefix / body /
end satisfy `claimsPinNativeOk` (original computation equations only) and which succeeds satisfies
`mfNativeFrameOk`. -/
theorem mf_native_frame {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : ClaimsPinData)
    (q : WireRun.RunState Committed × Frame × Dig)
    (hp : claimsPinNativeOk hL cs tidA tidM tidH hdM C bad s k active before ws H u base p)
    (hq : ((jBlkFixedProgGen L hL cs tidA tidM tidH hdM C bad s k active before ws).res H u base).1 = some q) :
    mfNativeFrameOk hL cs tidA tidM tidH C s k before ws H u base p q := by
  unfold mfNativeFrameOk
  unfold claimsPinNativeOk at hp
  dsimp only at hp ⊢
  generalize ham : (jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base = am at hp ⊢
  generalize hhh : (jBlkDrawHProg L hL cs tidH s k am.2.1.root am.2.2.getRoot am.1).res H u
    (base + jBlkCommitAMLen tidA tidM) = hh at hp ⊢
  have hA : am.2.1.root = (levelsOfV u (jTreeDepth tidA) (base + 2)).getRoot := by
    rw [← ham, ZkSDXCol2.zkdxCol_prefix_A hL cs tidA tidM C s k before H u base,
      B1PackRes.commitTowerTreeFixedProg_res]
  have hH : hh.2.1.root = (levelsOfV u (jTreeDepth tidH) (base + jBlkCommitAMLen tidA tidM + 7 + 3)).getRoot := by
    rw [← hhh, ZkSDXCol2.zkdxCol_prefix_H hL cs tidH s k am.2.1.root am.2.2.getRoot am.1 H u
      (base + jBlkCommitAMLen tidA tidM), B1PackRes.commitTowerTreeFixedProg_res]
  have hM : am.2.2.getRoot = (levelsOfV u (jTreeDepth tidM) (base + 2 + treePtLen tidA)).getRoot := by
    rw [← ham, SolB1DMidCode.mid_commit_mtree hL cs tidA tidM C s k before H u base]
  have hB : hh.1 = ZkSD2Stg.blkBga tidA tidM u base := by
    rw [← hhh]
    exact ZkSD2Stg.jBlkDrawHProg_res_bga hL cs tidA tidM tidH s k _ _ _ H u base
  have hq2 := hq
  rw [hp.2.2] at hq2
  have he := mf_end_encoded hL cs C s k _ before ws _ _ _ p H u _ q hq2
  rw [ZkSDXBV2.bv_committed_oracle, ZkSDXBV2.bv_committed_oracle, hA, hH, hM] at he
  exact ⟨hA, hH, hM, hB, he.1, he.2.1, he.2.2⟩

end Generic

/-! ## 2. Encoder controls (generic in the frame) -/

/-- The ORIGINAL block encoder refuses a frame with an empty tower. -/
theorem mf_encode_empty_tower (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame) (b s e : Dig)
    (bytes : List UInt8) (ht : f.tower = []) : encodeBlockJPure g rev2 k f b s e ≠ .ok bytes := by
  intro h
  have hv : jValidates g blockTowerCap f = false := by
    unfold jValidates
    rw [ht]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_and]
  unfold encodeBlockJPure at h
  cases hl : jLimit g blocks (k.val + 1) rev2 blockTowerCap with
  | error err =>
    rw [hl] at h
    cases h
  | ok limit =>
    rw [hl] at h
    simp only [Bind.bind, Except.bind, hv, Bool.not_false, Bool.or_true, ite_true] at h
    cases h

/-- Changing ONLY the A root word of a frame the ORIGINAL encoder accepts changes or refuses its bytes. -/
theorem mf_encode_root_change (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame) (a b s e : Dig)
    (bytes : List UInt8) (ha : a ≠ f.aRoot) (h : encodeBlockJPure g rev2 k f b s e = .ok bytes) :
    encodeBlockJPure g rev2 k {f with aRoot := a} b s e ≠ .ok bytes := by
  intro h'
  have hv : jValidates g blockTowerCap {f with aRoot := a} =
      jValidates g blockTowerCap f := rfl
  unfold encodeBlockJPure at h h'
  rw [hv] at h'
  cases hl : jLimit g blocks (k.val + 1) rev2 blockTowerCap with
  | error err =>
    rw [hl] at h
    cases h
  | ok limit =>
    rw [hl] at h h'
    simp only [Bind.bind, Except.bind] at h h'
    by_cases hc : (g.slots.length ≠ g.terms.length ||
        !jValidates g blockTowerCap f) = true
    · rw [ite_eq_left hc] at h
      cases h
    · rw [ite_eq_right hc] at h h'
      cases hp : packMaskPure g f.maskOpen with
      | error err =>
        rw [hp] at h
        cases h
      | ok mask =>
        rw [hp] at h h'
        unfold QLEmit.ebPost at h h'
        dsimp only at h h'
        split at h
        · cases h
        split at h'
        · cases h'
        have h1 := Except.ok.inj h
        have h2 := Except.ok.inj h'
        have h12 := h2.trans h1.symm
        simp only [List.append_assoc, List.append_cancel_left_eq] at h12
        have hl1 := (List.append_inj h12 (by simp only [List.Vector.toList_length])).1
        exact ha (List.Vector.toList_injective hl1)

/-! ## 3. The pure CURRENT middle frame getter -/

section Getter

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)

/-- The three public middle roots (A, H, M) of block `k`: original fixed-answer tree roots at the
original block prefix `jBlkBase + jBlkLen * k`, at the installed tree ids. Irreducible: read it only
through `mf_roots_spec`. -/
@[irreducible] noncomputable def mfRoots (u : ℕ → Dig) (k : Fin blocks) : Dig × Dig × Dig :=
  ((levelsOfV u (jTreeDepth (.inr (.blkA k))) (jBlkBase + jBlkLen * k.val + 2)).getRoot,
    (levelsOfV u (jTreeDepth (.inr (.blkH k)))
      (jBlkBase + jBlkLen * k.val + jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k))) + 7 + 3)).getRoot,
    (middleMaskTree u k).getRoot)

/-- The three public roots, componentwise. -/
theorem mf_roots_spec (u : ℕ → Dig) (k : Fin blocks) :
    (mfRoots u k).1 = (levelsOfV u (jTreeDepth (.inr (.blkA k))) (jBlkBase + jBlkLen * k.val + 2)).getRoot ∧
    (mfRoots u k).2.1 = (levelsOfV u (jTreeDepth (.inr (.blkH k)))
      (jBlkBase + jBlkLen * k.val + jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k))) + 7 + 3)).getRoot ∧
    (mfRoots u k).2.2 = (middleMaskTree u k).getRoot := by
  unfold mfRoots
  exact ⟨rfl, rfl, rfl⟩

/-- The pure CURRENT D2 M-opening of block `k`: the original 256-column opener at the public mask tree
`middleMaskTree` and public sample `segIdx`, on the D2 view's M component and retained salts. -/
noncomputable def mfMaskOf (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) : Block.MaskOpening :=
  openMask256 (shdSegNS (blkSeg k)) (segIdx (extend (vJ B W v)) (blkSeg k))
    (middleMaskTree (extend (vJ B W v)) k) x2.1.2 x2.2

/-- The pure CURRENT middle frame payload: public roots, the CURRENT ordered retained slot list, the
CURRENT D2 M-opening and the explicit tower bytes. -/
noncomputable def mfFrame (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) (towerBytes : List UInt8) : JFrame :=
  ⟨(mfRoots (extend (vJ B W v)) k).1, (mfRoots (extend (vJ B W v)) k).2.1, (mfRoots (extend (vJ B W v)) k).2.2,
    List.ofFn (fun t => blockViewProof B hdom hsh hx0 W v vd x1 k x2 t), mfMaskOf B W v k x2, towerBytes⟩

/-- The getter's tower field is its explicit tower-bytes argument. -/
theorem mf_frame_tower (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) (towerBytes : List UInt8) :
    (mfFrame B hdom hsh hx0 W v vd x1 k x2 towerBytes).tower = towerBytes := by
  unfold mfFrame
  rfl

/-- The getter's A root field is the public A root. -/
theorem mf_frame_aRoot (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) (towerBytes : List UInt8) :
    (mfFrame B hdom hsh hx0 W v vd x1 k x2 towerBytes).aRoot = (mfRoots (extend (vJ B W v)) k).1 := by
  unfold mfFrame
  rfl

/-- **The pure CURRENT middle frame getter**: the ORIGINAL block encoder at the actual middle geometry,
revision flag and index, on `mfFrame`; enclosing binding, wire start, end tag and tower bytes are data. -/
noncomputable def mfBlockGet (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k)))
    (binding wireStart endTag : Dig) (towerBytes : List UInt8) : Except String (List UInt8) :=
  encodeBlockJPure ((incCfg cfg vd).middle k).geom true k (mfFrame B hdom hsh hx0 W v vd x1 k x2 towerBytes)
    binding wireStart endTag

/-- Getter control 1: the getter refuses an empty tower, at every block, view and enclosing data. -/
def mfTowerControl : Prop :=
  ∀ (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) (b ws et : Dig) (bytes : List UInt8),
    mfBlockGet B hdom hsh hx0 W v vd x1 k x2 b ws et [] ≠ .ok bytes

theorem mf_tower_control : mfTowerControl B hdom hsh hx0 W v vd := by
  intro x1 k x2 b ws et bytes
  unfold mfBlockGet
  exact mf_encode_empty_tower _ true k (mfFrame B hdom hsh hx0 W v vd x1 k x2 []) b ws et bytes
    (mf_frame_tower B hdom hsh hx0 W v vd x1 k x2 [])

/-- Getter control 2: replacing the getter's public A root by any other word changes or refuses the
encoded bytes. -/
def mfRootControl : Prop :=
  ∀ (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) (b ws et : Dig)
    (tow bytes : List UInt8) (a : Dig),
    a ≠ (mfRoots (extend (vJ B W v)) k).1 →
    mfBlockGet B hdom hsh hx0 W v vd x1 k x2 b ws et tow = .ok bytes →
    encodeBlockJPure ((incCfg cfg vd).middle k).geom true k
      {mfFrame B hdom hsh hx0 W v vd x1 k x2 tow with aRoot := a} b ws et ≠ .ok bytes

theorem mf_root_control : mfRootControl B hdom hsh hx0 W v vd := by
  intro x1 k x2 b ws et tow bytes a ha h
  unfold mfBlockGet at h
  have ha' : a ≠ (mfFrame B hdom hsh hx0 W v vd x1 k x2 tow).aRoot := by
    rw [mf_frame_aRoot]
    exact ha
  have hr := mf_encode_root_change _ true k (mfFrame B hdom hsh hx0 W v vd x1 k x2 tow) a b ws et bytes ha' h
  exact hr

end Getter

/-! ## 4. The generic cut at the actual accepted run -/

section Run

open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dSampleStatic dInstStatic)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkFixedProg)

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)
  (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

/-- Block `k`'s original chain entry with its native prefix / body / end facts and the generic native
frame facts at the actual accepted run. -/
noncomputable def mfNativeAt (e : Ends) (k : Fin blocks) : Prop :=
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let C := incCfg cfg vd
  ∃ (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (q : WireRun.RunState Committed × Frame × Dig) (p : ClaimsPinData),
    claimsPinNativeOk hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl C
      (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) s k active before ws (fun _ => zeroDig) u
      (jBlkBase + jBlkLen * k.val) p ∧
    ((jBlkFixedProg L hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) s k active before ws).res
      (fun _ => zeroDig) u (jBlkBase + jBlkLen * k.val)).1 = some q ∧
    e.stages.block.2.1[k.val]? = some q.2.1 ∧
    mfNativeFrameOk hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) C s k before ws
      (fun _ => zeroDig) u (jBlkBase + jBlkLen * k.val) p q

include ha hPins in
/-- Every block of the actual accepted run satisfies the generic native frame cut at its own chain entry. -/
theorem mf_native_at (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin blocks) :
    mfNativeAt B W v vd y cs e k := by
  have hc := SolB1DClaimsPin.claimsPin_at B hdom hsh hx0 hPins W v vd ha y cs e he k
  unfold SolB1DClaimsPin.claimsPinAt at hc
  obtain ⟨active, before, ws, q, p, _, _, _, hq, hframe, hpn, _⟩ := hc
  exact ⟨active, before, ws, q, p, hpn, hq, hframe,
    mf_native_frame hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl (incCfg cfg vd)
      (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs)
      k active before ws (fun _ => zeroDig) (extend (vJ B W v)) (jBlkBase + jBlkLen * k.val) p q hpn hq⟩

end Run

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm)

/-- REAL accepting deployed vectors realize the generic native frame cut at every block of one `Ends`,
for every admitted input, verdict and installed full coin; the getter's own controls (empty tower
refused by the original encoder; a changed A root word changes or refuses the encoded bytes) are inside
the specification. Component witness; the final Dp NV is separate. -/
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
        ∀ k : Fin blocks, mfNativeAt B W v vd y cs e k) ∧
        mfTowerControl B admDom admSh ⟨x⟩ W v vd ∧ mfRootControl B admDom admSh ⟨x⟩ W v vd

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX, rfl, ?_⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v, ha, _⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  refine ⟨v, ha, fun vd y cs => ⟨?_, mf_tower_control B admDom admSh ⟨admX⟩ W v vd,
    mf_root_control B admDom admSh ⟨admX⟩ W v vd⟩⟩
  obtain ⟨e, he, _⟩ := SolB1DClaimsPin.claimsPin_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd
    ha y cs
  exact ⟨e, he, fun k => mf_native_at B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs e he k⟩

/-- The original encoder's empty-tower refusal, as a standalone statement. -/
theorem nonVacuity_discriminates (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame) (b s e : Dig)
    (bytes : List UInt8) (ht : f.tower = []) : encodeBlockJPure g rev2 k f b s e ≠ .ok bytes :=
  mf_encode_empty_tower g rev2 k f b s e bytes ht

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXMF1
