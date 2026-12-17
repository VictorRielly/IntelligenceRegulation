/-
Actual native tower END and BASE composition, part 2: ALL 26 compact block towers, and the
combined statement over the SAME accepted run.

For every block `k`, every original prefix state `before`, and every claim list / outer transcript:
the installed block tower call `blockTowerFixedProg` on the ACTUAL A / H commitments returned by
the original A/M and H prefix programs (`a = <blkSrcA (s.middle k), am.2.1>`,
`h = <blkSrcH (s.middle k) hh.1, hh.2.1>`, at the original prefix base
`jBlkBase + jBlkLen * k`) and the sample's own tower coins, at `blkBase k`, is the ORIGINAL
serialization of its first packet and of the SAME suffix tuple at `blkSuffixPos k (blkBase k)`.
The drawn `hh.1` is the public `blkBgaAt` draw and the union source is the tower array at that draw
(`blockSource_native`); the BASE field is the retained proof of the existing view
(`ZkdxBlockBaseEq`, consumed from the stage-source BASE theorem at the SAME first fold and the SAME
actual A / M / H outputs). Claims and outer stay universal here; pinning them to the run's own
opening input is a separate obligation of the privacy lane.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXEnd1

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXEnd2

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield ZK60.ZKHonest
open ZK60.Lib.SegmentRun.JHonest
open ProverTower (Committed TowerCoins)
open ProverCommit (SourceRows OracleData)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (merkleLevelsToArrays)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (suffixFixedProg suffixLen laterRungFixedProg laterRungLen)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBytes (towerBytesSuffixAt towerBytesBlockFinish towerBytes_suffix
  towerBytes_native)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBase (towerBaseProofOfView)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (jBlockW2Shp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (jBlockW3Shp jBlockW4Shp tailBaseCoins)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase1 (zkdxRead zkdxBaseSample zkdxMaskTree zkdxBaseLam)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase2 (ZkdxBlockBaseEq)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXEnd1 (zkdxEnd_second zkdxEnd_third zkdxEnd_block_pos)

section Generic

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- The block first geometry, spelled as the tower-array module spells it, is the deployed one. -/
theorem zkdxEnd_gB : ZkSDRead.gB = TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21 := rfl

/-- The block union shape, spelled as the BASE module spells it, is the deployed logical shape. -/
theorem zkdxEnd_union : IdealL1DrawsBridge.jBlockSrcShp =
    ProverBlockTower.unionShape (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21) := rfl

/-- **Generic block `k` END/BASE predicate**, at ANY A / H commitments, claims, outer transcript, tower
coins, BASE sample `c`, hash `H`, answers `u` and tower base `base`. All names are EXACTLY those of
`towerBytesBlockAt` at block `k`'s installed ids:
- the computed suffix base `b4` is `blkSuffixPos k base`;
- the installed block call's WHOLE result is the original serialization (original first-encoder
  refusal / default kept) of the SAME first packet and of THIS tail `tail`, with the original
  terminal transcript operations;
- `tail` is the original suffix result at the SAME W2 output, native batch and coins;
- `tail`'s two later packets are the original rungs `r2` / `r3` at the SAME positions;
- `ZkdxBlockBaseEq` holds at the SAME W2 output, native batch and suffix base, and `tail`'s BASE
  field is the retained proof of the existing view at the native `r3` W4 data / weights. -/
noncomputable def zkdxEndBlockAt {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (c : ZK60.B6b.BaseCoins shdP_K jBlockW4Shp.width jBlockW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) : Prop :=
  let g := TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21
  let ws := (B1TowerBlk.blockTowerBindProg L hL a.oracle.root h.oracle.root
    (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer).res H u base
  let prep := B1TowerBlk.blkPrepTuple g (ProverBlockTower.unionShape g) a h claims ws.1
  let b1 := base+(4+B1TowerBlk.blkTowerClaims)
  let ep := (B1TowerBlk.blockTowerPrepProg L hL g a.oracle.root h.oracle.root ws.2 prep.2.1.1 prep.2.2.2).res H u b1
  let b2 := b1+17
  let fw := (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) g (ProverBlockTower.unionShape g) prep.1
    prep.2.2.1 prep.2.1.1 prep.2.2.2 ep.1 ep.2 coins).res H u b2
  let b3 := b2+(2*(ProverBlockTower.unionShape g).rowVars+B1TowerSuffix.treePtLen (.inr (.blkW2 k)))
  let idx := (B1TowerBlk.blockTowerIdxDrawProg L hL g a h fw.1.2 fw.2.2).res H u b3
  let b4 := b3+(1+(g.a.checks+3)/4+(1+2*g.a.checks)+(2+2*g.a.checks))
  let first : FirstRungP := ⟨fw.2.2.root,⟨prep.2.2.2,fw.1.1⟩,idx.1⟩
  let c1 : Committed := ⟨fw.2.1,fw.2.2⟩
  let nb2 := B1TowerBlk.blkMakeB2 g prep.2.1.2 fw.1.2.point ep.1 idx.2
  let base2 := ZkSDRead.blkSuffixPos k base
  let tail := towerBytesSuffixAt hL cs .blkOpen 21 ZK60.J.Blk.laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k))
    (.inr (.blkBaseMask k)) c1 nb2 coins H u base2
  let r2 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 nb2
    coins.secondSwitch).res H u base2
  let base3 := base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))
  let r3 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k))
    r2.2.1 r2.2.2 coins.thirdSwitch).res H u base3
  let base4 := base3 + laterRungLen ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k))
  b4 = base2 ∧
  (B1TowerBlk.blockTowerFixedProg L hL cs k a h claims outer coins).res H u base =
    towerBytesBlockFinish hL g first ws.2 tail H u
      (base2+suffixLen ZK60.J.Blk.laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))) ∧
  (suffixFixedProg L hL cs .blkOpen 21 ZK60.J.Blk.laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
    c1 nb2 coins).res H u base2 = tail ∧
  tail.1.second = r2.1 ∧ tail.1.third = r3.1 ∧
  ZkdxBlockBaseEq hL cs k c1 nb2 coins c H u base2 ∧
  tail.1.base =
    towerBaseProofOfView (fun i => (zkdxBaseSample jBlockW4Shp (.inr (.blkBaseMask k)) u base4 i).val)
      (zkdxMaskTree (.inr (.blkBaseMask k)) u base4).getRoot jBlockW4Shp.codeLog jBlockW4Shp.codeLog
      r3.2.1.oracle.tree (merkleLevelsToArrays (zkdxMaskTree (.inr (.blkBaseMask k)) u base4))
      r3.2.1.oracle.salts coins.base.salts
      (ZK60.B6b.baseView (fun j : Fin jBlockW4Shp.domain =>
          TowerColumn.pointK (K := shdP_K) jBlockW4Shp.codeLog j.val)
        (zkdxBaseSample jBlockW4Shp (.inr (.blkBaseMask k)) u base4)
        (zkdxRead (n := jBlockW4Shp.width) r3.2.2.weights)
        ((zkdxBaseLam (.inr (.blkBaseMask k)) u base4).toK shdP_U)
        (zkdxRead (n := jBlockW4Shp.width) r3.2.1.source.data) c)

/-- Generic block END/BASE helper. Its only input is the stage-source BASE conclusion at the SAME
A / H commitments, claims and coins for every bound draw list and first-fold input; the actual-run
theorem discharges it internally. -/
theorem zkdx_end_block_at {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (c : ZK60.B6b.BaseCoins shdP_K jBlockW4Shp.width jBlockW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ)
    (hB0 : ∀ (ws : List Fp2) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (base1 : ℕ) (b2 : Batch)
      (base2 : ℕ),
      SolB1DBaseAt.baseAtBlockResult hL cs k (.inr (.blkW2 k))
        (B1TowerBlk.blkPrepTuple ZkSDRead.gB (ProverBlockTower.unionShape ZkSDRead.gB) a h claims ws).1 coins
        coeff target sum eps tr base1 b2 c H u base2) :
    zkdxEndBlockAt hL cs k a h claims outer coins c H u base := by
  unfold zkdxEndBlockAt
  dsimp only
  rw [(towerBytes_native hL cs).2 k a h claims outer coins H u base]
  unfold SolB1DTowerBytes.towerBytesBlockAt
  dsimp only
  rw [zkdxEnd_block_pos k base]
  generalize ((B1TowerBlk.blockTowerBindProg L hL a.oracle.root h.oracle.root
    (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer).res H u base) = ws
  have hB1 := hB0 ws.1
  unfold SolB1DBaseAt.baseAtBlockResult at hB1
  rw [zkdxEnd_union, zkdxEnd_gB] at hB1
  generalize B1TowerBlk.blkPrepTuple (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)
    (ProverBlockTower.unionShape (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21))
    a h claims ws.1 = prep at hB1 ⊢
  generalize ((B1TowerBlk.blockTowerPrepProg L hL
    (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21) a.oracle.root h.oracle.root ws.2
    prep.2.1.1 prep.2.2.2).res H u (base + (4 + B1TowerBlk.blkTowerClaims))) = ep
  have hB2 := hB1 prep.2.2.1 prep.2.1.1 prep.2.2.2 ep.1 ep.2 (base + (4 + B1TowerBlk.blkTowerClaims) + 17)
  generalize ((B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k))
    (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)
    (ProverBlockTower.unionShape (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21))
    prep.1 prep.2.2.1 prep.2.1.1 prep.2.2.2 ep.1 ep.2 coins).res H u
    (base + (4 + B1TowerBlk.blkTowerClaims) + 17)) = fw at hB2 ⊢
  generalize ((B1TowerBlk.blockTowerIdxDrawProg L hL
    (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21) a h fw.1.2 fw.2.2).res H u
    (base + (4 + B1TowerBlk.blkTowerClaims) + 17 +
      (2 * (ProverBlockTower.unionShape
        (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)).rowVars +
        B1TowerSuffix.treePtLen (.inr (.blkW2 k))))) = idx
  have hB := hB2 (B1TowerBlk.blkMakeB2 (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)
    prep.2.1.2 fw.1.2.point ep.1 idx.2) (ZkSDRead.blkSuffixPos k base)
  have hsuf := towerBytes_suffix hL cs .blkOpen 21 ZK60.J.Blk.laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k))
    (.inr (.blkBaseMask k)) ⟨fw.2.1, fw.2.2⟩
    (B1TowerBlk.blkMakeB2 (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)
      prep.2.1.2 fw.1.2.point ep.1 idx.2) coins H u (ZkSDRead.blkSuffixPos k base)
  have h3 := zkdxEnd_third hL cs .blkOpen 21 ZK60.J.Blk.laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k))
    (.inr (.blkBaseMask k)) ⟨fw.2.1, fw.2.2⟩
    (B1TowerBlk.blkMakeB2 (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)
      prep.2.1.2 fw.1.2.point ep.1 idx.2) coins H u (ZkSDRead.blkSuffixPos k base)
    ⟨jBlockW2Shp, jBlockW3Shp⟩ ⟨jBlockW3Shp, jBlockW4Shp⟩ rfl rfl
  refine ⟨rfl, rfl, hsuf,
    zkdxEnd_second hL cs .blkOpen 21 ZK60.J.Blk.laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k))
      (.inr (.blkBaseMask k)) _ _ coins H u _,
    h3, hB, ?_⟩
  exact (congrArg (fun t : LaterTail × Tr => t.1.base) hsuf).symm.trans hB

end Generic

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (vJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2^20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks,b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48+abLabShape.length+(cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)
  (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

/-- **Block `k` END/BASE at the SAME run's ACTUAL prefix outputs.** `am` / `hh` are the ORIGINAL A/M and
H prefix programs at block `k`'s installed ids, the configuration `incCfg cfg vd`, the actual sample,
ANY original prefix state `before`, the original prefix base `jBlkBase + jBlkLen * k`, `H = 0` and
the run's answers. The tower's A / H inputs are the actual `<blkSrcA, am.2.1>` and
`<blkSrcH hh.1, hh.2.1>`; the drawn `hh.1` is the public `blkBgaAt` draw; the union source of the
tower's own preprocessing is the tower array at that draw; and `zkdxEndBlockAt` holds at the
sample's own tower coins and BASE coins and `blkBase k`. Claims and outer are universal. -/
noncomputable def zkdxEndBlockOk (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (claims : BlockSrc) (outer : Tr) : Prop :=
  let u := extend (vJ B W v)
  let H : QB L → Dig := fun _ => zeroDig
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs
  let C := LeafRuleRun.shieldConfigR LeafRuleExec.lrV2 (B1RunProg.dInstStatic cfg vd)
  let prefixBase := B1RunProg.jBlkBase + B1StageProg.jBlkLen * k.val
  let am := (B1StageProg.jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))) C s k
    before).res H u prefixBase
  let hh := (B1StageProg.jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res H u
    (prefixBase + B1StageProg.jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))))
  let a : Committed := ⟨B1StageProg.blkSrcA (s.middle k), am.2.1⟩
  let h : Committed := ⟨B1StageProg.blkSrcH (s.middle k) hh.1, hh.2.1⟩
  hh.1 = ZkSDBDat.blkBgaAt u k ∧
  (∀ ws : List Fp2, (B1TowerBlk.blkPrepTuple ZkSDRead.gB (ProverBlockTower.unionShape ZkSDRead.gB) a h claims ws).1 =
    SolB1DTowerArrays.towerArrayBlock hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs k
      (ZkSDBDat.blkBgaAt u k)) ∧
  zkdxEndBlockAt hL cs k a h claims outer (s.middle k).tower (tailBaseCoins (tB k) (cs.1.1.2.2 k).2.2.2) H u
    (ZkSDRead.blkBase k)

/-- **Block END/BASE theorem, all 26 blocks.** No premise: `blockSource_native` pins the drawn H value
and the union source at the SAME actual A / M / H outputs, and `baseAt_block` is consumed at those SAME
outputs (`bga = hh.1`, `odA = am.2.1`, `odH = hh.2.1`), the tower's own bound draws and the native
first-fold inputs, native batch and computed suffix base. -/
theorem zkdx_end_block (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed) (claims : BlockSrc)
    (outer : Tr) : zkdxEndBlockOk B W v vd y cs k before claims outer := by
  have hs := SolB1DBlockSource.blockSource_native hL hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs vd k
    before (fun _ => zeroDig) (extend (vJ B W v))
  unfold SolB1DBlockSource.blockSourceNativeOk at hs
  unfold zkdxEndBlockOk
  exact ⟨hs.1, fun ws => (hs.2.2.2.1 claims ws).1,
    zkdx_end_block_at hL cs k _ _ claims outer _ _ _ _ _
      (fun ws coeff target sum eps tr base1 b2 base2 =>
        SolB1DBaseAt.baseAt_block hR hW hIn hOut cfg dBase hL (SolB1DGlobalParts.asAdm y) cs k _ _ _
          claims ws (.inr (.blkW2 k)) coeff target sum eps tr base1 b2 _ _ base2)⟩

/-- **END BASE, combined.** One `Ends` of the accepted run carries the original byte assembly, the joint
END/BASE composition, and every block's END/BASE composition at the actual prefix outputs. -/
noncomputable def zkdxEndReady (e : SolB1DGlobalParts.Ends) : Prop :=
  ZkSDXEnd1.zkdxEndJointReady B hdom hsh hx0 hPins W v vd y cs e ∧
  ∀ (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed) (claims : BlockSrc) (outer : Tr),
    zkdxEndBlockOk B W v vd y cs k before claims outer

include ha in
/-- The accepted branch supplies one `Ends` with `EndsOk` and the combined END/BASE statement. -/
theorem zkdx_end_ready :
    ∃ e : SolB1DGlobalParts.Ends,
      SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
        (fun _ => zeroDig) (extend (vJ B W v)) e ∧ zkdxEndReady B hdom hsh hx0 hPins W v vd y cs e := by
  obtain ⟨e, he, hj⟩ := ZkSDXEnd1.zkdx_end_joint_ready B hdom hsh hx0 hPins W v vd ha y cs
  exact ⟨e, he, hj, fun k before claims outer => zkdx_end_block B W v vd y cs k before claims outer⟩

/-! ## Non-vacuity -/

open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (baseLineFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase1 (zkdxBase_fields)

/-- Failure-control W4 input at the block W4 shape: one data word `1`, no pads, an empty oracle. -/
def zkdxEndNVDataB : Committed := ⟨⟨[Fp2.one], [], []⟩, ⟨jBlockW4Shp, zeroDig, [], fun _ => zeroDig, []⟩⟩

/-- The BASE-line fixed-answer control at block `k`'s installed W4 / base-mask ids. -/
def zkdxEndControlB {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks) : Prop :=
  ((baseLineFixedProg (2^20) le_rfl cs .blkOpen jBlockW4Shp (.inr (.blkBaseMask k)) zkdxEndNVDataB
      ZkSDXEnd1.zkdxEndNVBatch ZkSDXEnd1.zkdxEndNVCoins).res (fun _ => zeroDig)
      (fun _ => SolB1DFixedDraws.fixtureOne) 0).1.msg ≠
    ((baseLineFixedProg (2^20) le_rfl cs .blkOpen jBlockW4Shp (.inr (.blkBaseMask k)) zkdxEndNVDataB
      ZkSDXEnd1.zkdxEndNVBatch ZkSDXEnd1.zkdxEndNVCoins).res (fun _ => zeroDig) (fun _ => zeroDig) 0).1.msg

/-- **Failure control on the ORIGINAL BASE line at every block's installed ids.** Changing ONLY the fixed
public answers changes the original BASE packet's response; the BASE field of every block suffix tuple
is this program (`zkdxEnd_base`). -/
theorem zkdxEnd_block_failure {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks) : zkdxEndControlB cs k := by
  unfold zkdxEndControlB
  rw [zkdxBase_fields, zkdxBase_fields]
  unfold zkdxBaseLam
  dsimp only
  rw [SolB1DFixedDraws.fixture_one_decode]
  decide +kernel

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL accepting deployed vectors realize the combined END/BASE statement (byte assembly, joint and all 26
blocks at the actual prefix outputs) at one `Ends`, for every admitted input and installed full coin.
The original BASE-line fixed-answer control at every block's ids is inside the specification.
Component witness; the final honest-S NV is separate. -/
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
        zkdxEndReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
    ∀ (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin ZK60.J.blocks → JBlkFirstRung)
      (tB : Fin ZK60.J.blocks → JBlkTailChain) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks),
      zkdxEndControlB cs k

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX, rfl, ?_, ?_⟩
  swap
  · intro rJ tJ rB tB cs k
    exact zkdxEnd_block_failure cs k
  intro dBase rJ tJ rB tB B W
  obtain ⟨v, ha, _⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v, ha, fun vd y cs =>
    zkdx_end_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs⟩

/-- The same BASE-line fixed-answer control, as a standalone statement. -/
theorem nonVacuity_discriminates {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks) : zkdxEndControlB cs k :=
  zkdxEnd_block_failure cs k

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXEnd2
