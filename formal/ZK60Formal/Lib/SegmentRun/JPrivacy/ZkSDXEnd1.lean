/-
Actual native tower END and BASE composition, part 1: the generic suffix projection identities,
the exact suffix positions, and the JOINT tower.

At the SAME accepted run, the installed joint tower call `jointTowerFixedProg` (on the actual
`sourceSeal` source, the actual output-stage claims / outer transcript and the sample's own joint
switch coins, at `jointBase`) is the ORIGINAL serialization of its first packet and of the SAME
suffix tuple `towerBytesSuffixAt .. (jointSuffixPos jointBase)` built from the EXACT native
ingredients (`ws` / `prep` / `ep` / `fw` / `idx` / native batch) of `towerBytesJointAt`. That
tuple's W2 -> W3 and W3 -> W4 packets are the original later rungs at the packet consumer's
positions, and its BASE field is the retained proof of the existing view (`ZkdxJointBaseEq`,
consumed from the stage-source BASE theorem at the SAME first fold). Native bytes still include the
original child results: this is not the final view-only decomposition.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTowerBytes
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DBaseAt

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXEnd1

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield ZK60.ZKHonest
open ZK60.Lib.SegmentRun.JHonest
open ProverTower (Committed TowerCoins)
open ProverCommit (SourceRows OracleData)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag merkleLevelsToArrays)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (suffixFixedProg suffixLen laterRungFixedProg laterRungLen
  baseLineFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBytes (towerBytesSuffixAt towerBytesJointFinish towerBytes_suffix
  towerBytes_native)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBase (towerBaseProofOfView)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (jJointSrcShp jJointW2Shp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (jJointW3Shp jJointW4Shp tailBaseCoins)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase1 (zkdxRead zkdxBaseSample zkdxMaskTree zkdxBaseLam zkdxBase_fields)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase2 (ZkdxJointBaseEq)
open private jntPrepTuple jntMakeB2 from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt

section Generic

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- Projection identity: the SAME suffix tuple's W2 -> W3 packet is the ORIGINAL later rung at the
suffix base, on the suffix's own W2 input, batch and second switch coins. -/
theorem zkdxEnd_second {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (g : LaterGeo) (tid3 tid4 tidM : JTreeId)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (towerBytesSuffixAt hL cs tk nttLog g tid3 tid4 tidM w2 b2 coins H u base).1.second =
      ((laterRungFixedProg L hL cs tk nttLog ⟨g.w2, g.w3⟩ tid3 w2 b2 coins.secondSwitch).res H u base).1 :=
  rfl

/-- Projection identity: the SAME suffix tuple's W3 -> W4 packet is the ORIGINAL later rung on the
W2 -> W3 rung's own outputs, at the second rung's base. The two rung geometries are passed as any
spelling `T23` / `T34` of the suffix's own pairs. -/
theorem zkdxEnd_third {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (g : LaterGeo) (tid3 tid4 tidM : JTreeId)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ)
    (T23 T34 : Trans) (h23 : T23 = ⟨g.w2, g.w3⟩) (h34 : T34 = ⟨g.w3, g.w4⟩) :
    let r2 := (laterRungFixedProg L hL cs tk nttLog T23 tid3 w2 b2 coins.secondSwitch).res H u base
    (towerBytesSuffixAt hL cs tk nttLog g tid3 tid4 tidM w2 b2 coins H u base).1.third =
      ((laterRungFixedProg L hL cs tk nttLog T34 tid4 r2.2.1 r2.2.2 coins.thirdSwitch).res H u
        (base + laterRungLen T23 tid3)).1 := by
  subst h23 h34
  rfl

/-- Projection identity: the SAME suffix tuple's BASE packet is the ORIGINAL BASE line on the W3 -> W4
rung's own outputs and the tower's own BASE coins. -/
theorem zkdxEnd_base {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (g : LaterGeo) (tid3 tid4 tidM : JTreeId)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    let r2 := (laterRungFixedProg L hL cs tk nttLog ⟨g.w2, g.w3⟩ tid3 w2 b2 coins.secondSwitch).res H u base
    let b3 := base + laterRungLen ⟨g.w2, g.w3⟩ tid3
    let r3 := (laterRungFixedProg L hL cs tk nttLog ⟨g.w3, g.w4⟩ tid4 r2.2.1 r2.2.2 coins.thirdSwitch).res H u b3
    (towerBytesSuffixAt hL cs tk nttLog g tid3 tid4 tidM w2 b2 coins H u base).1.base =
      ((baseLineFixedProg L hL cs tk g.w4 tidM r3.2.1 r3.2.2 coins.base).res H u
        (b3 + laterRungLen ⟨g.w3, g.w4⟩ tid4)).1 :=
  rfl

/-- The joint tower's computed suffix base (the `b4` of `towerBytesJointAt` at the installed W2 id)
is EXACTLY `jointSuffixPos`. -/
theorem zkdxEnd_joint_pos (base : ℕ) :
    base + (B1TowerJnt.jointOuterAbsLen + ZK60.J.sites) + 10 +
        (2 * OutWire.shield3bOutJointGeo.src.rowVars + B1TowerSuffix.treePtLen (.inr .jointW2)) +
        B1TowerJnt.jointTowerIdxDrawLen OutWire.shield3bOutJointGeo.src.checks =
      ZkSDRead.jointSuffixPos base := by
  unfold ZkSDRead.jointSuffixPos ZkSDRead.jointFirstFold ZkSDRead.gJ
  rfl

/-- The compact tower's computed suffix base (the `b4` of `towerBytesBlockAt` at block `k`'s W2 id)
is EXACTLY `blkSuffixPos k`. -/
theorem zkdxEnd_block_pos (k : Fin ZK60.J.blocks) (base : ℕ) :
    base + (4 + B1TowerBlk.blkTowerClaims) + 17 +
        (2 * (ProverBlockTower.unionShape
          (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)).rowVars +
          B1TowerSuffix.treePtLen (.inr (.blkW2 k))) +
        (1 + ((TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21).a.checks + 3) / 4 +
          (1 + 2 * (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21).a.checks) +
          (2 + 2 * (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21).a.checks)) =
      ZkSDRead.blkSuffixPos k base := by
  have hk : (ProverBlockTower.unionShape
      (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)).rowVars = ZkSDRead.gB.k := by
    decide +kernel
  rw [hk]
  unfold ZkSDRead.blkSuffixPos ZkSDRead.blkFirstFold B1TowerBlk.blockTowerIdxDrawLen ZkSDRead.gB
  rfl

/-- **Generic joint END/BASE predicate**, at ANY source, claims, outer transcript, tower coins, BASE
sample `c`, hash `H`, answers `u` and tower base `base`. All names are EXACTLY those of
`towerBytesJointAt` with the installed ids:
- the computed suffix base `b4` is `jointSuffixPos base`;
- the native first-fold mask input is the source's own U prefix (the BASE theorem's form);
- the installed joint call's WHOLE result is the original serialization of the SAME first packet and
  of THIS tail `tail`, with the original terminal transcript operations;
- `tail` is the original suffix result at the SAME W2 output, native batch and coins;
- `tail`'s two later packets are the original rungs `r2` / `r3` at the SAME positions;
- `ZkdxJointBaseEq` holds at the SAME W2 output, native batch and suffix base, and `tail`'s BASE
  field is the retained proof of the existing view at the native `r3` W4 data / weights (no native
  `proveBaseLineR`). -/
noncomputable def zkdxEndJointAt {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (c : ZK60.B6b.BaseCoins shdP_K jJointW4Shp.width jJointW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) : Prop :=
  let g := OutWire.shield3bOutJointGeo
  let ws := (B1TowerJnt.jointTowerBindProg L hL source.oracle.root claims outer).res H u base
  let prep := jntPrepTuple g source claims ws.1
  let b1 := base+(B1TowerJnt.jointOuterAbsLen+ZK60.J.sites)
  let ep := (B1TowerJnt.jointTowerPrepProg L hL g source.oracle.root ws.2 prep.1.1 prep.2.2.2).res H u b1
  let b2 := b1+10
  let fw := (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) g source prep.2.1 prep.2.2.1
    prep.1.1 prep.2.2.2 ep.1 ep.2 coins).res H u b2
  let b3 := b2+(2*g.src.rowVars+B1TowerSuffix.treePtLen (.inr .jointW2))
  let idx := (B1TowerJnt.jointTowerIdxDrawProg L hL g source fw.1.2 fw.2.2).res H u b3
  let b4 := b3+B1TowerJnt.jointTowerIdxDrawLen g.src.checks
  let first : LaterP := ⟨fw.2.2.root,⟨prep.2.2.2,fw.1.1⟩,idx.1⟩
  let c1 : Committed := ⟨fw.2.1,fw.2.2⟩
  let nb2 := jntMakeB2 g prep.1.2 fw.1.2.point ep.1 idx.2
  let base2 := ZkSDRead.jointSuffixPos base
  let tail := towerBytesSuffixAt hL cs .jointOpen 21 g.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
    c1 nb2 coins H u base2
  let r2 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) c1 nb2
    coins.secondSwitch).res H u base2
  let base3 := base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)
  let r3 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4)
    r2.2.1 r2.2.2 coins.thirdSwitch).res H u base3
  let base4 := base3 + laterRungLen ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4)
  b4 = base2 ∧
  prep.2.2.1 = source.source.u.take jJointSrcShp.maskWords ∧
  (B1TowerJnt.jointTowerFixedProg L hL cs source claims outer coins).res H u base =
    towerBytesJointFinish hL first ws.2 tail H u
      (base2+suffixLen g.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)) ∧
  (suffixFixedProg L hL cs .jointOpen 21 g.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
    c1 nb2 coins).res H u base2 = tail ∧
  tail.1.second = r2.1 ∧ tail.1.third = r3.1 ∧
  ZkdxJointBaseEq hL cs c1 nb2 coins c H u base2 ∧
  tail.1.base =
    towerBaseProofOfView (fun i => (zkdxBaseSample jJointW4Shp (.inr .jointBaseMask) u base4 i).val)
      (zkdxMaskTree (.inr .jointBaseMask) u base4).getRoot jJointW4Shp.codeLog jJointW4Shp.codeLog
      r3.2.1.oracle.tree (merkleLevelsToArrays (zkdxMaskTree (.inr .jointBaseMask) u base4))
      r3.2.1.oracle.salts coins.base.salts
      (ZK60.B6b.baseView (fun j : Fin jJointW4Shp.domain =>
          TowerColumn.pointK (K := shdP_K) jJointW4Shp.codeLog j.val)
        (zkdxBaseSample jJointW4Shp (.inr .jointBaseMask) u base4)
        (zkdxRead (n := jJointW4Shp.width) r3.2.2.weights)
        ((zkdxBaseLam (.inr .jointBaseMask) u base4).toK shdP_U)
        (zkdxRead (n := jJointW4Shp.width) r3.2.1.source.data) c)

/-- Generic joint END/BASE helper. Its only input is the stage-source BASE conclusion at the SAME
source and coins for every first-fold input; the actual-run theorem discharges it internally. -/
theorem zkdx_end_joint_at {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (c : ZK60.B6b.BaseCoins shdP_K jJointW4Shp.width jJointW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ)
    (hJ0 : ∀ (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (base1 : ℕ) (b2 : Batch) (base2 : ℕ),
      SolB1DBaseAt.baseAtJointResult hL cs (.inr .jointW2) source coins coeff target sum eps tr base1 b2 c H u base2) :
    zkdxEndJointAt hL cs source claims outer coins c H u base := by
  unfold zkdxEndJointAt
  dsimp only
  rw [(towerBytes_native hL cs).1 source claims outer coins H u base]
  unfold SolB1DTowerBytes.towerBytesJointAt
  dsimp only
  rw [zkdxEnd_joint_pos base]
  have hu : (jntPrepTuple OutWire.shield3bOutJointGeo source claims
      ((B1TowerJnt.jointTowerBindProg L hL source.oracle.root claims outer).res H u base).1).2.2.1 =
      source.source.u.take jJointSrcShp.maskWords := rfl
  generalize ((B1TowerJnt.jointTowerBindProg L hL source.oracle.root claims outer).res H u base) = ws at hu ⊢
  generalize jntPrepTuple OutWire.shield3bOutJointGeo source claims ws.1 = prep at hu ⊢
  generalize ((B1TowerJnt.jointTowerPrepProg L hL OutWire.shield3bOutJointGeo source.oracle.root ws.2
    prep.1.1 prep.2.2.2).res H u (base + (B1TowerJnt.jointOuterAbsLen + ZK60.J.sites))) = ep
  have hJ1 := hJ0 prep.2.1 prep.1.1 prep.2.2.2 ep.1 ep.2 (base + (B1TowerJnt.jointOuterAbsLen + ZK60.J.sites) + 10)
  unfold SolB1DBaseAt.baseAtJointResult at hJ1
  rw [← hu] at hJ1
  generalize ((B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo source
    prep.2.1 prep.2.2.1 prep.1.1 prep.2.2.2 ep.1 ep.2 coins).res H u
    (base + (B1TowerJnt.jointOuterAbsLen + ZK60.J.sites) + 10)) = fw at hJ1 ⊢
  generalize ((B1TowerJnt.jointTowerIdxDrawProg L hL OutWire.shield3bOutJointGeo source fw.1.2 fw.2.2).res H u
    (base + (B1TowerJnt.jointOuterAbsLen + ZK60.J.sites) + 10 +
      (2 * OutWire.shield3bOutJointGeo.src.rowVars + B1TowerSuffix.treePtLen (.inr .jointW2)))) = idx
  have hJ := hJ1 (jntMakeB2 OutWire.shield3bOutJointGeo prep.1.2 fw.1.2.point ep.1 idx.2) (ZkSDRead.jointSuffixPos base)
  have hsuf := towerBytes_suffix hL cs .jointOpen 21 OutWire.shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4)
    (.inr .jointBaseMask) ⟨fw.2.1, fw.2.2⟩ (jntMakeB2 OutWire.shield3bOutJointGeo prep.1.2 fw.1.2.point ep.1 idx.2)
    coins H u (ZkSDRead.jointSuffixPos base)
  have h3 := zkdxEnd_third hL cs .jointOpen 21 OutWire.shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4)
    (.inr .jointBaseMask) ⟨fw.2.1, fw.2.2⟩ (jntMakeB2 OutWire.shield3bOutJointGeo prep.1.2 fw.1.2.point ep.1 idx.2)
    coins H u (ZkSDRead.jointSuffixPos base) ⟨jJointW2Shp, jJointW3Shp⟩ ⟨jJointW3Shp, jJointW4Shp⟩ rfl rfl
  refine ⟨rfl, hu, rfl, hsuf,
    zkdxEnd_second hL cs .jointOpen 21 OutWire.shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4)
      (.inr .jointBaseMask) _ _ coins H u _,
    h3, hJ, ?_⟩
  exact (congrArg (fun t : LaterTail × Tr => t.1.base) hsuf).symm.trans hJ

end Generic

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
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

/-- **Joint END/BASE at the SAME accepted run**: `zkdxEndJointAt` at the actual `sourceSeal` source,
the claims / outer transcript of the SAME `outEndAt` as the packet consumer, the sample's own joint
switch coins, the sample's own BASE coins, `H = 0`, the run's answers and `jointBase`. -/
noncomputable def zkdxEndJointOk (e : SolB1DGlobalParts.Ends) : Prop :=
  let u := extend (vJ B W v)
  let H : QB L → Dig := fun _ => zeroDig
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs
  let before := e.stages.block.1
  let eo := SolB1DStageCuts.outEndAt hL cs (ZkSD2IncF.incCfg cfg vd) s before
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 H u B1ShapeIndep.jOutOpenBase
  zkdxEndJointAt hL cs before.owner.sourceSeal.source eo.claims eo.mah.2 s.joint.switch
    (tailBaseCoins tJ cs.1.1.2.1.2.2.2) H u ZkSDRead.jointBase

/-- **Joint END/BASE theorem.** From the accepted branch's `EndsOk` alone. The stage-source BASE
theorem `baseAt_joint` is consumed at the SAME native first-fold inputs (`prep.2.1`, `prep.1.1`,
`prep.2.2.2`, `ep.1`, `ep.2`, first-fold base), native batch and computed suffix base; the suffix
address is the existing one (no duplicated suffix proof). -/
theorem zkdx_end_joint (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    zkdxEndJointOk B W v vd y cs e := by
  unfold zkdxEndJointOk
  intro u H s before eo
  exact zkdx_end_joint_at hL cs before.owner.sourceSeal.source eo.claims eo.mah.2 s.joint.switch
    (tailBaseCoins tJ cs.1.1.2.1.2.2.2) H u ZkSDRead.jointBase
    (fun coeff target sum eps tr base1 b2 base2 =>
      SolB1DBaseAt.baseAt_joint hR hW hIn hOut cfg dBase hL hdom hsh (SolB1DGlobalParts.asAdm y) cs H u
        e.stages he.1 (.inr .jointW2) coeff target sum eps tr base1 b2 base2)

/-- The SAME accepted run's complete native byte assembly (packets, parent cuts, first encoders) together
with the joint END/BASE composition at the SAME `Ends`. -/
noncomputable def zkdxEndJointReady (e : SolB1DGlobalParts.Ends) : Prop :=
  SolB1DTowerBytes.towerBytesReady B hdom hsh hx0 hPins W v vd y cs e ∧ zkdxEndJointOk B W v vd y cs e

include ha in
/-- The accepted branch supplies one `Ends` with `EndsOk`, the original byte assembly and the joint
END/BASE composition. -/
theorem zkdx_end_joint_ready :
    ∃ e : SolB1DGlobalParts.Ends,
      SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
        (fun _ => zeroDig) (extend (vJ B W v)) e ∧ zkdxEndJointReady B hdom hsh hx0 hPins W v vd y cs e := by
  obtain ⟨e, he, ht⟩ := SolB1DTowerBytes.towerBytes_ready B hdom hsh hx0 hPins W v vd ha y cs
  exact ⟨e, he, ht, zkdx_end_joint B hdom hsh W v vd y cs e he⟩

/-! ## Non-vacuity -/

/-- Failure-control W4 input: one data word `1`, no pads, an empty oracle. -/
def zkdxEndNVData : Committed := ⟨⟨[Fp2.one], [], []⟩, ⟨jJointW4Shp, zeroDig, [], fun _ => zeroDig, []⟩⟩

/-- Failure-control batch: one weight `1`. -/
def zkdxEndNVBatch : Batch := ⟨1, 1, [Fp2.one], Fp2.zero, ⟨zeroDig, 0, none⟩, true⟩

/-- Failure-control BASE coins: message word `0`, no pads. -/
def zkdxEndNVCoins : ProverTower.BaseCoins := ⟨[Fp2.zero], [], fun _ => zeroDig⟩

/-- The BASE-line fixed-answer control at the installed joint W4 / base-mask ids: the original BASE packet's
response at the fixed answer `1` differs from the one at the fixed answer `0`. -/
def zkdxEndControl {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) : Prop :=
  ((baseLineFixedProg (2^20) le_rfl cs .jointOpen jJointW4Shp (.inr .jointBaseMask) zkdxEndNVData zkdxEndNVBatch
        zkdxEndNVCoins).res (fun _ => zeroDig) (fun _ => SolB1DFixedDraws.fixtureOne) 0).1.msg ≠
      ((baseLineFixedProg (2^20) le_rfl cs .jointOpen jJointW4Shp (.inr .jointBaseMask) zkdxEndNVData zkdxEndNVBatch
        zkdxEndNVCoins).res (fun _ => zeroDig) (fun _ => zeroDig) 0).1.msg

/-- **Failure control on the ORIGINAL BASE line at the installed joint W4 / base-mask ids.** Changing ONLY
the fixed public answers (hence the BASE challenge) changes the original BASE packet's response. The
BASE field of every suffix tuple is this program (`zkdxEnd_base`). -/
theorem zkdxEnd_base_failure {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) : zkdxEndControl cs := by
  unfold zkdxEndControl
  rw [zkdxBase_fields, zkdxBase_fields]
  dsimp only
  unfold zkdxBaseLam
  rw [SolB1DFixedDraws.fixture_one_decode]
  decide +kernel

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL accepting deployed vectors realize the joint END/BASE composition at the SAME `Ends` as the
original byte assembly, for every admitted input and installed full coin. The original BASE-line
fixed-answer control is inside the specification. Component witness; the final honest-S NV is separate. -/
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
        zkdxEndJointReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
    ∀ (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin ZK60.J.blocks → JBlkFirstRung)
      (tB : Fin ZK60.J.blocks → JBlkTailChain) (cs : JFullSaltedCoins rJ tJ rB tB), zkdxEndControl cs

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX, rfl, ?_, ?_⟩
  swap
  · intro rJ tJ rB tB cs
    exact zkdxEnd_base_failure cs
  intro dBase rJ tJ rB tB B W
  obtain ⟨v, ha, _⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v, ha, fun vd y cs =>
    zkdx_end_joint_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs⟩

/-- The same BASE-line fixed-answer control, as a standalone statement. -/
theorem nonVacuity_discriminates {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) : zkdxEndControl cs :=
  zkdxEnd_base_failure cs

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXEnd1
