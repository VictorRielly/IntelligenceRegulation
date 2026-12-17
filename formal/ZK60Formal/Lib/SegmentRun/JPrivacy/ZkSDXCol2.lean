/-
The 27 ORIGINAL first-rung column lists. The joint tower's opened source columns at the ACTUAL
accepted `sourceSeal` source, and every block tower's paired A / H columns at the SAME original
A / M / H prefix commitments, are the restorer `ZkSDXCol1.zkdxCol` at the native source readings,
the original head trees and salts, and the CURRENT first-rung draw positions (all of them, in
order, duplicates included). The emitted W2 roots are the original fixed-answer roots at their
exact public tree offsets. Oracle, shape and source facts are derived internally from the
accepted stages, the original commit programs and the static sampler invariants.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DFirstBatch
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXPkt3
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXCol1

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXCol2

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield ZK60.ZKHonest
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData sourceRowsOk sourceRowsOkWith)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (merkleLevelsToArrays)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (commitTowerTreeFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkFirstGeo blkSrcA blkSrcH jBlkCommitAMProg jBlkDrawHProg
  jBlkCommitAMLen)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsMatrix)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase1 (zkdxRead)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXCol1 (zkdxCol zkdxCols zkdxCol_open zkdxCol_meta zkdxCols_openAt
  zkdxCols_pairOpen zkdxCols_ofFn)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstBatch (firstBatch_index_reader firstBatch_block_geometry)
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower
open private jointTowerIdxDrawProg_unpack blockTowerIdxDrawProg_unpack
  from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerDet
open private commitTableFixedProg_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

section Generic

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-! ## 1. The original first-stage commitments -/

/-- The ORIGINAL A / M prefix's A oracle is the original commitment of `blkSrcA` at `base + 2`. -/
theorem zkdxCol_prefix_A {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM : JTreeId) (C : NativeConfig) (s : NativeSample) (k : Fin ZK60.J.blocks)
    (before : WireRun.RunState Committed) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    ((jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base).2.1 =
      (commitTowerTreeFixedProg L hL cs tidA jBlkFirstGeo.a jBlkFirstGeo.a.maskWords
        (blkSrcA (s.middle k)) (s.middle k).aSalt).res H u (base + 2) := by
  unfold jBlkCommitAMProg
  rw [PProg.res_andThen H u _ _ 2 base (B1TowerOps.trAbsOpsFixedProg_ptLen L hL .stage _ _ _)]
  rw [PProg.res_andThen H u _ _ (treePtLen tidA) (base + 2)
    (B1TowerShape.commitTowerTreeFixedProg_ptLen L hL cs tidA _ _ _ _)]
  rw [PProg.res_andThen H u _ _ (treePtLen tidM) (base + 2 + treePtLen tidA)
    (commitTableFixedProg_ptLen L hL cs tidM _)]
  rfl

/-- The ORIGINAL H prefix's oracle is the original commitment, at the UNION `uWords`, of
`blkSrcH` at the prefix's OWN returned draw, at `base + 7 + 3`. -/
theorem zkdxCol_prefix_H {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidH : JTreeId) (s : NativeSample) (k : Fin ZK60.J.blocks) (ar mr : Dig) (tr : Tr)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    ((jBlkDrawHProg L hL cs tidH s k ar mr tr).res H u base).2.1 =
      (commitTowerTreeFixedProg L hL cs tidH jBlkFirstGeo.h jBlkFirstGeo.uWords
        (blkSrcH (s.middle k) ((jBlkDrawHProg L hL cs tidH s k ar mr tr).res H u base).1)
        (s.middle k).hSalt).res H u (base + 7 + 3) := by
  unfold jBlkDrawHProg
  rw [PProg.res_andThen H u _ _ 7 base (B1TowerOps.trAbsOpsFixedProg_ptLen L hL .stage _ _ _)]
  rw [PProg.res_andThen H u _ _ 3 (base + 7)
    (trChallengeFp2VecKeyed_ptLen L (by omega) B1SliceCore.JTrTag.stage.key 3 _)]
  rw [PProg.res_andThen H u _ _ (treePtLen tidH) (base + 7 + 3)
    (B1TowerShape.commitTowerTreeFixedProg_ptLen L hL cs tidH _ _ _ _)]
  rw [PProg.res_andThen H u _ _ 6 (base + 7 + 3 + treePtLen tidH)
    (B1TowerOps.trAbsOpsFixedProg_ptLen L hL .stage _ _ _)]
  rfl

/-- The emitted joint W2 root: the original fixed-answer root at `base + 2 * g.src.rowVars`. -/
theorem zkdxCol_joint_w2_root {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (g : JointGeo) (source : Committed) (coeff uT : List Fp2) (target sum eps : Fp2)
    (tr : Tr) (coins : TowerCoins) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((B1TowerJnt.jointTowerFoldW2Prog L hL cs tid g source coeff uT target sum eps tr coins).res H v base).2.2.root =
      (levelsOfV v (jTreeDepth tid) (base + 2 * g.src.rowVars)).getRoot := by
  rw [ZkSDXPkt3.zkdxPkt_joint_oracle]
  exact (zkdxCol_meta hL cs tid _ _ _ _ H v _).2.1

/-- The emitted block W2 root: the original fixed-answer root at `base + 2 * s.rowVars`. -/
theorem zkdxCol_block_w2_root {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (G : FirstGeo) (s : Shp) (source : SourceRows) (coeff : List Fp2) (target sum eps : Fp2)
    (tr : Tr) (coins : TowerCoins) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((B1TowerBlk.blockTowerFoldW2Prog L hL cs tid G s source coeff target sum eps tr coins).res H v base).2.2.root =
      (levelsOfV v (jTreeDepth tid) (base + 2 * s.rowVars)).getRoot := by
  rw [ZkSDXPkt3.zkdxPkt_block_oracle]
  exact (zkdxCol_meta hL cs tid _ _ _ _ H v _).2.1

end Generic

/-! ## 2. Positions -/

/-- The decoded first-rung positions are the CURRENT joint reader's positions. -/
theorem zkdxCol_joint_pos (u : ℕ → Dig) (b : ℕ) (ts : List (List TermJ)) :
    ZkSDRead.idxAt u (ZkSDRead.jointIdxPos b) ZkSDRead.gJ.checks ZkSDRead.gJ.domain =
      List.ofFn (fun t : Fin ZK60.J.sourceRung.checks => ((ZkSDRead.jointDrawsAt u b ts).first.s t).val) :=
  (firstBatch_index_reader u (ZkSDRead.jointIdxPos b) ZkSDRead.gJ.checks ZkSDRead.gJ.codeLog).2.2

/-- The decoded first-rung positions are the CURRENT block reader's positions. -/
theorem zkdxCol_block_pos (k : Fin ZK60.J.blocks) (u : ℕ → Dig) (b : ℕ) (tA tH : List (List TermJ)) :
    ZkSDRead.idxAt u (ZkSDRead.blkIdxPos k b) ZkSDRead.gB.a.checks ZkSDRead.gB.a.domain =
      List.ofFn (fun t : Fin firstRungV2.checks => ((ZkSDRead.blkDrawsAt k u b tA tH).first.s t).val) :=
  (firstBatch_index_reader u (ZkSDRead.blkIdxPos k b) ZkSDRead.gB.a.checks ZkSDRead.gB.a.codeLog).2.2

/-! ## 3. The block towers: all 26 paired A / H first column lists -/

section Block

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid}
  {cfg : DeployedV2.JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- The restored A column of block `k` at position `p` (native A source, A tree, A salts). -/
noncomputable def zkdxColA (s : NativeSample) (k : Fin ZK60.J.blocks) (tree : List (Array Dig)) (p : ℕ) : Col :=
  zkdxCol jBlkFirstGeo.a jBlkFirstGeo.a.maskWords tree (s.middle k).aSalt p
    (towerRowsMatrix jBlkFirstGeo.a.rows jBlkFirstGeo.a.width (blkSrcA (s.middle k)).data)
    (towerRowsMatrix jBlkFirstGeo.a.rows jBlkFirstGeo.a.pads (blkSrcA (s.middle k)).pads)
    (zkdxRead (n := jBlkFirstGeo.a.maskWords) ((blkSrcA (s.middle k)).u.take jBlkFirstGeo.a.maskWords))
    (zkdxRead (n := jBlkFirstGeo.a.pads) ((blkSrcA (s.middle k)).u.drop jBlkFirstGeo.a.maskWords))

/-- The restored H column of block `k` at draw `bga` and position `p` (native H source with the
UNION `uWords`, H tree, H salts). -/
noncomputable def zkdxColH (s : NativeSample) (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2)
    (tree : List (Array Dig)) (p : ℕ) : Col :=
  zkdxCol jBlkFirstGeo.h jBlkFirstGeo.uWords tree (s.middle k).hSalt p
    (towerRowsMatrix jBlkFirstGeo.h.rows jBlkFirstGeo.h.width (blkSrcH (s.middle k) bga).data)
    (towerRowsMatrix jBlkFirstGeo.h.rows jBlkFirstGeo.h.pads (blkSrcH (s.middle k) bga).pads)
    (zkdxRead (n := jBlkFirstGeo.uWords) ((blkSrcH (s.middle k) bga).u.take jBlkFirstGeo.uWords))
    (zkdxRead (n := jBlkFirstGeo.h.pads) ((blkSrcH (s.middle k) bga).u.drop jBlkFirstGeo.uWords))

/-- **All 26 block towers' ORIGINAL paired first columns.** At the SAME original A / M / H prefix
as `SolB1DFirstBatch.firstBatch_block_draws_prefix` (any config, prior state and base; installed
ids `.inr (.blkA k)`, `.inl (.segM (blkSeg k))`, `.inr (.blkH k)`; the ACTUAL static sample), ANY
first fold state and W2 oracle, the COMPLETE `.1` of the original index/draw stage at
`blkFirstFold (blkBase k) + 2 gB.k + treePtLen (.inr (.blkW2 k))` is the ordered list over the
CURRENT reader positions of the restored A column (A source, A tree at `base + 2`, A salts) and
H column (H source at the prefix's SAME returned draw, the UNION `uWords`, H tree at
`base + jBlkCommitAMLen .. + 7 + 3`, H salts). No caller premise. -/
theorem zkdxColBlockFirstCore (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample)
    (k : Fin ZK60.J.blocks) (hAok : sourceRowsOk jBlkFirstGeo.a (blkSrcA (s.middle k)) = true)
    (hHok : ∀ bga, sourceRowsOkWith jBlkFirstGeo.h jBlkFirstGeo.uWords (blkSrcH (s.middle k) bga) = true)
    (C : NativeConfig) (before : WireRun.RunState Committed) (base hb : ℕ)
    (st : RoundState) (odW2 : OracleData) (H : QB L → Dig) (u : ℕ → Dig) (tA tH : List (List TermJ))
    (am : Tr × OracleData × MerkleLevels (jTreeDepth (.inl (.segM (ZkSD2BlkG.blkSeg k)))))
    (ham : am = (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))) C s k before).res
      H u base)
    (hh : (Fp2 × Fp2 × Fp2) × OracleData × Tr)
    (hhh : hh = (jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res H u hb) :
    ((B1TowerBlk.blockTowerIdxDrawProg L hL ZkSDRead.gB ⟨blkSrcA (s.middle k), am.2.1⟩
        ⟨blkSrcH (s.middle k) hh.1, hh.2.1⟩ st odW2).res H u
        (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k) + 2 * ZkSDRead.gB.k + treePtLen (.inr (.blkW2 k)))).1 =
      List.ofFn (fun t : Fin firstRungV2.checks =>
        (⟨((ZkSDRead.blkDrawsAt k u (ZkSDRead.blkBase k) tA tH).first.s t).val,
          zkdxColA s k (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkA k))) (base + 2)))
            ((ZkSDRead.blkDrawsAt k u (ZkSDRead.blkBase k) tA tH).first.s t).val,
          zkdxColH s k hh.1 (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkH k))) (hb + 7 + 3)))
            ((ZkSDRead.blkDrawsAt k u (ZkSDRead.blkBase k) tA tH).first.s t).val⟩ : OldCol)) := by
  have hA : am.2.1 = (commitTowerTreeFixedProg L hL cs (.inr (.blkA k)) jBlkFirstGeo.a jBlkFirstGeo.a.maskWords
      (blkSrcA (s.middle k)) (s.middle k).aSalt).res H u (base + 2) := by
    rw [ham]
    exact zkdxCol_prefix_A hL cs (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))) C s k before H u base
  have hH : hh.2.1 = (commitTowerTreeFixedProg L hL cs (.inr (.blkH k)) jBlkFirstGeo.h jBlkFirstGeo.uWords
      (blkSrcH (s.middle k) hh.1) (s.middle k).hSalt).res H u (hb + 7 + 3) := by
    rw [hhh]
    exact zkdxCol_prefix_H hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1 H u hb
  generalize hid : (B1TowerBlk.blockTowerIdxDrawProg L hL ZkSDRead.gB ⟨blkSrcA (s.middle k), am.2.1⟩
      ⟨blkSrcH (s.middle k) hh.1, hh.2.1⟩ st odW2).res H u
      (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k) + 2 * ZkSDRead.gB.k + treePtLen (.inr (.blkW2 k))) = out
  rcases out with ⟨cols, dr⟩
  obtain ⟨idx, t3, hidx, hcols, -, -⟩ := blockTowerIdxDrawProg_unpack L hL _ _ _ st odW2 H u _ hid
  have hix := congrArg Prod.fst hidx
  rw [B1PackRes.chIdxFixedProg_res] at hix
  change ZkSDRead.idxAt u (ZkSDRead.blkIdxPos k (ZkSDRead.blkBase k)) ZkSDRead.gB.a.checks
    ZkSDRead.gB.a.domain = idx.1 at hix
  rw [← hix] at hcols
  have hf := firstBatch_index_reader u (ZkSDRead.blkIdxPos k (ZkSDRead.blkBase k)) ZkSDRead.gB.a.checks
    ZkSDRead.gB.a.codeLog
  dsimp only at hf
  have hpa : ∀ p ∈ ZkSDRead.idxAt u (ZkSDRead.blkIdxPos k (ZkSDRead.blkBase k)) ZkSDRead.gB.a.checks
      ZkSDRead.gB.a.domain, ProverCommit.opening am.2.1 p =
        some (zkdxColA s k (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkA k))) (base + 2))) p) := by
    intro p hp
    rw [hA]
    exact zkdxCol_open hL cs _ jBlkFirstGeo.a _ _ _ H u _ rfl hAok
      (fun h => absurd h (by decide)) p (hf.2.1 p hp)
  have hph : ∀ p ∈ ZkSDRead.idxAt u (ZkSDRead.blkIdxPos k (ZkSDRead.blkBase k)) ZkSDRead.gB.a.checks
      ZkSDRead.gB.a.domain, ProverCommit.opening hh.2.1 p =
        some (zkdxColH s k hh.1 (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkH k))) (hb + 7 + 3))) p) := by
    intro p hp
    rw [hH]
    have hlt : p < jBlkFirstGeo.h.domain := by
      have h1 := hf.2.1 p hp
      have h2 : jBlkFirstGeo.h.codeLog = ZkSDRead.gB.a.codeLog := firstBatch_block_geometry.1
      unfold Shp.domain
      rw [h2]
      exact h1
    exact zkdxCol_open hL cs _ jBlkFirstGeo.h _ _ _ H u _ rfl (hHok hh.1)
      (fun _ => by decide) p hlt
  have hp2 := zkdxCols_pairOpen OldCol.mk am.2.1 hh.2.1 _ _ _ hpa hph
  dsimp only
  rw [hcols, hp2, Option.getD_some, zkdxCol_block_pos k u (ZkSDRead.blkBase k) tA tH, List.map_ofFn]
  rfl

/-- **All 26 block towers' ORIGINAL paired first columns at the ACTUAL static sample.** The core
at `dSampleStatic x cs`; A / H source validity from the sampler invariants. No caller premise. -/
theorem zkdx_block_first_cols (x : B1RunProg.JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (C : NativeConfig) (before : WireRun.RunState Committed) (base : ℕ)
    (st : RoundState) (odW2 : OracleData) (H : QB L → Dig) (u : ℕ → Dig) (tA tH : List (List TermJ)) :
    let s := B1RunProg.dSampleStatic R hR hW hIn hOut cfg dBase x cs
    let am := (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))) C s k before).res
      H u base
    let hb := base + jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k)))
    let hh := (jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res H u hb
    ((B1TowerBlk.blockTowerIdxDrawProg L hL ZkSDRead.gB ⟨blkSrcA (s.middle k), am.2.1⟩
        ⟨blkSrcH (s.middle k) hh.1, hh.2.1⟩ st odW2).res H u
        (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k) + 2 * ZkSDRead.gB.k + treePtLen (.inr (.blkW2 k)))).1 =
      List.ofFn (fun t : Fin firstRungV2.checks =>
        (⟨((ZkSDRead.blkDrawsAt k u (ZkSDRead.blkBase k) tA tH).first.s t).val,
          zkdxColA s k (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkA k))) (base + 2)))
            ((ZkSDRead.blkDrawsAt k u (ZkSDRead.blkBase k) tA tH).first.s t).val,
          zkdxColH s k hh.1 (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkH k))) (hb + 7 + 3)))
            ((ZkSDRead.blkDrawsAt k u (ZkSDRead.blkBase k) tA tH).first.s t).val⟩ : OldCol)) :=
  have hi := B1ShapeIndep.dSampleStatic_invariants L hL R hR hW hIn hOut cfg dBase x cs
  zkdxColBlockFirstCore cs _ k (hi.blkSrcAOk k) (hi.blkSrcHOk k) C before base _ st odW2 H u tA tH _ rfl _ rfl

end Block

/-! ## 4. The joint tower: the accepted source seal's first columns -/

section Joint

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

/-- The ACTUAL accepted joint source seal: its source is the sampled native rows, its oracle the
original head commitment at `jSrcBase`, tree `.inr .jointSrc`, with that commitment's exact root,
stored levels and the sample's source salts. Derived from the accepted stages. -/
theorem zkdx_joint_source_meta (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    e.stages.block.1.owner.sourceSeal.source.source =
        SolB1DTowerArrays.towerArrayJoint hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs ∧
      e.stages.block.1.owner.sourceSeal.source.oracle.root =
        (levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr .jointSrc)) B1RunProg.jSrcBase).getRoot ∧
      e.stages.block.1.owner.sourceSeal.source.oracle.tree =
        merkleLevelsToArrays (levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr .jointSrc)) B1RunProg.jSrcBase) ∧
      e.stages.block.1.owner.sourceSeal.source.oracle.salts =
        (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).joint.sourceSalt := by
  have hs := SolB1DStageSource.stageSource_joint hL R hR hW hIn hOut cfg hdom hsh dBase
    (SolB1DGlobalParts.asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e.stages he.1
  dsimp only at hs
  rw [hs]
  dsimp only [SolB1DRunCuts.headAt]
  have hm := zkdxCol_meta hL cs (.inr .jointSrc) OutWire.shield3bOutJointGeo.src
    OutWire.shield3bOutJointGeo.src.maskWords
    (SolB1DTowerArrays.towerArrayJoint hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs)
    (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).joint.sourceSalt
    (fun _ => zeroDig) (extend (vJ B W v)) B1RunProg.jSrcBase
  exact ⟨rfl, hm.2.1, hm.2.2.1, hm.2.2.2⟩

/-- **The joint tower's ORIGINAL first columns at the ACTUAL accepted source seal.** For ANY first
fold state and W2 oracle (in particular the SAME original FoldW2 outputs), the COMPLETE `.1` of the
original index/draw stage at `jointFirstFold jointBase + 2 gJ.rowVars + treePtLen (.inr .jointW2)`
(zero H, the public readout `u`) is the restorer list over the CURRENT `jd.first.s` positions at the
accepted source's native readings, the original head tree at `jSrcBase` and the sample's source
salts. No caller premise beyond the accepted run. -/
theorem zkdx_joint_first_cols (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (st : RoundState) (odW2 : OracleData) :
    ((B1TowerJnt.jointTowerIdxDrawProg L hL OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source
        st odW2).res (fun _ => zeroDig) (extend (vJ B W v))
        (ZkSDRead.jointFirstFold ZkSDRead.jointBase + 2 * ZkSDRead.gJ.rowVars + treePtLen (.inr .jointW2))).1 =
      zkdxCols OutWire.shield3bOutJointGeo.src OutWire.shield3bOutJointGeo.src.maskWords
        (merkleLevelsToArrays (levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr .jointSrc)) B1RunProg.jSrcBase))
        (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).joint.sourceSalt
        (fun t : Fin ZK60.J.sourceRung.checks => (((towSideAt B hdom hsh hx0).jdOf W v).first.s t).val)
        (towerRowsMatrix OutWire.shield3bOutJointGeo.src.rows OutWire.shield3bOutJointGeo.src.width
          e.stages.block.1.owner.sourceSeal.source.source.data)
        (towerRowsMatrix OutWire.shield3bOutJointGeo.src.rows OutWire.shield3bOutJointGeo.src.pads
          e.stages.block.1.owner.sourceSeal.source.source.pads)
        (zkdxRead (n := OutWire.shield3bOutJointGeo.src.maskWords)
          (e.stages.block.1.owner.sourceSeal.source.source.u.take OutWire.shield3bOutJointGeo.src.maskWords))
        (zkdxRead (n := OutWire.shield3bOutJointGeo.src.pads)
          (e.stages.block.1.owner.sourceSeal.source.source.u.drop OutWire.shield3bOutJointGeo.src.maskWords)) := by
  have hs := SolB1DStageSource.stageSource_joint hL R hR hW hIn hOut cfg hdom hsh dBase
    (SolB1DGlobalParts.asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e.stages he.1
  dsimp only at hs
  rw [hs]
  generalize hid : (B1TowerJnt.jointTowerIdxDrawProg L hL OutWire.shield3bOutJointGeo
      ⟨SolB1DTowerArrays.towerArrayJoint hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs,
        (SolB1DRunCuts.headAt hL cfg hdom hsh cs (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs)
          (B1RunProg.verdictOf (SolB1DGlobalParts.asAdm y)) (fun _ => zeroDig) (extend (vJ B W v))).source⟩
      st odW2).res (fun _ => zeroDig) (extend (vJ B W v))
      (ZkSDRead.jointFirstFold ZkSDRead.jointBase + 2 * ZkSDRead.gJ.rowVars + treePtLen (.inr .jointW2)) = out
  rcases out with ⟨cols, dr⟩
  obtain ⟨idx, t3, hidx, hcols, -, -⟩ := jointTowerIdxDrawProg_unpack L hL _ _ st odW2 _ _ _ hid
  have hix := congrArg Prod.fst hidx
  rw [B1PackRes.chIdxFixedProg_res] at hix
  change ZkSDRead.idxAt (extend (vJ B W v)) (ZkSDRead.jointIdxPos ZkSDRead.jointBase) ZkSDRead.gJ.checks
    ZkSDRead.gJ.domain = idx.1 at hix
  rw [← hix] at hcols
  have hf := firstBatch_index_reader (extend (vJ B W v)) (ZkSDRead.jointIdxPos ZkSDRead.jointBase)
    ZkSDRead.gJ.checks ZkSDRead.gJ.codeLog
  dsimp only at hf
  have hop := zkdxCols_openAt
    ⟨SolB1DTowerArrays.towerArrayJoint hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs,
      (SolB1DRunCuts.headAt hL cfg hdom hsh cs (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs)
        (B1RunProg.verdictOf (SolB1DGlobalParts.asAdm y)) (fun _ => zeroDig) (extend (vJ B W v))).source⟩
    (fun p => zkdxCol OutWire.shield3bOutJointGeo.src OutWire.shield3bOutJointGeo.src.maskWords
      (merkleLevelsToArrays (levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr .jointSrc)) B1RunProg.jSrcBase))
      (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).joint.sourceSalt p
      (towerRowsMatrix OutWire.shield3bOutJointGeo.src.rows OutWire.shield3bOutJointGeo.src.width
        (SolB1DTowerArrays.towerArrayJoint hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).data)
      (towerRowsMatrix OutWire.shield3bOutJointGeo.src.rows OutWire.shield3bOutJointGeo.src.pads
        (SolB1DTowerArrays.towerArrayJoint hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).pads)
      (zkdxRead (n := OutWire.shield3bOutJointGeo.src.maskWords)
        ((SolB1DTowerArrays.towerArrayJoint hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).u.take
          OutWire.shield3bOutJointGeo.src.maskWords))
      (zkdxRead (n := OutWire.shield3bOutJointGeo.src.pads)
        ((SolB1DTowerArrays.towerArrayJoint hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).u.drop
          OutWire.shield3bOutJointGeo.src.maskWords)))
    (ZkSDRead.idxAt (extend (vJ B W v)) (ZkSDRead.jointIdxPos ZkSDRead.jointBase) ZkSDRead.gJ.checks
      ZkSDRead.gJ.domain) (fun p hp => by
      dsimp only [SolB1DRunCuts.headAt]
      exact zkdxCol_open hL cs (.inr .jointSrc) OutWire.shield3bOutJointGeo.src
        OutWire.shield3bOutJointGeo.src.maskWords
        (SolB1DTowerArrays.towerArrayJoint hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs)
        _ (fun _ => zeroDig) (extend (vJ B W v)) B1RunProg.jSrcBase rfl
        (SolB1DTowerArrays.towerArray_joint_valid hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs)
        (fun _ => by decide) p (hf.2.1 p hp))
  dsimp only
  rw [hcols, hop, Option.getD_some, ZkSDTowAt.towSideAt_jdOf,
    zkdxCol_joint_pos (extend (vJ B W v)) ZkSDRead.jointBase
      (ZkSDJCen.jTerms (ZkSDSelMap.selOf cfg hx0 (vJ B W v)))]
  exact zkdxCols_ofFn _ _ _ _ _ _ _ _ _

/-- The block first columns at the DEPLOYED readout: zero H, `u = extend (vJ B W v)`, positions
the CURRENT `bd.first.s` of `(towSideAt ..).bdOf W v k`. No caller premise. -/
theorem zkdx_block_first_cols_at (x : JAdmInput R) (k : Fin ZK60.J.blocks) (C : NativeConfig)
    (before : WireRun.RunState Committed) (base : ℕ) (st : RoundState) (odW2 : OracleData) :
    let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    let u := extend (vJ B W v)
    let am := (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))) C s k before).res
      (fun _ => zeroDig) u base
    let hb := base + jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k)))
    let hh := (jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res
      (fun _ => zeroDig) u hb
    ((B1TowerBlk.blockTowerIdxDrawProg L hL ZkSDRead.gB ⟨blkSrcA (s.middle k), am.2.1⟩
        ⟨blkSrcH (s.middle k) hh.1, hh.2.1⟩ st odW2).res (fun _ => zeroDig) u
        (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k) + 2 * ZkSDRead.gB.k + treePtLen (.inr (.blkW2 k)))).1 =
      List.ofFn (fun t : Fin firstRungV2.checks =>
        (⟨(((towSideAt B hdom hsh hx0).bdOf W v k).first.s t).val,
          zkdxColA s k (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkA k))) (base + 2)))
            (((towSideAt B hdom hsh hx0).bdOf W v k).first.s t).val,
          zkdxColH s k hh.1 (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkH k))) (hb + 7 + 3)))
            (((towSideAt B hdom hsh hx0).bdOf W v k).first.s t).val⟩ : OldCol)) := by
  rw [ZkSDTowAt.towSideAt_bdOf]
  exact zkdx_block_first_cols x cs k C before base st odW2 (fun _ => zeroDig) (extend (vJ B W v)) _ _

end Joint

/-! ## Non-vacuity -/

/-- Block 0. -/
def zkdxNVk : Fin ZK60.J.blocks := ⟨0, by decide⟩

/-- Fixture: the decoded first-rung position reader at a concrete readout (all-zero answers,
block 0) is the CURRENT block reader's position list; failure control below. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises b := b = ZkSDRead.blkBase zkdxNVk
  honestAccepts b := ZkSDRead.idxAt (fun _ => zeroDig) (ZkSDRead.blkIdxPos zkdxNVk b) ZkSDRead.gB.a.checks
      ZkSDRead.gB.a.domain =
    List.ofFn (fun t : Fin firstRungV2.checks => ((ZkSDRead.blkDrawsAt zkdxNVk (fun _ => zeroDig) b [] []).first.s t).val)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨ZkSDRead.blkBase zkdxNVk, rfl, zkdxCol_block_pos zkdxNVk (fun _ => zeroDig) _ [] []⟩

/-- Failure control: the A and H restorers differ in their U lanes (A appends none, the union H
appends two), so an A column can never stand for an H column. -/
theorem nonVacuity_discriminates :
    ZkSDXCol1.zkdxWantU jBlkFirstGeo.a.role = false ∧ ZkSDXCol1.zkdxWantU jBlkFirstGeo.h.role = true := by
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXCol2
