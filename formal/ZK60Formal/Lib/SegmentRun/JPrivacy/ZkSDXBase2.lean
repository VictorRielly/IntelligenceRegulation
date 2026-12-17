/-
BASE line at the actual suffix cut. The original `suffixFixedProg` BASE field is the original
`baseLineFixedProg` on the SAME `r3.2.1` / `r3.2.2` (the W3 -> W4 rung's committed data and batch)
and the tower's own base coins; the data oracle is the original fixed-answer commitment of that
same source. At the joint tower and every block tower of the SAME original sample, the BASE
packet is the retained proof of the existing view at the original BASE sample, with no caller
premise.

The sampler sources used at the sites are the stage sources of the original tower arrays. That
the run's actual stage source equals them is the NAMED OPEN producer input
`ZkdxBaseJointSourceOpen` / `ZkdxBaseBlockSourceOpen`, used only by the transport corollaries.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXBase1

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase2

open scoped BigOperators
open ZK60 ZK60.Exec ZK60.B6b.TowerExec ZK60.HonestShield ZK60.HonestClassify ZK60.ZKHonest
open ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData SwitchCoins sourceRowsOk)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed BaseCoins TowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords jJointW2Shp jBlockW2Shp jJointSrcShp jBlockSrcShp
  headLaterCoins)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (idealBaseMaskCoins tailBaseCoins idealTowerCoins
  jJointW3Shp jJointW4Shp jBlockW3Shp jBlockW4Shp)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag merkleLevelsToArrays)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (trAbsOpsFixedProg_ptLen commitTowerTreeFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes (foldRoundsFixedProg_ptLen)
open private trAbsOpsFixedProg_pad_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerShape
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape (chIdxFixedProg_ptLen commitTowerTreeFixedProg_ptLen
  drawsFixedProg_ptLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (baseLineFixedProg laterRungFixedProg laterRungLen suffixFixedProg
  treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBase (towerBaseProofOfView towerBaseWords_length towerBaseWords_canon)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays (towerArrayJoint towerArrayBlock)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerCoins (towerCoins_sample_joint towerCoins_sample_block towerCoinsU)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXRung (zkdxSuffixAddress)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase1

section Cut

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- The ORIGINAL later rung's committed output: its oracle is the original fixed-answer
commitment of its own returned source, at the rung's commit offset `base + 6 + 2 * rowVars`. -/
theorem zkdx_later_oracle {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tid : JTreeId) (data : Committed)
    (batch : Batch) (coins : SwitchCoins) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((laterRungFixedProg L hL cs tk nttLog T tid data batch coins).res H v base).2.1.oracle =
      (commitTowerTreeFixedProg L hL cs tid T.nxt T.nxt.maskWords
        ((laterRungFixedProg L hL cs tk nttLog T tid data batch coins).res H v base).2.1.source
        coins.salts).res H v (base + 6 + 2 * T.src.rowVars) := by
  unfold laterRungFixedProg
  rw [PProg.res_andThen H v _ _ 5 base (trAbsOpsFixedProg_ptLen L hL tk _ _ _)]
  rw [PProg.res_andThen H v _ _ 1 (base + 5) (trChallengeFp2Keyed_ptLen L (by omega) tk.key _)]
  rw [show base + 5 + 1 = base + 6 by omega]
  rw [PProg.res_andThen H v _ _ (2 * T.src.rowVars) (base + 6) (foldRoundsFixedProg_ptLen L hL tk _ _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (treePtLen tid) _ (commitTowerTreeFixedProg_ptLen L hL cs tid _ _ _ _)]
  rw [PProg.res_andThen H v _ _ 1 _ (trAbsorbKeyed_ptLen L hL tk.key _ _ _ _)]
  rw [PProg.res_andThen H v _ _ ((T.src.checks + 3) / 4) _ (chIdxFixedProg_ptLen L (by omega) tk _ _ _)]
  rw [PProg.res_andThen H v _ _ (1 + 2 * T.src.checks) _
    (trAbsOpsFixedProg_pad_ptLen hL tk (1 + 2 * T.src.checks) _ _ _)]
  rw [PProg.res_andThen H v _ _ (2 + 2 * T.src.checks) _ (drawsFixedProg_ptLen L hL tk _ _ _ _ _ _)]
  rfl

/-- **The exact r4 cut of the ORIGINAL suffix.** Its BASE field is the ORIGINAL BASE line on the
SAME `r3.2.1` / `r3.2.2` and the tower's own `coins.base`, at `base4`; `r3.2.1`'s oracle is the
original commitment of `r3.2.1`'s own source; and, given the exported source and coin-shape facts,
the BASE field is the retained proof of the existing view. -/
theorem zkdxBaseCut {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (G : LaterGeo) (s2 s3 s4 : Shp) (hG : G = ⟨s2,s3,s4⟩)
    (tidW3 tidW4 tidMask : JTreeId)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) (H : QB L → Dig) (v : ℕ → Dig) (base2 : ℕ)
    (hrole : s4.role = .w4) (hrows : s4.rows = 1)
    (hdM : s4.codeLog = jTreeDepth tidMask) (hd4 : s4.codeLog = jTreeDepth tidW4) :
    let r2 := (laterRungFixedProg L hL cs tk nttLog ⟨s2,s3⟩ tidW3 w2 b2 coins.secondSwitch).res H v base2
    let base3 := base2 + laterRungLen ⟨s2,s3⟩ tidW3
    let r3 := (laterRungFixedProg L hL cs tk nttLog ⟨s3,s4⟩ tidW4 r2.2.1 r2.2.2 coins.thirdSwitch).res H v base3
    let base4 := base3 + laterRungLen ⟨s3,s4⟩ tidW4
    ((suffixFixedProg L hL cs tk nttLog G tidW3 tidW4 tidMask w2 b2 coins).res H v base2).1.base =
        ((baseLineFixedProg L hL cs tk s4 tidMask r3.2.1 r3.2.2 coins.base).res H v base4).1 ∧
      r3.2.1.oracle = (commitTowerTreeFixedProg L hL cs tidW4 s4 s4.maskWords r3.2.1.source
        coins.thirdSwitch.salts).res H v (base3 + 6 + 2 * s3.rowVars) ∧
      (sourceRowsOk s4 r3.2.1.source = true → TowerBase.BaseCoinsOk s4 coins.base →
        ((suffixFixedProg L hL cs tk nttLog G tidW3 tidW4 tidMask w2 b2 coins).res H v base2).1.base =
          towerBaseProofOfView (fun i => (zkdxBaseSample s4 tidMask v base4 i).val)
            (zkdxMaskTree tidMask v base4).getRoot s4.codeLog s4.codeLog
            r3.2.1.oracle.tree (merkleLevelsToArrays (zkdxMaskTree tidMask v base4)) r3.2.1.oracle.salts
            coins.base.salts
            (ZK60.B6b.baseView (fun j : Fin s4.domain => TowerColumn.pointK (K := shdP_K) s4.codeLog j.val)
              (zkdxBaseSample s4 tidMask v base4) (zkdxRead (n := s4.width) r3.2.2.weights)
              ((zkdxBaseLam tidMask v base4).toK shdP_U) (zkdxRead (n := s4.width) r3.2.1.source.data)
              (zkdxRead (n := s4.width) coins.base.message, zkdxRead (n := s4.pads) coins.base.pads,
                zkdxRead (n := s4.pads) r3.2.1.source.pads))) := by
  subst hG
  have hA := zkdxSuffixAddress hL cs tk nttLog ⟨s2,s3,s4⟩ tidW3 tidW4 tidMask w2 b2 coins H v base2
  dsimp only at hA
  refine ⟨?_, zkdx_later_oracle hL cs tk nttLog ⟨s3,s4⟩ tidW4 _ _ coins.thirdSwitch H v _, fun hsrc hco => ?_⟩
  · rw [hA]
  · rw [hA]
    exact zkdxBase_res hL cs tk s4 tidMask hrole hrows hdM _ _ coins.base H v _ hsrc tidW4 hd4
      coins.thirdSwitch.salts _ (zkdx_later_oracle hL cs tk nttLog ⟨s3,s4⟩ tidW4 _ _ coins.thirdSwitch H v _) hco

end Cut

/-- Coins built from a retained BASE sample have the original BASE coin shapes. -/
theorem zkdx_ideal_coinsOk (s : Shp) (c : ZK60.B6b.BaseCoins shdP_K s.width s.pads) (salts : ℕ → Dig) :
    TowerBase.BaseCoinsOk s (idealBaseMaskCoins c salts) := by
  refine ⟨towerBaseWords_length _, towerBaseWords_length _, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact towerBaseWords_canon _ x h
  · exact towerBaseWords_canon _ x h

/-- The base-mask message of retained coins (field form, generic sizes). -/
theorem zkdx_ideal_message {n Q : ℕ} (c : ZK60.B6b.BaseCoins shdP_K n Q) (salts : ℕ → Dig) :
    (idealBaseMaskCoins c salts).message = idealExtWords c.1 := rfl

/-- The base-mask pads of retained coins (field form, generic sizes). -/
theorem zkdx_ideal_pads {n Q : ℕ} (c : ZK60.B6b.BaseCoins shdP_K n Q) (salts : ℕ → Dig) :
    (idealBaseMaskCoins c salts).pads = idealExtWords c.2.1 := rfl

/-- Reading retained words across two equal size expressions. -/
theorem zkdxRead_ideal_eq {n m : ℕ} (h : m = n) (f : Fin m → shdP_K) :
    zkdxRead (n := n) (idealExtWords f) = h ▸ f := by
  subst h
  exact zkdxRead_ideal f

/-- Reading a one-row pad matrix that equals a constant row. -/
theorem zkdx_read_row {n : ℕ} (l : List Fp2) (r : Fin n → shdP_K)
    (h : SolB1DTowerRows.towerRowsMatrix 1 n l = fun _ => r) : zkdxRead (n := n) l = r := by
  rw [← zkdxRead_matrix, h]

section Cores

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- **Joint BASE claim.** On the W2 input `c1`, batch `b2` and tower coins `coins` of the ORIGINAL
suffix at the installed joint tree ids, the BASE field is the retained proof of the existing view
at the BASE sample `c`, the fixed public challenge and indices, the W4 data's own words and the W4
batch's own weight reading. -/
def ZkdxJointBaseEq {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB) (c1 : Committed) (b2 : Batch)
    (coins : TowerCoins) (c : ZK60.B6b.BaseCoins shdP_K jJointW4Shp.width jJointW4Shp.pads)
    (H : QB L → Dig) (v : ℕ → Dig) (base2 : ℕ) : Prop :=
    let r2 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp,jJointW3Shp⟩ (.inr .jointW3) c1 b2
      coins.secondSwitch).res H v base2
    let base3 := base2 + laterRungLen ⟨jJointW2Shp,jJointW3Shp⟩ (.inr .jointW3)
    let r3 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW3Shp,jJointW4Shp⟩ (.inr .jointW4)
      r2.2.1 r2.2.2 coins.thirdSwitch).res H v base3
    let base4 := base3 + laterRungLen ⟨jJointW3Shp,jJointW4Shp⟩ (.inr .jointW4)
    ((suffixFixedProg L hL cs .jointOpen 21 OutWire.shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4)
        (.inr .jointBaseMask) c1 b2 coins).res H v base2).1.base =
      towerBaseProofOfView (fun i => (zkdxBaseSample jJointW4Shp (.inr .jointBaseMask) v base4 i).val)
        (zkdxMaskTree (.inr .jointBaseMask) v base4).getRoot jJointW4Shp.codeLog jJointW4Shp.codeLog
        r3.2.1.oracle.tree (merkleLevelsToArrays (zkdxMaskTree (.inr .jointBaseMask) v base4))
        r3.2.1.oracle.salts coins.base.salts
        (ZK60.B6b.baseView (fun j : Fin jJointW4Shp.domain =>
            TowerColumn.pointK (K := shdP_K) jJointW4Shp.codeLog j.val)
          (zkdxBaseSample jJointW4Shp (.inr .jointBaseMask) v base4)
          (zkdxRead (n := jJointW4Shp.width) r3.2.2.weights)
          ((zkdxBaseLam (.inr .jointBaseMask) v base4).toK shdP_U)
          (zkdxRead (n := jJointW4Shp.width) r3.2.1.source.data) c)

/-- Joint BASE over an ABSTRACT W2 input `c1` and coins `idealTowerCoins orig fill1 t z`. -/
theorem zkdxJointBaseCore {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (t : JJointTailChain) (z : t.Coins) (orig : TowerCoins) {fl1 : ℕ} (fill1 : Fin fl1 → shdP_K)
    (coins : TowerCoins) (hc : coins = idealTowerCoins orig fill1 t z) (c1 : Committed) (b2 : Batch)
    (hok : sourceRowsOk jJointW2Shp c1.source = true) (hu : c1.source.u = towerCoinsU (headLaterCoins t z))
    (H : QB L → Dig) (v : ℕ → Dig) (base2 : ℕ) :
    ZkdxJointBaseEq hL cs c1 b2 coins (tailBaseCoins t z) H v base2 := by
  unfold ZkdxJointBaseEq
  obtain ⟨-, h3⟩ := ZkSDXSites.zkdxJointTail hL cs t z orig fill1 coins hc (.inr .jointW3) (.inr .jointW4)
    c1 b2 hok hu H v base2
  have hcb : coins.base = idealBaseMaskCoins (tailBaseCoins t z) orig.base.salts := by
    subst hc
    rfl
  have hco : TowerBase.BaseCoinsOk jJointW4Shp coins.base := by
    rw [hcb]
    exact zkdx_ideal_coinsOk jJointW4Shp _ _
  rw [(zkdxBaseCut hL cs .jointOpen 21 OutWire.shield3bOutJointGeo.later jJointW2Shp jJointW3Shp jJointW4Shp rfl
    (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) c1 b2 coins H v base2 rfl rfl rfl rfl).2.2 h3.1 hco]
  have hm : zkdxRead (n := jJointW4Shp.width) coins.base.message = (tailBaseCoins t z).1 := by
    rw [hcb, zkdx_ideal_message]
    exact zkdxRead_ideal_eq (n := jJointW4Shp.width) rfl (tailBaseCoins t z).1
  have hp : zkdxRead (n := jJointW4Shp.pads) coins.base.pads = (tailBaseCoins t z).2.1 := by
    rw [hcb, zkdx_ideal_pads]
    exact zkdxRead_ideal_eq (n := jJointW4Shp.pads) rfl (tailBaseCoins t z).2.1
  have hq := zkdx_read_row _ _ h3.2.2.2
  rw [hm, hp, hq]
  rfl

/-- **Block `k` BASE claim**, as `ZkdxJointBaseEq` at the installed block tree ids. -/
def ZkdxBlockBaseEq {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks)
    (c1 : Committed) (b2 : Batch)
    (coins : TowerCoins) (c : ZK60.B6b.BaseCoins shdP_K jBlockW4Shp.width jBlockW4Shp.pads)
    (H : QB L → Dig) (v : ℕ → Dig) (base2 : ℕ) : Prop :=
    let r2 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp,jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 b2
      coins.secondSwitch).res H v base2
    let base3 := base2 + laterRungLen ⟨jBlockW2Shp,jBlockW3Shp⟩ (.inr (.blkW3 k))
    let r3 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW3Shp,jBlockW4Shp⟩ (.inr (.blkW4 k))
      r2.2.1 r2.2.2 coins.thirdSwitch).res H v base3
    let base4 := base3 + laterRungLen ⟨jBlockW3Shp,jBlockW4Shp⟩ (.inr (.blkW4 k))
    ((suffixFixedProg L hL cs .blkOpen 21 ZK60.J.Blk.laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k))
        (.inr (.blkBaseMask k)) c1 b2 coins).res H v base2).1.base =
      towerBaseProofOfView (fun i => (zkdxBaseSample jBlockW4Shp (.inr (.blkBaseMask k)) v base4 i).val)
        (zkdxMaskTree (.inr (.blkBaseMask k)) v base4).getRoot jBlockW4Shp.codeLog jBlockW4Shp.codeLog
        r3.2.1.oracle.tree (merkleLevelsToArrays (zkdxMaskTree (.inr (.blkBaseMask k)) v base4))
        r3.2.1.oracle.salts coins.base.salts
        (ZK60.B6b.baseView (fun j : Fin jBlockW4Shp.domain =>
            TowerColumn.pointK (K := shdP_K) jBlockW4Shp.codeLog j.val)
          (zkdxBaseSample jBlockW4Shp (.inr (.blkBaseMask k)) v base4)
          (zkdxRead (n := jBlockW4Shp.width) r3.2.2.weights)
          ((zkdxBaseLam (.inr (.blkBaseMask k)) v base4).toK shdP_U)
          (zkdxRead (n := jBlockW4Shp.width) r3.2.1.source.data) c)

/-- Block `k` BASE over an ABSTRACT W2 input `c1` and coins `idealTowerCoins orig fill1 t z`. -/
theorem zkdxBlockBaseCore {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks)
    (t : JBlkTailChain) (z : t.Coins) (orig : TowerCoins) {fl1 : ℕ} (fill1 : Fin fl1 → shdP_K)
    (coins : TowerCoins) (hc : coins = idealTowerCoins orig fill1 t z) (c1 : Committed) (b2 : Batch)
    (hok : sourceRowsOk jBlockW2Shp c1.source = true) (hu : c1.source.u = towerCoinsU (headLaterCoins t z))
    (H : QB L → Dig) (v : ℕ → Dig) (base2 : ℕ) :
    ZkdxBlockBaseEq hL cs k c1 b2 coins (tailBaseCoins t z) H v base2 := by
  unfold ZkdxBlockBaseEq
  obtain ⟨-, h3⟩ := ZkSDXSites.zkdxBlockTail hL cs t z orig fill1 coins hc (.inr (.blkW3 k)) (.inr (.blkW4 k))
    c1 b2 hok hu H v base2
  have hcb : coins.base = idealBaseMaskCoins (tailBaseCoins t z) orig.base.salts := by
    subst hc
    rfl
  have hco : TowerBase.BaseCoinsOk jBlockW4Shp coins.base := by
    rw [hcb]
    exact zkdx_ideal_coinsOk jBlockW4Shp _ _
  rw [(zkdxBaseCut hL cs .blkOpen 21 ZK60.J.Blk.laterV2 jBlockW2Shp jBlockW3Shp jBlockW4Shp rfl
    (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) c1 b2 coins H v base2 rfl rfl rfl rfl).2.2 h3.1 hco]
  have hm : zkdxRead (n := jBlockW4Shp.width) coins.base.message = (tailBaseCoins t z).1 := by
    rw [hcb, zkdx_ideal_message]
    exact zkdxRead_ideal_eq (n := jBlockW4Shp.width) rfl (tailBaseCoins t z).1
  have hp : zkdxRead (n := jBlockW4Shp.pads) coins.base.pads = (tailBaseCoins t z).2.1 := by
    rw [hcb, zkdx_ideal_pads]
    exact zkdxRead_ideal_eq (n := jBlockW4Shp.pads) rfl (tailBaseCoins t z).2.1
  have hq := zkdx_read_row _ _ h3.2.2.2
  rw [hm, hp, hq]
  rfl

end Cores

section Sites

variable {Hdr PB Theta : Type} {R : ClassifyRunPublicP shieldS0}
  (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Theta R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- **Joint tower BASE at the SAME original sample.** `r1` is the ORIGINAL joint FoldW2 result at
the tower array's stage source; the claim is about the ORIGINAL suffix at the installed tree ids
(`jointW3`, `jointW4`, `jointBaseMask`) on `c1 = (r1.2.1, r1.2.2)`, ANY batch `b2` and the sample's
own tower coins, at the ORIGINAL BASE sample `tailBaseCoins tJ z`. No caller premise. -/
theorem zkdx_joint_base {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (od : OracleData) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (base1 : ℕ)
    (b2 : Batch) (H : QB L → Dig) (v : ℕ → Dig) (base2 : ℕ) :
    let coins := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch
    let z := cs.1.1.2.1.2.2.2
    let source : Committed := ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs,od⟩
    let r1 := (B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res H v base1
    ZkdxJointBaseEq hL cs ⟨r1.2.1,r1.2.2⟩ b2 coins (tailBaseCoins tJ z) H v base2 := by
  intro coins z source r1
  obtain ⟨hok,hu⟩ := SolB1DTowerArrays.towerArray_joint_stage hR hW hIn hOut cfg dBase hL x cs tid od
    coeff target sum eps tr H v base1
  have hc := congrArg Prod.snd (towerCoins_sample_joint (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut)
    (cfg:=cfg) (dBase:=dBase) x cs)
  dsimp only at hc
  exact zkdxJointBaseCore hL cs tJ z (jInstallTowerSalts dBase cs.2).joint.switch cs.1.1.2.1.2.2.1.2 coins hc
    ⟨r1.2.1,r1.2.2⟩ b2 hok hu H v base2

/-- **Every block tower's BASE at the SAME original sample**, for ANY block `k` and ANY H draw
`bga`, at the installed tree ids (`blkW3 k`, `blkW4 k`, `blkBaseMask k`) and the ORIGINAL BASE sample
`tailBaseCoins (tB k) z`. No caller premise. -/
theorem zkdx_block_base {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2)
    (tid : JTreeId) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (base1 : ℕ)
    (b2 : Batch) (H : QB L → Dig) (v : ℕ → Dig) (base2 : ℕ) :
    let coins := ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower
    let z := (cs.1.1.2.2 k).2.2.2
    let source := towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga
    let r1 := (B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr coins).res H v base1
    ZkdxBlockBaseEq hL cs k ⟨r1.2.1,r1.2.2⟩ b2 coins (tailBaseCoins (tB k) z) H v base2 := by
  intro coins z source r1
  obtain ⟨hok,hu⟩ := SolB1DTowerArrays.towerArray_block_stage hR hW hIn hOut cfg dBase hL x cs k bga tid
    coeff target sum eps tr H v base1
  have hc := congrArg Prod.snd (towerCoins_sample_block (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut)
    (cfg:=cfg) (dBase:=dBase) x cs k)
  dsimp only at hc
  exact zkdxBlockBaseCore hL cs k (tB k) z ((jInstallTowerSalts dBase cs.2).compact k).tower
    (cs.1.1.2.2 k).2.2.1.2 coins hc ⟨r1.2.1,r1.2.2⟩ b2 hok hu H v base2

/-! ## The OPEN producer input: actual stage source = sampler source -/

/-- **OPEN producer input (joint).** The run's actual joint stage source rows equal the joint tower
array's sampler source. To be discharged by the privacy lane's main producer; never a final caller
premise. -/
def ZkdxBaseJointSourceOpen (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (src : SourceRows) : Prop :=
  src = towerArrayJoint hR hW hIn hOut cfg dBase x cs

/-- **OPEN producer input (block `k`).** The run's actual block stage source rows equal the block
tower array's sampler source at the run's drawn `bga`. To be discharged by the privacy lane's main
producer; never a final caller premise. -/
def ZkdxBaseBlockSourceOpen (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks)
    (bga : Fp2 × Fp2 × Fp2) (src : SourceRows) : Prop :=
  src = towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga

/-- Transport (joint): the BASE claim at the run's ACTUAL stage source, once the OPEN producer input
holds. -/
theorem zkdx_joint_base_actual {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (src : SourceRows) (hopen : ZkdxBaseJointSourceOpen hR hW hIn hOut cfg dBase x cs src)
    (tid : JTreeId) (od : OracleData) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (base1 : ℕ)
    (b2 : Batch) (H : QB L → Dig) (v : ℕ → Dig) (base2 : ℕ) :
    let coins := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch
    let z := cs.1.1.2.1.2.2.2
    let source : Committed := ⟨src,od⟩
    let r1 := (B1TowerJnt.jointTowerFoldW2Prog L hL cs tid OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res H v base1
    ZkdxJointBaseEq hL cs ⟨r1.2.1,r1.2.2⟩ b2 coins (tailBaseCoins tJ z) H v base2 := by
  unfold ZkdxBaseJointSourceOpen at hopen
  subst hopen
  exact zkdx_joint_base hR hW hIn hOut cfg dBase hL x cs tid od coeff target sum eps tr base1 b2 H v base2

/-- Transport (block `k`): the BASE claim at the run's ACTUAL stage source, once the OPEN producer
input holds. -/
theorem zkdx_block_base_actual {L : ℕ} (hL : 2 ^ 20 ≤ L) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) (src : SourceRows)
    (hopen : ZkdxBaseBlockSourceOpen hR hW hIn hOut cfg dBase x cs k bga src)
    (tid : JTreeId) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr) (base1 : ℕ)
    (b2 : Batch) (H : QB L → Dig) (v : ℕ → Dig) (base2 : ℕ) :
    let coins := ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower
    let z := (cs.1.1.2.2 k).2.2.2
    let source := src
    let r1 := (B1TowerBlk.blockTowerFoldW2Prog L hL cs tid ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr coins).res H v base1
    ZkdxBlockBaseEq hL cs k ⟨r1.2.1,r1.2.2⟩ b2 coins (tailBaseCoins (tB k) z) H v base2 := by
  unfold ZkdxBaseBlockSourceOpen at hopen
  subst hopen
  exact zkdx_block_base hR hW hIn hOut cfg dBase hL x cs k bga tid coeff target sum eps tr base1 b2 H v base2

end Sites

/-! ## Non-vacuity -/

/-- Component fixture: the installed joint W4 and base-mask tree ids carry EXACTLY the W4 shape's
code depth, the shape is the one-row W4 role, so the cut's shape premises hold at the actual ids. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JTreeId
  premises t := t = .inr .jointW4
  honestAccepts t := jJointW4Shp.codeLog = jTreeDepth t ∧
    jJointW4Shp.codeLog = jTreeDepth (.inr .jointBaseMask) ∧ jJointW4Shp.role = .w4 ∧ jJointW4Shp.rows = 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨.inr .jointW4, rfl, rfl, rfl, rfl, rfl⟩

/-- Failure control: the joint W3 tree id does not carry the W4 depth. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts (.inr .jointW3) := by
  rintro ⟨h, -⟩
  exact absurd h (by decide +kernel)

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase2
