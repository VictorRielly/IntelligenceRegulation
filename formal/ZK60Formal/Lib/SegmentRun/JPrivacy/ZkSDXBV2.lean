/-
Native BASE to the CURRENT retained BASE view, part 2: ALL 26 compact block towers and the combined
statement over the SAME accepted run.

For every block `k`, at the SAME `claimsPinAt e k` witness (original chain entry `before`, emitted
frame, native A/M/H prefix, body, end and retained source `p`), the SAME suffix tuple `tail` of the
block END composition (`ZkSDXEnd2.zkdxEndBlockAt` at the actual A / H outputs, claims `p.data.1`,
outer transcript `p.tr`, `blkBase k`) has as BASE field the pure block getter `bvBlockGet` evaluated
at the EXACT current retained Level-1 view: its block BASE component `(x1.2.2 k).2.2.2.2.2.2`, public
sampled positions and fixed-answer trees, and the original third-switch / base-mask salts. The lower
helper `bv_block_lower` takes the current retained source datum as its only named input; the
same-run theorem discharges it with `claimsPin_at`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXBV1
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXEnd2
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DClaimsPin

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBV2

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows sourceRowsOk OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords headLaterCoins jJointW2Shp jBlockW2Shp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
  (idealTowerCoins tailW2Fill tailW3Coins tailW3Fill tailBaseCoins jJointW3Shp jJointW4Shp jBlockW3Shp jBlockW4Shp)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams
  (JointTowerDraws BlkTowerDraws jointW2 jointW3 astJointTail blkW2 blkW3 astBlkTail towerDomain)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (merkleLevelsToArrays)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (laterRungFixedProg laterRungLen suffixFixedProg treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsMatrix)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerProg (towerProgPoints)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerCoins (towerCoinsU)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBase (towerBaseProofOfView towerBaseWords_getD)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXW1 (zkdxw_ideal_length zkdxw_ideal_canon)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt1
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt2
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase1 (zkdxRead zkdxRead_matrix zkdxRead_ideal zkdxBaseSample zkdxMaskTree
  zkdxBaseLam zkdxBaseIdx zkdxBaseIdx_length zkdxBaseIdx_lt)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open private jntPrepTuple jntMakeB2 from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerPack (towerPack_capacity)
open ZK60.HonestShield (levelsOfV)

open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBV1 (bv_layout_row bv_read_row bv_tail_base)
open ZK60.B6b.TowerExec (BlockSrc)

/-! ## Normal forms -/

/-- Projection of a committed pair, as a lemma: literal pairs are rewritten through it, never by an
elaborated `rfl` (which ran past 32 GiB at an actual block source). -/
theorem bv_committed_oracle (s : SourceRows) (o : OracleData) : (Committed.mk s o).oracle = o := rfl


/-- The retained block tail view's BASE component, in closed form. -/
theorem bv_block_view (bd : BlkTowerDraws) (D2 : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K)
    (z : (astBlkTail bd).Coins) :
    ((astBlkTail bd).view D2 z).2.2 =
      ZK60.B6b.baseView (towerDomain baseV2.codeLog) bd.sBase
        (fun j => batWeight (blkW3 bd).P ((blkW3 bd).e j)) bd.lam
        (fun j => carryCells (blkW3 bd).P
          (fun i l => carryCells (blkW2 bd).P D2 (headLaterCoins (astBlkTail bd) z) (tailW2Fill (astBlkTail bd) z)
            ((blkW2 bd).e (i, l)))
          (tailW3Coins (astBlkTail bd) z) (tailW3Fill (astBlkTail bd) z) ((blkW3 bd).e j))
        (tailBaseCoins (astBlkTail bd) z) := rfl

/-- The block W4 evaluation points are the retained BASE domain. -/
theorem bv_block_X : (fun j : Fin jBlockW4Shp.domain => TowerColumn.pointK (K := shdP_K) jBlockW4Shp.codeLog j.val) =
    towerDomain baseV2.codeLog := by
  funext j
  exact (AstParams.towerDomain_eq_code _ (by decide) j).symm

/-- The public BASE sample is the retained reader's sample. -/
theorem bv_block_sample (k : Fin ZK60.J.blocks) (u : ℕ → Dig) (b : ℕ) :
    zkdxBaseSample jBlockW4Shp (.inr (.blkBaseMask k)) u b =
      ZkSDRead.baseIdx ZK60.J.Blk.laterV2.w4 (.inr (.blkBaseMask k)) u b
        baseV2.checks baseV2.codeLog := by
  funext t
  apply Fin.ext
  have hl : ZkSDRead.idxAt u (b + treePtLen (.inr (.blkBaseMask k)) + 7) ZK60.J.Blk.laterV2.w4.checks
      ZK60.J.Blk.laterV2.w4.domain = zkdxBaseIdx jBlockW4Shp (.inr (.blkBaseMask k)) u b := by
    unfold ZkSDRead.idxAt zkdxBaseIdx B1TowerSuffix.baseLineIdxOff
    simp only [Nat.add_assoc]
  unfold zkdxBaseSample ZkSDRead.baseIdx ZkSDRead.idxFin SolB1DFixedDraws.sample
  dsimp only
  rw [hl, List.getD_eq_getElem _ _ (by rw [zkdxBaseIdx_length]; exact t.isLt), Nat.mod_eq_of_lt]
  exact zkdxBaseIdx_lt _ _ _ _ _ (List.getElem_mem _)

/-- The block BASE switch's one-row layout is the retained W3 rung's own layout. -/
theorem bv_block_layout (bd : BlkTowerDraws) (j : Fin jBlockW4Shp.width) :
    AstParams.matrixLayout (towerPack_capacity jBlockW3Shp jBlockW4Shp (IdealFullTowerDrawsBridge.tailW3Fl (astBlkTail bd))
      (Or.inr (ZkSDXSites.zkdx_block_w3_mem (astBlkTail bd)))) (⟨0, by decide⟩, j) = (blkW3 bd).e j :=
  bv_layout_row _ _ _ rfl j

/-- The BASE reader's offset inside a block suffix, spelled as the two later rung lengths. -/
theorem bv_block_off (k : Fin ZK60.J.blocks) (b : ℕ) :
    b + ZkSDRead.suffixBaseOff ZK60.J.Blk.laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) =
      b + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) +
        laterRungLen ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k)) :=
  (Nat.add_assoc _ _ _).symm

theorem bv_bidx3 (k : Fin ZK60.J.blocks) (b : ℕ) : b + ZkSDRead.laterIdxOff jBlockW3Shp (.inr (.blkW4 k)) =
    zkdxPktIdxPos ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k)) b := by
  unfold ZkSDRead.laterIdxOff zkdxPktIdxPos
  dsimp only
  omega

theorem bv_bdraw3 (k : Fin ZK60.J.blocks) (b : ℕ) : b + ZkSDRead.laterDrawOff jBlockW3Shp (.inr (.blkW4 k)) =
    zkdxPktDrawPos ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k)) b := by
  unfold ZkSDRead.laterDrawOff ZkSDRead.laterIdxOff zkdxPktDrawPos zkdxPktIdxPos
  dsimp only
  omega

section Cores

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- **Generic block `k` END/BASE-view predicate.** EXACTLY the names of `zkdxEndBlockAt` (`ws` /
`prep` / `ep` / `fw` / `idx` / native batch `nb2`, `tail` the SAME suffix tuple at `blkSuffixPos k base`):
the end composition holds, and THAT `tail`'s BASE field is the value `gv`. -/
noncomputable def bvBlockAt {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (c : ZK60.B6b.BaseCoins shdP_K jBlockW4Shp.width jBlockW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (gv : BaseP) : Prop :=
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
  let c1 : Committed := ⟨fw.2.1,fw.2.2⟩
  let nb2 := B1TowerBlk.blkMakeB2 g prep.2.1.2 fw.1.2.point ep.1 idx.2
  let base2 := ZkSDRead.blkSuffixPos k base
  let tail := SolB1DTowerBytes.towerBytesSuffixAt hL cs .blkOpen 21 ZK60.J.Blk.laterV2 (.inr (.blkW3 k))
    (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) c1 nb2 coins H u base2
  ZkSDXEnd2.zkdxEndBlockAt hL cs k a h claims outer coins c H u base ∧ tail.1.base = gv

/-- **Block W4 readings.** On the same inputs as the block later-packet core, the ORIGINAL
W3 -> W4 rung's returned batch weights read as the retained BASE weights, and its returned W4 data
reads as the retained tail view's carried BASE row (both carries at the SAME tail coins). -/
theorem bvBlockW4 {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (bd : BlkTowerDraws) (k : Fin ZK60.J.blocks) (z : (astBlkTail bd).Coins) (orig : TowerCoins) {fl1 : ℕ}
    (fill1 : Fin fl1 → shdP_K) (coins : TowerCoins) (hc : coins = idealTowerCoins orig fill1 (astBlkTail bd) z)
    (c1 : Committed) (b2 : Batch) (hok : sourceRowsOk jBlockW2Shp c1.source = true)
    (hu : c1.source.u = towerCoinsU (headLaterCoins (astBlkTail bd) z))
    (hpad : towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.pads c1.source.pads = (headLaterCoins (astBlkTail bd) z).1)
    (hop : ∀ p < 2 ^ jBlockW2Shp.codeLog, ∃ c : Col, ProverCommit.opening c1.oracle p = some c ∧
      jBlockW2Shp.rows < (pairsOf c.words).length)
    (H : QB L → Dig) (u : ℕ → Dig) (base2 : ℕ)
    (hw2 : bd.w2 = ZkSDRead.laterAt w2V2 jBlockW2Shp (.inr (.blkW3 k)) u base2)
    (hw3 : bd.w3 = ZkSDRead.laterAt w3V2 jBlockW3Shp (.inr (.blkW4 k)) u
      (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))))
    (D2 : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K)
    (hH : ZkdxLaterHeadOpenB c1 D2) (hB : ZkdxLaterBatchOpenB b2 bd) :
    let r2 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 b2
      coins.secondSwitch).res H u base2
    let base3 := base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))
    let r3 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k))
      r2.2.1 r2.2.2 coins.thirdSwitch).res H u base3
    zkdxRead (n := jBlockW4Shp.width) r3.2.2.weights = (fun j => batWeight (blkW3 bd).P ((blkW3 bd).e j)) ∧
      zkdxRead (n := jBlockW4Shp.width) r3.2.1.source.data = (fun j => carryCells (blkW3 bd).P
        (fun i l => carryCells (blkW2 bd).P D2 (headLaterCoins (astBlkTail bd) z) (tailW2Fill (astBlkTail bd) z)
          ((blkW2 bd).e (i, l)))
        (tailW3Coins (astBlkTail bd) z) (tailW3Fill (astBlkTail bd) z) ((blkW3 bd).e j)) := by
  dsimp only
  have ht := ZkSDXSites.zkdxBlockTail hL cs (astBlkTail bd) z orig fill1 coins hc (.inr (.blkW3 k)) (.inr (.blkW4 k))
    c1 b2 hok hu H u base2
  dsimp only at ht
  obtain ⟨⟨hok3, hu3, hM3, hP3⟩, ⟨-, -, hM4, -⟩⟩ := ht
  have hok3' := hok3
  unfold sourceRowsOk at hok hok3
  obtain ⟨hd2, hp2⟩ := SolB1DTowerArrays.towerArray_row_facts jBlockW2Shp c1.source jBlockW2Shp.maskWords hok
  -- the W2 -> W3 rung's returned batch (as in the later-packet core)
  have hout := zkdxPkt_out hL cs .blkOpen 21 jBlockW2Shp jBlockW3Shp zkdxPkt_mem_bw2 (.inr (.blkW3 k)) c1 b2
    coins.secondSwitch ⟨hB.1, hB.2.1⟩ hd2 hp2 hop H u base2
  have ePairs : zkdxPktPairs ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) u base2 =
      List.ofFn (fun t : Fin w2V2.checks =>
        ((bd.w2.s t).val, ofK shdP_U shdP_hbij (bd.w2.al t), ofK shdP_U shdP_hbij (bd.w2.be t))) := by
    unfold zkdxPktPairs
    rw [hw2]
    refine congrArg List.ofFn (funext fun t : Fin w2V2.checks => ?_)
    dsimp only [ZkSDRead.laterAt, ZkSDRead.rungAt, ZkSDRead.chAt, ZkSDRead.idxAt]
    rw [zkdxPkt_idxFin _ _ _ (by rw [List.length_map, List.length_range]), zkdxPkt_chal, zkdxPkt_chal,
      zkdxPkt_bdraw k, zkdxPkt_bidx k]
    rfl
  have eCf : idealExtWords (rowFold (ZkSDXRung.zkdxW jBlockW2Shp u (base2 + 6))
      (towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.width b2.weights)) = idealExtWords (blkW2 bd).P.cf := by
    rw [hB.2.2]
    refine congrArg idealExtWords ?_
    show _ = tabFold w2V2.foldRounds (embedRows (fun i => rowBits w2V2.foldRounds i.val)
      (blkW2 bd).P.w) bd.w2.rho
    rw [SolB1DTowerFold.towerFold_embedded_row, hw2]
    rfl
  have ePt : towerProgPoints u (base2 + 6) jBlockW2Shp.rowVars =
      idealExtWords (fun i : Fin w2V2.foldRounds => bd.w2.rho i) := by
    rw [zkdxPkt_points, hw2]
    rfl
  have eSig : challengeFp2Of (u (zkdxPktDrawPos ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) base2 + 1)) =
      ofK shdP_U shdP_hbij bd.w2.sig := by
    rw [hw2]
    dsimp only [ZkSDRead.laterAt, ZkSDRead.rungAt, ZkSDRead.chAt]
    rw [zkdxPkt_chal, zkdxPkt_bdraw k]
  have eEps : challengeFp2Of (u (base2 + 5)) = ofK shdP_U shdP_hbij bd.w2.eps := by
    rw [hw2]
    exact (zkdxPkt_chal _).symm
  rw [ePairs, eCf, ePt, eSig, eEps] at hout
  have hW3 := hout.trans (ZkSDXW2.zkdxw_ast_block_w2 bd).2.2.2.2.2
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))
      c1 b2 coins.secondSwitch).res H u base2 := ⟨_, rfl⟩
  have hor2 := ZkSDXBase2.zkdx_later_oracle hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 b2
    coins.secondSwitch H u base2
  rw [← hr2] at hW3 hok3 hok3' hu3 hM3 hP3 hM4 hor2 ⊢
  have hc3 : r2.2.2.weights.length = jBlockW3Shp.rows * jBlockW3Shp.width ∧ ∀ x ∈ r2.2.2.weights, x.Canon := by
    rw [hW3]
    exact ⟨zkdxw_ideal_length _, zkdxw_ideal_canon _⟩
  have hC3 := (congrArg (towerRowsMatrix jBlockW3Shp.rows jBlockW3Shp.width) hW3).trans
    (zkdxPkt_rows_ideal (r := jBlockW3Shp.rows) (w := jBlockW3Shp.width) (blkW3 bd).P.w)
  obtain ⟨hd3, hp3⟩ := SolB1DTowerArrays.towerArray_row_facts jBlockW3Shp _ jBlockW3Shp.maskWords hok3
  have hop3 : ∀ p < 2 ^ jBlockW3Shp.codeLog, ∃ c : Col, ProverCommit.opening r2.2.1.oracle p = some c ∧
      jBlockW3Shp.rows < (pairsOf c.words).length := by
    intro p hp
    rw [hor2]
    obtain ⟨c, hc', hl⟩ := zkdxPkt_open hL cs (.inr (.blkW3 k)) jBlockW3Shp rfl _ _ H u _ p hp
    exact ⟨c, hc', by rw [zkdxPkt_pairsOf_length, hl]; decide⟩
  -- the W3 -> W4 rung's returned batch
  have hout3 := zkdxPkt_out hL cs .blkOpen 21 jBlockW3Shp jBlockW4Shp zkdxPkt_mem_bw3 (.inr (.blkW4 k)) r2.2.1 r2.2.2
    coins.thirdSwitch hc3 hd3 hp3 hop3 H u (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)))
  have ePairs3 : zkdxPktPairs ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k)) u
      (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))) =
      List.ofFn (fun t : Fin w3V2.checks =>
        ((bd.w3.s t).val, ofK shdP_U shdP_hbij (bd.w3.al t), ofK shdP_U shdP_hbij (bd.w3.be t))) := by
    unfold zkdxPktPairs
    rw [hw3]
    refine congrArg List.ofFn (funext fun t : Fin w3V2.checks => ?_)
    dsimp only [ZkSDRead.laterAt, ZkSDRead.rungAt, ZkSDRead.chAt, ZkSDRead.idxAt]
    rw [zkdxPkt_idxFin _ _ _ (by rw [List.length_map, List.length_range]), zkdxPkt_chal, zkdxPkt_chal,
      bv_bdraw3 k, bv_bidx3 k]
    rfl
  have eCf3 : idealExtWords (rowFold (ZkSDXRung.zkdxW jBlockW3Shp u
      (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) + 6))
      (towerRowsMatrix jBlockW3Shp.rows jBlockW3Shp.width r2.2.2.weights)) = idealExtWords (blkW3 bd).P.cf := by
    rw [hC3]
    refine congrArg idealExtWords ?_
    show _ = tabFold w3V2.foldRounds (embedRows (fun i => rowBits w3V2.foldRounds i.val)
      (blkW3 bd).P.w) bd.w3.rho
    rw [SolB1DTowerFold.towerFold_embedded_row, hw3]
    rfl
  have ePt3 : towerProgPoints u (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) + 6)
      jBlockW3Shp.rowVars = idealExtWords (fun i : Fin w3V2.foldRounds => bd.w3.rho i) := by
    rw [zkdxPkt_points, hw3]
    rfl
  have eSig3 : challengeFp2Of (u (zkdxPktDrawPos ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k))
      (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))) + 1)) = ofK shdP_U shdP_hbij bd.w3.sig := by
    rw [hw3]
    dsimp only [ZkSDRead.laterAt, ZkSDRead.rungAt, ZkSDRead.chAt]
    rw [zkdxPkt_chal, bv_bdraw3 k]
  have eEps3 : challengeFp2Of (u (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) + 5)) =
      ofK shdP_U shdP_hbij bd.w3.eps := by
    rw [hw3]
    exact (zkdxPkt_chal _).symm
  rw [ePairs3, eCf3, ePt3, eSig3, eEps3] at hout3
  have hW4 := hout3.trans (ZkSDXW2.zkdxw_ast_block_w3 bd).2.2.2.2.2
  refine ⟨?_, ?_⟩
  · rw [hW4]
    funext j
    unfold zkdxRead
    rw [towerBaseWords_getD _ j.val (lt_of_lt_of_eq j.isLt (by decide)), toK_ofK]
    rfl
  · have eL : ZkSDXRung.zkdxW jBlockW2Shp u (base2 + 6) = (blkW2 bd).P.L := by
      funext i
      show _ = rowEqWeight w2V2.foldRounds bd.w2.rho (rowBits w2V2.foldRounds i.val)
      rw [hw2]
      rfl
    have eL3 : ZkSDXRung.zkdxW jBlockW3Shp u (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) + 6) =
        (blkW3 bd).P.L := by
      funext i
      show _ = rowEqWeight w3V2.foldRounds bd.w3.rho (rowBits w3V2.foldRounds i.val)
      rw [hw3]
      rfl
    unfold ZkdxLaterHeadOpenB at hH
    rw [hH, hpad, eL] at hM3
    rw [hM3, hP3, eL3] at hM4
    funext j
    rw [bv_read_row (r := jBlockW4Shp.rows) _ ⟨0, by decide⟩ rfl j, hM4]
    dsimp only
    rw [bv_block_layout]
    rfl

/-- **Block BASE core.** On the same inputs as `bvBlockW4` and the BASE reader positions of `bd`,
the ORIGINAL suffix's BASE field is the retained proof of the retained tail view's BASE component,
at the public sampled indices, the fixed-answer W4 data tree and base-mask tree, and the original
third-switch / base-mask salts. -/
theorem bvBlockBaseCore {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (bd : BlkTowerDraws) (k : Fin ZK60.J.blocks) (z : (astBlkTail bd).Coins) (orig : TowerCoins) {fl1 : ℕ}
    (fill1 : Fin fl1 → shdP_K) (coins : TowerCoins) (hc : coins = idealTowerCoins orig fill1 (astBlkTail bd) z)
    (c1 : Committed) (b2 : Batch) (hok : sourceRowsOk jBlockW2Shp c1.source = true)
    (hu : c1.source.u = towerCoinsU (headLaterCoins (astBlkTail bd) z))
    (hpad : towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.pads c1.source.pads = (headLaterCoins (astBlkTail bd) z).1)
    (hop : ∀ p < 2 ^ jBlockW2Shp.codeLog, ∃ c : Col, ProverCommit.opening c1.oracle p = some c ∧
      jBlockW2Shp.rows < (pairsOf c.words).length)
    (H : QB L → Dig) (u : ℕ → Dig) (base2 : ℕ)
    (hw2 : bd.w2 = ZkSDRead.laterAt w2V2 jBlockW2Shp (.inr (.blkW3 k)) u base2)
    (hw3 : bd.w3 = ZkSDRead.laterAt w3V2 jBlockW3Shp (.inr (.blkW4 k)) u
      (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))))
    (hlam : bd.lam = ZkSDRead.baseLam (.inr (.blkBaseMask k)) u
      (base2 + ZkSDRead.suffixBaseOff ZK60.J.Blk.laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k))))
    (hsb : bd.sBase = ZkSDRead.baseIdx ZK60.J.Blk.laterV2.w4 (.inr (.blkBaseMask k)) u
      (base2 + ZkSDRead.suffixBaseOff ZK60.J.Blk.laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)))
      baseV2.checks baseV2.codeLog)
    (D2 : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K)
    (hH : ZkdxLaterHeadOpenB c1 D2) (hB : ZkdxLaterBatchOpenB b2 bd) :
    let base3 := base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))
    let base4 := base3 + laterRungLen ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k))
    ((suffixFixedProg L hL cs .blkOpen 21 ZK60.J.Blk.laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k))
        (.inr (.blkBaseMask k)) c1 b2 coins).res H u base2).1.base =
      towerBaseProofOfView (fun i => (zkdxBaseSample jBlockW4Shp (.inr (.blkBaseMask k)) u base4 i).val)
        (zkdxMaskTree (.inr (.blkBaseMask k)) u base4).getRoot jBlockW4Shp.codeLog jBlockW4Shp.codeLog
        (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkW4 k))) (base3 + 6 + 2 * jBlockW3Shp.rowVars)))
        (merkleLevelsToArrays (zkdxMaskTree (.inr (.blkBaseMask k)) u base4))
        orig.thirdSwitch.salts orig.base.salts ((astBlkTail bd).view D2 z).2.2 := by
  dsimp only
  have hE := ZkSDXBase2.zkdxBlockBaseCore hL cs k (astBlkTail bd) z orig fill1 coins hc c1 b2 hok hu H u base2
  unfold ZkSDXBase2.ZkdxBlockBaseEq at hE
  dsimp only at hE
  have hW := bvBlockW4 hL cs bd k z orig fill1 coins hc c1 b2 hok hu hpad hop H u base2 hw2 hw3 D2 hH hB
  dsimp only at hW
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))
      c1 b2 coins.secondSwitch).res H u base2 := ⟨_, rfl⟩
  rw [← hr2] at hE hW
  have hor3 := ZkSDXBase2.zkdx_later_oracle hL cs .blkOpen 21 ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k)) r2.2.1 r2.2.2
    coins.thirdSwitch H u (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)))
  obtain ⟨r3, hr3⟩ : ∃ r3, r3 = (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k))
      r2.2.1 r2.2.2 coins.thirdSwitch).res H u (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))) :=
    ⟨_, rfl⟩
  rw [← hr3] at hE hW hor3
  have hres := B1PackRes.commitTowerTreeFixedProg_res L hL cs (.inr (.blkW4 k)) jBlockW4Shp jBlockW4Shp.maskWords
    r3.2.1.source coins.thirdSwitch.salts H u
    (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) + 6 + 2 * jBlockW3Shp.rowVars)
  have htr : r3.2.1.oracle.tree = merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkW4 k)))
      (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) + 6 + 2 * jBlockW3Shp.rowVars)) := by
    rw [hor3]
    exact congrArg OracleData.tree hres
  have hsl : r3.2.1.oracle.salts = orig.thirdSwitch.salts := by
    rw [hor3]
    refine (congrArg OracleData.salts hres).trans ?_
    subst hc
    rfl
  have hbs : coins.base.salts = orig.base.salts := by
    subst hc
    rfl
  have hS : zkdxBaseSample jBlockW4Shp (.inr (.blkBaseMask k)) u
      (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) +
        laterRungLen ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k))) = bd.sBase := by
    rw [hsb, bv_block_off k]
    exact bv_block_sample k u _
  have hLm : (zkdxBaseLam (.inr (.blkBaseMask k)) u
      (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) +
        laterRungLen ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k)))).toK shdP_U = bd.lam := by
    rw [hlam, bv_block_off k]
    rfl
  rw [hE, htr, hsl, hbs, hW.1, hW.2, bv_block_view, bv_block_X, hLm, hS]
  rfl

end Cores




/-! ## The pure block BASE getter -/

/-- **Block `k` BASE getter at public positions** (pure), as `bvJointGetAt` at block `k`'s W4 /
base-mask tree ids. -/
noncomputable def bvBlockGetAt (k : Fin ZK60.J.blocks) (u : ℕ → Dig) (b3 b4 : ℕ) (saltData saltMask : ℕ → Dig)
    (vw : SolB1DTowerBase.TowerBaseView jBlockW4Shp.width jBlockW4Shp.pads jBlockW4Shp.checks) : BaseP :=
  towerBaseProofOfView (fun i => (zkdxBaseSample jBlockW4Shp (.inr (.blkBaseMask k)) u b4 i).val)
    (zkdxMaskTree (.inr (.blkBaseMask k)) u b4).getRoot jBlockW4Shp.codeLog jBlockW4Shp.codeLog
    (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkW4 k))) (b3 + 6 + 2 * jBlockW3Shp.rowVars)))
    (merkleLevelsToArrays (zkdxMaskTree (.inr (.blkBaseMask k)) u b4)) saltData saltMask vw

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofCoins proofRetainedL1)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays (towerArrayBlock)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (jBlockSrcShp)

section Site

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (W : Unit) (v : Fin (B.FM W).k → Dig)

/-- **The pure block `k` BASE getter on the EXISTING retained Level-1 view.** Inputs: the retained
view `x1` only (block `k`'s BASE component `(x1.2.2 k).2.2.2.2.2.2`), the run's public readout and
the original data / mask salts. -/
noncomputable def bvBlockGet (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks)
    (saltData saltMask : ℕ → Dig) : BaseP :=
  bvBlockGetAt k (extend (vJ B W v))
    (ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k) + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)))
    (ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k) + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) +
      laterRungLen ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k)))
    saltData saltMask (x1.2.2 k).2.2.2.2.2.2

/-- **Block `k` BASE site.** At the SAME sample, ANY H draw `bga` and a union source equal to the tower
array at `bga`: the ORIGINAL suffix BASE field on the ORIGINAL block FoldW2 output, ANY batch, at
`blkSuffixPos k (blkBase k)`, is the block getter on the retained tail view at `DB2` and the SAME
`proofCoins` tail, with the original third-switch / base-mask salts. Inputs: the two named producer
predicates. -/
theorem bv_block_site (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) (source : SourceRows)
    (hs : source = towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga)
    (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) (b2 : Batch)
    (DB2 : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K) :
    let bd := (towSideAt B hdom hsh hx0).bdOf W v k
    let u := extend (vJ B W v)
    let coins := ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower
    let r1 := (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr coins).res H1 v1 base1
    let c1 : Committed := ⟨r1.2.1, r1.2.2⟩
    let base2 := ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k)
    let base3 := base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))
    ZkdxLaterHeadOpenB c1 DB2 → ZkdxLaterBatchOpenB b2 bd →
      ((suffixFixedProg L hL cs .blkOpen 21 ZK60.J.Blk.laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k))
          (.inr (.blkBaseMask k)) c1 b2 coins).res (fun _ => zeroDig) u base2).1.base =
        bvBlockGetAt k u base3 (base3 + laterRungLen ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k)))
          ((jInstallTowerSalts dBase cs.2).compact k).tower.thirdSwitch.salts
          ((jInstallTowerSalts dBase cs.2).compact k).tower.base.salts
          ((astBlkTail bd).view DB2 ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2).2.2 := by
  dsimp only
  intro hH hB
  subst hs
  have hh := ZkSDXPkt3.zkdxPkt_block_head B hdom hsh hx0 W v x cs k bga (.inr (.blkW2 k)) coeff target sum eps tr
    H1 v1 base1
  dsimp only at hh
  have hc := congrArg Prod.snd (SolB1DTowerCoins.towerCoins_block_installed B hdom hsh hx0 W v x cs k)
  dsimp only at hc
  have hop := ZkSDXPkt3.zkdxPkt_block_open hL cs k (towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga) coeff
    target sum eps tr ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower H1 v1 base1
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp
      (towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga) coeff target sum eps tr
      ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower).res H1 v1 base1 := ⟨_, rfl⟩
  rw [← hr1] at hh hop hH ⊢
  exact bvBlockBaseCore hL cs ((towSideAt B hdom hsh hx0).bdOf W v k) k
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2 ((jInstallTowerSalts dBase cs.2).compact k).tower
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.2 _ hc ⟨r1.2.1, r1.2.2⟩ b2 hh.1 hh.2.1 hh.2.2 hop
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k))
    (ZkSDXPkt3.zkdxPkt_bd_w2 B hdom hsh hx0 W v k) (ZkSDXPkt3.zkdxPkt_bd_w3 B hdom hsh hx0 W v k)
    (by rw [ZkSDTowAt.towSideAt_bdOf]; rfl) (by rw [ZkSDTowAt.towSideAt_bdOf]; rfl) DB2 hH hB

end Site


section Run

open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (d2At)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt (ClaimsSourceData claimsRetainedSource)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBV1 (bvView)

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)
  (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

/-- **Block `k` BASE view at ANY prefix state and outer transcript** (the lower helper's statement):
`bvBlockAt` at the ACTUAL A / H outputs of the original prefix programs from `before` (as in
`zkdxEndBlockOk`), the claims `data.1` of a source datum, `outer`, the sample's own tower and BASE
coins and `blkBase k`, with `gv` the pure block getter on the EXACT current retained view. -/
noncomputable def bvBlockLowerOk (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (data : ClaimsSourceData) (outer : Tr) : Prop :=
  let u := extend (vJ B W v)
  let H : QB L → Dig := fun _ => zeroDig
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs
  let C := LeafRuleRun.shieldConfigR LeafRuleExec.lrV2 (B1RunProg.dInstStatic cfg vd)
  let prefixBase := B1RunProg.jBlkBase + B1StageProg.jBlkLen * k.val
  let am := (B1StageProg.jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) C s k
    before).res H u prefixBase
  let hh := (B1StageProg.jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res H u
    (prefixBase + B1StageProg.jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k))))
  let a : Committed := ⟨B1StageProg.blkSrcA (s.middle k), am.2.1⟩
  let h : Committed := ⟨B1StageProg.blkSrcH (s.middle k) hh.1, hh.2.1⟩
  bvBlockAt hL cs k a h data.1 outer (s.middle k).tower (tailBaseCoins (tB k) (cs.1.1.2.2 k).2.2.2) H u
    (ZkSDRead.blkBase k)
    (bvBlockGet B hdom hsh hx0 W v (bvView B hdom hsh hx0 hPins W v vd y cs) k
      ((jInstallTowerSalts dBase cs.2).compact k).tower.thirdSwitch.salts
      ((jInstallTowerSalts dBase cs.2).compact k).tower.base.salts)

include ha in
/-- **Block BASE view, lower helper.** For ANY prefix state and outer transcript, at claims `data.1`
where `data` is the CURRENT retained source datum (the named temporary lower input `hs`). -/
theorem bv_block_lower (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (data : ClaimsSourceData) (outer : Tr)
    (hs : claimsRetainedSource B hdom hsh hx0 W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)) k
      ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))) =
        some data) :
    bvBlockLowerOk B hdom hsh hx0 hPins W v vd y cs k before data outer := by
  have hE := ZkSDXEnd2.zkdx_end_block B W v vd y cs k before data.1 outer
  have hP := fun (target sum : Fp2) (trial : Tr) =>
    SolB1DPacketsAt.packetsAt_block_at B hdom hsh hx0 hPins W v vd ha y cs e he k before outer target sum trial
  have hV := congrArg (fun t => t.2.2) (SolB1DFirstCarry.firstCarry_block_view
    ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd) y (proofCoins B hdom hsh hx0 W v cs) k)
  unfold ZkSDXEnd2.zkdxEndBlockOk at hE
  unfold SolB1DPacketsAt.packetsAtBlockPrefixOk at hP
  unfold bvBlockLowerOk
  dsimp only at hE hP ⊢
  generalize ham : (B1StageProg.jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k)))
    (LeafRuleRun.shieldConfigR LeafRuleExec.lrV2 (B1RunProg.dInstStatic cfg vd))
    (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs) k before).res (fun _ => zeroDig)
    (extend (vJ B W v)) (B1RunProg.jBlkBase + B1StageProg.jBlkLen * k.val) = am at hE hP ⊢
  generalize hhh : (B1StageProg.jBlkDrawHProg L hL cs (.inr (.blkH k))
    (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs) k am.2.1.root am.2.2.getRoot am.1).res
    (fun _ => zeroDig) (extend (vJ B W v))
    (B1RunProg.jBlkBase + B1StageProg.jBlkLen * k.val +
      B1StageProg.jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k)))) = hh at hE hP ⊢
  obtain ⟨hbga, hun, hEnd⟩ := hE
  unfold bvBlockAt
  refine ⟨hEnd, ?_⟩
  rw [hbga] at hun ⊢
  have hun1 := hun (ZkSDRead.fpAt (extend (vJ B W v)) (ZkSDRead.blkBatPos (ZkSDRead.blkBase k) 0)
    B1TowerBlk.blkTowerClaims)
  have eA := bv_committed_oracle (B1StageProg.blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k)) am.2.1
  have eH := bv_committed_oracle (B1StageProg.blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k) (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k)) hh.2.1
  rw [eA, eH]
  have hbd := SolB1DClaimsWeights.claims_weights_bind_draws hL am.2.1.root hh.2.1.root (data.1.a.map Prod.snd)
    (data.1.h.map Prod.snd) outer (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k)
  rw [hbd]
  generalize hws : (B1TowerBlk.blockTowerBindProg L hL am.2.1.root hh.2.1.root (data.1.a.map Prod.snd)
    (data.1.h.map Prod.snd) outer).res (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k) = ws
  generalize hprep : B1TowerBlk.blkPrepTuple (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21) (ProverBlockTower.unionShape (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21))
    ⟨B1StageProg.blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k), am.2.1⟩ ⟨B1StageProg.blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k) (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k), hh.2.1⟩ data.1 (ZkSDRead.fpAt (extend (vJ B W v)) (ZkSDRead.blkBatPos (ZkSDRead.blkBase k) 0) B1TowerBlk.blkTowerClaims) = prep
  have hprepS : B1TowerBlk.blkPrepTuple ZkSDRead.gB (ProverBlockTower.unionShape ZkSDRead.gB)
      ⟨B1StageProg.blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k), am.2.1⟩ ⟨B1StageProg.blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k) (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k), hh.2.1⟩ data.1 (ZkSDRead.fpAt (extend (vJ B W v)) (ZkSDRead.blkBatPos (ZkSDRead.blkBase k) 0) B1TowerBlk.blkTowerClaims) = prep := hprep
  have hsrc : prep.1 = towerArrayBlock hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs k (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k) := by
    rw [← hprepS]
    exact hun1
  obtain ⟨-, data', hd', hP2⟩ := hP prep.2.1.1 prep.2.2.2 ws.2
  obtain rfl : data = data' := (Option.some.inj (hd'.symm.trans hs)).symm
  dsimp only at hP2
  rw [SolB1DClaimsWeights.claims_weights_bind_draws hL am.2.1.root hh.2.1.root data.2.1 data.2.2 outer
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k)] at hP2
  rw [hprepS] at hP2
  have hk : ZkSDRead.gB.k = jBlockSrcShp.rowVars := by decide +kernel
  have hpos : ZkSDRead.blkFirstFold (ZkSDRead.blkBase k) + 2 * ZkSDRead.gB.k + treePtLen (.inr (.blkW2 k)) =
      ZkSDRead.blkBase k + (4 + B1TowerBlk.blkTowerClaims) + 17 +
        (2 * jBlockSrcShp.rowVars + treePtLen (.inr (.blkW2 k))) := by
    rw [hk]
    unfold ZkSDRead.blkFirstFold
    omega
  rw [hpos] at hP2
  rw [show ZkSDRead.blkFirstFold (ZkSDRead.blkBase k) =
    ZkSDRead.blkBase k + (4 + B1TowerBlk.blkTowerClaims) + 17 from rfl] at hP2
  rw [← ZkSDXEnd2.zkdxEnd_union, ← ZkSDXEnd2.zkdxEnd_gB]
  generalize hep : (B1TowerBlk.blockTowerPrepProg L hL ZkSDRead.gB am.2.1.root hh.2.1.root ws.2 prep.2.1.1
    prep.2.2.2).res (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k + (4 + B1TowerBlk.blkTowerClaims)) =
    ep at hP2 ⊢
  unfold SolB1DPacketsAt.packetsAtBlockNativeOk at hP2
  obtain ⟨hH, hB, -, -⟩ := hP2
  rw [bv_tail_base]
  have hsite := bv_block_site B hdom hsh hx0 W v (SolB1DGlobalParts.asAdm y) cs k
    (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k) prep.1 hsrc prep.2.2.1 prep.2.1.1 prep.2.2.2 ep.1 ep.2
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k + (4 + B1TowerBlk.blkTowerClaims) + 17)
  rw [hsite _ _ hH hB]
  unfold bvBlockGet
  rw [hV]

/-- The compact tower's base inside the original block prefix is `blkBase k`. -/
theorem bv_blk_base (k : Fin ZK60.J.blocks) :
    B1RunProg.jBlkBase + B1StageProg.jBlkLen * k.val +
        B1StageProg.jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k))) +
        B1StageProg.jBlkDrawHLen (.inr (.blkH k)) + 1373 = ZkSDRead.blkBase k := rfl

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsPin (claimsPinNativeOk claimsPinPrepOk)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt (claimsRetainedBlock)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSourceRun (sourceCustody)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMidCode (middleMaskTree)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkBgaU blkB0)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)

/-- **Block `k` BASE view at the SAME accepted run.** EXACTLY the witness of `claimsPinAt e k` (the
original chain entry `before`, its emitted frame, the native A/M/H/body/end, the retained source
`p.data` and its uniqueness), together with `bvBlockLowerOk` at THAT `before`, claims `p.data.1` and
outer transcript `p.tr`: the SAME `(before, p)` the original end call hands to the compact tower. -/
noncomputable def bvBlockOk (e : SolB1DGlobalParts.Ends) (k : Fin ZK60.J.blocks) : Prop :=
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs
  let C := incCfg cfg vd
  let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
  let x2 := (d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
  ∃ (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (q : WireRun.RunState Committed × ZK60.Lib.SegmentRun.JRunInterface.Frame × Dig)
    (p : SolB1DClaimsPin.ClaimsPinData) (act : Bool) (t : Tr),
    sourceCustody s.prepared before ∧
    ((B1StageProg.jBlkFixedProg L hL cs C (LeafRuleRunC.shieldBad (B1RunProg.dInstStatic cfg vd)) s k active before
      ws).res (fun _ => zeroDig) u (B1RunProg.jBlkBase+B1StageProg.jBlkLen*k.val)).1 = some q ∧
    e.stages.block.2.1[k.val]? = some q.2.1 ∧
    claimsPinNativeOk hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl C
      (LeafRuleRunC.shieldBad (B1RunProg.dInstStatic cfg vd)) s k active before ws (fun _ => zeroDig) u
      (B1RunProg.jBlkBase+B1StageProg.jBlkLen*k.val) p ∧
    (B1StageProg.jBlkBodyProg L hL C s k before act (blkBgaU u k) (middleMaskTree u k) t).res (fun _ => zeroDig) u
      (blkB0 k) = (some (p.sps,p.cur),p.mask,p.tr) ∧
    claimsRetainedBlock B hdom hsh hx0 W v vd x1 k x2 = some p.cur.acc.claims ∧
    claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some p.data ∧
    (∀ data, claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data → data = p.data) ∧
    mapShieldClaims p.cur.acc.claims.a p.cur.acc.claims.h (C.middle k).logupSumClaim = some p.data.1 ∧
    ZkSDBSel.ClRel p.cur.acc.claims (ZkSDBSel.blkClAt (C.middle k) k u (blkBgaU u k) (blkB0 k)) ∧
    (∀ (a h : Committed) (outer : Tr), claimsPinPrepOk B hdom hsh hx0 W v vd x1 k x2 p.data a h outer) ∧
    bvBlockLowerOk B hdom hsh hx0 hPins W v vd y cs k before p.data p.tr

include ha in
/-- **Block BASE view theorem, every block.** From the accepted branch's `EndsOk` alone: the
`claimsPinAt` witness is constructed by `claimsPin_at`, and its retained source discharges the lower
helper's named input internally. -/
theorem bv_block (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) :
    bvBlockOk B hdom hsh hx0 hPins W v vd y cs e k := by
  have hc := SolB1DClaimsPin.claimsPin_at B hdom hsh hx0 hPins W v vd ha y cs e he k
  unfold SolB1DClaimsPin.claimsPinAt at hc
  obtain ⟨active, before, ws, q, p, act, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hc
  unfold bvBlockOk
  exact ⟨active, before, ws, q, p, act, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    bv_block_lower B hdom hsh hx0 hPins W v vd ha y cs e he k before p.data p.tr h7⟩



/-- **BASE VIEW, combined.** One `Ends` of the accepted run carries the END/BASE composition (byte
assembly, joint and all 26 blocks), the pinned compact sources, the joint BASE view equation and,
for EVERY block, the BASE view equation at the SAME `claimsPinAt` witness. -/
noncomputable def bvReady (e : SolB1DGlobalParts.Ends) : Prop :=
  ZkSDXEnd2.zkdxEndReady B hdom hsh hx0 hPins W v vd y cs e ∧
  SolB1DClaimsPin.claimsPinReady B hdom hsh hx0 hPins W v vd y cs e ∧
  ZkSDXBV1.bvJointOk B hdom hsh hx0 hPins W v vd y cs e ∧
  ∀ k : Fin ZK60.J.blocks, bvBlockOk B hdom hsh hx0 hPins W v vd y cs e k

include ha in
/-- The accepted branch supplies one `Ends` with `EndsOk` and the combined BASE view statement. -/
theorem bv_ready :
    ∃ e : SolB1DGlobalParts.Ends,
      SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
        (fun _ => zeroDig) (extend (vJ B W v)) e ∧ bvReady B hdom hsh hx0 hPins W v vd y cs e := by
  obtain ⟨e, he, hz⟩ := ZkSDXEnd2.zkdx_end_ready B hdom hsh hx0 hPins W v vd ha y cs
  exact ⟨e, he, hz, ⟨hz.1.1, fun k => SolB1DClaimsPin.claimsPin_at B hdom hsh hx0 hPins W v vd ha y cs e he k⟩,
    ZkSDXBV1.bv_joint B hdom hsh hx0 hPins W v vd ha y cs e he,
    fun k => bv_block B hdom hsh hx0 hPins W v vd ha y cs e he k⟩

end Run

/-! ## Non-vacuity -/

/-- Control views: two retained block BASE views differing ONLY in the masked-target scalar. -/
noncomputable def bvBlockNVView (changed : Bool) :
    SolB1DTowerBase.TowerBaseView jBlockW4Shp.width jBlockW4Shp.pads jBlockW4Shp.checks :=
  (if changed then 1 else 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)

/-- The block getter's own value-change control, at EVERY block, public readout, positions and salts. -/
def bvBlockControl : Prop :=
  ∀ (k : Fin ZK60.J.blocks) (u : ℕ → Dig) (b3 b4 : ℕ) (sD sM : ℕ → Dig),
    bvBlockGetAt k u b3 b4 sD sM (bvBlockNVView false) ≠ bvBlockGetAt k u b3 b4 sD sM (bvBlockNVView true)

theorem bv_block_control : bvBlockControl := by
  intro k u b3 b4 sD sM he
  have h := congrArg (fun p : BaseP => p.maskTarget.toK shdP_U) he
  change (ofK shdP_U shdP_hbij (0 : shdP_K)).toK shdP_U = (ofK shdP_U shdP_hbij (1 : shdP_K)).toK shdP_U at h
  rw [toK_ofK, toK_ofK] at h
  exact zero_ne_one h

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL accepting deployed vectors realize the combined BASE view statement (END/BASE composition,
pinned sources, joint and all 26 block BASE view equations) at one `Ends`, for every admitted input
and installed full coin. Both getters' own value-change controls are inside the specification.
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
        bvReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
    ZkSDXBV1.bvJointControl ∧ bvBlockControl

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX, rfl, ?_, ZkSDXBV1.bv_joint_control, bv_block_control⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v, ha, _⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v, ha, fun vd y cs =>
    bv_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs⟩

/-- The block getter control, as a standalone statement. -/
theorem nonVacuity_discriminates : bvBlockControl := bv_block_control


end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBV2
