/-
Native BASE to the CURRENT retained BASE view, part 1: generic normal forms, the joint BASE core,
the pure joint BASE getter and the joint tower at the SAME accepted run.

At the SAME accepted run, the SAME suffix tuple `tail` of the joint END composition
(`ZkSDXEnd1.zkdxEndJointAt`: the value the original encoder serializes) has as BASE field the pure
joint getter `bvJointGet` evaluated at the EXACT current retained Level-1 view
`D1.view y (proofCoins ..)`: its joint BASE component `x1.2.1.2.2.2.2.2.2`, the public sampled
positions and fixed-answer trees read from the run's public answers, and the original third-switch /
base-mask salts. The native r3 W4 data and returned weights, the BASE sample, challenge and coins are
DERIVED: the W4 data is the retained carry of the CURRENT first carry head through the SAME tail
coins, the weights are the retained BASE weights, and the BASE coins are the tail view's own.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXEnd1

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBV1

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

/-! ## Normal forms -/

/-- The retained joint tail view's BASE component, in closed form. -/
theorem bv_joint_view (jd : JointTowerDraws) (D2 : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K)
    (z : (astJointTail jd).Coins) :
    ((astJointTail jd).view D2 z).2.2 =
      ZK60.B6b.baseView (towerDomain ZK60.J.base.codeLog) jd.sBase
        (fun j => batWeight (jointW3 jd).P ((jointW3 jd).e j)) jd.lam
        (fun j => carryCells (jointW3 jd).P
          (fun i l => carryCells (jointW2 jd).P D2 (headLaterCoins (astJointTail jd) z) (tailW2Fill (astJointTail jd) z)
            ((jointW2 jd).e (i, l)))
          (tailW3Coins (astJointTail jd) z) (tailW3Fill (astJointTail jd) z) ((jointW3 jd).e j))
        (tailBaseCoins (astJointTail jd) z) := rfl

/-- The joint W4 evaluation points are the retained BASE domain. -/
theorem bv_joint_X : (fun j : Fin jJointW4Shp.domain => TowerColumn.pointK (K := shdP_K) jJointW4Shp.codeLog j.val) =
    towerDomain ZK60.J.base.codeLog := by
  funext j
  exact (AstParams.towerDomain_eq_code _ (by decide) j).symm

/-- The public BASE sample is the retained reader's sample. -/
theorem bv_joint_sample (u : ℕ → Dig) (b : ℕ) :
    zkdxBaseSample jJointW4Shp (.inr .jointBaseMask) u b =
      ZkSDRead.baseIdx OutWire.shield3bOutJointGeo.later.w4 (.inr .jointBaseMask) u b
        ZK60.J.base.checks ZK60.J.base.codeLog := by
  funext t
  apply Fin.ext
  have hl : ZkSDRead.idxAt u (b + treePtLen (.inr .jointBaseMask) + 7) OutWire.shield3bOutJointGeo.later.w4.checks
      OutWire.shield3bOutJointGeo.later.w4.domain = zkdxBaseIdx jJointW4Shp (.inr .jointBaseMask) u b := by
    unfold ZkSDRead.idxAt zkdxBaseIdx B1TowerSuffix.baseLineIdxOff
    simp only [Nat.add_assoc]
  unfold zkdxBaseSample ZkSDRead.baseIdx ZkSDRead.idxFin SolB1DFixedDraws.sample
  dsimp only
  rw [hl, List.getD_eq_getElem _ _ (by rw [zkdxBaseIdx_length]; exact t.isLt), Nat.mod_eq_of_lt]
  exact zkdxBaseIdx_lt _ _ _ _ _ (List.getElem_mem _)

/-- The one-row layout of a BASE switch is the rung's own BASE layout. -/
theorem bv_layout_row {r w n Q k fl : ℕ} (h : r * w = n + (Q + ((2 * k + 1) + (Q + fl))))
    (h' : w = n + (Q + ((2 * k + 1) + (Q + fl)))) (i : Fin r) (hi : i.val = 0) (j : Fin w) :
    AstParams.matrixLayout h (i, j) = AstParams.baseLayout h' j := by
  unfold AstParams.matrixLayout AstParams.baseLayout
  simp only [Equiv.trans_apply]
  have he : (finCongr h) (finProdFinEquiv (i, j)) = (finCongr h') j := by
    apply Fin.ext
    simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, hi, Nat.mul_zero, Nat.add_zero]
  rw [he]

/-- The reading of a word list is the matrix reader at the zero row. -/
theorem bv_read_row {r n : ℕ} (l : List Fp2) (i : Fin r) (hi : i.val = 0) (j : Fin n) :
    zkdxRead (n := n) l j = towerRowsMatrix r n l i j := by
  unfold zkdxRead towerRowsMatrix
  rw [hi, Nat.zero_mul, Nat.zero_add]

/-- Reading a canonical word list given through a size cast. -/
theorem bv_read_cast {m n : ℕ} (h : m = n) (g : Fin n → shdP_K) :
    zkdxRead (n := n) (idealExtWords (fun j : Fin m => g (Fin.cast h j))) = g := by
  subst h
  exact zkdxRead_ideal _

/-- The joint BASE switch's one-row layout is the retained W3 rung's own layout. -/
theorem bv_joint_layout (jd : JointTowerDraws) (j : Fin jJointW4Shp.width) :
    AstParams.matrixLayout (towerPack_capacity jJointW3Shp jJointW4Shp (IdealFullTowerDrawsBridge.tailW3Fl (astJointTail jd))
      (Or.inr (ZkSDXSites.zkdx_joint_w3_mem (astJointTail jd)))) (⟨0, by decide⟩, j) = (jointW3 jd).e j :=
  bv_layout_row _ _ _ rfl j

/-- The BASE reader's offset inside the joint suffix, spelled as the two later rung lengths. -/
theorem bv_joint_off (b : ℕ) :
    b + ZkSDRead.suffixBaseOff OutWire.shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4) =
      b + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) +
        laterRungLen ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4) :=
  (Nat.add_assoc _ _ _).symm

theorem bv_jidx3 (b : ℕ) : b + ZkSDRead.laterIdxOff jJointW3Shp (.inr .jointW4) =
    zkdxPktIdxPos ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4) b := by
  unfold ZkSDRead.laterIdxOff zkdxPktIdxPos
  dsimp only
  omega

theorem bv_jdraw3 (b : ℕ) : b + ZkSDRead.laterDrawOff jJointW3Shp (.inr .jointW4) =
    zkdxPktDrawPos ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4) b := by
  unfold ZkSDRead.laterDrawOff ZkSDRead.laterIdxOff zkdxPktDrawPos zkdxPktIdxPos
  dsimp only
  omega

section Cores

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- The SAME suffix tuple's BASE field is the original suffix program's BASE field. -/
theorem bv_tail_base {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : B1SliceCore.JTrTag) (nttLog : ℕ) (g : LaterGeo) (tid3 tid4 tidM : JTreeId)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (SolB1DTowerBytes.towerBytesSuffixAt hL cs tk nttLog g tid3 tid4 tidM w2 b2 coins H u base).1.base =
      ((suffixFixedProg L hL cs tk nttLog g tid3 tid4 tidM w2 b2 coins).res H u base).1.base := by
  rw [SolB1DTowerBytes.towerBytes_suffix]

/-- **Generic joint END/BASE-view predicate.** EXACTLY the names of `zkdxEndJointAt` (`ws` / `prep`
/ `ep` / `fw` / `idx` / native batch `nb2`, `tail` the SAME suffix tuple at `jointSuffixPos base`):
the end composition holds, and THAT `tail`'s BASE field is the value `gv`. -/
noncomputable def bvJointAt {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (c : ZK60.B6b.BaseCoins shdP_K jJointW4Shp.width jJointW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (gv : BaseP) : Prop :=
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
  let c1 : Committed := ⟨fw.2.1,fw.2.2⟩
  let nb2 := jntMakeB2 g prep.1.2 fw.1.2.point ep.1 idx.2
  let base2 := ZkSDRead.jointSuffixPos base
  let tail := SolB1DTowerBytes.towerBytesSuffixAt hL cs .jointOpen 21 g.later (.inr .jointW3) (.inr .jointW4)
    (.inr .jointBaseMask) c1 nb2 coins H u base2
  ZkSDXEnd1.zkdxEndJointAt hL cs source claims outer coins c H u base ∧ tail.1.base = gv

/-- **Joint W4 readings.** On the same inputs as the joint later-packet core, the ORIGINAL
W3 -> W4 rung's returned batch weights read as the retained BASE weights, and its returned W4 data
reads as the retained tail view's carried BASE row (both carries at the SAME tail coins). -/
theorem bvJointW4 {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (jd : JointTowerDraws) (z : (astJointTail jd).Coins) (orig : TowerCoins) {fl1 : ℕ}
    (fill1 : Fin fl1 → shdP_K) (coins : TowerCoins) (hc : coins = idealTowerCoins orig fill1 (astJointTail jd) z)
    (c1 : Committed) (b2 : Batch) (hok : sourceRowsOk jJointW2Shp c1.source = true)
    (hu : c1.source.u = towerCoinsU (headLaterCoins (astJointTail jd) z))
    (hpad : towerRowsMatrix jJointW2Shp.rows jJointW2Shp.pads c1.source.pads = (headLaterCoins (astJointTail jd) z).1)
    (hop : ∀ p < 2 ^ jJointW2Shp.codeLog, ∃ c : Col, ProverCommit.opening c1.oracle p = some c ∧
      jJointW2Shp.rows < (pairsOf c.words).length)
    (H : QB L → Dig) (u : ℕ → Dig) (base2 : ℕ)
    (hw2 : jd.w2 = ZkSDRead.laterAt ZK60.J.w2 jJointW2Shp (.inr .jointW3) u base2)
    (hw3 : jd.w3 = ZkSDRead.laterAt ZK60.J.w3 jJointW3Shp (.inr .jointW4) u
      (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)))
    (D2 : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K)
    (hH : ZkdxLaterHeadOpenJ c1 D2) (hB : ZkdxLaterBatchOpenJ b2 jd) :
    let r2 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) c1 b2
      coins.secondSwitch).res H u base2
    let base3 := base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)
    let r3 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4)
      r2.2.1 r2.2.2 coins.thirdSwitch).res H u base3
    zkdxRead (n := jJointW4Shp.width) r3.2.2.weights = (fun j => batWeight (jointW3 jd).P ((jointW3 jd).e j)) ∧
      zkdxRead (n := jJointW4Shp.width) r3.2.1.source.data = (fun j => carryCells (jointW3 jd).P
        (fun i l => carryCells (jointW2 jd).P D2 (headLaterCoins (astJointTail jd) z) (tailW2Fill (astJointTail jd) z)
          ((jointW2 jd).e (i, l)))
        (tailW3Coins (astJointTail jd) z) (tailW3Fill (astJointTail jd) z) ((jointW3 jd).e j)) := by
  dsimp only
  have ht := ZkSDXSites.zkdxJointTail hL cs (astJointTail jd) z orig fill1 coins hc (.inr .jointW3) (.inr .jointW4)
    c1 b2 hok hu H u base2
  dsimp only at ht
  obtain ⟨⟨hok3, hu3, hM3, hP3⟩, ⟨-, -, hM4, -⟩⟩ := ht
  have hok3' := hok3
  unfold sourceRowsOk at hok hok3
  obtain ⟨hd2, hp2⟩ := SolB1DTowerArrays.towerArray_row_facts jJointW2Shp c1.source jJointW2Shp.maskWords hok
  -- the W2 -> W3 rung's returned batch (as in the later-packet core)
  have hout := zkdxPkt_out hL cs .jointOpen 21 jJointW2Shp jJointW3Shp zkdxPkt_mem_jw2 (.inr .jointW3) c1 b2
    coins.secondSwitch ⟨hB.1, hB.2.1⟩ hd2 hp2 hop H u base2
  have ePairs : zkdxPktPairs ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) u base2 =
      List.ofFn (fun t : Fin ZK60.J.w2.checks =>
        ((jd.w2.s t).val, ofK shdP_U shdP_hbij (jd.w2.al t), ofK shdP_U shdP_hbij (jd.w2.be t))) := by
    unfold zkdxPktPairs
    rw [hw2]
    refine congrArg List.ofFn (funext fun t : Fin ZK60.J.w2.checks => ?_)
    dsimp only [ZkSDRead.laterAt, ZkSDRead.rungAt, ZkSDRead.chAt, ZkSDRead.idxAt]
    rw [zkdxPkt_idxFin _ _ _ (by rw [List.length_map, List.length_range]), zkdxPkt_chal, zkdxPkt_chal,
      zkdxPkt_jdraw, zkdxPkt_jidx]
    rfl
  have eCf : idealExtWords (rowFold (ZkSDXRung.zkdxW jJointW2Shp u (base2 + 6))
      (towerRowsMatrix jJointW2Shp.rows jJointW2Shp.width b2.weights)) = idealExtWords (jointW2 jd).P.cf := by
    rw [hB.2.2]
    refine congrArg idealExtWords ?_
    show _ = tabFold ZK60.J.w2.foldRounds (embedRows (fun i => rowBits ZK60.J.w2.foldRounds i.val)
      (jointW2 jd).P.w) jd.w2.rho
    rw [SolB1DTowerFold.towerFold_embedded_row, hw2]
    rfl
  have ePt : towerProgPoints u (base2 + 6) jJointW2Shp.rowVars =
      idealExtWords (fun i : Fin ZK60.J.w2.foldRounds => jd.w2.rho i) := by
    rw [zkdxPkt_points, hw2]
    rfl
  have eSig : challengeFp2Of (u (zkdxPktDrawPos ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) base2 + 1)) =
      ofK shdP_U shdP_hbij jd.w2.sig := by
    rw [hw2]
    dsimp only [ZkSDRead.laterAt, ZkSDRead.rungAt, ZkSDRead.chAt]
    rw [zkdxPkt_chal, zkdxPkt_jdraw]
  have eEps : challengeFp2Of (u (base2 + 5)) = ofK shdP_U shdP_hbij jd.w2.eps := by
    rw [hw2]
    exact (zkdxPkt_chal _).symm
  rw [ePairs, eCf, ePt, eSig, eEps] at hout
  have hW3 := hout.trans (ZkSDXW2.zkdxw_ast_joint_w2 jd).2.2.2.2.2
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)
      c1 b2 coins.secondSwitch).res H u base2 := ⟨_, rfl⟩
  have hor2 := ZkSDXBase2.zkdx_later_oracle hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) c1 b2
    coins.secondSwitch H u base2
  rw [← hr2] at hW3 hok3 hok3' hu3 hM3 hP3 hM4 hor2 ⊢
  have hc3 : r2.2.2.weights.length = jJointW3Shp.rows * jJointW3Shp.width ∧ ∀ x ∈ r2.2.2.weights, x.Canon := by
    rw [hW3]
    exact ⟨zkdxw_ideal_length _, zkdxw_ideal_canon _⟩
  have hC3 := (congrArg (towerRowsMatrix jJointW3Shp.rows jJointW3Shp.width) hW3).trans
    (zkdxPkt_rows_ideal (r := jJointW3Shp.rows) (w := jJointW3Shp.width) (jointW3 jd).P.w)
  obtain ⟨hd3, hp3⟩ := SolB1DTowerArrays.towerArray_row_facts jJointW3Shp _ jJointW3Shp.maskWords hok3
  have hop3 : ∀ p < 2 ^ jJointW3Shp.codeLog, ∃ c : Col, ProverCommit.opening r2.2.1.oracle p = some c ∧
      jJointW3Shp.rows < (pairsOf c.words).length := by
    intro p hp
    rw [hor2]
    obtain ⟨c, hc', hl⟩ := zkdxPkt_open hL cs (.inr .jointW3) jJointW3Shp (by decide) _ _ H u _ p hp
    exact ⟨c, hc', by rw [zkdxPkt_pairsOf_length, hl]; decide⟩
  -- the W3 -> W4 rung's returned batch
  have hout3 := zkdxPkt_out hL cs .jointOpen 21 jJointW3Shp jJointW4Shp zkdxPkt_mem_jw3 (.inr .jointW4) r2.2.1 r2.2.2
    coins.thirdSwitch hc3 hd3 hp3 hop3 H u (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3))
  have ePairs3 : zkdxPktPairs ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4) u
      (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)) =
      List.ofFn (fun t : Fin ZK60.J.w3.checks =>
        ((jd.w3.s t).val, ofK shdP_U shdP_hbij (jd.w3.al t), ofK shdP_U shdP_hbij (jd.w3.be t))) := by
    unfold zkdxPktPairs
    rw [hw3]
    refine congrArg List.ofFn (funext fun t : Fin ZK60.J.w3.checks => ?_)
    dsimp only [ZkSDRead.laterAt, ZkSDRead.rungAt, ZkSDRead.chAt, ZkSDRead.idxAt]
    rw [zkdxPkt_idxFin _ _ _ (by rw [List.length_map, List.length_range]), zkdxPkt_chal, zkdxPkt_chal,
      bv_jdraw3, bv_jidx3]
    rfl
  have eCf3 : idealExtWords (rowFold (ZkSDXRung.zkdxW jJointW3Shp u
      (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) + 6))
      (towerRowsMatrix jJointW3Shp.rows jJointW3Shp.width r2.2.2.weights)) = idealExtWords (jointW3 jd).P.cf := by
    rw [hC3]
    refine congrArg idealExtWords ?_
    show _ = tabFold ZK60.J.w3.foldRounds (embedRows (fun i => rowBits ZK60.J.w3.foldRounds i.val)
      (jointW3 jd).P.w) jd.w3.rho
    rw [SolB1DTowerFold.towerFold_embedded_row, hw3]
    rfl
  have ePt3 : towerProgPoints u (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) + 6)
      jJointW3Shp.rowVars = idealExtWords (fun i : Fin ZK60.J.w3.foldRounds => jd.w3.rho i) := by
    rw [zkdxPkt_points, hw3]
    rfl
  have eSig3 : challengeFp2Of (u (zkdxPktDrawPos ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4)
      (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)) + 1)) = ofK shdP_U shdP_hbij jd.w3.sig := by
    rw [hw3]
    dsimp only [ZkSDRead.laterAt, ZkSDRead.rungAt, ZkSDRead.chAt]
    rw [zkdxPkt_chal, bv_jdraw3]
  have eEps3 : challengeFp2Of (u (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) + 5)) =
      ofK shdP_U shdP_hbij jd.w3.eps := by
    rw [hw3]
    exact (zkdxPkt_chal _).symm
  rw [ePairs3, eCf3, ePt3, eSig3, eEps3] at hout3
  have hW4 := hout3.trans (ZkSDXW2.zkdxw_ast_joint_w3 jd).2.2.2.2.2
  refine ⟨?_, ?_⟩
  · rw [hW4]
    funext j
    unfold zkdxRead
    rw [towerBaseWords_getD _ j.val (lt_of_lt_of_eq j.isLt (by decide)), toK_ofK]
    rfl
  · have eL : ZkSDXRung.zkdxW jJointW2Shp u (base2 + 6) = (jointW2 jd).P.L := by
      funext i
      show _ = rowEqWeight ZK60.J.w2.foldRounds jd.w2.rho (rowBits ZK60.J.w2.foldRounds i.val)
      rw [hw2]
      rfl
    have eL3 : ZkSDXRung.zkdxW jJointW3Shp u (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) + 6) =
        (jointW3 jd).P.L := by
      funext i
      show _ = rowEqWeight ZK60.J.w3.foldRounds jd.w3.rho (rowBits ZK60.J.w3.foldRounds i.val)
      rw [hw3]
      rfl
    unfold ZkdxLaterHeadOpenJ at hH
    rw [hH, hpad, eL] at hM3
    rw [hM3, hP3, eL3] at hM4
    funext j
    rw [bv_read_row (r := jJointW4Shp.rows) _ ⟨0, by decide⟩ rfl j, hM4]
    dsimp only
    rw [bv_joint_layout]
    rfl

/-- **Joint BASE core.** On the same inputs as `bvJointW4` and the BASE reader positions of `jd`,
the ORIGINAL suffix's BASE field is the retained proof of the retained tail view's BASE component,
at the public sampled indices, the fixed-answer W4 data tree and base-mask tree, and the original
third-switch / base-mask salts. -/
theorem bvJointBaseCore {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (jd : JointTowerDraws) (z : (astJointTail jd).Coins) (orig : TowerCoins) {fl1 : ℕ}
    (fill1 : Fin fl1 → shdP_K) (coins : TowerCoins) (hc : coins = idealTowerCoins orig fill1 (astJointTail jd) z)
    (c1 : Committed) (b2 : Batch) (hok : sourceRowsOk jJointW2Shp c1.source = true)
    (hu : c1.source.u = towerCoinsU (headLaterCoins (astJointTail jd) z))
    (hpad : towerRowsMatrix jJointW2Shp.rows jJointW2Shp.pads c1.source.pads = (headLaterCoins (astJointTail jd) z).1)
    (hop : ∀ p < 2 ^ jJointW2Shp.codeLog, ∃ c : Col, ProverCommit.opening c1.oracle p = some c ∧
      jJointW2Shp.rows < (pairsOf c.words).length)
    (H : QB L → Dig) (u : ℕ → Dig) (base2 : ℕ)
    (hw2 : jd.w2 = ZkSDRead.laterAt ZK60.J.w2 jJointW2Shp (.inr .jointW3) u base2)
    (hw3 : jd.w3 = ZkSDRead.laterAt ZK60.J.w3 jJointW3Shp (.inr .jointW4) u
      (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)))
    (hlam : jd.lam = ZkSDRead.baseLam (.inr .jointBaseMask) u
      (base2 + ZkSDRead.suffixBaseOff OutWire.shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4)))
    (hsb : jd.sBase = ZkSDRead.baseIdx OutWire.shield3bOutJointGeo.later.w4 (.inr .jointBaseMask) u
      (base2 + ZkSDRead.suffixBaseOff OutWire.shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4))
      ZK60.J.base.checks ZK60.J.base.codeLog)
    (D2 : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K)
    (hH : ZkdxLaterHeadOpenJ c1 D2) (hB : ZkdxLaterBatchOpenJ b2 jd) :
    let base3 := base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)
    let base4 := base3 + laterRungLen ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4)
    ((suffixFixedProg L hL cs .jointOpen 21 OutWire.shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4)
        (.inr .jointBaseMask) c1 b2 coins).res H u base2).1.base =
      towerBaseProofOfView (fun i => (zkdxBaseSample jJointW4Shp (.inr .jointBaseMask) u base4 i).val)
        (zkdxMaskTree (.inr .jointBaseMask) u base4).getRoot jJointW4Shp.codeLog jJointW4Shp.codeLog
        (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr .jointW4)) (base3 + 6 + 2 * jJointW3Shp.rowVars)))
        (merkleLevelsToArrays (zkdxMaskTree (.inr .jointBaseMask) u base4))
        orig.thirdSwitch.salts orig.base.salts ((astJointTail jd).view D2 z).2.2 := by
  dsimp only
  have hE := ZkSDXBase2.zkdxJointBaseCore hL cs (astJointTail jd) z orig fill1 coins hc c1 b2 hok hu H u base2
  unfold ZkSDXBase2.ZkdxJointBaseEq at hE
  dsimp only at hE
  have hW := bvJointW4 hL cs jd z orig fill1 coins hc c1 b2 hok hu hpad hop H u base2 hw2 hw3 D2 hH hB
  dsimp only at hW
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)
      c1 b2 coins.secondSwitch).res H u base2 := ⟨_, rfl⟩
  rw [← hr2] at hE hW
  have hor3 := ZkSDXBase2.zkdx_later_oracle hL cs .jointOpen 21 ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4) r2.2.1 r2.2.2
    coins.thirdSwitch H u (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3))
  obtain ⟨r3, hr3⟩ : ∃ r3, r3 = (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4)
      r2.2.1 r2.2.2 coins.thirdSwitch).res H u (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)) :=
    ⟨_, rfl⟩
  rw [← hr3] at hE hW hor3
  have hres := B1PackRes.commitTowerTreeFixedProg_res L hL cs (.inr .jointW4) jJointW4Shp jJointW4Shp.maskWords
    r3.2.1.source coins.thirdSwitch.salts H u
    (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) + 6 + 2 * jJointW3Shp.rowVars)
  have htr : r3.2.1.oracle.tree = merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr .jointW4))
      (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) + 6 + 2 * jJointW3Shp.rowVars)) := by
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
  have hS : zkdxBaseSample jJointW4Shp (.inr .jointBaseMask) u
      (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) +
        laterRungLen ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4)) = jd.sBase := by
    rw [hsb, bv_joint_off]
    exact bv_joint_sample u _
  have hLm : (zkdxBaseLam (.inr .jointBaseMask) u
      (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) +
        laterRungLen ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4))).toK shdP_U = jd.lam := by
    rw [hlam, bv_joint_off]
    rfl
  rw [hE, htr, hsl, hbs, hW.1, hW.2, bv_joint_view, bv_joint_X, hLm, hS]
  rfl

end Cores


/-! ## The pure joint BASE getter -/

/-- **Joint BASE getter at public positions** (pure): the retained proof of a retained BASE view at the
public sampled indices of the BASE line at `b4`, the fixed-answer W4 data tree committed at
`b3 + 6 + 2 * rowVars` and base-mask tree at `b4`, and the given data / mask salts. -/
noncomputable def bvJointGetAt (u : ℕ → Dig) (b3 b4 : ℕ) (saltData saltMask : ℕ → Dig)
    (vw : SolB1DTowerBase.TowerBaseView jJointW4Shp.width jJointW4Shp.pads jJointW4Shp.checks) : BaseP :=
  towerBaseProofOfView (fun i => (zkdxBaseSample jJointW4Shp (.inr .jointBaseMask) u b4 i).val)
    (zkdxMaskTree (.inr .jointBaseMask) u b4).getRoot jJointW4Shp.codeLog jJointW4Shp.codeLog
    (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr .jointW4)) (b3 + 6 + 2 * jJointW3Shp.rowVars)))
    (merkleLevelsToArrays (zkdxMaskTree (.inr .jointBaseMask) u b4)) saltData saltMask vw

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofCoins proofRetainedL1)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays (towerArrayJoint)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (jInstallTowerSalts)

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

/-- **The pure joint BASE getter on the EXISTING retained Level-1 view.** Inputs: the retained view
`x1` only (its joint BASE component `x1.2.1.2.2.2.2.2.2`), the run's public readout and the
original data / mask salts. -/
noncomputable def bvJointGet (x1 : proofRetainedL1 B hdom hsh hx0 W v) (saltData saltMask : ℕ → Dig) : BaseP :=
  bvJointGetAt (extend (vJ B W v))
    (ZkSDRead.jointSuffixPos ZkSDRead.jointBase + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3))
    (ZkSDRead.jointSuffixPos ZkSDRead.jointBase + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) +
      laterRungLen ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4))
    saltData saltMask x1.2.1.2.2.2.2.2.2

/-- **Joint BASE site.** At the SAME sample: the ORIGINAL suffix BASE field on the ORIGINAL joint
FoldW2 output (at the tower array's stage source), ANY batch, at `jointSuffixPos jointBase`, is the
joint getter on the retained tail view at `DJ2` and the SAME `proofCoins` tail, with the original
third-switch / base-mask salts. Inputs: the two named producer predicates. -/
theorem bv_joint_site (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (od : OracleData) (coeff uT : List Fp2)
    (huT : uT = (towerArrayJoint hR hW hIn hOut cfg dBase x cs).u.take
      ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge.jJointSrcShp.maskWords)
    (target sum eps : Fp2) (tr : Tr)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) (b2 : Batch)
    (DJ2 : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K) :
    let jd := (towSideAt B hdom hsh hx0).jdOf W v
    let u := extend (vJ B W v)
    let coins := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch
    let source : Committed := ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs, od⟩
    let r1 := (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo source coeff
      uT target sum eps tr coins).res H1 v1 base1
    let c1 : Committed := ⟨r1.2.1, r1.2.2⟩
    let base2 := ZkSDRead.jointSuffixPos ZkSDRead.jointBase
    let base3 := base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)
    ZkdxLaterHeadOpenJ c1 DJ2 → ZkdxLaterBatchOpenJ b2 jd →
      ((suffixFixedProg L hL cs .jointOpen 21 OutWire.shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4)
          (.inr .jointBaseMask) c1 b2 coins).res (fun _ => zeroDig) u base2).1.base =
        bvJointGetAt u base3 (base3 + laterRungLen ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4))
          (jInstallTowerSalts dBase cs.2).joint.switch.thirdSwitch.salts
          (jInstallTowerSalts dBase cs.2).joint.switch.base.salts
          ((astJointTail jd).view DJ2 (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2).2.2 := by
  dsimp only
  intro hH hB
  subst huT
  have hh := ZkSDXPkt3.zkdxPkt_joint_head B hdom hsh hx0 W v x cs (.inr .jointW2) od coeff target sum eps tr H1 v1 base1
  dsimp only at hh
  have hc := congrArg Prod.snd (SolB1DTowerCoins.towerCoins_joint_installed B hdom hsh hx0 W v x cs)
  dsimp only at hc
  have hop := ZkSDXPkt3.zkdxPkt_joint_open hL cs ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs, od⟩ coeff
    ((towerArrayJoint hR hW hIn hOut cfg dBase x cs).u.take
      ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge.jJointSrcShp.maskWords) target sum eps tr
    (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch H1 v1 base1
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo
      ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs, od⟩ coeff
      ((towerArrayJoint hR hW hIn hOut cfg dBase x cs).u.take
        ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge.jJointSrcShp.maskWords) target sum eps tr
      (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch).res H1 v1 base1 := ⟨_, rfl⟩
  rw [← hr1] at hh hop hH ⊢
  exact bvJointBaseCore hL cs ((towSideAt B hdom hsh hx0).jdOf W v)
    (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2 (jInstallTowerSalts dBase cs.2).joint.switch
    (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.2 _ hc ⟨r1.2.1, r1.2.2⟩ b2 hh.1 hh.2.1 hh.2.2 hop
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.jointSuffixPos ZkSDRead.jointBase)
    (ZkSDXPkt3.zkdxPkt_jd_w2 B hdom hsh hx0 W v) (ZkSDXPkt3.zkdxPkt_jd_w3 B hdom hsh hx0 W v)
    (by rw [ZkSDTowAt.towSideAt_jdOf]; rfl) (by rw [ZkSDTowAt.towSideAt_jdOf]; rfl) DJ2 hH hB

end Site


section Run

open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)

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

/-- The EXACT CURRENT retained Level-1 view of the run (`D1.view y (proofCoins ..)`). -/
noncomputable abbrev bvView : proofRetainedL1 B hdom hsh hx0 W v :=
  ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)

/-- **Joint BASE view at the SAME accepted run.** `bvJointAt` at EXACTLY the arguments of
`zkdxEndJointOk` (the actual `sourceSeal` source, the claims / outer transcript of the SAME
`outEndAt`, the sample's joint switch coins, `H = 0`, `jointBase`), with `gv` the pure joint getter on
the EXACT current retained view and the original third-switch / base-mask salts. -/
noncomputable def bvJointOk (e : SolB1DGlobalParts.Ends) : Prop :=
  let u := extend (vJ B W v)
  let H : QB L → Dig := fun _ => zeroDig
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs
  let before := e.stages.block.1
  let eo := SolB1DStageCuts.outEndAt hL cs (ZkSD2IncF.incCfg cfg vd) s before
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 H u B1ShapeIndep.jOutOpenBase
  bvJointAt hL cs before.owner.sourceSeal.source eo.claims eo.mah.2 s.joint.switch
    (tailBaseCoins tJ cs.1.1.2.1.2.2.2) H u ZkSDRead.jointBase
    (bvJointGet B hdom hsh hx0 W v (bvView B hdom hsh hx0 hPins W v vd y cs)
      (jInstallTowerSalts dBase cs.2).joint.switch.thirdSwitch.salts
      (jInstallTowerSalts dBase cs.2).joint.switch.base.salts)

include ha in
/-- **Joint BASE view theorem.** From the accepted branch's `EndsOk` alone. -/
theorem bv_joint (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    bvJointOk B hdom hsh hx0 hPins W v vd y cs e := by
  have hE := ZkSDXEnd1.zkdx_end_joint B hdom hsh W v vd y cs e he
  have hP := fun (target sum : Fp2) (trial : Tr) =>
    SolB1DPacketsAt.packetsAt_joint_at B hdom hsh hx0 hPins W v vd ha y cs e he target sum trial
  have hs := SolB1DStageSource.stageSource_joint hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
    (fun _ => zeroDig) (extend (vJ B W v)) e.stages he.1
  have hsource := congrArg (fun c : Committed => c.source) hs
  dsimp only at hsource
  have hrep := SolB1DFirstCarry.firstCarry_replace_source _ _ hsource
  have hV := congrArg (fun t => t.2.2) (SolB1DFirstCarry.firstCarry_joint_view
    ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd) y (proofCoins B hdom hsh hx0 W v cs))
  unfold ZkSDXEnd1.zkdxEndJointOk at hE
  unfold SolB1DPacketsAt.packetsAtJointOk at hP
  unfold bvJointOk bvJointAt
  dsimp only at hE hP ⊢
  generalize heo : SolB1DStageCuts.outEndAt hL cs (ZkSD2IncF.incCfg cfg vd)
    (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs) e.stages.block.1
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) (extend (vJ B W v))
    B1ShapeIndep.jOutOpenBase = eo at hE hP ⊢
  refine ⟨hE, ?_⟩
  generalize hws : (B1TowerJnt.jointTowerBindProg L hL e.stages.block.1.owner.sourceSeal.source.oracle.root eo.claims
    eo.mah.2).res (fun _ => zeroDig) (extend (vJ B W v)) ZkSDRead.jointBase = ws at hP ⊢
  have hu : (jntPrepTuple OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source eo.claims ws.1).2.2.1 =
      e.stages.block.1.owner.sourceSeal.source.source.u.take
        ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge.jJointSrcShp.maskWords := rfl
  generalize hprep : jntPrepTuple OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source eo.claims ws.1 =
    prep at hP hu ⊢
  have hP1 := hP prep.1.1 prep.2.2.2 ws.2
  unfold SolB1DPacketsAt.packetsAtJointNativeOk at hP1
  dsimp only at hP1
  have hpos : ZkSDRead.jointFirstFold ZkSDRead.jointBase + 2 * ZkSDRead.gJ.rowVars +
      B1TowerSuffix.treePtLen (.inr .jointW2) = ZkSDRead.jointBase + (B1TowerJnt.jointOuterAbsLen + ZK60.J.sites) + 10 +
        (2 * OutWire.shield3bOutJointGeo.src.rowVars + B1TowerSuffix.treePtLen (.inr .jointW2)) := by
    unfold ZkSDRead.jointFirstFold ZkSDRead.gJ
    omega
  rw [hpos] at hP1
  rw [show ZkSDRead.jointFirstFold ZkSDRead.jointBase =
    ZkSDRead.jointBase + (B1TowerJnt.jointOuterAbsLen + ZK60.J.sites) + 10 from rfl] at hP1
  generalize hep : (B1TowerJnt.jointTowerPrepProg L hL OutWire.shield3bOutJointGeo
    e.stages.block.1.owner.sourceSeal.source.oracle.root ws.2 prep.1.1 prep.2.2.2).res (fun _ => zeroDig)
    (extend (vJ B W v)) (ZkSDRead.jointBase + (B1TowerJnt.jointOuterAbsLen + ZK60.J.sites)) = ep at hP1 ⊢
  rw [← hu] at hP1
  rw [hrep] at hP1 hu ⊢
  obtain ⟨hH, hB, -, -⟩ := hP1
  rw [bv_tail_base]
  have hsite := bv_joint_site B hdom hsh hx0 W v (SolB1DGlobalParts.asAdm y) cs
    e.stages.block.1.owner.sourceSeal.source.oracle prep.2.1 prep.2.2.1 hu prep.1.1 prep.2.2.2 ep.1 ep.2
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.jointBase + (B1TowerJnt.jointOuterAbsLen + ZK60.J.sites) + 10)
  rw [hsite _ _ hH hB]
  unfold bvJointGet
  rw [hV]

/-- The SAME accepted run's joint END/BASE composition (with the original byte assembly) and the
joint BASE view equation, at one `Ends`. -/
noncomputable def bvJointReady (e : SolB1DGlobalParts.Ends) : Prop :=
  ZkSDXEnd1.zkdxEndJointReady B hdom hsh hx0 hPins W v vd y cs e ∧ bvJointOk B hdom hsh hx0 hPins W v vd y cs e

include ha in
/-- The accepted branch supplies one `Ends` with `EndsOk`, the joint END/BASE composition and the joint
BASE view equation. -/
theorem bv_joint_ready :
    ∃ e : SolB1DGlobalParts.Ends,
      SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
        (fun _ => zeroDig) (extend (vJ B W v)) e ∧ bvJointReady B hdom hsh hx0 hPins W v vd y cs e := by
  obtain ⟨e, he, hj⟩ := ZkSDXEnd1.zkdx_end_joint_ready B hdom hsh hx0 hPins W v vd ha y cs
  exact ⟨e, he, hj, bv_joint B hdom hsh hx0 hPins W v vd ha y cs e he⟩

end Run

/-! ## Non-vacuity -/

/-- Control views: two retained joint BASE views differing ONLY in the masked-target scalar. -/
noncomputable def bvJointNVView (changed : Bool) :
    SolB1DTowerBase.TowerBaseView jJointW4Shp.width jJointW4Shp.pads jJointW4Shp.checks :=
  (if changed then 1 else 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)

/-- The joint getter's own value-change control: at EVERY public readout, positions and salts, two
retained views differing only in the scalar give different BASE packets. -/
def bvJointControl : Prop :=
  ∀ (u : ℕ → Dig) (b3 b4 : ℕ) (sD sM : ℕ → Dig),
    bvJointGetAt u b3 b4 sD sM (bvJointNVView false) ≠ bvJointGetAt u b3 b4 sD sM (bvJointNVView true)

theorem bv_joint_control : bvJointControl := by
  intro u b3 b4 sD sM he
  have h := congrArg (fun p : BaseP => p.maskTarget.toK shdP_U) he
  change (ofK shdP_U shdP_hbij (0 : shdP_K)).toK shdP_U = (ofK shdP_U shdP_hbij (1 : shdP_K)).toK shdP_U at h
  rw [toK_ofK, toK_ofK] at h
  exact zero_ne_one h

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL accepting deployed vectors realize the joint END/BASE composition and the joint BASE view
equation at one `Ends`, for every admitted input and installed full coin. The joint getter's own
value-change control is inside the specification. Component witness; the final honest-S NV is separate. -/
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
        bvJointReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
    bvJointControl

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX, rfl, ?_, bv_joint_control⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v, ha, _⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v, ha, fun vd y cs =>
    bv_joint_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs⟩

/-- The same getter control, as a standalone statement. -/
theorem nonVacuity_discriminates : bvJointControl := bv_joint_control


end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBV1
