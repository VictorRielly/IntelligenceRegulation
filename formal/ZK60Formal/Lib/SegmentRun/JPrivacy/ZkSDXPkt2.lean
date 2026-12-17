/-
The two ORIGINAL later FoldP packets of one tower (W2 -> W3 and W3 -> W4), over an abstract
first-rung output and the parameter library's own tail chain: both packets equal the
retained tail view's packets. The two lower producer inputs are named predicates.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXPkt1
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXW3

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt2

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows sourceRowsOk OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords headLaterCoins jJointW2Shp jBlockW2Shp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
  (idealTowerCoins tailW3Coins jJointW3Shp jJointW4Shp jBlockW3Shp jBlockW4Shp)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams
  (JointTowerDraws BlkTowerDraws jointW2 jointW3 astJointTail blkW2 blkW3 astBlkTail)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (laterRungFixedProg laterRungLen treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsShapes towerRowsMatrix)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerProg (towerProgRho towerProgPoints)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerCoins (towerCoinsU)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstFold (firstFoldOfView firstFoldModel)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXW1 (zkdxw_ideal_getD zkdxw_ideal_length zkdxw_ideal_canon)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt1
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (decodeChIdx)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape (decodeChIdx_lt)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (decodeChIdx_length)

/-! ## The two named lower producer inputs (per tower kind) -/

/-- Joint head input: the first rung's output data matrix is the tail input `D2`. -/
def ZkdxLaterHeadOpenJ (c1 : Committed) (D2 : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K) : Prop :=
  towerRowsMatrix jJointW2Shp.rows jJointW2Shp.width c1.source.data = D2

/-- Joint batch input: the first outgoing batch weights are canonical, of full size, and read as
the retained W2 weight matrix. -/
def ZkdxLaterBatchOpenJ (b2 : Batch) (jd : JointTowerDraws) : Prop :=
  b2.weights.length = jJointW2Shp.rows * jJointW2Shp.width ∧ (∀ w ∈ b2.weights, w.Canon) ∧
    towerRowsMatrix jJointW2Shp.rows jJointW2Shp.width b2.weights = (jointW2 jd).P.w

/-- Block head input: the first rung's output data matrix is the tail input `D2`. -/
def ZkdxLaterHeadOpenB (c1 : Committed) (D2 : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K) : Prop :=
  towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.width c1.source.data = D2

/-- Block batch input: the first outgoing batch weights are canonical, of full size, and read as
the retained W2 weight matrix. -/
def ZkdxLaterBatchOpenB (b2 : Batch) (bd : BlkTowerDraws) : Prop :=
  b2.weights.length = jBlockW2Shp.rows * jBlockW2Shp.width ∧ (∀ w ∈ b2.weights, w.Canon) ∧
    towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.width b2.weights = (blkW2 bd).P.w

/-! ## Word helpers -/

theorem zkdxPkt_chal (d : Dig) : ofK shdP_U shdP_hbij ((challengeFp2Of d).toK shdP_U) = challengeFp2Of d :=
  ZK60.Lib.SegmentRun.JTowerSound.LaterExec.ofK_toK shdP_U shdP_hU shdP_hbij _ (canon_challengeFp2Of d)

/-- Row-major canonical words of a matrix read back as the matrix. -/
theorem zkdxPkt_rows_ideal {r w : ℕ} (M : Fin r → Fin w → shdP_K) :
    towerRowsMatrix r w (idealExtWords (fun j : Fin (r * w) =>
      M (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) = M := by
  funext i j
  unfold towerRowsMatrix
  have hlt : i.val * w + j.val < r * w := by
    have h1 : i.val * w + j.val < (i.val + 1) * w := by rw [Nat.succ_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ i.isLt)
  rw [zkdxw_ideal_getD _ _ hlt, toK_ofK]
  have he : finProdFinEquiv.symm (⟨i.val * w + j.val, hlt⟩ : Fin (r * w)) = (i, j) := by
    rw [Equiv.symm_apply_eq]
    ext
    rw [finProdFinEquiv_apply_val]
    dsimp only
    ring
  rw [he]

/-- The public fold points of a later rung are the canonical words of its reader's challenges. -/
theorem zkdxPkt_points (u : ℕ → Dig) (b n : ℕ) :
    towerProgPoints u b n = idealExtWords (fun i : Fin n => towerProgRho u b i) := by
  unfold towerProgPoints idealExtWords towerProgRho
  exact congrArg List.ofFn (funext fun i => (zkdxPkt_chal _).symm)

/-- A decoded index list read through the parameter library's position reader. -/
theorem zkdxPkt_idxFin (k n : ℕ) (ds : List Dig) (hds : ds.length = (n + 3) / 4) (t : Fin n) :
    (ZkSDRead.idxFin (decodeChIdx (2 ^ k) n ds) n k t).val = (decodeChIdx (2 ^ k) n ds).getD t.val 0 := by
  have hl := decodeChIdx_length (2 ^ k) n ds hds
  apply ZkSDRead.idxFin_val
  rw [List.getD_eq_getElem _ _ (by rw [hl]; exact t.isLt)]
  exact decodeChIdx_lt k n ds _ (List.getElem_mem _)

section Cores

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

theorem zkdxPkt_mem_jw2 : jJointW2Shp ∈ towerRowsShapes := by
  simp only [towerRowsShapes, List.mem_cons]; tauto

theorem zkdxPkt_mem_jw3 : jJointW3Shp ∈ towerRowsShapes := by
  simp only [towerRowsShapes, List.mem_cons]; tauto

theorem zkdxPkt_jidx (b : ℕ) : b + ZkSDRead.laterIdxOff jJointW2Shp (.inr .jointW3) =
    zkdxPktIdxPos ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) b := by
  unfold ZkSDRead.laterIdxOff zkdxPktIdxPos
  dsimp only
  omega

theorem zkdxPkt_jdraw (b : ℕ) : b + ZkSDRead.laterDrawOff jJointW2Shp (.inr .jointW3) =
    zkdxPktDrawPos ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) b := by
  unfold ZkSDRead.laterDrawOff ZkSDRead.laterIdxOff zkdxPktDrawPos zkdxPktIdxPos
  dsimp only
  omega

/-- **The joint tower's two ORIGINAL later FoldP packets** over an abstract first output `c1`, any
batch `b2`, the tail chain `astJointTail jd` and its coins `z`: W2 -> W3 at `base2` is the tail
view's first packet, W3 -> W4 at `base3` its second, with W3's incoming weights the ORIGINAL W2
rung's output batch. Inputs: the first output's source facts (validity, U, pads, openings), the
reader positions of `jd`, and the two named producer inputs. -/
theorem zkdxPktJointCore {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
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
    r2.1.fold = firstFoldOfView ((astJointTail jd).view D2 z).1 ∧
      r3.1.fold = firstFoldOfView ((astJointTail jd).view D2 z).2.1 := by
  dsimp only
  have ht := ZkSDXSites.zkdxJointTail hL cs (astJointTail jd) z orig fill1 coins hc (.inr .jointW3) (.inr .jointW4)
    c1 b2 hok hu H u base2
  dsimp only at ht
  obtain ⟨⟨hok3, hu3, hM3, -⟩, -⟩ := ht
  unfold sourceRowsOk at hok hok3
  obtain ⟨hd2, hp2⟩ := SolB1DTowerArrays.towerArray_row_facts jJointW2Shp c1.source jJointW2Shp.maskWords hok
  have hU2 : c1.source.u.take jJointW2Shp.maskWords = idealExtWords (headLaterCoins (astJointTail jd) z).2.1 := by
    rw [hu, show jJointW2Shp.maskWords = 2 * jJointW2Shp.rowVars + 1 by decide]
    exact SolB1DTowerCoins.towerCoins_u_prefix _ _
  refine ⟨?_, ?_⟩
  · refine (zkdxPkt_fold hL cs .jointOpen 21 jJointW2Shp jJointW3Shp zkdxPkt_mem_jw2 (.inr .jointW3) c1 b2
      coins.secondSwitch ⟨hB.1, hB.2.1⟩ hd2 _ _ hB.2.2 hH _ hU2 H u base2).trans ?_
    show _ = firstFoldModel (jointW2 jd).P.w D2 jd.w2.eps jd.w2.rho (headLaterCoins (astJointTail jd) z).2.1
    rw [hw2]
    rfl
  · -- W3's incoming weights: the ORIGINAL W2 rung's output batch, read at the retained W3 matrix.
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
    have hc3 : (((laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) c1 b2
        coins.secondSwitch).res H u base2).2.2.weights.length = jJointW3Shp.rows * jJointW3Shp.width ∧
        ∀ x ∈ ((laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) c1 b2
          coins.secondSwitch).res H u base2).2.2.weights, x.Canon) := by
      rw [hW3]
      exact ⟨zkdxw_ideal_length _, zkdxw_ideal_canon _⟩
    have hC3 := (congrArg (towerRowsMatrix jJointW3Shp.rows jJointW3Shp.width) hW3).trans
      (zkdxPkt_rows_ideal (r := jJointW3Shp.rows) (w := jJointW3Shp.width) (jointW3 jd).P.w)
    obtain ⟨hd3, -⟩ := SolB1DTowerArrays.towerArray_row_facts jJointW3Shp _ jJointW3Shp.maskWords hok3
    have eL : ZkSDXRung.zkdxW jJointW2Shp u (base2 + 6) = (jointW2 jd).P.L := by
      funext i
      show _ = rowEqWeight ZK60.J.w2.foldRounds jd.w2.rho (rowBits ZK60.J.w2.foldRounds i.val)
      rw [hw2]
      rfl
    unfold ZkdxLaterHeadOpenJ at hH
    rw [hH, hpad, eL] at hM3
    have hU3 : (((laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) c1 b2
        coins.secondSwitch).res H u base2).2.1.source.u).take jJointW3Shp.maskWords =
        idealExtWords (tailW3Coins (astJointTail jd) z).2.1 := by
      rw [hu3, show jJointW3Shp.maskWords = 2 * jJointW3Shp.rowVars + 1 by decide]
      exact SolB1DTowerCoins.towerCoins_u_prefix _ _
    refine (zkdxPkt_fold hL cs .jointOpen 21 jJointW3Shp jJointW4Shp zkdxPkt_mem_jw3 (.inr .jointW4) _ _
      coins.thirdSwitch hc3 hd3 _ _ hC3 hM3 _ hU3 H u _).trans ?_
    show _ = firstFoldModel (jointW3 jd).P.w (fun i j => carryCells (jointW2 jd).P D2
      (headLaterCoins (astJointTail jd) z) (IdealFullTowerDrawsBridge.tailW2Fill (astJointTail jd) z)
      ((jointW2 jd).e (i, j))) jd.w3.eps jd.w3.rho (tailW3Coins (astJointTail jd) z).2.1
    rw [hw3]
    rfl

theorem zkdxPkt_mem_bw2 : jBlockW2Shp ∈ towerRowsShapes := by
  simp only [towerRowsShapes, List.mem_cons]; tauto

theorem zkdxPkt_mem_bw3 : jBlockW3Shp ∈ towerRowsShapes := by
  simp only [towerRowsShapes, List.mem_cons]; tauto

theorem zkdxPkt_bidx (k : Fin ZK60.J.blocks) (b : ℕ) : b + ZkSDRead.laterIdxOff jBlockW2Shp (.inr (.blkW3 k)) =
    zkdxPktIdxPos ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) b := by
  unfold ZkSDRead.laterIdxOff zkdxPktIdxPos
  dsimp only
  omega

theorem zkdxPkt_bdraw (k : Fin ZK60.J.blocks) (b : ℕ) : b + ZkSDRead.laterDrawOff jBlockW2Shp (.inr (.blkW3 k)) =
    zkdxPktDrawPos ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) b := by
  unfold ZkSDRead.laterDrawOff ZkSDRead.laterIdxOff zkdxPktDrawPos zkdxPktIdxPos
  dsimp only
  omega

/-- **Every block tower's two ORIGINAL later FoldP packets** over an abstract first output `c1`, any
batch `b2`, the tail chain `astBlkTail bd` and its coins `z`: W2 -> W3 at `base2` is the tail
view's first packet, W3 -> W4 at `base3` its second, with W3's incoming weights the ORIGINAL W2
rung's output batch. Inputs: the first output's source facts (validity, U, pads, openings), the
reader positions of `bd`, and the two named producer inputs. -/
theorem zkdxPktBlockCore {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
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
    r2.1.fold = firstFoldOfView ((astBlkTail bd).view D2 z).1 ∧
      r3.1.fold = firstFoldOfView ((astBlkTail bd).view D2 z).2.1 := by
  dsimp only
  have ht := ZkSDXSites.zkdxBlockTail hL cs (astBlkTail bd) z orig fill1 coins hc (.inr (.blkW3 k)) (.inr (.blkW4 k))
    c1 b2 hok hu H u base2
  dsimp only at ht
  obtain ⟨⟨hok3, hu3, hM3, -⟩, -⟩ := ht
  unfold sourceRowsOk at hok hok3
  obtain ⟨hd2, hp2⟩ := SolB1DTowerArrays.towerArray_row_facts jBlockW2Shp c1.source jBlockW2Shp.maskWords hok
  have hU2 : c1.source.u.take jBlockW2Shp.maskWords = idealExtWords (headLaterCoins (astBlkTail bd) z).2.1 := by
    rw [hu, show jBlockW2Shp.maskWords = 2 * jBlockW2Shp.rowVars + 1 by decide]
    exact SolB1DTowerCoins.towerCoins_u_prefix _ _
  refine ⟨?_, ?_⟩
  · refine (zkdxPkt_fold hL cs .blkOpen 21 jBlockW2Shp jBlockW3Shp zkdxPkt_mem_bw2 (.inr (.blkW3 k)) c1 b2
      coins.secondSwitch ⟨hB.1, hB.2.1⟩ hd2 _ _ hB.2.2 hH _ hU2 H u base2).trans ?_
    show _ = firstFoldModel (blkW2 bd).P.w D2 bd.w2.eps bd.w2.rho (headLaterCoins (astBlkTail bd) z).2.1
    rw [hw2]
    rfl
  · -- W3's incoming weights: the ORIGINAL W2 rung's output batch, read at the retained W3 matrix.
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
        zkdxPkt_bdraw, zkdxPkt_bidx]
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
      rw [zkdxPkt_chal, zkdxPkt_bdraw]
    have eEps : challengeFp2Of (u (base2 + 5)) = ofK shdP_U shdP_hbij bd.w2.eps := by
      rw [hw2]
      exact (zkdxPkt_chal _).symm
    rw [ePairs, eCf, ePt, eSig, eEps] at hout
    have hW3 := hout.trans (ZkSDXW2.zkdxw_ast_block_w2 bd).2.2.2.2.2
    have hc3 : (((laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 b2
        coins.secondSwitch).res H u base2).2.2.weights.length = jBlockW3Shp.rows * jBlockW3Shp.width ∧
        ∀ x ∈ ((laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 b2
          coins.secondSwitch).res H u base2).2.2.weights, x.Canon) := by
      rw [hW3]
      exact ⟨zkdxw_ideal_length _, zkdxw_ideal_canon _⟩
    have hC3 := (congrArg (towerRowsMatrix jBlockW3Shp.rows jBlockW3Shp.width) hW3).trans
      (zkdxPkt_rows_ideal (r := jBlockW3Shp.rows) (w := jBlockW3Shp.width) (blkW3 bd).P.w)
    obtain ⟨hd3, -⟩ := SolB1DTowerArrays.towerArray_row_facts jBlockW3Shp _ jBlockW3Shp.maskWords hok3
    have eL : ZkSDXRung.zkdxW jBlockW2Shp u (base2 + 6) = (blkW2 bd).P.L := by
      funext i
      show _ = rowEqWeight w2V2.foldRounds bd.w2.rho (rowBits w2V2.foldRounds i.val)
      rw [hw2]
      rfl
    unfold ZkdxLaterHeadOpenB at hH
    rw [hH, hpad, eL] at hM3
    have hU3 : (((laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 b2
        coins.secondSwitch).res H u base2).2.1.source.u).take jBlockW3Shp.maskWords =
        idealExtWords (tailW3Coins (astBlkTail bd) z).2.1 := by
      rw [hu3, show jBlockW3Shp.maskWords = 2 * jBlockW3Shp.rowVars + 1 by decide]
      exact SolB1DTowerCoins.towerCoins_u_prefix _ _
    refine (zkdxPkt_fold hL cs .blkOpen 21 jBlockW3Shp jBlockW4Shp zkdxPkt_mem_bw3 (.inr (.blkW4 k)) _ _
      coins.thirdSwitch hc3 hd3 _ _ hC3 hM3 _ hU3 H u _).trans ?_
    show _ = firstFoldModel (blkW3 bd).P.w (fun i j => carryCells (blkW2 bd).P D2
      (headLaterCoins (astBlkTail bd) z) (IdealFullTowerDrawsBridge.tailW2Fill (astBlkTail bd) z)
      ((blkW2 bd).e (i, j))) bd.w3.eps bd.w3.rho (tailW3Coins (astBlkTail bd) z).2.1
    rw [hw3]
    rfl

end Cores

/-! ## The named batch inputs are satisfiable: the retained W2 matrix's row-major words -/

/-- The row-major canonical words of the retained joint W2 weight matrix, as a batch. -/
noncomputable def zkdxPktIdealBatchJ (jd : JointTowerDraws) : Batch :=
  ⟨jJointW2Shp.rows, jJointW2Shp.width, idealExtWords (fun j : Fin (jJointW2Shp.rows * jJointW2Shp.width) =>
    (jointW2 jd).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2), Fp2.zero, ⟨zeroDig, 0, none⟩, true⟩

/-- The row-major canonical words of a retained block W2 weight matrix, as a batch. -/
noncomputable def zkdxPktIdealBatchB (bd : BlkTowerDraws) : Batch :=
  ⟨jBlockW2Shp.rows, jBlockW2Shp.width, idealExtWords (fun j : Fin (jBlockW2Shp.rows * jBlockW2Shp.width) =>
    (blkW2 bd).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2), Fp2.zero, ⟨zeroDig, 0, none⟩, true⟩

theorem zkdxPkt_batchJ_ok (jd : JointTowerDraws) : ZkdxLaterBatchOpenJ (zkdxPktIdealBatchJ jd) jd := by
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [zkdxPktIdealBatchJ]
  · exact zkdxw_ideal_length _
  · exact zkdxw_ideal_canon _
  · exact zkdxPkt_rows_ideal (r := jJointW2Shp.rows) (w := jJointW2Shp.width) (jointW2 jd).P.w

theorem zkdxPkt_batchB_ok (bd : BlkTowerDraws) : ZkdxLaterBatchOpenB (zkdxPktIdealBatchB bd) bd := by
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [zkdxPktIdealBatchB]
  · exact zkdxw_ideal_length _
  · exact zkdxw_ideal_canon _
  · exact zkdxPkt_rows_ideal (r := jBlockW2Shp.rows) (w := jBlockW2Shp.width) (blkW2 bd).P.w

/-- Zero typed block draws, unit incoming weights. -/
noncomputable def zkdxPktNvBlk : BlkTowerDraws :=
  ⟨⟨0, fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos _⟩, 0, fun _ => 0, fun _ => 0⟩,
    ⟨0, fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos _⟩, 0, fun _ => 0, fun _ => 0⟩,
    ⟨0, fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos _⟩, 0, fun _ => 0, fun _ => 0⟩,
    fun _ _ => 1, fun _ => 1, 1, fun _ => ⟨0, Nat.two_pow_pos _⟩⟩

/-- Component fixture: the named joint batch input holds at the retained matrix's own words. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Batch
  premises b := b = zkdxPktIdealBatchJ ZkSDXW3.zkdxwNvJoint
  honestAccepts b := ZkdxLaterBatchOpenJ b ZkSDXW3.zkdxwNvJoint ∧
    ZkdxLaterBatchOpenB (zkdxPktIdealBatchB zkdxPktNvBlk) zkdxPktNvBlk

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zkdxPktIdealBatchJ ZkSDXW3.zkdxwNvJoint, rfl, zkdxPkt_batchJ_ok _, zkdxPkt_batchB_ok _⟩

/-- Failure control: an empty weight list is refused by the named batch input. -/
theorem nonVacuity_discriminates :
    ¬ nonVacuitySpec.honestAccepts ⟨jJointW2Shp.rows, jJointW2Shp.width, [], Fp2.zero, ⟨zeroDig, 0, none⟩, true⟩ := by
  rintro ⟨⟨hl, -, -⟩, -⟩
  exact absurd hl (by decide)

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt2
