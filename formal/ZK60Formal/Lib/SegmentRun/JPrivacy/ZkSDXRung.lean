/-
Later tower rungs: the original fixed-answer later-rung program returns the original
switchPack source, valid at the next shape, with its exact fresh U, carried data matrix and
fresh pad matrix. Generic over the rung's committed input, batch and coins.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXRung

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState maskCubeSum)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows sourceRowsOk switchPack SwitchCoins)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords idealSwitchCoins jJointSrcShp jJointW2Shp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (idealBaseSwitchCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerPack
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays (towerArrayNext towerArrayFold towerArray_row_facts)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerCoins (towerCoinsU)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsMatrix)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerProg (towerProgRho)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (foldRoundsFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape (laterRungFixedProg_ptLen baseLineFixedProg_ptLen)

/-- Public row weights of a fixed-answer fold of shape `old` whose challenges start at point `fb`. -/
noncomputable def zkdxW (old : Shp) (v : ℕ → Dig) (fb : ℕ) : Fin old.rows → shdP_K :=
  fun i => rowEqWeight old.rowVars (towerProgRho v fb)
    (ZK60.Lib.SegmentRun.JTowerSound.LaterWeights.rowBits old.rowVars i.val)

/-- Post-condition of one MASKED switch (`old -> next`), on the returned next source `nx`,
with the preceding source `prev`, its U / U-pad slices, the filler and the fresh next-rung coins. -/
def zkdxMaskedPost (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackMasked) (prev : SourceRows)
    (U : Fin (2 * old.rowVars + 1) → shdP_K) (UP : Fin old.pads → shdP_K) (fill : Fin fl → shdP_K)
    (fresh : LaterCoins shdP_K next.rows next.pads next.rowVars) (v : ℕ → Dig) (fb : ℕ)
    (nx : SourceRows) : Prop :=
  sourceRowsOk next nx = true ∧ nx.u = towerCoinsU fresh ∧
    towerRowsMatrix next.rows next.width nx.data = (fun i j =>
      towerPackCells (zkdxW old v fb) (towerRowsMatrix old.rows old.width prev.data)
        (towerRowsMatrix old.rows old.pads prev.pads) U UP fill
        (AstParams.matrixLayout (towerPack_capacity old next fl (Or.inl hs)) (i,j))) ∧
    towerRowsMatrix next.rows next.pads nx.pads = fresh.1

/-- Post-condition of one BASE (unmasked) switch (`old -> next`): no fresh U, and the single
BASE source pad row is the BASE coins' `.2.2` slice. -/
def zkdxBasePost (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackBase) (prev : SourceRows)
    (U : Fin (2 * old.rowVars + 1) → shdP_K) (UP : Fin old.pads → shdP_K) (fill : Fin fl → shdP_K)
    (fresh : BaseCoins shdP_K next.width next.pads) (v : ℕ → Dig) (fb : ℕ)
    (nx : SourceRows) : Prop :=
  sourceRowsOk next nx = true ∧ nx.u = [] ∧
    towerRowsMatrix next.rows next.width nx.data = (fun i j =>
      towerPackCells (zkdxW old v fb) (towerRowsMatrix old.rows old.width prev.data)
        (towerRowsMatrix old.rows old.pads prev.pads) U UP fill
        (AstParams.matrixLayout (towerPack_capacity old next fl (Or.inr hs)) (i,j))) ∧
    towerRowsMatrix 1 next.pads nx.pads = (fun _ => fresh.2.2)

/-- The original masked switch after the SAME fixed-answer fold, from ANY source valid at `old`
whose U field is a U vector followed by its U pads. -/
theorem zkdxMaskedNextF {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackMasked)
    (coeff : List Fp2) (rows : SourceRows)
    (hd : rows.data.length = old.rows * old.width ∧ ∀ x ∈ rows.data, x.Canon)
    (hp : rows.pads.length = old.rows * old.pads ∧ ∀ x ∈ rows.pads, x.Canon)
    (U : Fin (2 * old.rowVars + 1) → shdP_K) (UP : Fin old.pads → shdP_K)
    (hu : rows.u = idealExtWords U ++ idealExtWords UP)
    (fill : Fin fl → shdP_K) (fresh : LaterCoins shdP_K next.rows next.pads next.rowVars) (salts : ℕ → Dig)
    (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    zkdxMaskedPost old next fl hs rows U UP fill fresh v base
      (towerArrayNext hL tk old next coeff rows (idealSwitchCoins fill fresh salts) eps sum tr H v base) := by
  have hm := (towerPack_masked_geometry old next fl hs).2.2.2.2
  obtain ⟨data,pads,u⟩ := rows
  dsimp only at hu hd hp
  subst hu
  have hut : (idealExtWords U ++ idealExtWords UP).take old.maskWords = idealExtWords U := by
    rw [hm]
    exact SolB1DTowerCoins.towerCoins_u_prefix U UP
  obtain ⟨rs,hk,hM,hP,_,hv⟩ := towerPack_masked_model hL tk old next fl hs coeff data pads hd hp
    U UP fill fresh salts eps sum tr H v base
  have hf := towerPack_result_fields old next _ _ _ rs hk
  have he : towerArrayNext hL tk old next coeff ⟨data,pads,idealExtWords U ++ idealExtWords UP⟩
      (idealSwitchCoins fill fresh salts) eps sum tr H v base = rs := by
    unfold towerArrayNext towerArrayFold
    dsimp only
    rw [hut,hk]
    rfl
  rw [he]
  exact ⟨hv,hf.2.2.1,hM,hP⟩

/-- The same masked switch from ANY source passing the original `sourceRowsOk` at `old`. -/
theorem zkdxMaskedNext {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackMasked)
    (coeff : List Fp2) (rows : SourceRows) (hok : sourceRowsOk old rows = true)
    (U : Fin (2 * old.rowVars + 1) → shdP_K) (UP : Fin old.pads → shdP_K)
    (hu : rows.u = idealExtWords U ++ idealExtWords UP)
    (fill : Fin fl → shdP_K) (fresh : LaterCoins shdP_K next.rows next.pads next.rowVars) (salts : ℕ → Dig)
    (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    zkdxMaskedPost old next fl hs rows U UP fill fresh v base
      (towerArrayNext hL tk old next coeff rows (idealSwitchCoins fill fresh salts) eps sum tr H v base) := by
  unfold sourceRowsOk at hok
  obtain ⟨hd,hp⟩ := towerArray_row_facts old rows old.maskWords hok
  exact zkdxMaskedNextF hL tk old next fl hs coeff rows hd hp U UP hu fill fresh salts eps sum tr H v base

/-- The original BASE switch after the SAME fixed-answer fold, from ANY source valid at `old`. -/
theorem zkdxBaseNext {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackBase)
    (coeff : List Fp2) (rows : SourceRows) (hok : sourceRowsOk old rows = true)
    (U : Fin (2 * old.rowVars + 1) → shdP_K) (UP : Fin old.pads → shdP_K)
    (hu : rows.u = idealExtWords U ++ idealExtWords UP)
    (fill : Fin fl → shdP_K) (fresh : BaseCoins shdP_K next.width next.pads) (salts : ℕ → Dig)
    (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    zkdxBasePost old next fl hs rows U UP fill fresh v base
      (towerArrayNext hL tk old next coeff rows (idealBaseSwitchCoins fill fresh salts) eps sum tr H v base) := by
  unfold sourceRowsOk at hok
  obtain ⟨hd,hp⟩ := towerArray_row_facts old rows old.maskWords hok
  have hm := (towerPack_base_geometry old next fl hs).2.2.2.2
  obtain ⟨data,pads,u⟩ := rows
  dsimp only at hu hd hp
  subst hu
  have hut : (idealExtWords U ++ idealExtWords UP).take old.maskWords = idealExtWords U := by
    rw [hm]
    exact SolB1DTowerCoins.towerCoins_u_prefix U UP
  obtain ⟨rs,hk,hM,hP,hu0,hv⟩ := towerPack_base_model hL tk old next fl hs coeff data pads hd hp
    U UP fill fresh salts eps sum tr H v base
  have he : towerArrayNext hL tk old next coeff ⟨data,pads,idealExtWords U ++ idealExtWords UP⟩
      (idealBaseSwitchCoins fill fresh salts) eps sum tr H v base = rs := by
    unfold towerArrayNext towerArrayFold
    dsimp only
    rw [hut,hk]
    rfl
  rw [he]
  exact ⟨hv,hu0,hM,hP⟩

section Later

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- The ORIGINAL later-rung program's next source is the fixed-answer fold / switch wrapper at the
rung's fold point `base + 6`, for some epsilon, running sum and transcript. -/
theorem zkdxLaterProj {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (old next : Shp) (tid : JTreeId) (data : Committed)
    (batch : Batch) (coins : SwitchCoins) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ∃ (eps sum : Fp2) (tr : Tr),
      ((B1TowerSuffix.laterRungFixedProg L hL cs tk nttLog ⟨old,next⟩ tid data batch coins).res H v base).2.1.source =
        towerArrayNext hL tk old next batch.weights data.source coins eps sum tr H v (base + 6) := by
  refine ⟨?e,?s,?t,?h⟩
  case h =>
    unfold towerArrayNext towerArrayFold
    exact towerPack_later_source hL cs tk nttLog ⟨old,next⟩ tid data batch coins H v base

/-- ONE masked later rung (W2 -> W3 kind) of the ORIGINAL program, for ANY committed input valid at
`old` with U field `U ++ UP`, ANY batch, tree id, answer vector and point offset. -/
theorem zkdxLaterMasked {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackMasked)
    (tid : JTreeId) (data : Committed) (batch : Batch) (hok : sourceRowsOk old data.source = true)
    (U : Fin (2 * old.rowVars + 1) → shdP_K) (UP : Fin old.pads → shdP_K)
    (hu : data.source.u = idealExtWords U ++ idealExtWords UP)
    (fill : Fin fl → shdP_K) (fresh : LaterCoins shdP_K next.rows next.pads next.rowVars) (salts : ℕ → Dig)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    zkdxMaskedPost old next fl hs data.source U UP fill fresh v (base + 6)
      ((B1TowerSuffix.laterRungFixedProg L hL cs tk nttLog ⟨old,next⟩ tid data batch
        (idealSwitchCoins fill fresh salts)).res H v base).2.1.source := by
  obtain ⟨E,S,TR,he⟩ := zkdxLaterProj hL cs tk nttLog old next tid data batch
    (idealSwitchCoins fill fresh salts) H v base
  rw [he]
  exact zkdxMaskedNext hL tk old next fl hs batch.weights data.source hok U UP hu fill fresh salts
    E S TR H v (base + 6)

/-- ONE BASE later rung (W3 -> W4 kind) of the ORIGINAL program, for ANY committed input valid at
`old` with U field `U ++ UP`, ANY batch, tree id, answer vector and point offset. -/
theorem zkdxLaterBase {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackBase)
    (tid : JTreeId) (data : Committed) (batch : Batch) (hok : sourceRowsOk old data.source = true)
    (U : Fin (2 * old.rowVars + 1) → shdP_K) (UP : Fin old.pads → shdP_K)
    (hu : data.source.u = idealExtWords U ++ idealExtWords UP)
    (fill : Fin fl → shdP_K) (fresh : BaseCoins shdP_K next.width next.pads) (salts : ℕ → Dig)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    zkdxBasePost old next fl hs data.source U UP fill fresh v (base + 6)
      ((B1TowerSuffix.laterRungFixedProg L hL cs tk nttLog ⟨old,next⟩ tid data batch
        (idealBaseSwitchCoins fill fresh salts)).res H v base).2.1.source := by
  obtain ⟨E,S,TR,he⟩ := zkdxLaterProj hL cs tk nttLog old next tid data batch
    (idealBaseSwitchCoins fill fresh salts) H v base
  rw [he]
  exact zkdxBaseNext hL tk old next fl hs batch.weights data.source hok U UP hu fill fresh salts
    E S TR H v (base + 6)

/-- Generic address of the ORIGINAL suffix: its W2 -> W3 rung runs at `base2`, its W3 -> W4 rung
at `base2 + laterRungLen <w2,w3> tidW3` on the first rung's outputs, and its BASE line after both. -/
theorem zkdxSuffixAddress {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (G : LaterGeo) (tidW3 tidW4 tidMask : JTreeId)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) (H : QB L → Dig) (v : ℕ → Dig) (base2 : ℕ) :
    (B1TowerSuffix.suffixFixedProg L hL cs tk nttLog G tidW3 tidW4 tidMask w2 b2 coins).res H v base2 =
      let r2 := (B1TowerSuffix.laterRungFixedProg L hL cs tk nttLog ⟨G.w2,G.w3⟩ tidW3 w2 b2
        coins.secondSwitch).res H v base2
      let base3 := base2 + B1TowerSuffix.laterRungLen ⟨G.w2,G.w3⟩ tidW3
      let r3 := (B1TowerSuffix.laterRungFixedProg L hL cs tk nttLog ⟨G.w3,G.w4⟩ tidW4 r2.2.1 r2.2.2
        coins.thirdSwitch).res H v base3
      let r4 := (B1TowerSuffix.baseLineFixedProg L hL cs tk G.w4 tidMask r3.2.1 r3.2.2 coins.base).res H v
        (base3 + B1TowerSuffix.laterRungLen ⟨G.w3,G.w4⟩ tidW4)
      (⟨r2.1,r3.1,r4.1⟩,r4.2) := by
  unfold B1TowerSuffix.suffixFixedProg
  rw [PProg.res_andThen H v _ _ _ base2 (laterRungFixedProg_ptLen L hL cs tk nttLog _ tidW3 _ _ _)]
  rw [PProg.res_andThen H v _ _ _ _ (laterRungFixedProg_ptLen L hL cs tk nttLog _ tidW4 _ _ _)]
  rw [PProg.res_andThen H v _ _ _ _ (baseLineFixedProg_ptLen L hL cs tk _ tidMask _ _ _)]
  rfl

end Later

/-- Component fixture (not the final honest-S witness, which is reused unchanged): the ORIGINAL
masked packer at the actual joint src -> W2 transition returns a valid next source whose U field is
EXACTLY `towerCoinsU` of its fresh coins, the U conclusion of `zkdxMaskedPost`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises changed := changed = false
  honestAccepts changed := ∃ rows : SourceRows,
    switchPack jJointSrcShp jJointW2Shp towerPackFixtureState towerPackFixtureU
      (towerPackFixtureCoins changed) = some rows ∧
      rows.u = towerCoinsU towerPackFixtureFresh ∧ sourceRowsOk jJointW2Shp rows = true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨changed,hch,rows,hk,_,hok⟩ := SolB1DTowerPack.nonVacuity
  change changed = false at hch
  subst changed
  refine ⟨false,rfl,rows,hk,?_,hok⟩
  have hf := (towerPack_result_fields _ _ _ _ _ rows hk).2.2.1
  rw [hf]
  unfold towerPackFixtureCoins
  dsimp only [Bool.false_eq_true,ite_false]
  rfl

/-- Failure control: dropping ONLY the final fresh filler word leaves no packed source at all. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts true := by
  rintro ⟨rows,hk,_,_⟩
  rw [towerPack_fixture_reject] at hk
  cases hk

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXRung
