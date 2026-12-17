/-
Original installed tower switch packing after fixed-answer row folds.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTowerCoins

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerPack

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape
  (commitTowerTreeFixedProg_ptLen chIdxFixedProg_ptLen drawsFixedProg_ptLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes (foldRoundsFixedProg_ptLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SwitchCoins)
open private trAbsOpsFixedProg_pad_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerShape
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState maskCubeSum)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows switchPack)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
  (idealExtWords idealSwitchCoins carryVec jJointSrcShp jJointW2Shp jBlockSrcShp jBlockW2Shp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
  (idealBaseSwitchCoins jJointW3Shp jJointW4Shp jBlockW3Shp jBlockW4Shp)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows
  (towerRowsShapes towerRows_geometry towerRowsMatrix towerRowsTable towerRowsPadTable towerRows_padded_native towerRows_pads_native)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerProg
  (towerProgPoints towerProgRho towerProgPoints_getD towerProg_arrays towerProg_widths towerProg_tabFold_congr)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerFold
  (towerFoldWords towerFold_foldl_words towerFold_embedded_row)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (foldRoundsFixedProg)
open private switch_ok idealExtWords_canon idealExtWords_len from ZK60Formal.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
open private switch_w3_ok switch_w4_ok from ZK60Formal.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge

/-- The FOUR actual masked transitions of the installed joint and block towers. -/
def towerPackMasked : List (Shp × Shp × ℕ) :=
  [(jJointSrcShp,jJointW2Shp,15823),(jJointW2Shp,jJointW3Shp,771),
    (jBlockSrcShp,jBlockW2Shp,32203),(jBlockW2Shp,jBlockW3Shp,735)]

/-- The TWO actual unmasked BASE transitions. -/
def towerPackBase : List (Shp × Shp × ℕ) :=
  [(jJointW3Shp,jJointW4Shp,773),(jBlockW3Shp,jBlockW4Shp,771)]

/-- Every installed switch begins at one of the already-verified original fold shapes. -/
theorem towerPack_old_shape (old next : Shp) (fl : ℕ)
    (hs : (old,next,fl) ∈ towerPackMasked ∨ (old,next,fl) ∈ towerPackBase) : old ∈ towerRowsShapes := by
  rcases hs with hs | hs
  · simp only [towerPackMasked,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with h | h | h | h <;> cases h <;> simp only [towerRowsShapes,List.mem_cons,List.not_mem_nil,or_false] <;> tauto
  · simp only [towerPackBase,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with h | h <;> cases h <;> simp only [towerRowsShapes,List.mem_cons,List.not_mem_nil,or_false] <;> tauto

/-- All numeric native masked-switch guards, including the last occupied row, at actual geometries. -/
theorem towerPack_masked_geometry (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackMasked) :
    (next.role = .w2 ∨ next.role = .w3) ∧
    (2 ≤ next.width ∧ 0 < next.rows ∧ 0 < next.checks ∧ next.checks ≤ next.pads ∧
      next.pads ≤ next.width ∧ next.codeLog ≤ 32 ∧ next.width + next.pads + 2 ≤ 2 ^ next.codeLog ∧
      isPow2 next.width = true ∧ 2 * next.rowVars + 1 = 1 + 2 * rowVars next.rows) ∧
    old.width + old.pads + (old.maskWords + old.pads) + fl = next.rows * next.width ∧
    (next.rows - 1) * next.width < old.width + old.pads + (old.maskWords + old.pads) ∧
    old.maskWords = 2 * old.rowVars + 1 := by
  simp only [towerPackMasked,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with h | h | h | h <;> cases h <;> decide +kernel

/-- Original masked switchPack is total on its SAME three carried field arrays and finite native coins. -/
theorem towerPack_masked_fields (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackMasked)
    (st : RoundState) (D : Fin old.width → shdP_K) (P : Fin old.pads → shdP_K)
    (U : Fin (2 * old.rowVars + 1) → shdP_K) (UP : Fin old.pads → shdP_K)
    (fill : Fin fl → shdP_K) (fresh : LaterCoins shdP_K next.rows next.pads next.rowVars)
    (salts : ℕ → Dig) (hd : st.data = idealExtWords D) (hp : st.pads = idealExtWords P) :
    let u := idealExtWords U ++ idealExtWords UP
    let coins := idealSwitchCoins fill fresh salts
    switchPack old next st u coins = some ⟨carryVec st u ++ idealExtWords fill,coins.freshPads,coins.freshU⟩ := by
  intro u coins
  obtain ⟨hrole,hgeo,hcap,hlast,hmask⟩ := towerPack_masked_geometry old next fl hs
  have hdlen : st.data.length = old.width := by rw [hd,idealExtWords_len]
  have hplen : st.pads.length = old.pads := by rw [hp,idealExtWords_len]
  have hulen : u.length = old.maskWords + old.pads := by
    change (idealExtWords U ++ idealExtWords UP).length = _
    rw [List.length_append,idealExtWords_len,idealExtWords_len,hmask]
  have hcan : (carryVec st u).all canon = true := by
    change (st.data ++ st.pads ++ (idealExtWords U ++ idealExtWords UP)).all canon = true
    rw [hd,hp]
    simp only [List.all_append,idealExtWords_canon,Bool.and_self]
  rcases next with ⟨role,r,w,Q,q,code⟩
  rcases hrole with rfl | rfl
  · exact switch_ok old st u fill fresh salts hgeo hcap hlast hdlen hplen hulen hcan
  · exact switch_w3_ok old st u fill fresh salts hgeo hcap hlast hdlen hplen hulen hcan

/-- Actual BASE geometry and capacity guards, including the nonempty carried row. -/
theorem towerPack_base_geometry (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackBase) :
    (next.role = .w4 ∧ next.rows = 1) ∧
    (2 ≤ next.width ∧ 0 < next.checks ∧ next.checks ≤ next.pads ∧ next.pads ≤ next.width ∧
      next.codeLog ≤ 32 ∧ next.width + next.pads + 2 ≤ 2 ^ next.codeLog ∧ isPow2 next.width = true) ∧
    old.width + old.pads + (old.maskWords + old.pads) + fl = next.width ∧
    0 < old.width + old.pads + (old.maskWords + old.pads) ∧ old.maskWords = 2 * old.rowVars + 1 := by
  simp only [towerPackBase,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with h | h <;> cases h <;> decide +kernel

/-- Original BASE switchPack is total with the SAME carried fields and independent BASE source pads. -/
theorem towerPack_base_fields (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackBase)
    (st : RoundState) (D : Fin old.width → shdP_K) (P : Fin old.pads → shdP_K)
    (U : Fin (2 * old.rowVars + 1) → shdP_K) (UP : Fin old.pads → shdP_K)
    (fill : Fin fl → shdP_K) (fresh : BaseCoins shdP_K next.width next.pads)
    (salts : ℕ → Dig) (hd : st.data = idealExtWords D) (hp : st.pads = idealExtWords P) :
    let u := idealExtWords U ++ idealExtWords UP
    let coins := idealBaseSwitchCoins fill fresh salts
    switchPack old next st u coins = some ⟨carryVec st u ++ idealExtWords fill,coins.freshPads,[]⟩ := by
  intro u coins
  obtain ⟨⟨hrole,hrows⟩,hgeo,hcap,hpos,hmask⟩ := towerPack_base_geometry old next fl hs
  have hdlen : st.data.length = old.width := by rw [hd,idealExtWords_len]
  have hplen : st.pads.length = old.pads := by rw [hp,idealExtWords_len]
  have hulen : u.length = old.maskWords + old.pads := by
    change (idealExtWords U ++ idealExtWords UP).length = _
    rw [List.length_append,idealExtWords_len,idealExtWords_len,hmask]
  have hcan : (carryVec st u).all canon = true := by
    change (st.data ++ st.pads ++ (idealExtWords U ++ idealExtWords UP)).all canon = true
    rw [hd,hp]
    simp only [List.all_append,idealExtWords_canon,Bool.and_self]
  rcases next with ⟨role,r,w,Q,q,code⟩
  dsimp only at hrole hrows
  subst role
  subst r
  exact switch_w4_ok old st u fill fresh salts hgeo hcap hpos hdlen hplen hulen hcan

/-- One serialized table folds at the actual public challenge reader. -/
theorem towerPack_fold_words {n d : ℕ} (T : BitTab shdP_K d n) (v : ℕ → Dig) (base : ℕ) :
    (towerProgPoints v base d).foldl shrink (towerFoldWords d T) =
      idealExtWords (tabFold d T (towerProgRho v base)) := by
  have hl : (towerProgPoints v base d).length = d := List.length_ofFn
  rw [towerFold_foldl_words d T _ hl]
  apply congrArg idealExtWords
  apply towerProg_tabFold_congr
  intro j hj
  rw [towerProgPoints_getD v base d j hj]
  rfl

/-- SAME original fixed-answer data/pad arrays at native rowFold, with NO coefficient-array premise.
The switch never reads the folded coefficient array. -/
theorem towerPack_data_pad_res {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (old : Shp) (hs : old ∈ towerRowsShapes) (coeff data pads u : List Fp2)
    (hd : data.length = old.rows * old.width ∧ ∀ x ∈ data, x.Canon)
    (hp : pads.length = old.rows * old.pads ∧ ∀ x ∈ pads, x.Canon)
    (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let out := (foldRoundsFixedProg L hL tk old.rowVars u eps old.rowVars
      ⟨[],sum,tr,padded old coeff,padded old data,
        pads ++ List.replicate ((2 ^ old.rowVars - old.rows) * old.pads) Fp2.zero⟩).res H v base
    let w := fun i : Fin old.rows => rowEqWeight old.rowVars (towerProgRho v base)
      (ZK60.Lib.SegmentRun.JTowerSound.LaterWeights.rowBits old.rowVars i.val)
    out.2.data = idealExtWords (rowFold w (towerRowsMatrix old.rows old.width data)) ∧
    out.2.pads = idealExtWords (rowFold w (towerRowsMatrix old.rows old.pads pads)) := by
  intro out w
  obtain ⟨hr,_⟩ := towerRows_geometry old hs
  have hd0 := towerRows_padded_native old data (towerProg_widths old hs).1 hr hd.1 hd.2
  have hp0 := towerRows_pads_native old pads (towerProg_widths old hs).2 hr hp.1 hp.2
  change padded old data = towerFoldWords old.rowVars (towerRowsTable old data) at hd0
  have ha := (towerProg_arrays hL tk old.rowVars u eps H v old.rowVars
    ⟨[],sum,tr,padded old coeff,padded old data,
      pads ++ List.replicate ((2 ^ old.rowVars - old.rows) * old.pads) Fp2.zero⟩ base).2
  change out.2.data = (towerProgPoints v base old.rowVars).foldl shrink (padded old data) ∧
    out.2.pads = (towerProgPoints v base old.rowVars).foldl shrink
      (pads ++ List.replicate ((2 ^ old.rowVars - old.rows) * old.pads) Fp2.zero) at ha
  rw [hd0,hp0,towerPack_fold_words,towerPack_fold_words] at ha
  dsimp only [towerRowsTable,towerRowsPadTable] at ha
  rw [towerFold_embedded_row,towerFold_embedded_row] at ha
  exact ha

/-- The SAME installed capacity proof in the ACTUAL AstParams carried-cell layout. -/
theorem towerPack_capacity (old next : Shp) (fl : ℕ)
    (hs : (old,next,fl) ∈ towerPackMasked ∨ (old,next,fl) ∈ towerPackBase) :
    next.rows * next.width = old.width + (old.pads + ((2 * old.rowVars + 1) + (old.pads + fl))) := by
  rcases hs with hm | hb
  · obtain ⟨_,_,hcap,_,hmask⟩ := towerPack_masked_geometry old next fl hm
    rw [hmask] at hcap
    omega
  · obtain ⟨⟨_,hrows⟩,_,hcap,_,hmask⟩ := towerPack_base_geometry old next fl hb
    rw [hrows,Nat.one_mul]
    rw [hmask] at hcap
    omega

/-- All original switches use a nonempty, fixed-size fresh filler slice. -/
theorem towerPack_fill_pos (old next : Shp) (fl : ℕ)
    (hs : (old,next,fl) ∈ towerPackMasked ∨ (old,next,fl) ∈ towerPackBase) : 0 < fl := by
  rcases hs with hm | hb
  · simp only [towerPackMasked,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h | h | h | h <;> cases h <;> decide +kernel
  · simp only [towerPackBase,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with h | h <;> cases h <;> decide +kernel

/-- Original successful switchPack preserves its exact assembled row fields and native validity check. -/
theorem towerPack_result_fields (old next : Shp) (st : RoundState) (u : List Fp2)
    (coins : ProverCommit.SwitchCoins) (rows : SourceRows)
    (h : switchPack old next st u coins = some rows) :
    rows.data = carryVec st u ++ coins.unusedWords ∧ rows.pads = coins.freshPads ∧
      rows.u = coins.freshU ∧ ProverCommit.sourceRowsOk next rows = true := by
  unfold switchPack at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
  obtain ⟨_,_,_,_,_,hok,he⟩ := h
  have hr : (⟨(st.data ++ st.pads ++ u) ++ coins.unusedWords,coins.freshPads,coins.freshU⟩ : SourceRows) = rows :=
    Option.some.inj he
  rw [← hr]
  exact ⟨rfl,rfl,rfl,hok⟩

/-- The original row-validity predicate itself supplies the exact data-array size. -/
theorem towerPack_valid_length (s : Shp) (rows : SourceRows) (h : ProverCommit.sourceRowsOk s rows = true) :
    rows.data.length = s.rows * s.width := by
  simp only [ProverCommit.sourceRowsOk,ProverCommit.sourceRowsOkWith,Bool.and_eq_true,decide_eq_true_eq] at h
  tauto

/-- A wrong fresh filler length is rejected by ORIGINAL switchPack, regardless of its other fresh fields. -/
theorem towerPack_wrong_fill (old next : Shp) (fl : ℕ)
    (hs : (old,next,fl) ∈ towerPackMasked ∨ (old,next,fl) ∈ towerPackBase)
    (st : RoundState) (u : List Fp2) (coins : ProverCommit.SwitchCoins)
    (hd : st.data.length = old.width) (hp : st.pads.length = old.pads)
    (hu : u.length = old.maskWords + old.pads) (hf : coins.unusedWords.length ≠ fl) :
    switchPack old next st u coins = none := by
  cases he : switchPack old next st u coins with
  | none => rfl
  | some rows =>
    obtain ⟨hdata,_,_,hok⟩ := towerPack_result_fields old next st u coins rows he
    have hl := towerPack_valid_length next rows hok
    rw [hdata,carryVec,List.length_append,List.length_append,List.length_append,hd,hp,hu] at hl
    have hc := towerPack_capacity old next fl hs
    have hm : old.maskWords = 2 * old.rowVars + 1 := by
      rcases hs with hm | hb
      · exact (towerPack_masked_geometry old next fl hm).2.2.2.2
      · exact (towerPack_base_geometry old next fl hb).2.2.2.2
    rw [hm] at hl
    exfalso
    exact hf (by omega)

/-- ORIGINAL masked switchPack after actual fixed-answer folds, at all four installed transitions.
There is NO ordinary-oracle fold-success, coefficient-array or caller packing premise. -/
theorem towerPack_masked_res {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackMasked)
    (coeff data pads : List Fp2)
    (hd : data.length = old.rows * old.width ∧ ∀ x ∈ data, x.Canon)
    (hp : pads.length = old.rows * old.pads ∧ ∀ x ∈ pads, x.Canon)
    (U : Fin (2 * old.rowVars + 1) → shdP_K) (UP : Fin old.pads → shdP_K)
    (fill : Fin fl → shdP_K) (fresh : LaterCoins shdP_K next.rows next.pads next.rowVars) (salts : ℕ → Dig)
    (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let out := (foldRoundsFixedProg L hL tk old.rowVars (idealExtWords U) eps old.rowVars
      ⟨[],sum,tr,padded old coeff,padded old data,
        pads ++ List.replicate ((2 ^ old.rowVars - old.rows) * old.pads) Fp2.zero⟩).res H v base
    let u := idealExtWords U ++ idealExtWords UP
    let coins := idealSwitchCoins fill fresh salts
    switchPack old next out.2 u coins = some ⟨carryVec out.2 u ++ idealExtWords fill,coins.freshPads,coins.freshU⟩ := by
  intro out u coins
  obtain ⟨hD,hP⟩ := towerPack_data_pad_res hL tk old (towerPack_old_shape old next fl (Or.inl hs))
    coeff data pads (idealExtWords U) hd hp eps sum tr H v base
  exact towerPack_masked_fields old next fl hs out.2 _ _ U UP fill fresh salts hD hP

/-- ORIGINAL BASE switchPack after actual fixed-answer folds, at both installed transitions. -/
theorem towerPack_base_res {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackBase)
    (coeff data pads : List Fp2)
    (hd : data.length = old.rows * old.width ∧ ∀ x ∈ data, x.Canon)
    (hp : pads.length = old.rows * old.pads ∧ ∀ x ∈ pads, x.Canon)
    (U : Fin (2 * old.rowVars + 1) → shdP_K) (UP : Fin old.pads → shdP_K)
    (fill : Fin fl → shdP_K) (fresh : BaseCoins shdP_K next.width next.pads) (salts : ℕ → Dig)
    (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let out := (foldRoundsFixedProg L hL tk old.rowVars (idealExtWords U) eps old.rowVars
      ⟨[],sum,tr,padded old coeff,padded old data,
        pads ++ List.replicate ((2 ^ old.rowVars - old.rows) * old.pads) Fp2.zero⟩).res H v base
    let u := idealExtWords U ++ idealExtWords UP
    let coins := idealBaseSwitchCoins fill fresh salts
    switchPack old next out.2 u coins = some ⟨carryVec out.2 u ++ idealExtWords fill,coins.freshPads,[]⟩ := by
  intro out u coins
  obtain ⟨hD,hP⟩ := towerPack_data_pad_res hL tk old (towerPack_old_shape old next fl (Or.inr hs))
    coeff data pads (idealExtWords U) hd hp eps sum tr H v base
  exact towerPack_base_fields old next fl hs out.2 _ _ U UP fill fresh salts hD hP

/-- Name only the existing carried-cell function's dependence on its row weights. -/
noncomputable def towerPackCells {r n Q k fl : ℕ} (w : Fin r → shdP_K)
    (D : Fin r → Fin n → shdP_K) (P : Fin r → Fin Q → shdP_K)
    (U : Fin (2 * k + 1) → shdP_K) (UP : Fin Q → shdP_K) (fill : Fin fl → shdP_K) : Cells n Q k fl → shdP_K :=
  Sum.elim (rowFold w D) (Sum.elim (rowFold w P) (Sum.elim U (Sum.elim UP fill)))

/-- This function is EXACT original carryCells, with no alternate layout or carried data. -/
theorem towerPack_cells_native {r n q N Q k fl : ℕ} (P : LaterPub shdP_K r n q N)
    (D : Fin r → Fin n → shdP_K) (c : LaterCoins shdP_K r Q k) (fill : Fin fl → shdP_K) :
    towerPackCells P.L D c.1 c.2.1 c.2.2 fill = carryCells P D c fill := rfl

/-- The full original native carry word order is ACTUAL AstParams.serialCells order. -/
theorem towerPack_cells_words {r n Q k fl : ℕ} (w : Fin r → shdP_K)
    (D : Fin r → Fin n → shdP_K) (P : Fin r → Fin Q → shdP_K)
    (U : Fin (2 * k + 1) → shdP_K) (UP : Fin Q → shdP_K) (fill : Fin fl → shdP_K) :
    idealExtWords (rowFold w D) ++ (idealExtWords (rowFold w P) ++
      (idealExtWords U ++ (idealExtWords UP ++ idealExtWords fill))) =
      idealExtWords (fun i => towerPackCells w D P U UP fill ((AstParams.serialCells n Q k fl).symm i)) := by
  exact (SolB1DTowerRows.towerRows_serial_words (towerPackCells w D P U UP fill)).symm

/-- The actual installed next-rung matrix is the existing matrixLayout of those SAME carryCells. -/
theorem towerPack_matrix (old next : Shp) (fl : ℕ)
    (hs : (old,next,fl) ∈ towerPackMasked ∨ (old,next,fl) ∈ towerPackBase)
    (w : Fin old.rows → shdP_K)
    (D : Fin old.rows → Fin old.width → shdP_K) (P : Fin old.rows → Fin old.pads → shdP_K)
    (U : Fin (2 * old.rowVars + 1) → shdP_K) (UP : Fin old.pads → shdP_K) (fill : Fin fl → shdP_K) :
    towerRowsMatrix next.rows next.width (idealExtWords (rowFold w D) ++ (idealExtWords (rowFold w P) ++
      (idealExtWords U ++ (idealExtWords UP ++ idealExtWords fill)))) =
      fun i j => towerPackCells w D P U UP fill (AstParams.matrixLayout (towerPack_capacity old next fl hs) (i,j)) := by
  rw [towerPack_cells_words]
  exact SolB1DTowerRows.towerRows_serial_matrix (towerPack_capacity old next fl hs) _

/-- Complete ORIGINAL masked source after fixed-answer execution: successful pack, actual
next-rung carried matrix, fresh pads/U and sourceRowsOk. No caller packing/matrix premise. -/
theorem towerPack_masked_model {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackMasked)
    (coeff data pads : List Fp2)
    (hd : data.length = old.rows * old.width ∧ ∀ x ∈ data, x.Canon)
    (hp : pads.length = old.rows * old.pads ∧ ∀ x ∈ pads, x.Canon)
    (U : Fin (2 * old.rowVars + 1) → shdP_K) (UP : Fin old.pads → shdP_K)
    (fill : Fin fl → shdP_K) (fresh : LaterCoins shdP_K next.rows next.pads next.rowVars) (salts : ℕ → Dig)
    (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let out := (foldRoundsFixedProg L hL tk old.rowVars (idealExtWords U) eps old.rowVars
      ⟨[],sum,tr,padded old coeff,padded old data,
        pads ++ List.replicate ((2 ^ old.rowVars - old.rows) * old.pads) Fp2.zero⟩).res H v base
    let u := idealExtWords U ++ idealExtWords UP
    let coins := idealSwitchCoins fill fresh salts
    let w := fun i : Fin old.rows => rowEqWeight old.rowVars (towerProgRho v base)
      (ZK60.Lib.SegmentRun.JTowerSound.LaterWeights.rowBits old.rowVars i.val)
    ∃ rows : SourceRows, switchPack old next out.2 u coins = some rows ∧
      towerRowsMatrix next.rows next.width rows.data = (fun i j =>
        towerPackCells w (towerRowsMatrix old.rows old.width data) (towerRowsMatrix old.rows old.pads pads)
          U UP fill (AstParams.matrixLayout (towerPack_capacity old next fl (Or.inl hs)) (i,j))) ∧
      towerRowsMatrix next.rows next.pads rows.pads = fresh.1 ∧
      rows.u.take (2 * next.rowVars + 1) = idealExtWords fresh.2.1 ∧ ProverCommit.sourceRowsOk next rows = true := by
  intro out u coins w
  let rows : SourceRows := ⟨carryVec out.2 u ++ idealExtWords fill,coins.freshPads,coins.freshU⟩
  have hk := towerPack_masked_res hL tk old next fl hs coeff data pads hd hp U UP fill fresh salts eps sum tr H v base
  change switchPack old next out.2 u coins = some rows at hk
  refine ⟨rows,hk,?_,(SolB1DTowerCoins.towerCoins_switch_view fill fresh salts).1,
    (SolB1DTowerCoins.towerCoins_switch_view fill fresh salts).2,(towerPack_result_fields old next out.2 u coins rows hk).2.2.2⟩
  obtain ⟨hD,hP⟩ := towerPack_data_pad_res hL tk old (towerPack_old_shape old next fl (Or.inl hs))
    coeff data pads (idealExtWords U) hd hp eps sum tr H v base
  change towerRowsMatrix next.rows next.width (carryVec out.2 u ++ idealExtWords fill) = _
  rw [carryVec,hD,hP]
  simpa only [u,List.append_assoc] using towerPack_matrix old next fl (Or.inl hs) w
    (towerRowsMatrix old.rows old.width data) (towerRowsMatrix old.rows old.pads pads) U UP fill

/-- Complete ORIGINAL BASE source after fixed-answer folds, with the actual unmasked
source pads and carried-cell layout. The independent BASE mask is not part of this source. -/
theorem towerPack_base_model {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : JTrTag)
    (old next : Shp) (fl : ℕ) (hs : (old,next,fl) ∈ towerPackBase)
    (coeff data pads : List Fp2)
    (hd : data.length = old.rows * old.width ∧ ∀ x ∈ data, x.Canon)
    (hp : pads.length = old.rows * old.pads ∧ ∀ x ∈ pads, x.Canon)
    (U : Fin (2 * old.rowVars + 1) → shdP_K) (UP : Fin old.pads → shdP_K)
    (fill : Fin fl → shdP_K) (fresh : BaseCoins shdP_K next.width next.pads) (salts : ℕ → Dig)
    (eps sum : Fp2) (tr : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let out := (foldRoundsFixedProg L hL tk old.rowVars (idealExtWords U) eps old.rowVars
      ⟨[],sum,tr,padded old coeff,padded old data,
        pads ++ List.replicate ((2 ^ old.rowVars - old.rows) * old.pads) Fp2.zero⟩).res H v base
    let u := idealExtWords U ++ idealExtWords UP
    let coins := idealBaseSwitchCoins fill fresh salts
    let w := fun i : Fin old.rows => rowEqWeight old.rowVars (towerProgRho v base)
      (ZK60.Lib.SegmentRun.JTowerSound.LaterWeights.rowBits old.rowVars i.val)
    ∃ rows : SourceRows, switchPack old next out.2 u coins = some rows ∧
      towerRowsMatrix next.rows next.width rows.data = (fun i j =>
        towerPackCells w (towerRowsMatrix old.rows old.width data) (towerRowsMatrix old.rows old.pads pads)
          U UP fill (AstParams.matrixLayout (towerPack_capacity old next fl (Or.inr hs)) (i,j))) ∧
      towerRowsMatrix 1 next.pads rows.pads = (fun _ => fresh.2.2) ∧ rows.u = [] ∧ ProverCommit.sourceRowsOk next rows = true := by
  intro out u coins w
  let rows : SourceRows := ⟨carryVec out.2 u ++ idealExtWords fill,coins.freshPads,[]⟩
  have hk := towerPack_base_res hL tk old next fl hs coeff data pads hd hp U UP fill fresh salts eps sum tr H v base
  change switchPack old next out.2 u coins = some rows at hk
  refine ⟨rows,hk,?_,SolB1DTowerCoins.towerCoins_base_matrix _,rfl,
    (towerPack_result_fields old next out.2 u coins rows hk).2.2.2⟩
  obtain ⟨hD,hP⟩ := towerPack_data_pad_res hL tk old (towerPack_old_shape old next fl (Or.inr hs))
    coeff data pads (idealExtWords U) hd hp eps sum tr H v base
  change towerRowsMatrix next.rows next.width (carryVec out.2 u ++ idealExtWords fill) = _
  rw [carryVec,hD,hP]
  simpa only [u,List.append_assoc] using towerPack_matrix old next fl (Or.inr hs) w
    (towerRowsMatrix old.rows old.width data) (towerRowsMatrix old.rows old.pads pads) U UP fill

section OriginalStages

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- The actual joint FoldW2 source is EXACTLY its original switchPack result through the commit. -/
theorem towerPack_joint_source {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (g : JointGeo) (source : Committed) (coeff u : List Fp2)
    (target sum eps : Fp2) (tr : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let rf := (foldRoundsFixedProg L hL .jointOpen g.src.rowVars u eps g.src.rowVars
      ⟨[],sum.add (eps.mul target),tr,padded g.src coeff,padded g.src source.source.data,
        source.source.pads ++ List.replicate ((2 ^ g.src.rowVars - g.src.rows) * g.src.pads) Fp2.zero⟩).res H v base
    ((B1TowerJnt.jointTowerFoldW2Prog L hL cs tid g source coeff u target sum eps tr coins).res H v base).2.1 =
      (switchPack g.src g.later.w2 rf.2 source.source.u coins.firstSwitch).getD ⟨[],[],[]⟩ := by
  intro rf
  unfold B1TowerJnt.jointTowerFoldW2Prog
  rw [PProg.res_andThen H v _ _ (2 * g.src.rowVars) base (foldRoundsFixedProg_ptLen L hL .jointOpen _ _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (treePtLen tid) (base + 2 * g.src.rowVars)
    (commitTowerTreeFixedProg_ptLen L hL cs tid _ _ _ _)]
  rfl

/-- Every original block FoldW2 source is its SAME A/H-union switch result. -/
theorem towerPack_block_source {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (g : FirstGeo) (s : Shp) (source : SourceRows) (coeff : List Fp2)
    (target sum eps : Fp2) (tr : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let rf := (foldRoundsFixedProg L hL .blkOpen s.rowVars (source.u.take g.uWords) eps s.rowVars
      ⟨[],sum.add (eps.mul target),tr,padded s coeff,padded s source.data,
        source.pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero⟩).res H v base
    ((B1TowerBlk.blockTowerFoldW2Prog L hL cs tid g s source coeff target sum eps tr coins).res H v base).2.1 =
      (switchPack s g.w2 rf.2 source.u coins.firstSwitch).getD ⟨[],[],[]⟩ := by
  intro rf
  unfold B1TowerBlk.blockTowerFoldW2Prog
  rw [PProg.res_andThen H v _ _ (2 * s.rowVars) base (foldRoundsFixedProg_ptLen L hL .blkOpen _ _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (treePtLen tid) (base + 2 * s.rowVars)
    (commitTowerTreeFixedProg_ptLen L hL cs tid _ _ _ _)]
  rfl

/-- The original later-rung next source stays the SAME switchPack result through all later phases. -/
theorem towerPack_later_source {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tid : JTreeId) (data : Committed)
    (batch : Batch) (coins : SwitchCoins) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let u := data.source.u.take T.src.maskWords
    let sum := maskCubeSum T.src.rowVars u
    let t0 := (B1TowerOps.trAbsOpsFixedProg L hL tk batch.tr
      (B1TowerSuffix.laterT0Ops T data.oracle.root batch.target sum)
      (B1TowerSuffix.laterT0Ops_lab64 T data.oracle.root batch.target sum)).res H v base
    let rEps := (trChallengeFp2Keyed L (by omega) tk.key t0).res H v (base + 5)
    let rFold := (foldRoundsFixedProg L hL tk T.src.rowVars u rEps.1 T.src.rowVars
      ⟨[],sum.add (rEps.1.mul batch.target),rEps.2,padded T.src batch.weights,padded T.src data.source.data,
        data.source.pads ++ List.replicate ((2 ^ T.src.rowVars - T.src.rows) * T.src.pads) Fp2.zero⟩).res H v (base + 6)
    ((B1TowerSuffix.laterRungFixedProg L hL cs tk nttLog T tid data batch coins).res H v base).2.1.source =
      (switchPack T.src T.nxt rFold.2 data.source.u coins).getD ⟨[],[],[]⟩ := by
  intro u sum t0 rEps rFold
  unfold B1TowerSuffix.laterRungFixedProg
  rw [PProg.res_andThen H v _ _ 5 base (B1TowerOps.trAbsOpsFixedProg_ptLen L hL tk _ _ _)]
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


end OriginalStages

/-- An actual joint src->W2 packing fixture: nonzero carried data and extension-pad values. -/
@[irreducible] noncomputable def towerPackFixtureState : RoundState :=
  ⟨[],Fp2.zero,⟨zeroDig,0,none⟩,[],
    idealExtWords (fun _ : Fin jJointSrcShp.width => (1 : shdP_K)),
    idealExtWords (fun _ : Fin jJointSrcShp.pads => shdP_U)⟩

noncomputable def towerPackFixtureU : List Fp2 :=
  idealExtWords (fun _ : Fin (2 * jJointSrcShp.rowVars + 1) => (0 : shdP_K)) ++
    idealExtWords (fun _ : Fin jJointSrcShp.pads => (0 : shdP_K))

noncomputable def towerPackFixtureFill : Fin 15823 → shdP_K := fun _ => 1

noncomputable def towerPackFixtureFresh : LaterCoins shdP_K jJointW2Shp.rows jJointW2Shp.pads jJointW2Shp.rowVars := 0

/-- Remove ONLY the final fresh filler word in the failure-control record. -/
noncomputable def towerPackFixtureCoins (changed : Bool) : ProverCommit.SwitchCoins :=
  let c := idealSwitchCoins towerPackFixtureFill towerPackFixtureFresh (fun _ => SolB1DFixedDraws.fixtureOne)
  if changed then {c with unusedWords := c.unusedWords.take 15822} else c

private theorem towerPack_fixture_member : (jJointSrcShp,jJointW2Shp,15823) ∈ towerPackMasked := by
  simp only [towerPackMasked,List.mem_cons,List.not_mem_nil,or_false]
  exact Or.inl trivial

private theorem towerPack_fixture_fields :
    towerPackFixtureState.data = idealExtWords (fun _ : Fin jJointSrcShp.width => (1 : shdP_K)) ∧
    towerPackFixtureState.pads = idealExtWords (fun _ : Fin jJointSrcShp.pads => shdP_U) := by
  unfold towerPackFixtureState
  with_reducible exact ⟨rfl,rfl⟩

/-- Component witness uses the ORIGINAL packer at the actual joint transition, with native
540672-word capacity and sourceRowsOk. It is not the final honest-S acceptance witness. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises changed := changed = false
  honestAccepts changed := ∃ rows : SourceRows,
    switchPack jJointSrcShp jJointW2Shp towerPackFixtureState towerPackFixtureU (towerPackFixtureCoins changed) = some rows ∧
      rows.data.length = 540672 ∧ ProverCommit.sourceRowsOk jJointW2Shp rows = true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  let rows : SourceRows := ⟨carryVec towerPackFixtureState towerPackFixtureU ++ idealExtWords towerPackFixtureFill,
    (towerPackFixtureCoins false).freshPads,(towerPackFixtureCoins false).freshU⟩
  have hk : switchPack jJointSrcShp jJointW2Shp towerPackFixtureState towerPackFixtureU
      (towerPackFixtureCoins false) = some rows := by
    dsimp only [rows,towerPackFixtureU,towerPackFixtureCoins,Bool.false_eq_true,ite_false]
    exact towerPack_masked_fields jJointSrcShp jJointW2Shp 15823 towerPack_fixture_member towerPackFixtureState
      _ _ (fun _ => 0) (fun _ => 0) towerPackFixtureFill towerPackFixtureFresh (fun _ => SolB1DFixedDraws.fixtureOne)
      towerPack_fixture_fields.1 towerPack_fixture_fields.2
  have hok := (towerPack_result_fields jJointSrcShp jJointW2Shp towerPackFixtureState towerPackFixtureU
    (towerPackFixtureCoins false) rows hk).2.2.2
  refine ⟨false,rfl,rows,hk,?_,hok⟩
  exact (towerPack_valid_length jJointW2Shp rows hok).trans (by decide +kernel)

/-- Dropping ONLY the final fresh filler is rejected by the SAME original packer at the SAME geometry. -/
theorem towerPack_fixture_reject :
    switchPack jJointSrcShp jJointW2Shp towerPackFixtureState towerPackFixtureU (towerPackFixtureCoins true) = none := by
  have hd : towerPackFixtureState.data.length = jJointSrcShp.width := by
    rw [towerPack_fixture_fields.1,idealExtWords_len]
  have hp : towerPackFixtureState.pads.length = jJointSrcShp.pads := by
    rw [towerPack_fixture_fields.2,idealExtWords_len]
  have hu : towerPackFixtureU.length = jJointSrcShp.maskWords + jJointSrcShp.pads := by
    unfold towerPackFixtureU
    rw [List.length_append,idealExtWords_len,idealExtWords_len,
      (towerPack_masked_geometry jJointSrcShp jJointW2Shp 15823 towerPack_fixture_member).2.2.2.2]
  apply towerPack_wrong_fill jJointSrcShp jJointW2Shp 15823 (Or.inl towerPack_fixture_member)
    towerPackFixtureState towerPackFixtureU (towerPackFixtureCoins true) hd hp hu
  unfold towerPackFixtureCoins
  dsimp only [idealSwitchCoins]
  rw [ite_eq_left rfl]
  dsimp only
  rw [List.length_take,idealExtWords_len]
  decide +kernel

/-- The same original-source fixture cannot meet the positive contract after that single-word change. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts true := by
  rintro ⟨rows,hk,_,_⟩
  rw [towerPack_fixture_reject] at hk
  cases hk

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerPack
