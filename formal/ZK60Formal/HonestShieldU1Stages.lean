/-
D63 Item (7), Wave 1A (`HonestShieldU1Stages.lean`):
W16R2 Shieldstral-1.0-3B T128 (`export_u1`, `w16r2Prm = ⟨14, 2, 280, 280⟩`, depth `15`, `Q = 280`)
boundary table infrastructure, Stage IN-C completeness, and Stage OUT-C completeness.

Zero slot re-proofs:
1. Boundary tables (`BndRandU1`, `BndTableSpecU1`, `FullBndTableSpecU1`, `shdU1_bndTable`):
   38-row, `logN = 14`, `lr = 1`, `Q = 280`, depth `15`, `nn = 2^15` honest PCS tables.
2. Stage IN-C (`IncRandU1`, `shdU1_incTB`, `shdU1_incTables`, `shdU1_inc_arith`,
   `shdU1_inc_segComplete_of_adm`): `shdVi` is identical between R13 and W16R2; `shdU1_incTB`
   shares the exact `tabMat 38 14` with `shdP_incTB`, so `shdP_inc_slots_ok` and
   `shdP_inc_segComplete` apply directly.
3. Stage OUT-C (`shdU1Vo`, `shdU1Go`, `shdU1_outcDataAt`, `shdU1_outcVerify_of_tables`,
   `shdU1_outcP`, `shdU1_outc_stageOutOK`, `shdU1_outc_segComplete`, `shdU1_outcTables`,
   `BndTableSpecU1.r13Proxy`, `shdU1_outc_arith`, `shdU1_outcTables_total`,
   `shdU1_outc_segComplete_of_adm`): `(shdU1Vo ...).bp = (shdVo ...).bp` by `rfl`, and
   `BndTableSpecU1.r13Proxy` transports `shdP_outc_slots_ok` directly across identical `tabMat 38 14`.

Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/
import ZK60Formal.HonestShieldStageInArith
import ZK60Formal.HonestShieldStageOutArith
import ZK60Formal.RunBlkU1Spec

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.TokenRun ZK60.StageX
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestRun
open ZK60.HonestShield
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Block (i16)
open ZK60.Circuit (gP GF)
open ZK60.Exec.Block (Core SlotProof Column OpeningZk MaskOpening Dim Geom BlockParams Hist SlotRec Acc
  slotsLoop slotStep histOf absorbRoot pathsDepth labA labH labM posTag
  CoreCanon CoreShape HidingCanon HidingShape MaskCanon SlotCanon Cm
  encCore encHiding encMask encSlot encColumn encFp2s encOpt)

/-! ## 1. W16R2 Boundary Table & Randomness (`lr = 1`, `Q = 280`, depth `15`, `nn = 2^15`) -/

section BoundaryU1

/-- Prover blinding randomness for a W16R2 38-row, `logN = 14`, `Q = 280` boundary table. -/
structure BndRandU1 where
  bMask : Fin 4 → Fin 16384 → GF
  bProx : Fin 2 → Fin 16384 → GF
  bPads : Fin 38 → Fin 280 → Fp
  bSalts : ℕ → Dig

/-- Truncate W16R2 boundary randomness to R13 `BndRand` (retains identical `bMask`, `bProx`, `bSalts`). -/
def BndRandU1.toR13 (rnd : BndRandU1) : BndRand where
  bMask := rnd.bMask
  bProx := rnd.bProx
  bPads := fun r j => rnd.bPads r ⟨j.val, by omega⟩
  bSalts := rnd.bSalts

/-- Abstract specification for Block 25's W16R2 output boundary table `TB_25` handed into Stage OUT-C
(`38` rows, `logN = 14`, `lr = 1`, `Q = 280`, depth `15`, `nn = 2^15`). -/
structure BndTableSpecU1 (y25 : shieldS0.Pos → ℤ) (row : shieldS0.Tok) (TB : Table) : Prop where
  rows_len : TB.rows.length = 38
  cols_len : ∀ j, (TB.cols j).length = 38
  cols_canon : ∀ j, ∀ w ∈ TB.cols j, w.Canon
  cols_honest : ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) TB
  row_eq : ∀ (r : Fin 32) (col : Fin 16384),
    (r.val * 16384 + col.val) / 4096 = row.val →
    (TB.rows.getD r.val []).getD col.val Fp.zero =
      if hc : (r.val * 16384 + col.val) % 4096 < 3072 then
        Fp.fromI64 (y25 (row, ⟨(r.val * 16384 + col.val) % 4096, hc⟩))
      else Fp.zero

/-- Full 128-token × 3072-dim W16R2 boundary table contract (`38` rows, `logN = 14`, `Q = 280`,
`ColsHonest` at `(lagK 14, 280, cosetPt (rootFp 15), 2^15)`). -/
structure FullBndTableSpecU1 (y : shieldS0.Pos → ℤ) (TB : Table) : Prop where
  rows_len : TB.rows.length = 38
  cols_len : ∀ j, (TB.cols j).length = 38
  cols_canon : ∀ j, ∀ w ∈ TB.cols j, w.Canon
  cols_honest : ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) TB
  entry_eq : ∀ (r : Fin 32) (col : Fin 16384),
    (TB.rows.getD r.val []).getD col.val Fp.zero =
      if hc : (r.val * 16384 + col.val) % 4096 < 3072 then
        Fp.fromI64 (y (⟨(r.val * 16384 + col.val) / 4096,
            show (r.val * 16384 + col.val) / 4096 < 128 by have := r.isLt; have := col.isLt; omega⟩,
          ⟨(r.val * 16384 + col.val) % 4096, hc⟩))
      else Fp.zero

/-- Project `FullBndTableSpecU1 y TB` directly to Stage OUT-C's `BndTableSpecU1 y row TB`. -/
theorem FullBndTableSpecU1.toBndTableSpecU1 {y : shieldS0.Pos → ℤ} {TB : Table}
    (h : FullBndTableSpecU1 y TB) (row : shieldS0.Tok) : BndTableSpecU1 y row TB where
  rows_len := h.rows_len
  cols_len := h.cols_len
  cols_canon := h.cols_canon
  cols_honest := h.cols_honest
  row_eq := fun r col ht => by
    rw [h.entry_eq r col]
    by_cases hc : (r.val * 16384 + col.val) % 4096 < 3072
    · rw [dite_eq_left hc, dite_eq_left hc]; congr 2; exact Prod.ext (Fin.ext ht) rfl
    · rw [dite_eq_right hc, dite_eq_right hc]

/-- Reading `tabMat 38 14 TB.rows` at `(r, col)` under `FullBndTableSpecU1 y TB` and `i16 y`. -/
theorem FullBndTableSpecU1.tabMat_at {y : shieldS0.Pos → ℤ} {TB : Table}
    (h : FullBndTableSpecU1 y TB) (hy : ∀ p, i16 (y p)) (r : Fin 32) (col : Fin 16384) :
    tabMat (K := shdP_K) 38 14 TB.rows ⟨r.val, by have := r.isLt; omega⟩ ⟨col.val, col.isLt⟩ =
      if hc : (r.val * 16384 + col.val) % 4096 < 3072 then
        algebraMap GF shdP_K
          ((y (⟨(r.val * 16384 + col.val) / 4096,
              show (r.val * 16384 + col.val) / 4096 < 128 by have := r.isLt; have := col.isLt; omega⟩,
            ⟨(r.val * 16384 + col.val) % 4096, hc⟩) : ℤ) : GF)
      else 0 := by
  unfold tabMat; dsimp only; rw [h.entry_eq r col]
  by_cases hc : (r.val * 16384 + col.val) % 4096 < 3072
  · rw [dite_eq_left hc, dite_eq_left hc]
    obtain ⟨hlo, hhi⟩ := hy _
    rw [Fp.toGF_fromI64 _ (by norm_num at hlo ⊢; linarith) (by norm_num at hhi ⊢; linarith)]
  · rw [dite_eq_right hc, dite_eq_right hc, fp_zero_toGF, map_zero]

/-- Canonical 38-row × 16384-col W16R2 boundary table data for `y : shieldS0.Pos → ℤ`. -/
noncomputable abbrev shdU1_bndData (y : shieldS0.Pos → ℤ) (rnd : BndRandU1) : Fin 38 → Fin 16384 → Fp :=
  shdP_outcBndData y rnd.toR13

/-- Canonical W16R2 boundary table `TB` (`38` rows, `logN = 14`, `lr = 1`, `Q = 280`, depth `15`). -/
noncomputable def shdU1_bndTable (y : shieldS0.Pos → ℤ) (rnd : BndRandU1) : Table :=
  mkPcsTable 14 1 280 (by norm_num) (mkRows 38 16384 280 (shdP_outcBndData y rnd.toR13) rnd.bPads) rnd.bSalts

/-- `shdU1_bndTable y rnd` satisfies `FullBndTableSpecU1 y`. -/
theorem shdU1_bndTable_spec (y : shieldS0.Pos → ℤ) (rnd : BndRandU1) :
    FullBndTableSpecU1 y (shdU1_bndTable y rnd) where
  rows_len := mkRows_length 38 16384 280 _ _
  cols_len := fun j =>
    (mkPcsTable_cols_length 14 1 280 (by norm_num) _ _ j).trans (mkRows_length 38 16384 280 _ _)
  cols_canon := mkPcsTable_cols_canon 14 1 280 (by norm_num) _ _
  cols_honest := by
    have h := mkPcsTable_colsHonest shdP_U 14 1 280 (by norm_num)
      (mkRows 38 16384 280 (shdP_outcBndData y rnd.toR13) rnd.bPads) rnd.bSalts
    rwa [show (2 : ℕ) ^ 14 * 2 ^ 1 = 2 ^ 15 by norm_num] at h
  entry_eq := fun r col => by
    change ((mkRows 38 16384 280 (shdP_outcBndData y rnd.toR13) rnd.bPads).getD r.val []).getD col.val Fp.zero = _
    rw [mkRows_data_getD 38 16384 280 _ _ ⟨r.val, by have := r.isLt; omega⟩ col]
    unfold shdP_outcBndData; dsimp only; rw [dite_eq_left r.isLt]

/-- `ClaimTrue` depends only on `rows.length` and `tabMat R lc rows`. -/
theorem claimTrue_iff_of_tabMat_eq (R lc : ℕ) (rows₁ rows₂ : List (List Fp))
    (h1 : rows₁.length = R) (h2 : rows₂.length = R)
    (hmat : tabMat (K := shdP_K) R lc rows₁ = tabMat R lc rows₂) (z : Exec.Block.ZClaim) :
    ClaimTrue shdP_U (2 ^ lc) lc rows₁ (toZClaim z) ↔ ClaimTrue shdP_U (2 ^ lc) lc rows₂ (toZClaim z) := by
  rw [claimTrue_iff_claimSem shdP_U R lc rows₁ h1 z,
      claimTrue_iff_claimSem shdP_U R lc rows₂ h2 z, hmat]

end BoundaryU1

/-! ## 2. W16R2 Stage IN-C (zero slot re-proofs; reuses `shdP_inc_slots_ok` & `shdP_inc_segComplete`) -/

section StageInU1

/-- Prover blinding randomness for W16R2 Stage IN-C (identical to `IncRand` except `bPads : Fin 38 → Fin 280 → Fp`). -/
structure IncRandU1 where
  aMask : Fin 6 → Fin 4096 → GF
  aProx : Fin 2 → Fin 4096 → GF
  aPads : Fin 41 → Fin 256 → Fp
  aSalts : ℕ → Dig
  hMask : Fin 6 → Fin 4096 → GF
  hProx : Fin 2 → Fin 4096 → GF
  hURaw : Fin 4096 → GF × GF
  hPads : Fin 76 → Fin 256 → Fp
  hSalts : ℕ → Dig
  bMask : Fin 4 → Fin 16384 → GF
  bProx : Fin 2 → Fin 16384 → GF
  bPads : Fin 38 → Fin 280 → Fp
  bSalts : ℕ → Dig
  mA : Fin 4 → Fin 512 → Fp2
  mBRe : Fin 1024 → GF
  mBIm : Fin 1024 → GF
  mURe : Fin 1024 → GF
  mUIm : Fin 1024 → GF
  mSalts : ℕ → Dig

/-- Project W16R2 `IncRandU1` to R13 `IncRand` (truncating `bPads` to 256). -/
def IncRandU1.toR13 (rnd : IncRandU1) : IncRand where
  aMask := rnd.aMask
  aProx := rnd.aProx
  aPads := rnd.aPads
  aSalts := rnd.aSalts
  hMask := rnd.hMask
  hProx := rnd.hProx
  hURaw := rnd.hURaw
  hPads := rnd.hPads
  hSalts := rnd.hSalts
  bMask := rnd.bMask
  bProx := rnd.bProx
  bPads := fun r j => rnd.bPads r ⟨j.val, by omega⟩
  bSalts := rnd.bSalts
  mA := rnd.mA
  mBRe := rnd.mBRe
  mBIm := rnd.mBIm
  mURe := rnd.mURe
  mUIm := rnd.mUIm
  mSalts := rnd.mSalts

/-- Extract boundary randomness from `IncRandU1`. -/
def IncRandU1.toBnd (rnd : IncRandU1) : BndRandU1 where
  bMask := rnd.bMask
  bProx := rnd.bProx
  bPads := rnd.bPads
  bSalts := rnd.bSalts

/-- Honest W16R2 `TB_in` boundary table (`38` rows, `logN = 14`, `lr = 1`, `Q = 280`; shared with Block 0). -/
noncomputable def shdU1_incTB (Rp : ClassifyRunPublicP shieldS0) (x : shieldS0.Tok → ℕ)
    (rnd : IncRandU1) : Table :=
  mkPcsTable 14 1 280 (by norm_num)
    (mkRows 38 16384 280 (shdP_incTBData Rp x rnd.toR13) rnd.bPads) rnd.bSalts

theorem shdU1_incTB_rows_len (Rp : ClassifyRunPublicP shieldS0) (x : shieldS0.Tok → ℕ)
    (rnd : IncRandU1) : (shdU1_incTB Rp x rnd).rows.length = 38 :=
  mkRows_length 38 16384 280 _ _

theorem shdU1_incTB_colsHonest (Rp : ClassifyRunPublicP shieldS0) (x : shieldS0.Tok → ℕ)
    (rnd : IncRandU1) :
    ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) (shdU1_incTB Rp x rnd) := by
  have h := mkPcsTable_colsHonest shdP_U 14 1 280 (by norm_num)
    (mkRows 38 16384 280 (shdP_incTBData Rp x rnd.toR13) rnd.bPads) rnd.bSalts
  rwa [show (2 : ℕ) ^ 14 * 2 ^ 1 = 2 ^ 15 by norm_num] at h

/-- Stage IN-C's W16R2 output boundary table `shdU1_incTB Rp x rnd` satisfies `FullBndTableSpecU1` for `x_0`. -/
theorem shdU1_incTB_fullBndTableSpec (Rp : ClassifyRunPublicP shieldS0)
    (x : shieldS0.Tok → ℕ) (rnd : IncRandU1) :
    FullBndTableSpecU1 (fun p => Rp.inp.emb (x p.1) p.2) (shdU1_incTB Rp x rnd) where
  rows_len := shdU1_incTB_rows_len Rp x rnd
  cols_len := fun j =>
    (mkPcsTable_cols_length 14 1 280 (by norm_num) _ _ j).trans (mkRows_length 38 16384 280 _ _)
  cols_canon := mkPcsTable_cols_canon 14 1 280 (by norm_num) _ _
  cols_honest := shdU1_incTB_colsHonest Rp x rnd
  entry_eq := fun r col => by
    change ((mkRows 38 16384 280 (shdP_incTBData Rp x rnd.toR13) rnd.bPads).getD r.val []).getD col.val Fp.zero = _
    rw [mkRows_data_getD 38 16384 280 _ _ ⟨r.val, by have := r.isLt; omega⟩ col]
    unfold shdP_incTBData; dsimp only; rw [dite_eq_left r.isLt]

/-- Key reuse lemma: `shdU1_incTB` has the exact same `tabMat 38 14` as R13's `shdP_incTB`. -/
theorem shdU1_incTB_tabMat_eq (Rp : ClassifyRunPublicP shieldS0) (x : shieldS0.Tok → ℕ)
    (rnd : IncRandU1) :
    tabMat (K := shdP_K) 38 14 (shdU1_incTB Rp x rnd).rows
      = tabMat 38 14 (shdP_incTB Rp x rnd.toR13).rows := by
  funext i t
  unfold tabMat
  dsimp only [shdU1_incTB, shdP_incTB, mkPcsTable]
  rw [mkRows_data_getD 38 16384 280 _ _ i ⟨t.val, by have := t.isLt; omega⟩,
      mkRows_data_getD 38 16384 256 _ _ i ⟨t.val, by have := t.isLt; omega⟩]

theorem shdU1_incCs_eq (TA TH TE : Table) (Rp : ClassifyRunPublicP shieldS0) (x : shieldS0.Tok → ℕ)
    (rnd : IncRandU1) :
    incCs TA TH TE (shdU1_incTB Rp x rnd) = incCs TA TH TE (shdP_incTB Rp x rnd.toR13) := by
  funext cm z
  cases cm with
  | a => dsimp only [incCs]
  | h => dsimp only [incCs]
  | inp => dsimp only [incCs]
  | out =>
    dsimp only [incCs]
    rw [shdU1_incTB_tabMat_eq]

theorem shdU1_incSlotData_eq {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (x : shieldS0.Tok → ℕ) (epR : EpxSalt 6) (rnd : IncRandU1)
    (ch : List Fp2) :
    shdP_incSlotData tag Rp embDigest bInRow ch (shdP_incTA x rnd.toR13)
        (shdP_incTH Rp embDigest x rnd.toR13 ch) (shdP_epTable (Hdr := Hdr) tag x epR)
        (shdU1_incTB Rp x rnd) rnd.toR13
      = shdP_incSlotData tag Rp embDigest bInRow ch (shdP_incTA x rnd.toR13)
          (shdP_incTH Rp embDigest x rnd.toR13 ch) (shdP_epTable (Hdr := Hdr) tag x epR)
          (shdP_incTB Rp x rnd.toR13) rnd.toR13 := by
  unfold shdP_incSlotData
  dsimp only
  rw [shdU1_incCs_eq]

/-- Complete `IncTables` instantiation for W16R2 Stage IN-C (`bRoot` at depth `15` for `shdU1_incTB`). -/
noncomputable def shdU1_incTables {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (H : HIn → Dig) (x : shieldS0.Tok → ℕ)
    (epR : EpxSalt 6) (rnd : IncRandU1) : IncTables (shdVi tag Rp embDigest bInRow) where
  bRoot := rootOf H tag 15 (shdU1_incTB Rp x rnd)
  TA := shdP_incTA x rnd.toR13
  M := shdP_incM rnd.toR13
  TH ch := shdP_incTH Rp embDigest x rnd.toR13 ch
  TE := shdP_epTable (Hdr := Hdr) tag x epR
  slot ch := shdP_incSlotData tag Rp embDigest bInRow ch
    (shdP_incTA x rnd.toR13) (shdP_incTH Rp embDigest x rnd.toR13 ch)
    (shdP_epTable (Hdr := Hdr) tag x epR) (shdU1_incTB Rp x rnd) rnd.toR13

/-- **Main W16R2 Stage IN-C arithmetic theorem**: discharges all 20 conjuncts of `shdP_inc_segComplete`'s
`hArith` AND proves `ClaimTrue` on `R.acc.claims.out` against `shdU1_incTB` (Block 0's carry invariant)
by reusing `shdP_inc_slots_ok` directly! -/
theorem shdU1_inc_arith {Hdr : Type} (H : HIn → Dig) (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (hP : Rp.inp.Valid) (hV : Rp.inp.V = 131072) (embDigest : Dig) (bInRow : ℕ)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x)
    (epR : EpxSalt 6) (rnd : IncRandU1) (t : Tr) (R : IncRun)
    (hR : incProve H (shdVi tag Rp embDigest bInRow)
      (incDataAt H tag shdP_U shdP_hbij (shdVi tag Rp embDigest bInRow) 2 3 256 256
        (shdU1_incTables (Hdr := Hdr) tag Rp embDigest bInRow H x epR rnd) t) t = .ok R) :
    let ct := shdU1_incTables (Hdr := Hdr) tag Rp embDigest bInRow H x epR rnd
    ((∀ s hist acc df ch0, ((ct.slot R.ch).scalar s hist acc df ch0).Canon)
      ∧ (∀ s hist acc df ch0 rho, ∀ w ∈ (ct.slot R.ch).terms s hist acc df ch0 rho, w.Canon)
      ∧ (∀ j, ∀ w ∈ ct.TA.cols j, w.Canon)
      ∧ (∀ j, ∀ w ∈ (ct.TH R.ch).cols j, w.Canon)
      ∧ (∀ j, ∀ w ∈ ct.TE.cols j, w.Canon)
      ∧ (∀ j, (ct.TA.cols j).length = ct.TA.rows.length)
      ∧ (∀ j, ((ct.TH R.ch).cols j).length = (ct.TH R.ch).rows.length)
      ∧ (∀ j, (ct.TE.cols j).length = ct.TE.rows.length)
      ∧ StSlotsSum H ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub R.ch))
          (incElog (shdVi tag Rp embDigest bInRow).pub 14) shdP_U (ct.slot R.ch) Fp2.zero Fp2.zero Fp2.zero 4 [] 0 {} R.t3
      ∧ MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) ct.M 4
      ∧ (∀ i : Fin ((R.acc.fs ++ R.acc.hostFs).map toMF).length,
          (((R.acc.fs ++ R.acc.hostFs).map toMF).get i).value.toK shdP_U
            = mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((R.acc.fs ++ R.acc.hostFs).map toMF) 4)
                (mA shdP_U ct.M 4) i)
      ∧ 41 = ct.TA.rows.length
      ∧ ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) ct.TA
      ∧ (∀ cl ∈ R.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 ct.TA.rows (toZClaim cl))
      ∧ 76 = (ct.TH R.ch).rows.length
      ∧ ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) (ct.TH R.ch)
      ∧ (∀ cl ∈ R.acc.claims.h ++ [(shdVi tag Rp embDigest bInRow).lay.logupSumClaim],
          ClaimTrue shdP_U (2 ^ 12) 12 (ct.TH R.ch).rows (toZClaim cl))
      ∧ 6 = ct.TE.rows.length
      ∧ ColsHonest shdP_U (lagK 8 (by norm_num)) 256 (cosetPt (rootFp 11)) (2 ^ 8 * 2 ^ 3) ct.TE
      ∧ (∀ cl ∈ R.acc.claims.inp, ClaimTrue shdP_U (2 ^ 8) 8 ct.TE.rows (toZClaim cl)))
    ∧ (∀ cl ∈ R.acc.claims.out, ClaimTrue shdP_U (2 ^ 14) 14 (shdU1_incTB Rp x rnd).rows (toZClaim cl)) := by
  intro ct
  obtain ⟨hxV, -, -, -, -⟩ := inSpec_of_adm Rp hV x hx
  obtain ⟨hbad, hch, -, hslotsP, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    incProve_ok H (shdVi tag Rp embDigest bInRow) _ t R hR
  have hchLen : R.ch.length = 15 := by
    rw [hch]
    unfold incCh
    rw [chalVec_length]
    exact (shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)).2.2.2.2
  have hchCan : ∀ a ∈ R.ch, a.Canon := by
    rw [hch]
    exact chalVec_canon H _ _
  have hsdEq := shdU1_incSlotData_eq (Hdr := Hdr) tag Rp embDigest bInRow x epR rnd R.ch
  have hslotsP' : stSlotsProve H
      ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub R.ch))
      (incElog (shdVi tag Rp embDigest bInRow).pub 14)
      (shdP_incSlotData tag Rp embDigest bInRow R.ch (shdP_incTA x rnd.toR13)
        (shdP_incTH Rp embDigest x rnd.toR13 R.ch) (shdP_epTable (Hdr := Hdr) tag x epR)
        (shdP_incTB Rp x rnd.toR13) rnd.toR13)
      Fp2.zero Fp2.zero Fp2.zero 4 [] 0 {} R.t3 = .ok (R.seg.core.slots, R.recs, R.acc, R.t4) := by
    rw [← hsdEq]
    exact hslotsP
  have hsl := shdP_inc_slots_ok (Hdr := Hdr) H tag Rp hP hV embDigest bInRow x hx epR rnd.toR13 R.ch
    hchLen hchCan hbad 4 0 (by norm_num) [] {} R.t3
  have hinv0 : IncAccInv (shdP_incTA x rnd.toR13) (shdP_incTH Rp embDigest x rnd.toR13 R.ch)
      (shdP_epTable (Hdr := Hdr) tag x epR) (shdP_incTB Rp x rnd.toR13) (shdP_incM rnd.toR13) {} :=
    ⟨rfl, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ h => by simp at h⟩
  obtain ⟨hhostNil, hclA, hclH, hclE, hclB_r13, hfsOk⟩ :=
    hsl.2 hinv0 R.seg.core.slots R.recs R.acc R.t4 hslotsP'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hclA, ?_, ?_, ?_, ?_, ?_, hclE⟩, ?_⟩
  · intro _ _ _ _ _; exact ofK_canon shdP_U shdP_hbij _
  · intro _ _ _ _ _ _ w hw; exact stgPrivVals_canon shdP_U shdP_hbij _ _ _ _ _ w hw
  · exact mkPcsTable_cols_canon 12 2 256 (by norm_num) _ _
  · exact mkPcsTable_cols_canon 12 2 256 (by norm_num) _ _
  · exact shdP_epTable_cols_canon (Hdr := Hdr) tag x epR
  · exact mkPcsTable_cols_length 12 2 256 (by norm_num) _ _
  · exact mkPcsTable_cols_length 12 2 256 (by norm_num) _ _
  · exact shdP_epTable_cols_length (Hdr := Hdr) tag x epR
  · dsimp only [ct, shdU1_incTables]; rw [hsdEq]; exact hsl.1
  · exact mkMTable_honest 4 rnd.mA rnd.mBRe rnd.mBIm rnd.mURe rnd.mUIm rnd.mSalts
  · intro i
    have hmem : (R.acc.fs ++ R.acc.hostFs)[i.val]'(by simpa using i.isLt) ∈ R.acc.fs := by
      have hall : ∀ y, y ∈ R.acc.fs ++ R.acc.hostFs → y ∈ R.acc.fs := by
        rw [hhostNil, List.append_nil]; exact fun _ h => h
      exact hall _ (List.getElem_mem (l := R.acc.fs ++ R.acc.hostFs) (n := i.val) (by simpa using i.isLt))
    have hget : ((R.acc.fs ++ R.acc.hostFs).map toMF).get i
        = toMF ((R.acc.fs ++ R.acc.hostFs)[i.val]'(by simpa using i.isLt)) := by
      rw [List.get_eq_getElem, List.getElem_map]
    unfold mTrue wtOf
    rw [hget]
    exact hfsOk _ hmem
  · exact (shdP_incTA_rows_len x rnd.toR13).symm
  · exact shdP_incTA_colsHonest x rnd.toR13
  · exact (shdP_incTH_rows_len Rp embDigest x rnd.toR13 R.ch).symm
  · exact shdP_incTH_colsHonest Rp embDigest x rnd.toR13 R.ch
  · intro cl hcl
    rcases List.mem_append.mp hcl with h1 | h2
    · exact hclH cl h1
    · rw [List.mem_singleton.mp h2]
      exact shdP_inc_logupSumClaim_true tag Rp embDigest bInRow x hxV rnd.toR13 R.ch
  · exact (shdP_epTable_rows_length (Hdr := Hdr) tag x epR).symm
  · exact shdP_epTable_colsHonest (Hdr := Hdr) tag x epR
  · intro cl hcl
    exact (claimTrue_iff_of_tabMat_eq 38 14 (shdU1_incTB Rp x rnd).rows (shdP_incTB Rp x rnd.toR13).rows
      (shdU1_incTB_rows_len Rp x rnd) (shdP_incTB_rows_len Rp x rnd.toR13)
      (shdU1_incTB_tabMat_eq Rp x rnd) cl).mpr (hclB_r13 cl hcl)

/-- **Top-level W16R2 Stage IN-C `SegComplete` theorem**: discharges `hsegIn` of
`RunShieldU1OpenShell.sshU1_productionReadyL_epP_openShell` directly via `shdP_inc_segComplete`. -/
theorem shdU1_inc_segComplete_of_adm {Hdr Coins : Type} (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (Rp : ClassifyRunPublicP shieldS0) (hP : Rp.inp.Valid) (hV : Rp.inp.V = 131072)
    (embDigest : Dig) (bInRow : ℕ)
    (epBase : Coins → EpxSalt 6) (rndOf : Coins → IncRandU1)
    (stOf : (QB Lq → Dig) → (shieldS0.Tok → ℕ) → Coins → ClsStmt Hdr)
    (hInRoot : ∀ G x c, (classifyModelP Rp).admissible x →
      (stOf G x c).inRoot = honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr (Hdr := Hdr) tag hL20) G x (epBase c)) :
    SegComplete (classifyModelP Rp).admissible (fun G : QB Lq → Dig => liftH G) stOf
      (inSegP _ (shdP_incP tag Rp embDigest bInRow (fun H _ x c =>
        shdU1_incTables (Hdr := Hdr) tag Rp embDigest bInRow H x (epBase c) (rndOf c))))
      (inSeg (incStageV (fun _ : Hdr => shdVi tag Rp embDigest bInRow) (fun _ => shdGi tag Rp embDigest bInRow))) :=
  shdP_inc_segComplete tag Rp embDigest bInRow (classifyModelP Rp).admissible
    (fun G : QB Lq → Dig => liftH G) stOf
    (fun H _ x c => shdU1_incTables (Hdr := Hdr) tag Rp embDigest bInRow H x (epBase c) (rndOf c))
    (fun G x c hx => by
      rw [hInRoot G x c hx]
      exact shdP_epTable_root (Hdr := Hdr) tag Lq hL20 G x (epBase c))
    (fun G x c t R hx hR =>
      (shdU1_inc_arith (Hdr := Hdr) (liftH G) tag Rp hP hV embDigest bInRow x hx (epBase c) (rndOf c) t R hR).1)

end StageInU1

/-! ## 3. W16R2 Stage OUT-C (`shdU1_outcV`, `blr = 1`, `bq = 280`, depth `15` — zero slot re-proofs via `r13Proxy`) -/

section StageOutU1Abstract

open Classical in
/-- Repaired `outcDataAt` for an abstract W16R2 Stage OUT-C verifier `V : OutcV`:
opens `B_out` at `w16r2Prm` (depth `15`) and checks both `cr.root = rootOf H tag 15 C.TB`
AND `ClaimTrue` on every pending carry claim. -/
noncomputable def outcDataAt_abs_u1 (tag : MTag) (H : HIn → Dig) (V : OutcV) (C : OutcTables V) (t : Tr) :
    OutcData V where
  aRoot := rootOf H tag 14 C.TA
  maskRoot := rootOf H tag 12 (mTab 8 (cosetPt (rootFp 12)) C.M)
  hRoot := fun ch => rootOf H tag 14 (C.TH ch)
  slot := C.slot
  mOpen := bMask H tag shdP_U shdP_hbij C.M 8
  aOpen := bOpen H tag ⟨12, 4, 256, 256⟩ 14 C.TA
  hOpen := bOpen H tag ⟨12, 4, 256, 256⟩ 14
    (C.TH (outcChOf H V (rootOf H tag 14 C.TA) (rootOf H tag 12 (mTab 8 (cosetPt (rootFp 12)) C.M)) t))
  bOpen := bOpen H tag w16r2Prm 15 C.TB
  own cr := decide (cr.root = rootOf H tag 15 C.TB
    ∧ ∀ cl ∈ cr.pending, ClaimTrue shdP_U (2 ^ 14) 14 C.TB.rows (toZClaim cl))

open Classical in
/-- Bounded `outcVerify_of_tables` for an abstract W16R2 Stage OUT-C verifier `V : OutcV`. -/
private theorem outcVerify_of_tables_abs_u1 (H : HIn → Dig) (tag : MTag) (V : OutcV)
    (hVm : V.maskVerify = maskField tag 8)
    (hVa : ∀ (H' : HIn → Dig) root cl o t, V.pcsVerify H' .a root cl o t = pcsAt tag 12 2 256 H' root V.lay.aRows cl o t)
    (hVh : ∀ (H' : HIn → Dig) root cl o t, V.pcsVerify H' .h root cl o t = pcsAt tag 12 2 256 H' root V.lay.hRows cl o t)
    (hVb : ∀ (H' : HIn → Dig) root cl o t, V.bVerify H' root cl o t = pcsAt tag 14 1 280 H' root 38 cl o t)
    (hns : V.lay.ns = 8) (hdB : V.blk.path = 14) (hdBD : V.bd.path = 15)
    (haR : V.lay.aRows = 76) (hhR : V.lay.hRows = 38)
    (C : OutcTables V) (cr : Carry) (t : Tr) (R : OutcRun)
    (h : outcProve H V (outcDataAt_abs_u1 tag H V C t) cr t = .ok R)
    (hslots : SlotsSum H V.bp shdP_U C.slot
      (OutcV.bga R.ch).1 (OutcV.bga R.ch).2.1 (OutcV.bga R.ch).2.2 8 [] 0 {} R.t3)
    (hMh : MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) C.M 8)
    (hMt : ∀ i : Fin ((R.acc.fs ++ R.acc.hostFs).map toMF).length,
      (((R.acc.fs ++ R.acc.hostFs).map toMF).get i).value.toK shdP_U
        = mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((R.acc.fs ++ R.acc.hostFs).map toMF) 8)
            (mA shdP_U C.M 8) i)
    (hrA : 76 = C.TA.rows.length)
    (hcA : ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) C.TA)
    (htA : ∀ c ∈ R.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 C.TA.rows (toZClaim c))
    (hrH : 38 = (C.TH R.ch).rows.length)
    (hcH : ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) (C.TH R.ch))
    (htH : ∀ c ∈ R.acc.claims.h ++ [V.lay.logupSumClaim],
      ClaimTrue shdP_U (2 ^ 12) 12 (C.TH R.ch).rows (toZClaim c))
    (hrB : 38 = C.TB.rows.length)
    (hcB : ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) C.TB)
    (htB_inp : ∀ c ∈ R.acc.claims.inp, ClaimTrue shdP_U (2 ^ 14) 14 C.TB.rows (toZClaim c)) :
    V.verify H cr.root cr.pending R.seg t = .ok R.t8 := by
  let D := outcDataAt_abs_u1 tag H V C t
  obtain ⟨hown, -, hch, ht3, hs, hfs, hout, hcA', hcH', hcB', hbr, haR', hmR, hhR', hmo, hao, hho, hcl, ht8⟩ :=
    outcProve_ok H V D cr t R h
  have haR0 := haR'
  have hmR0 := hmR
  have hhR0 := hhR'
  dsimp only [D, outcDataAt_abs_u1] at hown hs haR' hmR hhR' hmo hao hho hcl ht8
  have hown' : cr.root = rootOf H tag 15 C.TB
      ∧ ∀ cl ∈ cr.pending, ClaimTrue shdP_U (2 ^ 14) 14 C.TB.rows (toZClaim cl) :=
    of_decide_eq_true hown
  have hroot := hown'.1
  have htB : ∀ c ∈ cr.pending ++ R.acc.claims.inp, ClaimTrue shdP_U (2 ^ 14) 14 C.TB.rows (toZClaim c) := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hown'.2 c h1
    · exact htB_inp c h2
  have hdeg : ∀ j, j < 8 → 1 ≤ slotD V.bp (0 + j) ∧ slotD V.bp (0 + j) < gP := by
    intro j hj
    rw [Nat.zero_add]
    obtain ⟨h1, h5, -⟩ := rc_outcBounds V j hj
    exact ⟨h1, lt_of_le_of_lt h5 (by norm_num [gP])⟩
  have hloop : slotsLoop H V.bp (OutcV.bga R.ch).1 (OutcV.bga R.ch).2.1 (OutcV.bga R.ch).2.2
      [] 0 R.seg.core.slots {} R.t3 = .ok (R.recs, R.acc, R.t4) := by
    generalize hm : V.lay.ns = m at hs
    have hm8 : 8 = m := hns.symm.trans hm
    rw [hm8] at hdeg hslots
    exact slotsLoop_of_prove_bd H V.bp shdP_U shdP_hU C.slot
      (OutcV.bga R.ch).1 (OutcV.bga R.ch).2.1 (OutcV.bga R.ch).2.2 m [] 0 {} R.t3
      R.seg.core.slots R.recs R.acc R.t4 hdeg hslots hs
  have hchO : outcChOf H V (rootOf H tag 14 C.TA)
      (rootOf H tag 12 (mTab 8 (cosetPt (rootFp 12)) C.M)) t = R.ch := hch.symm
  have hmo' : (R.seg.core.maskOpen, R.t5) = bMask H tag shdP_U shdP_hbij C.M 8 (R.acc.fs ++ R.acc.hostFs) R.t4 := hmo
  have hao' : (R.seg.core.aOpen, R.t6) = bOpen H tag ⟨12, 4, 256, 256⟩ 14 C.TA R.acc.claims.a R.t5 := hao
  have hho' : (R.seg.core.hOpen, R.t7) = bOpen H tag ⟨12, 4, 256, 256⟩ 14 (C.TH R.ch)
      (R.acc.claims.h ++ [V.lay.logupSumClaim]) R.t6 := by
    rw [hchO] at hho; exact hho
  have hcl' : R.seg.closes = [(bOpen H tag w16r2Prm 15 C.TB (cr.pending ++ R.acc.claims.inp) R.t7).1] := hcl
  have ht8' : R.t8 = (bOpen H tag w16r2Prm 15 C.TB (cr.pending ++ R.acc.claims.inp) R.t7).2 := ht8
  have hm1 : R.seg.core.maskOpen = (bMask H tag shdP_U shdP_hbij C.M 8 (R.acc.fs ++ R.acc.hostFs) R.t4).1 :=
    congrArg Prod.fst hmo'
  have hm2 : R.t5 = (bMask H tag shdP_U shdP_hbij C.M 8 (R.acc.fs ++ R.acc.hostFs) R.t4).2 :=
    congrArg Prod.snd hmo'
  have ha1 : R.seg.core.aOpen = (bOpen H tag ⟨12, 4, 256, 256⟩ 14 C.TA R.acc.claims.a R.t5).1 :=
    congrArg Prod.fst hao'
  have ha2 : R.t6 = (bOpen H tag ⟨12, 4, 256, 256⟩ 14 C.TA R.acc.claims.a R.t5).2 :=
    congrArg Prod.snd hao'
  have hh1 : R.seg.core.hOpen = (bOpen H tag ⟨12, 4, 256, 256⟩ 14 (C.TH R.ch)
      (R.acc.claims.h ++ [V.lay.logupSumClaim]) R.t6).1 := congrArg Prod.fst hho'
  have hh2 : R.t7 = (bOpen H tag ⟨12, 4, 256, 256⟩ 14 (C.TH R.ch)
      (R.acc.claims.h ++ [V.lay.logupSumClaim]) R.t6).2 := congrArg Prod.snd hho'
  have hnn : (⟨12, 4, 256, 256⟩ : PcsPrm).nn = 2 ^ 14 := by norm_num [PcsPrm.nn]
  have hnnB : w16r2Prm.nn = 2 ^ 15 := by norm_num [PcsPrm.nn, w16r2Prm]
  have hnQB : 0 < w16r2Prm.nQ := by norm_num [w16r2Prm]
  refine (outcVerify_ok_iff H V cr.root cr.pending R.seg t R.t8).mpr
    ⟨by rw [hcl']; rfl, hbr, ?_, ?_, ?_, ?_, R.ch, R.recs, R.acc, R.t4, R.t5, R.t6, R.t7,
      ?_, hfs, ?_, hout, hcA', ?_, hcH', ?_, hcB', ?_⟩
  · rw [ha1, hdB]; exact bOpen_pathsDepth H tag "stage OUT-C A" ⟨12, 4, 256, 256⟩ 14 hnn (by norm_num) C.TA _ _ 0
  · rw [hh1, hdB]; exact bOpen_pathsDepth H tag "stage OUT-C H" ⟨12, 4, 256, 256⟩ 14 hnn (by norm_num) _ _ _ 0
  · rw [hm1]; exact bMask_pathsDepth H tag shdP_U shdP_hbij "M" C.M 8 _ _ 0
  · rw [hcl', hdBD]; exact bOpen_pathsDepth H tag "B_out" w16r2Prm 15 hnnB hnQB C.TB _ _ 0
  · have e1 : ((absorbRoot H (V.frame H t) labA R.seg.core.aRoot V.bp.aRows V.bp.logCols).absorb H labM
        R.seg.core.maskRoot.toList).challengeFp2Vec H 2 = outcCh H V D t := by
      simp only [outcCh, haR0, hmR0]
    show (match slotsLoop H V.bp (OutcV.bga (((absorbRoot H (V.frame H t) labA R.seg.core.aRoot V.bp.aRows
        V.bp.logCols).absorb H labM R.seg.core.maskRoot.toList).challengeFp2Vec H 2).1).1
        (OutcV.bga (((absorbRoot H (V.frame H t) labA R.seg.core.aRoot V.bp.aRows V.bp.logCols).absorb H labM
          R.seg.core.maskRoot.toList).challengeFp2Vec H 2).1).2.1
        (OutcV.bga (((absorbRoot H (V.frame H t) labA R.seg.core.aRoot V.bp.aRows V.bp.logCols).absorb H labM
          R.seg.core.maskRoot.toList).challengeFp2Vec H 2).1).2.2 [] 0 R.seg.core.slots {}
        (absorbRoot H (((absorbRoot H (V.frame H t) labA R.seg.core.aRoot V.bp.aRows V.bp.logCols).absorb H labM
          R.seg.core.maskRoot.toList).challengeFp2Vec H 2).2 labH R.seg.core.hRoot V.bp.hRows V.bp.logCols) with
      | .ok r => (.ok ((((absorbRoot H (V.frame H t) labA R.seg.core.aRoot V.bp.aRows V.bp.logCols).absorb H labM
          R.seg.core.maskRoot.toList).challengeFp2Vec H 2).1, r) : Except String _)
      | .error e => .error e) = .ok (R.ch, R.recs, R.acc, R.t4)
    rw [e1, hhR0, hch, ← ht3]
    rw [hch] at hloop
    rw [hloop]
  · rw [hVm, hmR, hm1, hm2]
    exact maskField_of_prove H tag shdP_U shdP_hbij shdP_hU C.M 8 hMh _ hMt _
  · rw [haR', ha1, ha2, hVa, haR, hrA]
    exact pcsAt_of_prove H tag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num) C.TA hcA _ htA _
  · rw [hhR', hh1, hh2, hVh, hhR, hrH]
    exact pcsAt_of_prove H tag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num) (C.TH R.ch) hcH _ htH _
  · rw [hroot, hcl', ht8', hVb, hrB]
    exact pcsAt_of_prove H tag shdP_U shdP_hU 14 1 280 (by norm_num) (by norm_num) C.TB
      (by simpa only [show (2 : ℕ) ^ 14 * 2 ^ 1 = 2 ^ 15 by norm_num] using hcB) _ htB _

/-- Abstract-`V` `StageOutOK` proof at W16R2 boundary dimensions (`shdU1_blkDim`, `w16r2Prm`, depth `15`). -/
private theorem outc_stageOutOK_abs_u1 {Hdr Coins Γ : Type} (tag : MTag) (V : ℕ → OutcV)
    (hgeom : ∀ v, (V v).geom = (V 0).geom)
    (hVm : ∀ v, (V v).maskVerify = maskField tag 8)
    (hVa : ∀ v (H' : HIn → Dig) root cl o t, (V v).pcsVerify H' .a root cl o t = pcsAt tag 12 2 256 H' root (V v).lay.aRows cl o t)
    (hVh : ∀ v (H' : HIn → Dig) root cl o t, (V v).pcsVerify H' .h root cl o t = pcsAt tag 12 2 256 H' root (V v).lay.hRows cl o t)
    (hVb : ∀ v (H' : HIn → Dig) root cl o t, (V v).bVerify H' root cl o t = pcsAt tag 14 1 280 H' root 38 cl o t)
    (hns : ∀ v, (V v).lay.ns = 8) (hmR : ∀ v, (V v).lay.mRows = 2 * 8 + 4)
    (hlt : ∀ v, (V v).pub.lt = 12) (hblk : ∀ v, (V v).blk = shdP_stgDim) (hbd : ∀ v, (V v).bd = shdU1_blkDim)
    (haR : ∀ v, (V v).lay.aRows = 76) (hhR : ∀ v, (V v).lay.hRows = 38)
    (hbLog : ∀ v, (V v).geo.bLogN = 14) (hbS : ∀ v, (V v).geo.bSites = 2) (hbR : ∀ v, (V v).geo.bRows = 38)
    (adm : (shieldS0.Tok → ℕ) → Prop) (hOf : Γ → HIn → Dig)
    (stOf : Γ → (shieldS0.Tok → ℕ) → Coins → ClsStmt Hdr)
    (C : (HIn → Dig) → (s : ClsStmt Hdr) → (shieldS0.Tok → ℕ) → Coins → OutcTables (V s.verdict))
    (hArith : ∀ g x c cr t R, adm x →
      outcProve (hOf g) (V (stOf g x c).verdict)
        (outcDataAt_abs_u1 tag (hOf g) (V (stOf g x c).verdict) (C (hOf g) (stOf g x c) x c) t) cr t = .ok R →
      let v := (stOf g x c).verdict
      let ct := C (hOf g) (stOf g x c) x c
      (∀ s hist acc df ch0, (ct.slot.scalar s hist acc df ch0).Canon)
      ∧ (∀ s hist acc df ch0 rho, ∀ w ∈ ct.slot.terms s hist acc df ch0 rho, w.Canon)
      ∧ (∀ j, ∀ w ∈ ct.TA.cols j, w.Canon)
      ∧ (∀ j, ∀ w ∈ (ct.TH R.ch).cols j, w.Canon)
      ∧ (∀ j, ∀ w ∈ ct.TB.cols j, w.Canon)
      ∧ (∀ j, (ct.TA.cols j).length = ct.TA.rows.length)
      ∧ (∀ j, ((ct.TH R.ch).cols j).length = (ct.TH R.ch).rows.length)
      ∧ (∀ j, (ct.TB.cols j).length = ct.TB.rows.length)
      ∧ SlotsSum (hOf g) (V v).bp shdP_U ct.slot
          (OutcV.bga R.ch).1 (OutcV.bga R.ch).2.1 (OutcV.bga R.ch).2.2 8 [] 0 {} R.t3
      ∧ MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) ct.M 8
      ∧ (∀ i : Fin ((R.acc.fs ++ R.acc.hostFs).map toMF).length,
          (((R.acc.fs ++ R.acc.hostFs).map toMF).get i).value.toK shdP_U
            = mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((R.acc.fs ++ R.acc.hostFs).map toMF) 8)
                (mA shdP_U ct.M 8) i)
      ∧ 76 = ct.TA.rows.length
      ∧ ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) ct.TA
      ∧ (∀ cl ∈ R.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 ct.TA.rows (toZClaim cl))
      ∧ 38 = (ct.TH R.ch).rows.length
      ∧ ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) (ct.TH R.ch)
      ∧ (∀ cl ∈ R.acc.claims.h ++ [(V v).lay.logupSumClaim],
          ClaimTrue shdP_U (2 ^ 12) 12 (ct.TH R.ch).rows (toZClaim cl))
      ∧ 38 = ct.TB.rows.length
      ∧ ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) ct.TB
      ∧ (∀ cl ∈ R.acc.claims.inp, ClaimTrue shdP_U (2 ^ 14) 14 ct.TB.rows (toZClaim cl))) :
    StageOutOK adm hOf stOf (outcStageV (fun (_ : Hdr) v => V v) (fun _ => rcOutcGeom (V 0) 28))
      { prove := fun H s x c cr t =>
          match outcProve H (V s.verdict) (outcDataAt_abs_u1 tag H (V s.verdict) (C H s x c) t) cr t with
          | .error _ => .error ()
          | .ok R => .ok (R.seg, R.t8)
        encode := fun _ bnd start seg e => encStage (rcOutcGeom (V 0) 28) bnd start seg e } := by
  intro g x c bnd cr t seg t' hx hrun
  let v := (stOf g x c).verdict
  let G := rcOutcGeom (V 0) 28
  let ct := C (hOf g) (stOf g x c) x c
  let D := outcDataAt_abs_u1 tag (hOf g) (V v) ct t
  cases hR : outcProve (hOf g) (V v) D cr t with
  | error _ =>
    change (match outcProve (hOf g) (V v) D cr t with | Except.error _ => Except.error () | Except.ok R => _) = _ at hrun
    rw [hR] at hrun; cases hrun
  | ok R =>
    change (match outcProve (hOf g) (V v) D cr t with | Except.error _ => Except.error () | Except.ok R => _) = _ at hrun
    rw [hR] at hrun
    simp only [Except.ok.injEq] at hrun
    cases hrun
    obtain ⟨hSc, hTm, hcanA, hcanH, hcanB, hlenA, hlenH, hlenB,
      hslots, hMh, hMt, hrA, hcA, htA, hrH, hcH, htH, hrB, hcB, htB_inp⟩ := hArith g x c cr t R hx hR
    obtain ⟨-, -, hch, -, hs, -, -, hcA', hcH', hcB', hbr, -, -, -, hmo, hao, hho, hcl, -⟩ :=
      outcProve_ok (hOf g) (V v) D cr t R hR
    have hchO : outcChOf (hOf g) (V v) (rootOf (hOf g) tag 14 ct.TA)
        (rootOf (hOf g) tag 12 (mTab 8 (cosetPt (rootFp 12)) ct.M)) t = R.ch := hch.symm
    dsimp only [D, outcDataAt_abs_u1] at hs hmo hao hho hcl
    have hm1 : R.seg.core.maskOpen = (bMask (hOf g) tag shdP_U shdP_hbij ct.M 8 (R.acc.fs ++ R.acc.hostFs) R.t4).1 :=
      congrArg Prod.fst hmo
    have ha1 : R.seg.core.aOpen = (bOpen (hOf g) tag ⟨12, 4, 256, 256⟩ 14 ct.TA R.acc.claims.a R.t5).1 :=
      congrArg Prod.fst hao
    have hh1 : R.seg.core.hOpen = (bOpen (hOf g) tag ⟨12, 4, 256, 256⟩ 14 (ct.TH R.ch)
        (R.acc.claims.h ++ [(V v).lay.logupSumClaim]) R.t6).1 := by
      rw [hchO] at hho; exact congrArg Prod.fst hho
    have hcl' : R.seg.closes = [(bOpen (hOf g) tag w16r2Prm 15 ct.TB (cr.pending ++ R.acc.claims.inp) R.t7).1] := hcl
    have hnn : (⟨12, 4, 256, 256⟩ : PcsPrm).nn = 2 ^ 14 := by norm_num [PcsPrm.nn]
    have hnnB : w16r2Prm.nn = 2 ^ 15 := by norm_num [PcsPrm.nn, w16r2Prm]
    have hnQB : 0 < w16r2Prm.nQ := by norm_num [w16r2Prm]
    have ⟨hslLen, hslCan, hslSh⟩ :
        R.seg.core.slots.length = (V v).lay.ns
          ∧ (∀ p ∈ R.seg.core.slots, SlotCanon p)
          ∧ (∀ (i : ℕ) (p : SlotProof) (s' : ℕ × ℕ × ℕ) (t' : ℕ),
              R.seg.core.slots[i]? = some p → (V v).bp.geom.slots[0 + i]? = some s' →
              (V v).bp.geom.terms[0 + i]? = some t' →
              p.rounds.length = s'.1 + s'.2.1 ∧ (∀ r ∈ p.rounds, r.length = s'.2.2 + 1) ∧ p.terms.length = t') := by
      have hsl' := hslots
      generalize hm : (V v).lay.ns = m at hs ⊢
      have hm8 : 8 = m := (hns v).symm.trans hm
      rw [hm8] at hsl'
      exact slotsProve_shape_canon (hOf g) (V v).bp shdP_U ct.slot
        (OutcV.bga R.ch).1 (OutcV.bga R.ch).2.1 (OutcV.bga R.ch).2.2 hSc hTm
        m [] 0 {} R.t3 R.seg.core.slots R.recs R.acc R.t4 hsl' hs
    have hcan : CoreCanon R.seg.core := by
      refine ⟨hslCan, ?_, ?_, ?_⟩
      · rw [hm1]; exact bMask_canon (hOf g) tag shdP_U shdP_hbij ct.M 8 _ _
      · rw [ha1]; exact bOpen_canon (hOf g) tag ⟨12, 4, 256, 256⟩ 14 hnn (by norm_num) ct.TA hcanA _ _
      · rw [hh1]; exact bOpen_canon (hOf g) tag ⟨12, 4, 256, 256⟩ 14 hnn (by norm_num) (ct.TH R.ch) hcanH _ _
    have hmSh := bMask_shape (hOf g) tag shdP_U shdP_hbij ct.M 8 (R.acc.fs ++ R.acc.hostFs) R.t4
    have haSh := bOpen_shape (hOf g) tag ⟨12, 4, 256, 256⟩ 14 hnn (by norm_num) ct.TA hlenA R.acc.claims.a R.t5
    have hhSh := bOpen_shape (hOf g) tag ⟨12, 4, 256, 256⟩ 14 hnn (by norm_num) (ct.TH R.ch) hlenH
      (R.acc.claims.h ++ [(V v).lay.logupSumClaim]) R.t6
    have hbSh := bOpen_shape (hOf g) tag w16r2Prm 15 hnnB hnQB ct.TB hlenB
      (cr.pending ++ R.acc.claims.inp) R.t7
    have hlogN : (V v).lay.logN = 12 := hlt v
    have hgA : (groupZclaims (R.acc.claims.a.map toZClaim) ct.TA.rows.length 12).length = outcAGroups := by
      have hcA12 : checkOpeningExec (hOf g) ⟨(V v).lay.aRows, (V v).lay.aSiteRows, none, (V v).lay.aProx, outcAGroups⟩
          12 R.acc.claims.a R.t5 = .ok () := by
        unfold OutcV.checkOpening at hcA'; rw [hlogN] at hcA'; exact hcA'
      exact groupZclaims_length_of_checkOpeningExec (hOf g) _ 12 ct.TA.rows.length R.acc.claims.a R.t5 hcA12
    have hgH : (groupZclaims ((R.acc.claims.h ++ [(V v).lay.logupSumClaim]).map toZClaim) (ct.TH R.ch).rows.length 12).length
        = outcHGroups := by
      have hcH12 : checkOpeningExec (hOf g) ⟨(V v).lay.hRows, (V v).lay.hSiteRows, some (V v).lay.hURows, (V v).lay.hProx, outcHGroups⟩
          12 (R.acc.claims.h ++ [(V v).lay.logupSumClaim]) R.t6 = .ok () := by
        unfold OutcV.checkOpening at hcH'; rw [hlogN] at hcH'; exact hcH'
      exact groupZclaims_length_of_checkOpeningExec (hOf g) _ 12 (ct.TH R.ch).rows.length _ R.t6 hcH12
    have hgB : (groupZclaims ((cr.pending ++ R.acc.claims.inp).map toZClaim) ct.TB.rows.length 14).length = 2 := by
      unfold OutcV.bCheck at hcB'
      rw [hbLog v, hbS v] at hcB'
      exact groupZclaims_length_of_checkOpeningExec (hOf g) _ 14 ct.TB.rows.length _ R.t7 hcB'
    have hsh : CoreShape G.g R.seg.core := by
      change CoreShape (V 0).geom R.seg.core
      rw [← hgeom v]
      refine ⟨hslLen.trans (List.length_map _).symm, fun i p s t' hp hs' ht' =>
          hslSh i p s t' hp (by rw [Nat.zero_add]; exact hs') (by rw [Nat.zero_add]; exact ht'),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hm1]; exact hmSh.1
      · rw [hm1]; exact hmSh.2.1
      · rw [hm1]; exact hmSh.2.2.1
      · rw [hm1]; intro col hcol
        obtain ⟨h1, h2, h3⟩ := hmSh.2.2.2 col hcol
        exact ⟨h1, h2.trans (hmR v).symm, h3⟩
      · intro o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · rw [ha1]; dsimp only [OutcV.geom]; rw [hblk v]; dsimp only [shdP_stgDim]
          exact ⟨haSh.2.2.1, haSh.2.1, haSh.2.2.2.1, fun col hcol => ⟨(haSh.2.2.2.2 col hcol).1, (haSh.2.2.2.2 col hcol).2.2⟩⟩
        · rw [hh1]; dsimp only [OutcV.geom]; rw [hblk v]; dsimp only [shdP_stgDim]
          exact ⟨hhSh.2.2.1, hhSh.2.1, hhSh.2.2.2.1, fun col hcol => ⟨(hhSh.2.2.2.2 col hcol).1, (hhSh.2.2.2.2 col hcol).2.2⟩⟩
      · rw [ha1, haSh.1, hgA]; rfl
      · rw [hh1, hhSh.1, hgH]; rfl
      · intro col hcol; rw [ha1] at hcol
        exact (haSh.2.2.2.2 col hcol).2.1.trans (hrA.symm.trans (haR v).symm)
      · intro col hcol; rw [hh1] at hcol
        exact (hhSh.2.2.2.2 col hcol).2.1.trans (hrH.symm.trans (hhR v).symm)
    have hclose : List.Forall₂ CloseOk G.closes R.seg.closes := by
      rw [hcl']
      refine List.Forall₂.cons ⟨?_, ?_, by change (V 0).bd.encCols ≤ 2 ^ 64; rw [hbd 0]; norm_num [shdU1_blkDim, Exec.Block.Join.W16U1.Cover.covDimW16]⟩ List.Forall₂.nil
      · exact bOpen_canon (hOf g) tag w16r2Prm 15 hnnB hnQB ct.TB hcanB _ _
      · change HidingShape (V 0).bd (V 0).geo.bSites (V 0).geo.bRows _; rw [hbd 0, hbS 0, hbR 0]
        refine ⟨hbSh.1.trans hgB, hbSh.2.1, hbSh.2.2.1, hbSh.2.2.2.1, fun col hcol => ?_⟩
        obtain ⟨hj, hclen, hcp⟩ := hbSh.2.2.2.2 col hcol
        exact ⟨hj, hclen.trans hrB.symm, hcp⟩
    have hbr_eq : R.seg.bRoot.isSome = G.hasB := by rw [hbr]; rfl
    have hdomBlk : G.g.blk.encCols ≤ 2 ^ 64 := by change (V 0).blk.encCols ≤ 2 ^ 64; rw [hblk 0]; norm_num [shdP_stgDim]
    have hmd : G.g.maskDom ≤ 2 ^ 64 := by change 4096 ≤ 2 ^ 64; norm_num
    refine ⟨?_, ?_⟩
    · exact decodeStage_enc G (rc_outcGeom_gt (V 0)) hmd hdomBlk rfl bnd (posTag (hOf g) t) R.seg (posTag (hOf g) R.t8)
        hcan hsh hbr_eq hclose (encStage_length G (rc_outcGeom_gt (V 0)) rfl _ _ _ _ hsh hbr_eq hclose)
    · exact outcVerify_of_tables_abs_u1 (hOf g) tag (V v) (hVm v) (hVa v) (hVh v) (hVb v) (hns v)
        (by rw [hblk v]; rfl) (by rw [hbd v]; rfl) (haR v) (hhR v) ct cr t R hR
        hslots hMh hMt hrA hcA htA hrH hcH htH hrB hcB htB_inp

/-- Abstract transcript-indexed W16R2 `StageOutP` for any `V : ℕ → OutcV`. -/
noncomputable def outcP_abs_u1 {Hdr Coins : Type} (tag : MTag) (V : ℕ → OutcV)
    (C : (HIn → Dig) → (s : ClsStmt Hdr) → (shieldS0.Tok → ℕ) → Coins → OutcTables (V s.verdict)) :
    StageOutP (ClsStmt Hdr) (shieldS0.Tok → ℕ) Coins
      (outcStageV (fun (_ : Hdr) v => V v) (fun _ => rcOutcGeom (V 0) 28)) where
  prove H s x c cr t :=
    match outcProve H (V s.verdict) (outcDataAt_abs_u1 tag H (V s.verdict) (C H s x c) t) cr t with
    | .error _ => .error ()
    | .ok R => .ok (R.seg, R.t8)
  encode _ bnd start seg e := encStage (rcOutcGeom (V 0) 28) bnd start seg e

private theorem outcVAt_u1_maskVerify (tag : MTag) (pub : OutcPub) (geo : OutcGeo) (blk bd : Dim) (si lr blr q bq : ℕ) :
    (outcVAt tag pub geo blk bd si lr blr q bq).maskVerify = maskField tag 8 := rfl

private theorem outcVAt_u1_pcsVerify_a (tag : MTag) (pub : OutcPub) (geo : OutcGeo) (blk bd : Dim) (si lr blr q bq : ℕ)
    (hlt : pub.lt = 12) (H' : HIn → Dig) (root : Dig) (cl : List Exec.Block.ZClaim) (o : Exec.Block.OpeningZk) (t : Tr) :
    (outcVAt tag pub geo blk bd si lr blr q bq).pcsVerify H' .a root cl o t
      = pcsAt tag 12 lr q H' root (outcVAt tag pub geo blk bd si lr blr q bq).lay.aRows cl o t := by
  show pcsAt tag pub.lt lr q H' root (outcLay pub geo.bLogN).aRows cl o t = _
  rw [hlt]; rfl

private theorem outcVAt_u1_pcsVerify_h (tag : MTag) (pub : OutcPub) (geo : OutcGeo) (blk bd : Dim) (si lr blr q bq : ℕ)
    (hlt : pub.lt = 12) (H' : HIn → Dig) (root : Dig) (cl : List Exec.Block.ZClaim) (o : Exec.Block.OpeningZk) (t : Tr) :
    (outcVAt tag pub geo blk bd si lr blr q bq).pcsVerify H' .h root cl o t
      = pcsAt tag 12 lr q H' root (outcVAt tag pub geo blk bd si lr blr q bq).lay.hRows cl o t := by
  show pcsAt tag pub.lt lr q H' root (outcLay pub geo.bLogN).hRows cl o t = _
  rw [hlt]; rfl

private theorem outcVAt_u1_bVerify (tag : MTag) (pub : OutcPub) (geo : OutcGeo) (blk bd : Dim) (si lr blr q bq : ℕ)
    (hbLog : geo.bLogN = 14) (hbR : geo.bRows = 38)
    (H' : HIn → Dig) (root : Dig) (cl : List Exec.Block.ZClaim) (o : Exec.Block.OpeningZk) (t : Tr) :
    (outcVAt tag pub geo blk bd si lr blr q bq).bVerify H' root cl o t
      = pcsAt tag 14 blr bq H' root 38 cl o t := by
  show pcsAt tag geo.bLogN blr bq H' root geo.bRows cl o t = _
  rw [hbLog, hbR]

private theorem outcVAt_u1_lay_ns (tag : MTag) (pub : OutcPub) (geo : OutcGeo) (blk bd : Dim) (si lr blr q bq : ℕ) :
    (outcVAt tag pub geo blk bd si lr blr q bq).lay.ns = 8 := rfl

private theorem outcVAt_u1_lay_mRows (tag : MTag) (pub : OutcPub) (geo : OutcGeo) (blk bd : Dim) (si lr blr q bq : ℕ) :
    (outcVAt tag pub geo blk bd si lr blr q bq).lay.mRows = 2 * 8 + 4 := rfl

end StageOutU1Abstract

section StageOutU1Concrete

variable {Hdr Coins : Type}
  (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow : ℕ)

/-- Concrete W16R2 Shieldstral Stage OUT-C verifier at verdict `v`. -/
abbrev shdU1Vo (v : ℕ) : OutcV := shdU1_outcV tag Rp wDigest bOutRow v

/-- Concrete W16R2 Shieldstral Stage OUT-C segment geometry (`28` segments, index `27`). -/
abbrev shdU1Go : StageGeom := rcOutcGeom (shdU1Vo tag Rp wDigest bOutRow 0) 28

/-- Definitional agreement of `bp`, `lay`, and `pub` between `shdU1Vo` and R13's `shdVo`. -/
theorem shdU1Vo_bp_eq (v : ℕ) :
    (shdU1Vo tag Rp wDigest bOutRow v).bp = (shdVo tag Rp wDigest bOutRow v).bp := rfl

theorem shdU1Vo_lay_eq (v : ℕ) :
    (shdU1Vo tag Rp wDigest bOutRow v).lay = (shdVo tag Rp wDigest bOutRow v).lay := rfl

theorem shdU1Vo_pub_eq (v : ℕ) :
    (shdU1Vo tag Rp wDigest bOutRow v).pub = (shdVo tag Rp wDigest bOutRow v).pub := rfl

private theorem shdU1Vo_aRows (v : ℕ) : (shdU1Vo tag Rp wDigest bOutRow v).lay.aRows = 76 := by
  change (outcLay (rcVerdict (shdP_outcPub Rp wDigest) v) 14).aRows = 76
  rw [rc_outcLay_verdict]
  exact (shdP_outcLay_nums Rp wDigest).1

private theorem shdU1Vo_hRows (v : ℕ) : (shdU1Vo tag Rp wDigest bOutRow v).lay.hRows = 38 := by
  change (outcLay (rcVerdict (shdP_outcPub Rp wDigest) v) 14).hRows = 38
  rw [rc_outcLay_verdict]
  exact (shdP_outcLay_nums Rp wDigest).2.1

private theorem shdU1Vo_ns (v : ℕ) : (shdU1Vo tag Rp wDigest bOutRow v).lay.ns = 8 :=
  outcVAt_u1_lay_ns tag (rcVerdict (shdP_outcPub Rp wDigest) v) (shdP_outcGeo bOutRow) shdP_stgDim shdU1_blkDim 27 2 1 256 280

private theorem shdU1Vo_mRows (v : ℕ) : (shdU1Vo tag Rp wDigest bOutRow v).lay.mRows = 2 * 8 + 4 :=
  outcVAt_u1_lay_mRows tag (rcVerdict (shdP_outcPub Rp wDigest) v) (shdP_outcGeo bOutRow) shdP_stgDim shdU1_blkDim 27 2 1 256 280

private theorem shdU1Vo_geom_eq (v : ℕ) :
    (shdU1Vo tag Rp wDigest bOutRow v).geom = (shdU1Vo tag Rp wDigest bOutRow 0).geom :=
  (rc_outcV_geom tag (shdP_outcPub Rp wDigest) (shdP_outcGeo bOutRow) shdP_stgDim shdU1_blkDim
    27 2 1 256 280 v).trans
    (rc_outcV_geom tag (shdP_outcPub Rp wDigest) (shdP_outcGeo bOutRow) shdP_stgDim shdU1_blkDim
      27 2 1 256 280 0).symm

/-- Repaired `outcDataAt` for `shdU1Vo v` (`w16r2Prm`, depth `15`, L25-1 `own` predicate). -/
noncomputable abbrev shdU1_outcDataAt (H : HIn → Dig) (v : ℕ)
    (C : OutcTables (shdU1Vo tag Rp wDigest bOutRow v)) (t : Tr) :
    OutcData (shdU1Vo tag Rp wDigest bOutRow v) :=
  outcDataAt_abs_u1 tag H (shdU1Vo tag Rp wDigest bOutRow v) C t

/-- **Bounded `outcVerify_of_tables` at `shdU1Vo v`** (`w16r2Prm`, depth `15`, `Q = 280`). -/
theorem shdU1_outcVerify_of_tables (H : HIn → Dig) (v : ℕ)
    (C : OutcTables (shdU1Vo tag Rp wDigest bOutRow v)) (cr : Carry) (t : Tr) (R : OutcRun)
    (h : outcProve H (shdU1Vo tag Rp wDigest bOutRow v)
      (shdU1_outcDataAt tag Rp wDigest bOutRow H v C t) cr t = .ok R)
    (hslots : SlotsSum H (shdU1Vo tag Rp wDigest bOutRow v).bp shdP_U C.slot
      (OutcV.bga R.ch).1 (OutcV.bga R.ch).2.1 (OutcV.bga R.ch).2.2 8 [] 0 {} R.t3)
    (hMh : MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) C.M 8)
    (hMt : ∀ i : Fin ((R.acc.fs ++ R.acc.hostFs).map toMF).length,
      (((R.acc.fs ++ R.acc.hostFs).map toMF).get i).value.toK shdP_U
        = mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((R.acc.fs ++ R.acc.hostFs).map toMF) 8)
            (mA shdP_U C.M 8) i)
    (hrA : 76 = C.TA.rows.length)
    (hcA : ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) C.TA)
    (htA : ∀ c ∈ R.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 C.TA.rows (toZClaim c))
    (hrH : 38 = (C.TH R.ch).rows.length)
    (hcH : ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) (C.TH R.ch))
    (htH : ∀ c ∈ R.acc.claims.h ++ [(shdU1Vo tag Rp wDigest bOutRow v).lay.logupSumClaim],
      ClaimTrue shdP_U (2 ^ 12) 12 (C.TH R.ch).rows (toZClaim c))
    (hrB : 38 = C.TB.rows.length)
    (hcB : ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) C.TB)
    (htB_inp : ∀ c ∈ R.acc.claims.inp, ClaimTrue shdP_U (2 ^ 14) 14 C.TB.rows (toZClaim c)) :
    (shdU1Vo tag Rp wDigest bOutRow v).verify H cr.root cr.pending R.seg t = .ok R.t8 :=
  outcVerify_of_tables_abs_u1 H tag (shdU1Vo tag Rp wDigest bOutRow v)
    (outcVAt_u1_maskVerify tag _ _ _ _ _ _ _ _ _)
    (outcVAt_u1_pcsVerify_a tag _ _ _ _ _ _ _ _ _ rfl)
    (outcVAt_u1_pcsVerify_h tag _ _ _ _ _ _ _ _ _ rfl)
    (outcVAt_u1_bVerify tag _ _ _ _ _ _ _ _ _ rfl rfl)
    (shdU1Vo_ns tag Rp wDigest bOutRow v) rfl rfl
    (shdU1Vo_aRows tag Rp wDigest bOutRow v) (shdU1Vo_hRows tag Rp wDigest bOutRow v)
    C cr t R h hslots hMh hMt hrA hcA htA hrH hcH htH hrB hcB htB_inp

/-- Transcript-indexed W16R2 `StageOutP` from honest `OutcTables`. -/
noncomputable abbrev shdU1_outcP
    (C : (HIn → Dig) → (s : ClsStmt Hdr) → (shieldS0.Tok → ℕ) → Coins →
      OutcTables (shdU1Vo tag Rp wDigest bOutRow s.verdict)) :
    StageOutP (ClsStmt Hdr) (shieldS0.Tok → ℕ) Coins
      (outcStageV (fun (_ : Hdr) v => shdU1Vo tag Rp wDigest bOutRow v) (fun _ => shdU1Go tag Rp wDigest bOutRow)) :=
  outcP_abs_u1 tag (shdU1Vo tag Rp wDigest bOutRow) C

/-- **W16R2 Stage OUT-C `StageOutOK`** from honest `OutcTables` arithmetic contracts. -/
theorem shdU1_outc_stageOutOK {Γ : Type} (adm : (shieldS0.Tok → ℕ) → Prop) (hOf : Γ → HIn → Dig)
    (stOf : Γ → (shieldS0.Tok → ℕ) → Coins → ClsStmt Hdr)
    (C : (HIn → Dig) → (s : ClsStmt Hdr) → (shieldS0.Tok → ℕ) → Coins →
      OutcTables (shdU1Vo tag Rp wDigest bOutRow s.verdict))
    (hArith : ∀ g x c cr t R, adm x →
      outcProve (hOf g) (shdU1Vo tag Rp wDigest bOutRow (stOf g x c).verdict)
        (shdU1_outcDataAt tag Rp wDigest bOutRow (hOf g) (stOf g x c).verdict (C (hOf g) (stOf g x c) x c) t) cr t = .ok R →
      let v := (stOf g x c).verdict
      let ct := C (hOf g) (stOf g x c) x c
      (∀ s hist acc df ch0, (ct.slot.scalar s hist acc df ch0).Canon)
      ∧ (∀ s hist acc df ch0 rho, ∀ w ∈ ct.slot.terms s hist acc df ch0 rho, w.Canon)
      ∧ (∀ j, ∀ w ∈ ct.TA.cols j, w.Canon)
      ∧ (∀ j, ∀ w ∈ (ct.TH R.ch).cols j, w.Canon)
      ∧ (∀ j, ∀ w ∈ ct.TB.cols j, w.Canon)
      ∧ (∀ j, (ct.TA.cols j).length = ct.TA.rows.length)
      ∧ (∀ j, ((ct.TH R.ch).cols j).length = (ct.TH R.ch).rows.length)
      ∧ (∀ j, (ct.TB.cols j).length = ct.TB.rows.length)
      ∧ SlotsSum (hOf g) (shdU1Vo tag Rp wDigest bOutRow v).bp shdP_U ct.slot
          (OutcV.bga R.ch).1 (OutcV.bga R.ch).2.1 (OutcV.bga R.ch).2.2 8 [] 0 {} R.t3
      ∧ MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) ct.M 8
      ∧ (∀ i : Fin ((R.acc.fs ++ R.acc.hostFs).map toMF).length,
          (((R.acc.fs ++ R.acc.hostFs).map toMF).get i).value.toK shdP_U
            = mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((R.acc.fs ++ R.acc.hostFs).map toMF) 8)
                (mA shdP_U ct.M 8) i)
      ∧ 76 = ct.TA.rows.length
      ∧ ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) ct.TA
      ∧ (∀ cl ∈ R.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 ct.TA.rows (toZClaim cl))
      ∧ 38 = (ct.TH R.ch).rows.length
      ∧ ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) (ct.TH R.ch)
      ∧ (∀ cl ∈ R.acc.claims.h ++ [(shdU1Vo tag Rp wDigest bOutRow v).lay.logupSumClaim],
          ClaimTrue shdP_U (2 ^ 12) 12 (ct.TH R.ch).rows (toZClaim cl))
      ∧ 38 = ct.TB.rows.length
      ∧ ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) ct.TB
      ∧ (∀ cl ∈ R.acc.claims.inp, ClaimTrue shdP_U (2 ^ 14) 14 ct.TB.rows (toZClaim cl))) :
    StageOutOK adm hOf stOf
      (outcStageV (fun (_ : Hdr) v => shdU1Vo tag Rp wDigest bOutRow v) (fun _ => shdU1Go tag Rp wDigest bOutRow))
      (shdU1_outcP tag Rp wDigest bOutRow C) :=
  outc_stageOutOK_abs_u1 tag (shdU1Vo tag Rp wDigest bOutRow)
    (shdU1Vo_geom_eq tag Rp wDigest bOutRow)
    (fun _ => outcVAt_u1_maskVerify tag _ _ _ _ _ _ _ _ _)
    (fun _ => outcVAt_u1_pcsVerify_a tag _ _ _ _ _ _ _ _ _ rfl)
    (fun _ => outcVAt_u1_pcsVerify_h tag _ _ _ _ _ _ _ _ _ rfl)
    (fun _ => outcVAt_u1_bVerify tag _ _ _ _ _ _ _ _ _ rfl rfl)
    (shdU1Vo_ns tag Rp wDigest bOutRow) (shdU1Vo_mRows tag Rp wDigest bOutRow)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (shdU1Vo_aRows tag Rp wDigest bOutRow) (shdU1Vo_hRows tag Rp wDigest bOutRow)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    adm hOf stOf C hArith

/-- **W16R2 Stage OUT-C `SegComplete` for `O.parts` / `sshU1_productionReadyL_epP_openShell`**. -/
theorem shdU1_outc_segComplete {Γ : Type} (adm : (shieldS0.Tok → ℕ) → Prop) (hOf : Γ → HIn → Dig)
    (stOf : Γ → (shieldS0.Tok → ℕ) → Coins → ClsStmt Hdr)
    (C : (HIn → Dig) → (s : ClsStmt Hdr) → (shieldS0.Tok → ℕ) → Coins →
      OutcTables (shdU1Vo tag Rp wDigest bOutRow s.verdict))
    (hArith : ∀ g x c cr t R, adm x →
      outcProve (hOf g) (shdU1Vo tag Rp wDigest bOutRow (stOf g x c).verdict)
        (shdU1_outcDataAt tag Rp wDigest bOutRow (hOf g) (stOf g x c).verdict (C (hOf g) (stOf g x c) x c) t) cr t = .ok R →
      let v := (stOf g x c).verdict
      let ct := C (hOf g) (stOf g x c) x c
      (∀ s hist acc df ch0, (ct.slot.scalar s hist acc df ch0).Canon)
      ∧ (∀ s hist acc df ch0 rho, ∀ w ∈ ct.slot.terms s hist acc df ch0 rho, w.Canon)
      ∧ (∀ j, ∀ w ∈ ct.TA.cols j, w.Canon)
      ∧ (∀ j, ∀ w ∈ (ct.TH R.ch).cols j, w.Canon)
      ∧ (∀ j, ∀ w ∈ ct.TB.cols j, w.Canon)
      ∧ (∀ j, (ct.TA.cols j).length = ct.TA.rows.length)
      ∧ (∀ j, ((ct.TH R.ch).cols j).length = (ct.TH R.ch).rows.length)
      ∧ (∀ j, (ct.TB.cols j).length = ct.TB.rows.length)
      ∧ SlotsSum (hOf g) (shdU1Vo tag Rp wDigest bOutRow v).bp shdP_U ct.slot
          (OutcV.bga R.ch).1 (OutcV.bga R.ch).2.1 (OutcV.bga R.ch).2.2 8 [] 0 {} R.t3
      ∧ MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) ct.M 8
      ∧ (∀ i : Fin ((R.acc.fs ++ R.acc.hostFs).map toMF).length,
          (((R.acc.fs ++ R.acc.hostFs).map toMF).get i).value.toK shdP_U
            = mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((R.acc.fs ++ R.acc.hostFs).map toMF) 8)
                (mA shdP_U ct.M 8) i)
      ∧ 76 = ct.TA.rows.length
      ∧ ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) ct.TA
      ∧ (∀ cl ∈ R.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 ct.TA.rows (toZClaim cl))
      ∧ 38 = (ct.TH R.ch).rows.length
      ∧ ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) (ct.TH R.ch)
      ∧ (∀ cl ∈ R.acc.claims.h ++ [(shdU1Vo tag Rp wDigest bOutRow v).lay.logupSumClaim],
          ClaimTrue shdP_U (2 ^ 12) 12 (ct.TH R.ch).rows (toZClaim cl))
      ∧ 38 = ct.TB.rows.length
      ∧ ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) ct.TB
      ∧ (∀ cl ∈ R.acc.claims.inp, ClaimTrue shdP_U (2 ^ 14) 14 ct.TB.rows (toZClaim cl))) :
    SegComplete adm hOf stOf
      (outSegP _ (shdU1_outcP tag Rp wDigest bOutRow C))
      (outSeg (outcStageV (fun (_ : Hdr) v => shdU1Vo tag Rp wDigest bOutRow v) (fun _ => shdU1Go tag Rp wDigest bOutRow))) :=
  outSeg_complete adm hOf stOf _ _ (shdU1_outc_stageOutOK tag Rp wDigest bOutRow adm hOf stOf C hArith)

/-! ### `BndTableSpecU1.r13Proxy` and zero-reproof Stage OUT-C arithmetic -/

/-- Re-encode `TB.rows` (`38 × 16384`) of any `TB : Table` as a standalone R13 PCS table
so `shdP_outc_slots_ok` applies verbatim with definitionally identical `.rows` and `tabMat 38 14`. -/
noncomputable def BndTableSpecU1.r13Proxy (TB : Table) : Table :=
  mkPcsTable 14 2 256 (by norm_num) TB.rows (fun _ => zeroDig)

theorem BndTableSpecU1.r13Proxy_spec {y25 : shieldS0.Pos → ℤ} {row : shieldS0.Tok} {TB : Table}
    (hTB : BndTableSpecU1 y25 row TB) :
    BndTableSpec y25 row (BndTableSpecU1.r13Proxy TB) where
  rows_len := hTB.rows_len
  cols_len := fun j =>
    (mkPcsTable_cols_length 14 2 256 (by norm_num) TB.rows _ j).trans hTB.rows_len
  cols_canon := mkPcsTable_cols_canon 14 2 256 (by norm_num) TB.rows _
  cols_honest := mkPcsTable_colsHonest shdP_U 14 2 256 (by norm_num) TB.rows _
  row_eq := hTB.row_eq

theorem BndTableSpecU1.r13Proxy_tabMat_eq (TB : Table) :
    tabMat (K := shdP_K) 38 14 TB.rows = tabMat 38 14 (BndTableSpecU1.r13Proxy TB).rows :=
  rfl

theorem BndTableSpecU1.r13Proxy_claimTrue_iff {y25 : shieldS0.Pos → ℤ} {row : shieldS0.Tok} {TB : Table}
    (_hTB : BndTableSpecU1 y25 row TB) (z : Exec.Block.ZClaim) :
    ClaimTrue shdP_U (2 ^ 14) 14 TB.rows (toZClaim z)
      ↔ ClaimTrue shdP_U (2 ^ 14) 14 (BndTableSpecU1.r13Proxy TB).rows (toZClaim z) :=
  Iff.rfl

theorem shdU1_outcSlotData_eq_proxy (v : ℕ) {x : shieldS0.Tok → ℕ} (w : OutcWitness Rp x)
    (TA TB : Table) (rnd : OutcRand) :
    shdP_outcSlotData tag Rp wDigest bOutRow v w TA TB rnd
      = shdP_outcSlotData tag Rp wDigest bOutRow v w TA (BndTableSpecU1.r13Proxy TB) rnd := by
  unfold shdP_outcSlotData
  dsimp only
  have hcs : ∀ TH, outcCs TA TH TB = outcCs TA TH (BndTableSpecU1.r13Proxy TB) := fun TH => by
    funext cm z
    cases cm with
    | a => rfl
    | h => rfl
    | inp => rfl
    | out => rfl
  simp_rw [hcs]

/-- Concrete `OutcTables (shdU1Vo tag Rp wDigest bOutRow v)` parameterized by abstract `TB : Table` (`TB_25`). -/
noncomputable def shdU1_outcTables (v : ℕ) {x : shieldS0.Tok → ℕ} (w : OutcWitness Rp x)
    (TB : Table) (rnd : OutcRand) :
    OutcTables (shdU1Vo tag Rp wDigest bOutRow v) where
  TA := shdP_outcTA Rp w rnd
  M := shdP_outcM rnd
  TH := fun ch => shdP_outcTH Rp w rnd (ch.getD 0 Fp2.zero) (ch.getD 1 Fp2.zero)
  TB := TB
  slot := shdP_outcSlotData tag Rp wDigest bOutRow v w (shdP_outcTA Rp w rnd) TB rnd

/-- **Main W16R2 Stage OUT-C arithmetic theorem**: discharges all 20 conjuncts of `shdU1_outc_segComplete`'s
`hArith` for any valid `TB` satisfying `BndTableSpecU1`, reusing `shdP_outc_slots_ok` via `r13Proxy`! -/
theorem shdU1_outc_arith (H : HIn → Dig) (hOut : Rp.out.Valid)
    {x : shieldS0.Tok → ℕ} (w : OutcWitness Rp x) (TB : Table) (hTB : BndTableSpecU1 w.y25 Rp.row TB)
    (rnd : OutcRand) (cr : Carry) (t : Tr) (R : OutcRun)
    (hR : outcProve H (shdU1Vo tag Rp wDigest bOutRow w.v)
      (shdU1_outcDataAt tag Rp wDigest bOutRow H w.v
        (shdU1_outcTables tag Rp wDigest bOutRow w.v w TB rnd) t) cr t = .ok R) :
    let V := shdU1Vo tag Rp wDigest bOutRow w.v
    let ct := shdU1_outcTables tag Rp wDigest bOutRow w.v w TB rnd
    (∀ s hist acc df ch0, (ct.slot.scalar s hist acc df ch0).Canon)
    ∧ (∀ s hist acc df ch0 rho, ∀ w' ∈ ct.slot.terms s hist acc df ch0 rho, w'.Canon)
    ∧ (∀ j, ∀ w' ∈ ct.TA.cols j, w'.Canon)
    ∧ (∀ j, ∀ w' ∈ (ct.TH R.ch).cols j, w'.Canon)
    ∧ (∀ j, ∀ w' ∈ ct.TB.cols j, w'.Canon)
    ∧ (∀ j, (ct.TA.cols j).length = ct.TA.rows.length)
    ∧ (∀ j, ((ct.TH R.ch).cols j).length = (ct.TH R.ch).rows.length)
    ∧ (∀ j, (ct.TB.cols j).length = ct.TB.rows.length)
    ∧ SlotsSum H V.bp shdP_U ct.slot (OutcV.bga R.ch).1 (OutcV.bga R.ch).2.1 (OutcV.bga R.ch).2.2 8 [] 0 {} R.t3
    ∧ MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) ct.M 8
    ∧ (∀ i : Fin ((R.acc.fs ++ R.acc.hostFs).map toMF).length,
        (((R.acc.fs ++ R.acc.hostFs).map toMF).get i).value.toK shdP_U
          = mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((R.acc.fs ++ R.acc.hostFs).map toMF) 8)
              (mA shdP_U ct.M 8) i)
    ∧ 76 = ct.TA.rows.length
    ∧ ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) ct.TA
    ∧ (∀ cl ∈ R.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 ct.TA.rows (toZClaim cl))
    ∧ 38 = (ct.TH R.ch).rows.length
    ∧ ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) (ct.TH R.ch)
    ∧ (∀ cl ∈ R.acc.claims.h ++ [V.lay.logupSumClaim],
        ClaimTrue shdP_U (2 ^ 12) 12 (ct.TH R.ch).rows (toZClaim cl))
    ∧ 38 = ct.TB.rows.length
    ∧ ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) ct.TB
    ∧ (∀ cl ∈ R.acc.claims.inp, ClaimTrue shdP_U (2 ^ 14) 14 ct.TB.rows (toZClaim cl)) := by
  intro V ct
  obtain ⟨-, hbad, hch, -, hslotsP, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    outcProve_ok H V _ cr t R hR
  have hchCan : ∀ a ∈ R.ch, a.Canon := by
    rw [hch]; unfold outcCh; exact chalVec_canon H 2 _
  let TB' := BndTableSpecU1.r13Proxy TB
  have hTB' : BndTableSpec w.y25 Rp.row TB' := hTB.r13Proxy_spec
  have hsdEq := shdU1_outcSlotData_eq_proxy tag Rp wDigest bOutRow w.v w (shdP_outcTA Rp w rnd) TB rnd
  have hslotsP' : slotsProve H (shdVo tag Rp wDigest bOutRow w.v).bp
      (shdP_outcSlotData tag Rp wDigest bOutRow w.v w (shdP_outcTA Rp w rnd) TB' rnd)
      (OutcV.bga R.ch).1 (OutcV.bga R.ch).2.1 (OutcV.bga R.ch).2.2 8 [] 0 {} R.t3
      = .ok (R.seg.core.slots, R.recs, R.acc, R.t4) := by
    rw [← hsdEq]
    exact hslotsP
  have hinv0 : OutcAccInv Rp w (shdVo tag Rp wDigest bOutRow w.v).bp ct.TA (ct.TH R.ch) TB' ct.M rnd 0 {} :=
    ⟨rfl, fun _ h => (by cases h), rfl, fun _ h => (by cases h),
      fun h => (by omega), fun h => (by omega),
      fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
      fun _ h => (by cases h)⟩
  have hsl := shdP_outc_slots_ok H tag Rp hOut wDigest bOutRow w TB' hTB' rnd R.ch hchCan hbad
    8 0 (by norm_num) [] {} R.t3 hinv0
  obtain ⟨-, -, -, -, -, -, hclA, hclH, hclB_proxy, hfsOk⟩ :=
    hsl.2 R.seg.core.slots R.recs R.acc R.t4 hslotsP'
  refine ⟨?_, ?_, ?_, ?_, hTB.cols_canon, ?_, ?_, fun j => (hTB.cols_len j).trans hTB.rows_len.symm,
    ?_, ?_, ?_, ?_, ?_, hclA, ?_, ?_, ?_, hTB.rows_len.symm, hTB.cols_honest, ?_⟩
  · intro s hist acc df ch0
    dsimp only [ct, shdU1_outcTables, shdP_outcSlotData, polySlotData]
    split <;> exact ofK_canon shdP_U shdP_hbij _
  · intro _ _ _ _ _ _ w' hw'; exact stgPrivVals_canon shdP_U shdP_hbij _ _ _ _ _ w' hw'
  · exact mkPcsTable_cols_canon 12 2 256 (by norm_num) _ _
  · exact mkPcsTable_cols_canon 12 2 256 (by norm_num) _ _
  · exact mkPcsTable_cols_length 12 2 256 (by norm_num) _ _
  · exact mkPcsTable_cols_length 12 2 256 (by norm_num) _ _
  · dsimp only [ct, shdU1_outcTables]; rw [hsdEq]; exact hsl.1
  · exact mkMTable_honest 8 rnd.mA rnd.mBRe rnd.mBIm rnd.mURe rnd.mUIm rnd.mSalts
  · intro i
    have hmem := List.getElem_mem (l := R.acc.fs ++ R.acc.hostFs) (n := i.val) (by simpa using i.isLt)
    have hget : ((R.acc.fs ++ R.acc.hostFs).map toMF).get i
        = toMF ((R.acc.fs ++ R.acc.hostFs)[i.val]'(by simpa using i.isLt)) := by
      simp only [List.get_eq_getElem, List.getElem_map]
    unfold mTrue wtOf
    rw [hget]
    exact hfsOk _ hmem
  · exact (shdP_outcTA_rows_len Rp w rnd).symm
  · exact shdP_outcTA_colsHonest Rp w rnd
  · exact (shdP_outcTH_rows_len Rp w rnd _ _).symm
  · exact shdP_outcTH_colsHonest Rp w rnd _ _
  · intro cl hcl
    rcases List.mem_append.mp hcl with h1 | h2
    · exact hclH cl h1
    · rw [List.mem_singleton.mp h2]
      exact shdP_outc_logupSumClaim_true tag Rp wDigest bOutRow w.v w rnd R.ch
  · intro cl hcl
    exact (hTB.r13Proxy_claimTrue_iff cl).mpr (hclB_proxy cl hcl)

/-- Total wrapper `OutcTables` builder for W16R2 Stage OUT-C (using `Classical.dec` on admissibility). -/
noncomputable def shdU1_outcTables_total (hOut : Rp.out.Valid)
    (TBOf : (HIn → Dig) → ClsStmt Hdr → (shieldS0.Tok → ℕ) → Coins → Table)
    (rndOf : Coins → OutcRand)
    (H : HIn → Dig) (s : ClsStmt Hdr) (x : shieldS0.Tok → ℕ) (c : Coins) :
    OutcTables (shdU1Vo tag Rp wDigest bOutRow s.verdict) := by
  classical
  by_cases hx : (classifyModelP Rp).admissible x
  · exact shdU1_outcTables tag Rp wDigest bOutRow s.verdict (outcWitness_of_adm Rp hOut x hx) (TBOf H s x c) (rndOf c)
  · exact
      { TA := mkPcsTable 12 2 256 (by norm_num) [] (fun _ => wDigest)
        M := shdP_outcM (rndOf c)
        TH := fun _ => mkPcsTable 12 2 256 (by norm_num) [] (fun _ => wDigest)
        TB := TBOf H s x c
        slot := polySlotData (shdU1Vo tag Rp wDigest bOutRow s.verdict).bp shdP_U shdP_hbij
          (fun _ _ _ _ _ => Fp2.zero) (fun _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ => []) }

/-- **Top-level W16R2 Stage OUT-C `SegComplete` theorem**: discharges `hsegOut` of
`RunShieldU1OpenShell.sshU1_productionReadyL_epP_openShell` completely from `Rp.out.Valid`,
verdict consistency `hVerdict`, and Block 25's W16R2 boundary table contract `hTB`! -/
theorem shdU1_outc_segComplete_of_adm (Lq : ℕ) (hOut : Rp.out.Valid)
    (TBOf : (HIn → Dig) → ClsStmt Hdr → (shieldS0.Tok → ℕ) → Coins → Table)
    (rndOf : Coins → OutcRand)
    (stOf : (QB Lq → Dig) → (shieldS0.Tok → ℕ) → Coins → ClsStmt Hdr)
    (hVerdict : ∀ G x c, (classifyModelP Rp).admissible x →
      (stOf G x c).verdict = (classifySpecP Rp x).getD 0)
    (hTB : ∀ G x c (hx : (classifyModelP Rp).admissible x),
      BndTableSpecU1 (outcWitness_of_adm Rp hOut x hx).y25 Rp.row (TBOf (liftH G) (stOf G x c) x c)) :
    SegComplete (classifyModelP Rp).admissible (fun G : QB Lq → Dig => liftH G) stOf
      (outSegP _ (shdU1_outcP tag Rp wDigest bOutRow
        (shdU1_outcTables_total tag Rp wDigest bOutRow hOut TBOf rndOf)))
      (outSeg (outcStageV (fun (_ : Hdr) v => shdU1Vo tag Rp wDigest bOutRow v)
        (fun _ => shdU1Go tag Rp wDigest bOutRow))) := by
  refine shdU1_outc_segComplete tag Rp wDigest bOutRow (classifyModelP Rp).admissible
    (fun G : QB Lq → Dig => liftH G) stOf
    (shdU1_outcTables_total tag Rp wDigest bOutRow hOut TBOf rndOf) ?_
  intro G x c cr t R hx hR
  set w := outcWitness_of_adm Rp hOut x hx with hw_def
  have hv_eq : (stOf G x c).verdict = w.v := by
    rw [hVerdict G x c hx, w.hv_spec]; rfl
  have hct_eq : shdU1_outcTables_total tag Rp wDigest bOutRow hOut TBOf rndOf (liftH G) (stOf G x c) x c
      = shdU1_outcTables tag Rp wDigest bOutRow (stOf G x c).verdict w (TBOf (liftH G) (stOf G x c) x c) (rndOf c) := by
    unfold shdU1_outcTables_total; exact dite_eq_left hx
  rw [hct_eq] at hR ⊢
  revert hR
  rw [hv_eq]
  intro hR
  exact shdU1_outc_arith tag Rp wDigest bOutRow (liftH G) hOut w
    (TBOf (liftH G) (stOf G x c) x c) (hTB G x c hx) (rndOf c) cr t R hR

end StageOutU1Concrete

end ZK60.HonestShieldU1
