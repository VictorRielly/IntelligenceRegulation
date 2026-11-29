/-
D63 Item (7), Wave 4-part1 (`HonestShieldU1ZKViewBridge.lean`):
Parametric-`Q` (`Q = 280`, `w16r2Prm = ⟨14, 2, 280, 280⟩`, `logN = 14`, `lr = 1`, `depth = 15`,
`nn = 2^15`) PCS evaluation-matrix, coin-packing / `mkRows` row-matching, and audit-to-`PcsStdData` /
`PcsAHData` opening-reconstruction view bridges for W16R2 Shieldstral `export_u1` (`B_0..26`, `Blk A`,
`Blk H`), maximizing reuse of `HonestShieldZKViewBridge.lean` and `HonestShieldZKSegView.lean` (whose
`Q = 256` bridges for `TE`, `IN-C A/H`, `OUT-C A/H`, `nodupCols`/`dedupIdx`/`dedupFind`, `auditClaims`
inversions, and Level-2 `slotProof`/`mOpenView` bridges apply verbatim).

What this file defines and proves (only standard Lean foundations `propext`, `Classical.choice`,
`Quot.sound`; all proofs complete):
1. **Parametric-`Q` coin packing, `mkRows` row-matching, `w16r2Prm` index helpers, & audit extraction**:
   - `rowMsgQ`, `rowPadFpQ`, `packSiteMaskQ`, `packProxMaskQ`, `packStdPadsQ`, `packHPadsQ`,
     `packHURawQ`, `stdRowOfQ`, `hRowOfQ`, `mkRows_std_eq_Q`, `mkRows_h_eq_Q`, `rowAt_inl_eq`.
   - `w16r2Prm_n`, `w16r2Prm_nn`, `w16r2Prm_qPad`, `w16r2Prm_nQ`, `w16r2Prm_logCols`, `w16r2Prm_sqLen`,
     `sqOfU1`, `idxsOfU1`, `idxsOfU1_length`, `idxsOfU1_lt`, `idxsOfU1_w16r2Prm`.
   - `openingAuditOk_det_ne_zero`, `openingHdrOk_auditClaims_ok`, `checkOpeningExec_inv`.
2. **Parametric-`Q` coset evaluation matrix & `ColsHonest` column bridge**:
   - `pcsEvalMatQ`, `pcsEvalMatQ_padSurj` (1-liner via `shdP_coset_padSurj`), `pcsEvalMatQ_mul_row`,
     `colsHonest_pow_add`, `colsHonest_of_pow_add`, `colsHonest_col_eq_evalMatQ` (at `2^(logN+lr)`,
     matching W16R2's `2^15`), and `colsHonest_col_eq_evalMatQ_mul` (at `2^logN * 2^lr`).
3. **Parametric-`Q` `combAt`, `ClaimTrue`, `claimSem`, `groupRhosAux`, & `openingAuditFixedProg` bridges**:
   - `stdClaim_combAt_eq_view_Q`, `stdProx_combAt_eq_view_Q`,
     `hSumClaim_combAt_eq_view_Q`, `hEvalClaim_combAt_eq_view_Q`, `hProx_combAt_eq_view_Q`.
   - `claimTrue_toK_of_vecQ`, `claimValFromVecQ`, `claimSem_of_vecQ`,
     `lookupClaimValQ`, `lookupClaimValQ_eq_claimSem`.
   - `groupVecsReconGoQ`, `groupVecsReconQ`, `groupRhosAux_combVec_of_claimVecs_Q`,
     `openingAuditFixedProg_cols_eq_Q`.
4. **Parametric-`Q` & W16R2 (`Q = 280`) Standard PCS (`B_0..26`, `Blk A`) builders & reconstruction**:
   - `mkStdSpecQ`, `mkStdSpecQ_u1_bnd`, `mkStdSpecQ_u1_blkA`, `mkStdSpecQ_u1_blkH` (all `rfl`).
   - `stdColFromViewQ`, `stdCol_eq_view_Q`, `stdPcsData_of_audit_Q`, `stdClaim_combAt_eq_of_audit_Q`,
     `stdOpenReconQ`, `stdOpen_of_view_Q`.
   - W16R2 specializations: `stdPcsData_of_audit_u1`, `bndPcsData_of_audit_u1`, `stdOpen_of_view_u1`.
5. **Parametric-`Q` & W16R2 (`Q = 280`) `H` / `PcsAHData` (`Blk A/H`) builders & reconstruction**:
   - `hdH_of_logupSumClaim_true_Q`, `hdH_of_audit_logupSum_Q`, `hColFromViewQ`, `hCol_eq_view_Q`,
     `hWeightsOfAudit`, `pcsAHData_of_audit_Q`, `hPcsData_of_audit_Q`,
     `pcsAHData_of_audit_Q_view_A`, `pcsAHData_of_audit_Q_view_H`,
     `hClaimVecOfViewQ`, `hClaim_combAt_eq_of_audit_Q`, `hOpenReconQ`, `hOpen_of_view_Q`.
   - W16R2 specializations: `pcsAHData_of_audit_u1`, `hPcsData_of_audit_u1`,
     `blkAHPcsData_of_audit_u1`, `hOpen_of_view_u1`.
-/
import ZK60Formal.HonestShieldZKViewBridge
import ZK60Formal.HonestShieldZKSegView
import ZK60Formal.HonestShieldU1ZKBase

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open Polynomial Finset
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.Hiding ZK60.ZKW16 ZK60.ZKLinks ZK60.ZKHonest
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestRun ZK60.ProtocolClassify ZK60.HonestShield
open ZK60.Circuit (gP GF)

/-! ## 1. Parametric-`Q` Coin Packing, `mkRows` Row-Matching, `w16r2Prm` Indices, & Audit Helpers -/

section CoinPackingAndAuditQ

/-- Extract message slice (`Sum.inl`) of a `Hiding.Row GF n Q`. -/
def rowMsgQ {n Q : ℕ} (r : Hiding.Row GF n Q) (col : Fin n) : GF :=
  r (Sum.inl col)

/-- Extract pad slice (`Sum.inr`) of a `Hiding.Row GF n Q` as canonical `Fp` words. -/
def rowPadFpQ {n Q : ℕ} (r : Hiding.Row GF n Q) (p : Fin Q) : Fp :=
  Fp.ofGF (r (Sum.inr p))

/-- Pack a standard PCS table's site-mask rows `Fin g × Bool → Row GF n Q` into `Fin (2 * g) → Fin n → GF`:
pair `i : Fin (2 * g)` maps to `(⟨i / 2, _⟩, i % 2 == 0)` (`true` = `a`-row, `false` = `b`-row). -/
def packSiteMaskQ {n Q g : ℕ} (site : Fin g × Bool → Hiding.Row GF n Q) (i : Fin (2 * g)) : Fin n → GF :=
  rowMsgQ (site (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 0)))

/-- Pack a PCS table's proximity pair `Bool → Row GF n Q` into `Fin 2 → Fin n → GF` (`0 ↦ true`, `1 ↦ false`). -/
def packProxMaskQ {n Q : ℕ} (prox : Bool → Hiding.Row GF n Q) (i : Fin 2) : Fin n → GF :=
  rowMsgQ (prox (decide (i.val = 0)))

/-- Pack all `d + 2*g + 2` pad rows of a standard PCS table (`B_0..26`, `Blk A`) as canonical `Fp` words. -/
def packStdPadsQ {n Q d g : ℕ} (c : Hiding.Coins GF n Q (Fin d) (Fin g))
    (r : Fin (d + 2 * g + 2)) (p : Fin Q) : Fp :=
  if h1 : r.val < d then Fp.ofGF (c.1 ⟨r.val, h1⟩ p)
  else if h2 : r.val < d + 2 * g then
    rowPadFpQ (c.2.1 (⟨(r.val - d) / 2, by omega⟩, decide ((r.val - d) % 2 = 0))) p
  else
    rowPadFpQ (c.2.2 (decide (r.val = d + 2 * g))) p

/-- Pack all `d + 2 + 2*g + 2` pad rows of an `H` PCS table (`Blk H`: data, `H_U` re/im, site masks, prox)
as canonical `Fp` words. -/
def packHPadsQ {n Q d g : ℕ} (c : Hiding.CoinsH GF n Q (Fin d) (Fin g))
    (r : Fin (d + 2 + 2 * g + 2)) (p : Fin Q) : Fp :=
  if h1 : r.val < d then Fp.ofGF (c.1 ⟨r.val, h1⟩ p)
  else if h2 : r.val < d + 2 then
    rowPadFpQ (c.2.1 (decide (r.val = d))) p
  else if h3 : r.val < d + 2 + 2 * g then
    rowPadFpQ (c.2.2.1 (⟨(r.val - (d + 2)) / 2, by omega⟩, decide ((r.val - (d + 2)) % 2 = 0))) p
  else
    rowPadFpQ (c.2.2.2 (decide (r.val = d + 2 + 2 * g))) p

/-- Pack `H_U`'s raw random pair (`true` = re, `false` = im) from `Hiding.CoinsH GF n Q`. -/
def packHURawQ {n Q d g : ℕ} (c : Hiding.CoinsH GF n Q (Fin d) (Fin g)) (col : Fin n) : GF × GF :=
  (rowMsgQ (c.2.1 true) col, rowMsgQ (c.2.1 false) col)

/-- For a standard PCS table with `d` data rows (`0..d-1`), `g` site pairs (`d..d+2g-1`), and
`2` prox rows (`d+2g..d+2g+1`), pack `(d, site, prox)` row vectors into `Fin (d + 2*g + 2) → Row GF n Q`. -/
def stdRowOfQ {n Q d g : ℕ} (dat : Fin d → Fin n → GF) (c : Hiding.Coins GF n Q (Fin d) (Fin g))
    (r : Fin (d + 2 * g + 2)) : Hiding.Row GF n Q :=
  if h1 : r.val < d then Sum.elim (dat ⟨r.val, h1⟩) (c.1 ⟨r.val, h1⟩)
  else if h2 : r.val < d + 2 * g then
    c.2.1 (⟨(r.val - d) / 2, by omega⟩, decide ((r.val - d) % 2 = 0))
  else
    c.2.2 (decide (r.val = d + 2 * g))

/-- Pack `(d, H_U, site, prox)` row vectors of an `H` PCS table into `Fin (d + 2 + 2*g + 2) → Row GF n Q`. -/
def hRowOfQ {n Q d g : ℕ} (dat : Fin d → Fin n → GF) (c : Hiding.CoinsH GF n Q (Fin d) (Fin g))
    (r : Fin (d + 2 + 2 * g + 2)) : Hiding.Row GF n Q :=
  if h1 : r.val < d then Sum.elim (dat ⟨r.val, h1⟩) (c.1 ⟨r.val, h1⟩)
  else if h2 : r.val < d + 2 then
    Hiding.zsRow shdP_zsGen (c.2.1 (decide (r.val = d)))
  else if h3 : r.val < d + 2 + 2 * g then
    c.2.2.1 (⟨(r.val - (d + 2)) / 2, by omega⟩, decide ((r.val - (d + 2)) % 2 = 0))
  else
    c.2.2.2 (decide (r.val = d + 2 + 2 * g))

/-- Generic helper: `mkRows` with `packStdPadsQ c` and data rows matching `dat` / `packSiteMaskQ` /
`packProxMaskQ` equals `rowAt (stdRowOfQ dat c r) k` at every `r < d + 2*g + 2` and `k < n + Q`. -/
theorem mkRows_std_eq_Q {n Q d g : ℕ} (dat : Fin d → Fin n → GF)
    (c : Hiding.Coins GF n Q (Fin d) (Fin g))
    (f : Fin (d + 2 * g + 2) → Fin n → Fp)
    (hfDat : ∀ (i : Fin d) (col : Fin n), (f ⟨i.val, by omega⟩ col).toGF = dat i col)
    (hfSite : ∀ (r : Fin (d + 2 * g + 2)) (_h1 : ¬ r.val < d) (_h2 : r.val < d + 2 * g) (col : Fin n),
      (f r col).toGF = packSiteMaskQ c.2.1 ⟨r.val - d, by omega⟩ col)
    (hfProx : ∀ (r : Fin (d + 2 * g + 2)) (_h1 : ¬ r.val < d + 2 * g) (col : Fin n),
      (f r col).toGF = packProxMaskQ c.2.2 ⟨r.val - (d + 2 * g), by omega⟩ col)
    (r : Fin (d + 2 * g + 2)) (k : ℕ) (hk : k < n + Q) :
    (((mkRows (d + 2 * g + 2) n Q f (packStdPadsQ c)).getD r.val []).getD k Fp.zero).toGF
      = rowAt (stdRowOfQ dat c r) k := by
  rw [mkRows_getD_eq _ _ _ _ _ r.val k r.isLt hk]
  unfold rowAt stdRowOfQ packStdPadsQ rowPadFpQ
  by_cases hk1 : k < n
  · rw [dite_eq_left hk1, dite_eq_left hk1]
    by_cases h1 : r.val < d
    · rw [dite_eq_left h1]
      exact hfDat ⟨r.val, h1⟩ ⟨k, hk1⟩
    · rw [dite_eq_right h1]
      by_cases h2 : r.val < d + 2 * g
      · rw [dite_eq_left h2]
        simpa only [packSiteMaskQ, rowMsgQ] using hfSite r h1 h2 ⟨k, hk1⟩
      · rw [dite_eq_right h2]
        have hp := hfProx r h2 ⟨k, hk1⟩
        have hsub : (r.val - (d + 2 * g) = 0) ↔ (r.val = d + 2 * g) := by omega
        simpa only [packProxMaskQ, rowMsgQ, hsub] using hp
  · have hk2 : k - n < Q := by omega
    rw [dite_eq_right hk1, dite_eq_right hk1, dite_eq_left hk2]
    by_cases h1 : r.val < d
    · rw [dite_eq_left h1, dite_eq_left h1, Fp.toGF_ofGF]; rfl
    · rw [dite_eq_right h1, dite_eq_right h1]
      by_cases h2 : r.val < d + 2 * g
      · rw [dite_eq_left h2, dite_eq_left h2, Fp.toGF_ofGF]
      · rw [dite_eq_right h2, dite_eq_right h2, Fp.toGF_ofGF]

/-- Generic helper: `mkRows` with `packHPadsQ c` and data / `shdP_zsGen` / `packSiteMaskQ` /
`packProxMaskQ` equals `rowAt (hRowOfQ dat c r) k` at every `r < d + 2 + 2*g + 2` and `k < n + Q`. -/
theorem mkRows_h_eq_Q {n Q d g : ℕ} (dat : Fin d → Fin n → GF)
    (c : Hiding.CoinsH GF n Q (Fin d) (Fin g))
    (f : Fin (d + 2 + 2 * g + 2) → Fin n → Fp)
    (hfDat : ∀ (i : Fin d) (col : Fin n), (f ⟨i.val, by omega⟩ col).toGF = dat i col)
    (hfU : ∀ (b : Bool) (col : Fin n),
      (f ⟨if b then d else d + 1, by cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩ col).toGF
        = shdP_zsGen (fun j => rowMsgQ (c.2.1 b) j) col)
    (hfSite : ∀ (r : Fin (d + 2 + 2 * g + 2)) (_h1 : ¬ r.val < d + 2) (_h2 : r.val < d + 2 + 2 * g) (col : Fin n),
      (f r col).toGF = packSiteMaskQ c.2.2.1 ⟨r.val - (d + 2), by omega⟩ col)
    (hfProx : ∀ (r : Fin (d + 2 + 2 * g + 2)) (_h1 : ¬ r.val < d + 2 + 2 * g) (col : Fin n),
      (f r col).toGF = packProxMaskQ c.2.2.2 ⟨r.val - (d + 2 + 2 * g), by omega⟩ col)
    (r : Fin (d + 2 + 2 * g + 2)) (k : ℕ) (hk : k < n + Q) :
    (((mkRows (d + 2 + 2 * g + 2) n Q f (packHPadsQ c)).getD r.val []).getD k Fp.zero).toGF
      = rowAt (hRowOfQ dat c r) k := by
  rw [mkRows_getD_eq _ _ _ _ _ r.val k r.isLt hk]
  unfold rowAt hRowOfQ packHPadsQ rowPadFpQ Hiding.zsRow
  by_cases hk1 : k < n
  · rw [dite_eq_left hk1, dite_eq_left hk1]
    by_cases h1 : r.val < d
    · rw [dite_eq_left h1]
      exact hfDat ⟨r.val, h1⟩ ⟨k, hk1⟩
    · rw [dite_eq_right h1]
      by_cases h2 : r.val < d + 2
      · rw [dite_eq_left h2]
        by_cases hEq : r.val = d
        · have hr : r = ⟨d, by omega⟩ := Fin.ext hEq
          rw [hr]; simpa only [↓reduceIte, decide_true, Sum.elim_inl, rowMsgQ] using hfU true ⟨k, hk1⟩
        · have hEq1 : r.val = d + 1 := by omega
          have hr : r = ⟨d + 1, by omega⟩ := Fin.ext hEq1
          rw [hr]; simpa only [Bool.false_eq_true, ↓reduceIte, show d + 1 ≠ d by omega, decide_false, Sum.elim_inl, rowMsgQ] using hfU false ⟨k, hk1⟩
      · rw [dite_eq_right h2]
        by_cases h3 : r.val < d + 2 + 2 * g
        · rw [dite_eq_left h3]
          simpa only [packSiteMaskQ, rowMsgQ] using hfSite r h2 h3 ⟨k, hk1⟩
        · rw [dite_eq_right h3]
          have hp := hfProx r h3 ⟨k, hk1⟩
          have hsub : (r.val - (d + 2 + 2 * g) = 0) ↔ (r.val = d + 2 + 2 * g) := by omega
          simpa only [packProxMaskQ, rowMsgQ, hsub] using hp
  · have hk2 : k - n < Q := by omega
    rw [dite_eq_right hk1, dite_eq_right hk1, dite_eq_left hk2]
    by_cases h1 : r.val < d
    · rw [dite_eq_left h1, dite_eq_left h1, Fp.toGF_ofGF]; rfl
    · rw [dite_eq_right h1, dite_eq_right h1]
      by_cases h2 : r.val < d + 2
      · rw [dite_eq_left h2, dite_eq_left h2, Fp.toGF_ofGF]; rfl
      · rw [dite_eq_right h2, dite_eq_right h2]
        by_cases h3 : r.val < d + 2 + 2 * g
        · rw [dite_eq_left h3, dite_eq_left h3, Fp.toGF_ofGF]
        · rw [dite_eq_right h3, dite_eq_right h3, Fp.toGF_ofGF]

/-- On any message column `col : Fin n`, `rowAt r col.val = r (Sum.inl col)`. -/
theorem rowAt_inl_eq {K : Type} [Zero K] {n Q : ℕ} (r : Hiding.Row K n Q) (col : Fin n) :
    rowAt r col.val = r (Sum.inl col) := by
  unfold rowAt; rw [dite_eq_left col.isLt]

/-- Exact field constants for `w16r2Prm = ⟨14, 2, 280, 280⟩`. -/
theorem w16r2Prm_n : w16r2Prm.n = 2 ^ 14 := rfl
theorem w16r2Prm_nn : w16r2Prm.nn = 2 ^ 15 := by norm_num [PcsPrm.nn, w16r2Prm]
theorem w16r2Prm_qPad : w16r2Prm.qPad = 280 := rfl
theorem w16r2Prm_nQ : w16r2Prm.nQ = 280 := rfl
theorem w16r2Prm_logCols : w16r2Prm.logCols = 14 := rfl
theorem w16r2Prm_sqLen : (w16r2Prm.nQ + 3) / 4 = 70 := rfl

/-- Pure `vf`-only squeeze vector (`70` digests = `(280 + 3) / 4`) for `w16r2Prm` openings. -/
def sqOfU1 (vf : ℕ → Dig) (base : ℕ) : List Dig :=
  (List.range 70).map (fun j => vf (base + j))

/-- Pure `vf`-only `w16r2Prm` PCS column index list (`280` entries in `[0, 2^15)`). -/
def idxsOfU1 (vf : ℕ → Dig) (base : ℕ) : List ℕ :=
  idxOf (2 ^ 15) 280 (sqOfU1 vf base)

theorem idxsOfU1_length (vf : ℕ → Dig) (base : ℕ) :
    (idxsOfU1 vf base).length = 280 := by
  simp [idxsOfU1, sqOfU1, idxOf_length]

theorem idxsOfU1_lt (vf : ℕ → Dig) (base : ℕ) :
    ∀ j ∈ idxsOfU1 vf base, j < 2 ^ 15 :=
  idxOf_lt (2 ^ 15) 280 (Nat.two_pow_pos 15) _

theorem idxsOfU1_w16r2Prm (vf : ℕ → Dig) (base : ℕ) :
    idxOf w16r2Prm.nn w16r2Prm.nQ ((List.range ((w16r2Prm.nQ + 3) / 4)).map (fun j => vf (base + j)))
      = idxsOfU1 vf base := by
  rw [w16r2Prm_nn]; rfl

/-- `openingAuditOk` directly implies the proximity-pair determinant is nonzero. -/
theorem openingAuditOk_det_ne_zero {lams proxR : List Fp2} {rows prox : ℕ}
    (hok : openingAuditOk lams proxR rows prox = true) :
    (Exec.Block.det (proxR.getD prox Fp2.zero) (proxR.getD (prox + 1) Fp2.zero)).v ≠ 0 := by
  unfold openingAuditOk at hok
  have h2 := ((Bool.and_eq_true _ _).mp hok).2
  have hfalse : decide (prox + 1 ≥ rows ∨ (Exec.Block.det (proxR.getD prox Fp2.zero) (proxR.getD (prox + 1) Fp2.zero)).v = 0) = false := by
    cases hd : decide (prox + 1 ≥ rows ∨ (Exec.Block.det (proxR.getD prox Fp2.zero) (proxR.getD (prox + 1) Fp2.zero)).v = 0)
    · rfl
    · rw [hd] at h2; cases h2
  intro h0
  exact Bool.false_ne_true (hfalse.symm.trans (decide_eq_true (Or.inr h0)))

/-- `openingHdrOk` directly implies `auditClaims ... = .ok ()`. -/
theorem openingHdrOk_auditClaims_ok {g : OpenGeom} {logCols : ℕ} {cl : List Exec.Block.ZClaim}
    (hok : openingHdrOk g logCols cl = true) :
    auditClaims cl (2 ^ logCols) g.rows g.siteRows g.sumRows g.prox = .ok () := by
  unfold openingHdrOk at hok
  cases ha : auditClaims cl (2 ^ logCols) g.rows g.siteRows g.sumRows g.prox with
  | error _ => rw [ha] at hok; cases hok
  | ok u => cases u; rfl

/-- Direct inversion of `checkOpeningExec`: yields `auditClaims = .ok ()`, exact group count,
and nonzero proximity-pair determinant (`openingAuditOk = true`) for the transcript's challenges. -/
theorem checkOpeningExec_inv (H : HIn → Dig) (g : OpenGeom) (logN : ℕ)
    (claims : List Exec.Block.ZClaim) (t : Tr)
    (hok : checkOpeningExec H g logN claims t = .ok ()) :
    auditClaims claims (2 ^ logN) g.rows g.siteRows g.sumRows g.prox = .ok ()
      ∧ ∃ groups, openingGroupsAt claims logN = .ok groups
        ∧ groups.length = g.groups
        ∧ openingAuditOk (t.challengeFp2Vec H (groups.map (·.2)).sum).1
            ((t.challengeFp2Vec H (groups.map (·.2)).sum).2.challengeFp2Vec H g.rows).1 g.rows g.prox = true
        ∧ (Exec.Block.det
            (((t.challengeFp2Vec H (groups.map (·.2)).sum).2.challengeFp2Vec H g.rows).1.getD g.prox Fp2.zero)
            (((t.challengeFp2Vec H (groups.map (·.2)).sum).2.challengeFp2Vec H g.rows).1.getD (g.prox + 1) Fp2.zero)).v ≠ 0 := by
  unfold checkOpeningExec at hok
  simp only [Bind.bind, Except.bind] at hok
  cases ha : auditClaims claims (2 ^ logN) g.rows g.siteRows g.sumRows g.prox with
  | error e => rw [ha] at hok; cases hok
  | ok u =>
    cases u
    rw [ha] at hok
    cases hg : openingGroupsAt claims logN with
    | error e => rw [hg] at hok; cases hok
    | ok groups =>
      rw [hg] at hok
      dsimp only at hok
      by_cases hlen : groups.length ≠ g.groups
      · rw [ite_eq_left hlen] at hok; cases hok
      · rw [ite_eq_right hlen] at hok
        have hch := (openingChallenges_ok_iff H (groups.map (·.2)) g.rows g.prox t).mp hok
        exact ⟨rfl, groups, rfl, Classical.not_not.mp hlen, hch, openingAuditOk_det_ne_zero hch⟩

end CoinPackingAndAuditQ

/-! ## 2. Parametric-`Q` Coset Evaluation Matrix & `ColsHonest` Bridge (`pcsEvalMatQ`) -/

section EvalMatQ

/-- Basis row with a single `1` at `c : Fin n`. -/
private def stdBasisGFQ (n : ℕ) (c : Fin n) : Fin n → GF :=
  fun i => if i = c then 1 else 0

/-- Parametric-`Q` base-field evaluation matrix `E : Matrix (Fin kOpen) (Fin (2^logN) ⊕ Fin Q) GF` for
the Shieldstral Lagrange+pad PCS encoder at distinct coset points `idx : Fin kOpen → Fin (2^(logN+lr))`
(instantiated at `logN = 14, lr = 1, Q = 280` for W16R2 `B_0..26`, `Blk A`, `Blk H`). -/
noncomputable def pcsEvalMatQ (logN lr Q : ℕ) (hkl : logN + lr ≤ 31) {kOpen : ℕ}
    (idx : Fin kOpen → Fin (2 ^ (logN + lr))) :
    Matrix (Fin kOpen) (Fin (2 ^ logN) ⊕ Fin Q) GF :=
  fun j col =>
    let x := (7 : GF) * (rootFp (logN + lr)).toGF ^ (idx j : ℕ)
    match col with
    | Sum.inl c => ((lagGF logN (by omega)).poly (stdBasisGFQ (2 ^ logN) c)).eval x
    | Sum.inr l => (x ^ (2 ^ logN) - 1) * x ^ (l : ℕ)

/-- **`pcsEvalMatQ` satisfies `hE` (`Function.Surjective` of the pad block)** for any `kOpen ≤ Q`
distinct coset points (`logN + lr ≤ 31`, in particular `Q = 280, logN = 14, lr = 1`). -/
theorem pcsEvalMatQ_padSurj (logN lr Q : ℕ) (hkl : logN + lr ≤ 31) {kOpen : ℕ} (hkQ : kOpen ≤ Q)
    (idx : Fin kOpen → Fin (2 ^ (logN + lr))) (hidx : Function.Injective idx) :
    Function.Surjective (fun p : Fin Q → GF => fun j => ∑ l, pcsEvalMatQ logN lr Q hkl idx j (Sum.inr l) * p l) :=
  shdP_coset_padSurj hkl hkQ idx hidx (pcsEvalMatQ logN lr Q hkl idx) (fun _ _ => rfl)

/-- Linearity of `lagGF.poly` decomposes `encPoly` into the exact matrix-vector product with `pcsEvalMatQ`. -/
theorem pcsEvalMatQ_mul_row (logN lr Q : ℕ) (hkl : logN + lr ≤ 31) {kOpen : ℕ}
    (idx : Fin kOpen → Fin (2 ^ (logN + lr))) (r : Hiding.Row GF (2 ^ logN) Q) (j : Fin kOpen) :
    ∑ col : Fin (2 ^ logN) ⊕ Fin Q, pcsEvalMatQ logN lr Q hkl idx j col * r col
      = (encPoly (lagGF logN (by omega)) (fun t => r (Sum.inl t)) (fun l => r (Sum.inr l))).eval
          ((7 : GF) * (rootFp (logN + lr)).toGF ^ (idx j : ℕ)) := by
  set x := (7 : GF) * (rootFp (logN + lr)).toGF ^ (idx j : ℕ)
  rw [Fintype.sum_sum_type]
  unfold encPoly
  rw [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hlin : (fun t : Fin (2 ^ logN) => r (Sum.inl t))
        = ∑ c : Fin (2 ^ logN), r (Sum.inl c) • stdBasisGFQ (2 ^ logN) c := by
      funext t
      rw [Finset.sum_apply, Finset.sum_eq_single t]
      · simp [stdBasisGFQ]
      · intro c _ hne; simp [stdBasisGFQ, hne.symm]
      · intro h; exact absurd (Finset.mem_univ t) h
    conv_rhs => rw [hlin, map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, eval_smul, smul_eq_mul, mul_comm]; rfl
  · rw [coefPoly_apply, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Polynomial.eval_monomial]
    dsimp only [pcsEvalMatQ, x]
    ring

/-- Convert `ColsHonest ... (2 ^ logN * 2 ^ lr)` (from `mkPcsTable_colsHonest`) to `2 ^ (logN + lr)`
(matching W16R2's `2 ^ 15 = 2 ^ (14 + 1)`). -/
theorem colsHonest_pow_add {U : shdP_K} {logN lr Q : ℕ} {f : RowForm shdP_K (2 ^ logN)}
    {pt : ℕ → Fp} {T : Table}
    (h : ColsHonest U f Q pt (2 ^ logN * 2 ^ lr) T) :
    ColsHonest U f Q pt (2 ^ (logN + lr)) T := by
  rwa [pow_add]

theorem colsHonest_of_pow_add {U : shdP_K} {logN lr Q : ℕ} {f : RowForm shdP_K (2 ^ logN)}
    {pt : ℕ → Fp} {T : Table}
    (h : ColsHonest U f Q pt (2 ^ (logN + lr)) T) :
    ColsHonest U f Q pt (2 ^ logN * 2 ^ lr) T := by
  rwa [← pow_add]

/-- **Parametric-`Q` column evaluation bridge for ANY `ColsHonest` table** (at `nn = 2 ^ (logN + lr)`,
matching W16R2's `2 ^ 15` directly for `logN = 14, lr = 1, Q = 280`): at every opened index
`idx t < 2 ^ (logN + lr)`, row `i`'s canonical `Fp` word in `T.cols (idx t)` equals
`Fp.ofGF (∑ col, pcsEvalMatQ ... t col * rowGF col)`. -/
theorem colsHonest_col_eq_evalMatQ (logN lr Q : ℕ) (hkl : logN + lr ≤ 31)
    {kOpen : ℕ} (idx : Fin kOpen → Fin (2 ^ (logN + lr)))
    (T : Table)
    (hcols : ColsHonest shdP_U (lagK logN (by omega)) Q (cosetPt (rootFp (logN + lr))) (2 ^ (logN + lr)) T)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon)
    (i : ℕ) (hi : i < T.rows.length) (t : Fin kOpen) :
    (T.cols (idx t).val).getD i Fp.zero =
      Fp.ofGF (∑ col : Fin (2 ^ logN) ⊕ Fin Q, pcsEvalMatQ logN lr Q hkl idx t col *
        Sum.elim (fun c : Fin (2 ^ logN) => ((T.rows.getD i []).getD c.val Fp.zero).toGF)
          (fun l : Fin Q => ((T.rows.getD i []).getD (2 ^ logN + l.val) Fp.zero).toGF) col) := by
  have hlt64 : (idx t).val < 2 ^ 64 :=
    lt_of_lt_of_le (idx t).isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨hlen, hspec⟩ := hcols (idx t).val (idx t).isLt
  have hcolCan : ((T.cols (idx t).val).getD i Fp.zero).Canon :=
    hcan (idx t).val _ (mem_of_getD_lt _ i (by rw [hlen]; exact hi) Fp.zero)
  have hGF : ((T.cols (idx t).val).getD i Fp.zero).toGF =
      ∑ col : Fin (2 ^ logN) ⊕ Fin Q, pcsEvalMatQ logN lr Q hkl idx t col *
        Sum.elim (fun c : Fin (2 ^ logN) => ((T.rows.getD i []).getD c.val Fp.zero).toGF)
          (fun l : Fin Q => ((T.rows.getD i []).getD (2 ^ logN + l.val) Fp.zero).toGF) col := by
    apply (algebraMap GF shdP_K).injective
    rw [hspec i hi, pcsEvalMatQ_mul_row logN lr Q hkl idx _ t]
    have hext : RowFormExt (lagGF logN (by omega)) (lagK (K := shdP_K) logN (by omega)) :=
      lagForm_ext (Nat.two_pow_pos logN) (rootFp_isPrimitiveRoot (by omega))
    have hmp := encPoly_map_base (lagGF logN (by omega)) (lagK (K := shdP_K) logN (by omega)) hext
      (fun c : Fin (2 ^ logN) => ((T.rows.getD i []).getD c.val Fp.zero).toGF)
      (fun l : Fin Q => ((T.rows.getD i []).getD (2 ^ logN + l.val) Fp.zero).toGF)
    have hv : vecK shdP_U (2 ^ logN) (liftRow (T.rows.getD i [])) =
        fun c : Fin (2 ^ logN) => algebraMap GF shdP_K ((T.rows.getD i []).getD c.val Fp.zero).toGF := by
      funext c; exact toK_liftRow shdP_U (T.rows.getD i []) c.val
    have hp : padK shdP_U (2 ^ logN) Q (liftRow (T.rows.getD i [])) =
        fun l : Fin Q => algebraMap GF shdP_K ((T.rows.getD i []).getD (2 ^ logN + l.val) Fp.zero).toGF := by
      funext l; exact toK_liftRow shdP_U (T.rows.getD i []) (2 ^ logN + l.val)
    unfold encK
    rw [hv, hp, hmp, cosetPt_rootFp_toGF (logN + lr) (idx t).val hlt64, Polynomial.eval_map_apply]
    rfl
  rw [← hGF, Fp.ofGF_toGF _ hcolCan]

/-- Variant of `colsHonest_col_eq_evalMatQ` taking `ColsHonest ... (2 ^ logN * 2 ^ lr)` directly. -/
theorem colsHonest_col_eq_evalMatQ_mul (logN lr Q : ℕ) (hkl : logN + lr ≤ 31)
    {kOpen : ℕ} (idx : Fin kOpen → Fin (2 ^ (logN + lr)))
    (T : Table)
    (hcols : ColsHonest shdP_U (lagK logN (by omega)) Q (cosetPt (rootFp (logN + lr))) (2 ^ logN * 2 ^ lr) T)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon)
    (i : ℕ) (hi : i < T.rows.length) (t : Fin kOpen) :
    (T.cols (idx t).val).getD i Fp.zero =
      Fp.ofGF (∑ col : Fin (2 ^ logN) ⊕ Fin Q, pcsEvalMatQ logN lr Q hkl idx t col *
        Sum.elim (fun c : Fin (2 ^ logN) => ((T.rows.getD i []).getD c.val Fp.zero).toGF)
          (fun l : Fin Q => ((T.rows.getD i []).getD (2 ^ logN + l.val) Fp.zero).toGF) col) :=
  colsHonest_col_eq_evalMatQ logN lr Q hkl idx T (colsHonest_pow_add hcols) hcan i hi t

end EvalMatQ

/-! ## 3. Parametric-`Q` `combAt`, `ClaimTrue` / `claimSem`, & Grouped-Vector Reconstruction -/

section CombAtAndClaimReconQ

private theorem fin_sum_split_std_Q (d g : ℕ) (f : Fin (d + 2 * g + 2) → shdP_K) :
    ∑ r : Fin (d + 2 * g + 2), f r =
      (∑ i : Fin d, f ⟨i.val, by omega⟩)
      + (∑ q : Fin g, (f ⟨d + 2 * q.val, by omega⟩ + f ⟨d + 2 * q.val + 1, by omega⟩))
      + (f ⟨d + 2 * g, by omega⟩ + f ⟨d + 2 * g + 1, by omega⟩) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : ∀ (m : ℕ) (h : Fin (d + 2 * m) → shdP_K),
      ∑ r : Fin (d + 2 * m), h r =
        (∑ i : Fin d, h ⟨i.val, by omega⟩) +
        ∑ q : Fin m, (h ⟨d + 2 * q.val, by omega⟩ + h ⟨d + 2 * q.val + 1, by omega⟩) := by
    intro m; induction m with
    | zero => intro h; simp
    | succ m' ihm =>
      intro h
      have hstep : ∑ r : Fin (d + 2 * (m' + 1)), h r =
          (∑ r : Fin (d + 2 * m'), h ⟨r.val, by omega⟩) +
          h ⟨d + 2 * m', by omega⟩ + h ⟨d + 2 * m' + 1, by omega⟩ := by
        rw [show ∑ r : Fin (d + 2 * (m' + 1)), h r =
              ∑ r : Fin (d + 2 * m' + 1 + 1), h ⟨r.val, by omega⟩ by
            refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun r => by simp [finCongr]]
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        rfl
      rw [hstep, ihm (fun r => h ⟨r.val, by omega⟩), Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
  have hm := h1 g (fun r => f ⟨r.val, by omega⟩)
  have hcast : ∑ r : Fin (d + 2 * g), f r.castSucc.castSucc = ∑ r : Fin (d + 2 * g), f ⟨r.val, by omega⟩ := rfl
  have hl1 : (Fin.last (d + 2 * g)).castSucc = (⟨d + 2 * g, by omega⟩ : Fin (d + 2 * g + 2)) := rfl
  have hl2 : Fin.last (d + 2 * g + 1) = (⟨d + 2 * g + 1, by omega⟩ : Fin (d + 2 * g + 2)) := rfl
  rw [hcast, hm, hl1, hl2]; ring

/-- Standard PCS table's `combAt` on an audited claim (touching only site pair `p` and rows `< d`)
equals `openingView.1 p` at every `k < n + Q`. -/
theorem stdClaim_combAt_eq_view_Q {n Q d g kOpen : ℕ} {E : Matrix (Fin kOpen) (Fin n ⊕ Fin Q) GF}
    (ω : Hiding.Weights shdP_K (Fin d) (Fin g))
    (dat : Fin d → Fin n → GF) (c : Hiding.Coins GF n Q (Fin d) (Fin g))
    (rows : List (List Fp)) (hrowsLen : rows.length = d + 2 * g + 2)
    (hrowsEq : ∀ (r : Fin (d + 2 * g + 2)) (k : ℕ), k < n + Q →
      ((rows.getD r.val []).getD k Fp.zero).toGF = rowAt (stdRowOfQ dat c r) k)
    (rw : List Fp2) (hrwLen : rw.length = d + 2 * g + 2) (p : Fin g)
    (hwD : ∀ i : Fin d, (rw.getD i.val Fp2.zero).toK shdP_U = ω.wD p i)
    (hwSite : ∀ q : Fin g, ∀ b : Bool,
      (rw.getD (d + 2 * q.val + if b then 0 else 1) Fp2.zero).toK shdP_U =
        if q = p then (if b then ω.a p else ω.b p) else 0)
    (hwProx : (rw.getD (d + 2 * g) Fp2.zero).toK shdP_U = 0
      ∧ (rw.getD (d + 2 * g + 1) Fp2.zero).toK shdP_U = 0)
    (k : ℕ) (hk : k < n + Q) :
    (combAt rw rows k).toK shdP_U = rowAt ((Hiding.openingView E ω dat c).1 p) k := by
  rw [toK_combAt shdP_U rw rows (by rw [hrwLen, hrowsLen]) k, hrowsLen, Finset.sum_range, fin_sum_split_std_Q]
  have hprox0 :
      (rw.getD (d + 2 * g) Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD (d + 2 * g) []).getD k Fp.zero).toGF
      + (rw.getD (d + 2 * g + 1) Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD (d + 2 * g + 1) []).getD k Fp.zero).toGF
      = 0 := by rw [hwProx.1, hwProx.2, zero_mul, zero_mul, add_zero]
  rw [hprox0, add_zero]
  have hsite :
      ∑ q : Fin g,
        ((rw.getD (d + 2 * q.val) Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD (d + 2 * q.val) []).getD k Fp.zero).toGF
        + (rw.getD (d + 2 * q.val + 1) Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD (d + 2 * q.val + 1) []).getD k Fp.zero).toGF)
      = ω.a p * algebraMap GF shdP_K (rowAt (c.2.1 (p, true)) k)
        + ω.b p * algebraMap GF shdP_K (rowAt (c.2.1 (p, false)) k) := by
    rw [Finset.sum_eq_single p]
    · have ha := hwSite p true; simp only [↓reduceIte, Nat.add_zero] at ha
      have hb := hwSite p false; simp only [↓reduceIte, Bool.false_eq_true] at hb
      rw [ha, hb, hrowsEq ⟨d + 2 * p.val, by omega⟩ k hk, hrowsEq ⟨d + 2 * p.val + 1, by omega⟩ k hk]
      have hs1 : stdRowOfQ dat c ⟨d + 2 * p.val, by omega⟩ = c.2.1 (p, true) := by
        unfold stdRowOfQ; dsimp only
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        exact congrArg c.2.1 (Prod.ext (Fin.ext (by dsimp only; omega)) (decide_eq_true (by omega)))
      have hs2 : stdRowOfQ dat c ⟨d + 2 * p.val + 1, by omega⟩ = c.2.1 (p, false) := by
        unfold stdRowOfQ; dsimp only
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        exact congrArg c.2.1 (Prod.ext (Fin.ext (by dsimp only; omega)) (decide_eq_false (by omega)))
      rw [hs1, hs2]
    · intro q _ hne
      have ha := hwSite q true; simp only [↓reduceIte, Nat.add_zero, ite_eq_right hne] at ha
      have hb := hwSite q false; simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hne] at hb
      rw [ha, hb, zero_mul, zero_mul, add_zero]
    · intro h; exact absurd (Finset.mem_univ p) h
  rw [hsite]
  have hdat :
      ∑ i : Fin d, (rw.getD i.val Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD i.val []).getD k Fp.zero).toGF
      = ∑ i : Fin d, ω.wD p i * algebraMap GF shdP_K (rowAt (Sum.elim (dat i) (c.1 i)) k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hwD i, hrowsEq ⟨i.val, by omega⟩ k hk]
    have hs : stdRowOfQ dat c ⟨i.val, by omega⟩ = Sum.elim (dat i) (c.1 i) := by
      unfold stdRowOfQ; dsimp only; rw [dite_eq_left i.isLt]
    rw [hs]
  rw [hdat]
  unfold Hiding.openingView rowAt; dsimp only
  by_cases h1 : k < n
  · simp only [dite_eq_left h1]; ring
  · have h2 : k - n < Q := by omega
    simp only [dite_eq_right h1, dite_eq_left h2]; ring

/-- Standard PCS table's proximity vector `combAt proxRho rows k` equals `openingView.2.1` at every `k < n + Q`. -/
theorem stdProx_combAt_eq_view_Q {n Q d g kOpen : ℕ} {E : Matrix (Fin kOpen) (Fin n ⊕ Fin Q) GF}
    (ω : Hiding.Weights shdP_K (Fin d) (Fin g))
    (dat : Fin d → Fin n → GF) (c : Hiding.Coins GF n Q (Fin d) (Fin g))
    (rows : List (List Fp)) (hrowsLen : rows.length = d + 2 * g + 2)
    (hrowsEq : ∀ (r : Fin (d + 2 * g + 2)) (k : ℕ), k < n + Q →
      ((rows.getD r.val []).getD k Fp.zero).toGF = rowAt (stdRowOfQ dat c r) k)
    (proxRho : List Fp2) (hproxLen : proxRho.length = d + 2 * g + 2)
    (hpD : ∀ i : Fin d, (proxRho.getD i.val Fp2.zero).toK shdP_U = ω.pD i)
    (hpG : ∀ q : Fin g, ∀ b : Bool,
      (proxRho.getD (d + 2 * q.val + if b then 0 else 1) Fp2.zero).toK shdP_U = ω.pG (q, b))
    (hpa : (proxRho.getD (d + 2 * g) Fp2.zero).toK shdP_U = ω.pa)
    (hpb : (proxRho.getD (d + 2 * g + 1) Fp2.zero).toK shdP_U = ω.pb)
    (k : ℕ) (hk : k < n + Q) :
    (combAt proxRho rows k).toK shdP_U = rowAt ((Hiding.openingView E ω dat c).2.1) k := by
  rw [toK_combAt shdP_U proxRho rows (by rw [hproxLen, hrowsLen]) k, hrowsLen, Finset.sum_range, fin_sum_split_std_Q]
  have hdat :
      ∑ i : Fin d, (proxRho.getD i.val Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD i.val []).getD k Fp.zero).toGF
      = ∑ i : Fin d, ω.pD i * algebraMap GF shdP_K (rowAt (Sum.elim (dat i) (c.1 i)) k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpD i, hrowsEq ⟨i.val, by omega⟩ k hk]
    have hs : stdRowOfQ dat c ⟨i.val, by omega⟩ = Sum.elim (dat i) (c.1 i) := by
      unfold stdRowOfQ; dsimp only; rw [dite_eq_left i.isLt]
    rw [hs]
  have hsite :
      ∑ q : Fin g,
        ((proxRho.getD (d + 2 * q.val) Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD (d + 2 * q.val) []).getD k Fp.zero).toGF
        + (proxRho.getD (d + 2 * q.val + 1) Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD (d + 2 * q.val + 1) []).getD k Fp.zero).toGF)
      = ∑ gs : Fin g × Bool, ω.pG gs * algebraMap GF shdP_K (rowAt (c.2.1 gs) k) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_bool]
    have ha := hpG q true; simp only [↓reduceIte, Nat.add_zero] at ha
    have hb := hpG q false; simp only [Bool.false_eq_true, ↓reduceIte] at hb
    rw [ha, hb, hrowsEq ⟨d + 2 * q.val, by omega⟩ k hk, hrowsEq ⟨d + 2 * q.val + 1, by omega⟩ k hk]
    have hs1 : stdRowOfQ dat c ⟨d + 2 * q.val, by omega⟩ = c.2.1 (q, true) := by
      unfold stdRowOfQ; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg c.2.1 (Prod.ext (Fin.ext (by dsimp only; omega)) (decide_eq_true (by omega)))
    have hs2 : stdRowOfQ dat c ⟨d + 2 * q.val + 1, by omega⟩ = c.2.1 (q, false) := by
      unfold stdRowOfQ; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg c.2.1 (Prod.ext (Fin.ext (by dsimp only; omega)) (decide_eq_false (by omega)))
    rw [hs1, hs2]
  have hprx :
      (proxRho.getD (d + 2 * g) Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD (d + 2 * g) []).getD k Fp.zero).toGF
      + (proxRho.getD (d + 2 * g + 1) Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD (d + 2 * g + 1) []).getD k Fp.zero).toGF
      = ω.pa * algebraMap GF shdP_K (rowAt (c.2.2 true) k) + ω.pb * algebraMap GF shdP_K (rowAt (c.2.2 false) k) := by
    rw [hpa, hpb, hrowsEq ⟨d + 2 * g, by omega⟩ k hk, hrowsEq ⟨d + 2 * g + 1, by omega⟩ k hk]
    have hs1 : stdRowOfQ dat c ⟨d + 2 * g, by omega⟩ = c.2.2 true := by
      unfold stdRowOfQ; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; simp
    have hs2 : stdRowOfQ dat c ⟨d + 2 * g + 1, by omega⟩ = c.2.2 false := by
      unfold stdRowOfQ; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      simp
    rw [hs1, hs2]
  rw [hdat, hsite, hprx]
  unfold Hiding.openingView rowAt; dsimp only
  by_cases h1 : k < n
  · simp only [dite_eq_left h1]; ring
  · have h2 : k - n < Q := by omega
    simp only [dite_eq_right h1, dite_eq_left h2]; ring

/-- **`H`-table sum-claim vector** equals `openingViewH.1` at every `k < n + Q`. -/
theorem hSumClaim_combAt_eq_view_Q {n Q d g kOpen : ℕ} {E : Matrix (Fin kOpen) (Fin n ⊕ Fin Q) GF}
    (ω : Hiding.WeightsH shdP_K (Fin d) (Fin g))
    (dat : Fin d → Fin n → GF) (c : Hiding.CoinsH GF n Q (Fin d) (Fin g))
    (rows : List (List Fp)) (hrowsLen : rows.length = d + 2 + 2 * g + 2)
    (hrowsEq : ∀ (r : Fin (d + 2 + 2 * g + 2)) (k : ℕ), k < n + Q →
      ((rows.getD r.val []).getD k Fp.zero).toGF = rowAt (hRowOfQ dat c r) k)
    (rw : List Fp2) (hrwLen : rw.length = d + 2 + 2 * g + 2)
    (hsD : ∀ i : Fin d, (rw.getD i.val Fp2.zero).toK shdP_U = ω.sD i)
    (hsa : (rw.getD d Fp2.zero).toK shdP_U = ω.sa)
    (hsb : (rw.getD (d + 1) Fp2.zero).toK shdP_U = ω.sb)
    (hrest0 : ∀ r : ℕ, d + 2 ≤ r → r < d + 2 + 2 * g + 2 → (rw.getD r Fp2.zero).toK shdP_U = 0)
    (k : ℕ) (hk : k < n + Q) :
    (combAt rw rows k).toK shdP_U = rowAt ((Hiding.openingViewH E shdP_zsGen ω dat c).1) k := by
  rw [toK_combAt shdP_U rw rows (by rw [hrwLen, hrowsLen]) k, hrowsLen,
    show d + 2 + 2 * g + 2 = (d + 2) + (2 * g + 2) by omega, Finset.sum_range_add]
  have htail0 : ∑ j ∈ Finset.range (2 * g + 2),
      (rw.getD (d + 2 + j) Fp2.zero).toK shdP_U *
        algebraMap GF shdP_K ((rows.getD (d + 2 + j) []).getD k Fp.zero).toGF = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [hrest0 (d + 2 + j) (by omega) (by have := Finset.mem_range.mp hj; omega), zero_mul]
  rw [htail0, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range]
  have hdat :
      ∑ i : Fin d, (rw.getD i.val Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD i.val []).getD k Fp.zero).toGF
      = ∑ i : Fin d, ω.sD i * algebraMap GF shdP_K (rowAt (Sum.elim (dat i) (c.1 i)) k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsD i, hrowsEq ⟨i.val, by omega⟩ k hk]
    have hs : hRowOfQ dat c ⟨i.val, by omega⟩ = Sum.elim (dat i) (c.1 i) := by
      unfold hRowOfQ; dsimp only; rw [dite_eq_left i.isLt]
    rw [hs]
  have hu0 : hRowOfQ dat c ⟨d, by omega⟩ = Hiding.zsRow shdP_zsGen (c.2.1 true) := by
    unfold hRowOfQ; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; simp
  have hu1 : hRowOfQ dat c ⟨d + 1, by omega⟩ = Hiding.zsRow shdP_zsGen (c.2.1 false) := by
    unfold hRowOfQ; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    simp
  rw [hdat, hsa, hsb, hrowsEq ⟨d, by omega⟩ k hk, hrowsEq ⟨d + 1, by omega⟩ k hk, hu0, hu1]
  unfold Hiding.openingViewH rowAt; dsimp only
  by_cases h1 : k < n
  · simp only [dite_eq_left h1]
  · have h2 : k - n < Q := by omega
    simp only [dite_eq_right h1, dite_eq_left h2]

/-- **`H`-table evaluation-claim vector** equals `openingViewH.2.1 p` at every `k < n + Q`. -/
theorem hEvalClaim_combAt_eq_view_Q {n Q d g kOpen : ℕ} {E : Matrix (Fin kOpen) (Fin n ⊕ Fin Q) GF}
    (ω : Hiding.WeightsH shdP_K (Fin d) (Fin g))
    (dat : Fin d → Fin n → GF) (c : Hiding.CoinsH GF n Q (Fin d) (Fin g))
    (rows : List (List Fp)) (hrowsLen : rows.length = d + 2 + 2 * g + 2)
    (hrowsEq : ∀ (r : Fin (d + 2 + 2 * g + 2)) (k : ℕ), k < n + Q →
      ((rows.getD r.val []).getD k Fp.zero).toGF = rowAt (hRowOfQ dat c r) k)
    (rw : List Fp2) (hrwLen : rw.length = d + 2 + 2 * g + 2) (p : Fin g)
    (hwD : ∀ i : Fin d, (rw.getD i.val Fp2.zero).toK shdP_U = ω.wD p i)
    (hwU : (rw.getD d Fp2.zero).toK shdP_U = ω.wU p true ∧ (rw.getD (d + 1) Fp2.zero).toK shdP_U = ω.wU p false)
    (hwSite : ∀ q : Fin g, ∀ b : Bool,
      (rw.getD (d + 2 + 2 * q.val + if b then 0 else 1) Fp2.zero).toK shdP_U =
        if q = p then (if b then ω.a p else ω.b p) else 0)
    (hwProx : (rw.getD (d + 2 + 2 * g) Fp2.zero).toK shdP_U = 0
      ∧ (rw.getD (d + 2 + 2 * g + 1) Fp2.zero).toK shdP_U = 0)
    (k : ℕ) (hk : k < n + Q) :
    (combAt rw rows k).toK shdP_U = rowAt ((Hiding.openingViewH E shdP_zsGen ω dat c).2.1 p) k := by
  have hsum2 : ∀ f : ℕ → shdP_K, ∑ x ∈ Finset.range 2, f x = f 0 + f 1 := fun f => by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [toK_combAt shdP_U rw rows (by rw [hrwLen, hrowsLen]) k, hrowsLen]
  rw [show d + 2 + 2 * g + 2 = ((d + 2) + 2 * g) + 2 by omega,
    Finset.sum_range_add, Finset.sum_range_add, hsum2]
  have hprox0 :
      (rw.getD (d + 2 + 2 * g + 0) Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD (d + 2 + 2 * g + 0) []).getD k Fp.zero).toGF
      + (rw.getD (d + 2 + 2 * g + 1) Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD (d + 2 + 2 * g + 1) []).getD k Fp.zero).toGF
      = 0 := by simp only [hwProx.1, hwProx.2, zero_mul, add_zero]
  rw [hprox0, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range]
  have hdat :
      ∑ i : Fin d, (rw.getD i.val Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD i.val []).getD k Fp.zero).toGF
      = ∑ i : Fin d, ω.wD p i * algebraMap GF shdP_K (rowAt (Sum.elim (dat i) (c.1 i)) k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hwD i, hrowsEq ⟨i.val, by omega⟩ k hk]
    have hs : hRowOfQ dat c ⟨i.val, by omega⟩ = Sum.elim (dat i) (c.1 i) := by
      unfold hRowOfQ; dsimp only; rw [dite_eq_left i.isLt]
    rw [hs]
  have hu0 : hRowOfQ dat c ⟨d, by omega⟩ = Hiding.zsRow shdP_zsGen (c.2.1 true) := by
    unfold hRowOfQ; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; simp
  have hu1 : hRowOfQ dat c ⟨d + 1, by omega⟩ = Hiding.zsRow shdP_zsGen (c.2.1 false) := by
    unfold hRowOfQ; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    simp
  have hsite :
      ∑ j ∈ Finset.range (2 * g),
        (rw.getD (d + 2 + j) Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD (d + 2 + j) []).getD k Fp.zero).toGF
      = ω.a p * algebraMap GF shdP_K (rowAt (c.2.2.1 (p, true)) k)
        + ω.b p * algebraMap GF shdP_K (rowAt (c.2.2.1 (p, false)) k) := by
    have hpairSum : ∀ (m : ℕ) (f : ℕ → shdP_K),
        ∑ j ∈ Finset.range (2 * m), f j = ∑ q : Fin m, (f (2 * q.val) + f (2 * q.val + 1)) := by
      intro m f; induction m with
      | zero => simp
      | succ m' ihm =>
        rw [show 2 * (m' + 1) = 2 * m' + 2 by omega, Finset.sum_range_add, Finset.sum_range_succ,
          Finset.sum_range_one, ihm, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.add_zero]
    rw [hpairSum, Finset.sum_eq_single p]
    · have ha := hwSite p true; simp only [↓reduceIte, Nat.add_zero] at ha
      have hb := hwSite p false; simp only [↓reduceIte, Bool.false_eq_true] at hb
      rw [show d + 2 + (2 * p.val + 1) = d + 2 + 2 * p.val + 1 by omega,
        ha, hb, hrowsEq ⟨d + 2 + 2 * p.val, by omega⟩ k hk, hrowsEq ⟨d + 2 + 2 * p.val + 1, by omega⟩ k hk]
      have hs1 : hRowOfQ dat c ⟨d + 2 + 2 * p.val, by omega⟩ = c.2.2.1 (p, true) := by
        unfold hRowOfQ; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        exact congrArg c.2.2.1 (Prod.ext (Fin.ext (by dsimp only; omega)) (decide_eq_true (by omega)))
      have hs2 : hRowOfQ dat c ⟨d + 2 + 2 * p.val + 1, by omega⟩ = c.2.2.1 (p, false) := by
        unfold hRowOfQ; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        exact congrArg c.2.2.1 (Prod.ext (Fin.ext (by dsimp only; omega)) (decide_eq_false (by omega)))
      rw [hs1, hs2]
    · intro q _ hne
      have ha := hwSite q true; simp only [↓reduceIte, Nat.add_zero, ite_eq_right hne] at ha
      have hb := hwSite q false; simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hne] at hb
      rw [show d + 2 + (2 * q.val + 1) = d + 2 + 2 * q.val + 1 by omega, ha, hb, zero_mul, zero_mul, add_zero]
    · intro h; exact absurd (Finset.mem_univ p) h
  rw [hdat, hwU.1, hwU.2, hrowsEq ⟨d, by omega⟩ k hk, hrowsEq ⟨d + 1, by omega⟩ k hk, hu0, hu1, hsite]
  unfold Hiding.openingViewH rowAt; dsimp only
  by_cases h1 : k < n
  · simp only [dite_eq_left h1, Fintype.sum_bool]; ring
  · have h2 : k - n < Q := by omega
    simp only [dite_eq_right h1, dite_eq_left h2, Fintype.sum_bool]; ring

/-- **`H`-table proximity vector** equals `openingViewH.2.2.1` at every `k < n + Q`. -/
theorem hProx_combAt_eq_view_Q {n Q d g kOpen : ℕ} {E : Matrix (Fin kOpen) (Fin n ⊕ Fin Q) GF}
    (ω : Hiding.WeightsH shdP_K (Fin d) (Fin g))
    (dat : Fin d → Fin n → GF) (c : Hiding.CoinsH GF n Q (Fin d) (Fin g))
    (rows : List (List Fp)) (hrowsLen : rows.length = d + 2 + 2 * g + 2)
    (hrowsEq : ∀ (r : Fin (d + 2 + 2 * g + 2)) (k : ℕ), k < n + Q →
      ((rows.getD r.val []).getD k Fp.zero).toGF = rowAt (hRowOfQ dat c r) k)
    (proxRho : List Fp2) (hproxLen : proxRho.length = d + 2 + 2 * g + 2)
    (hpD : ∀ i : Fin d, (proxRho.getD i.val Fp2.zero).toK shdP_U = ω.pD i)
    (hpU : (proxRho.getD d Fp2.zero).toK shdP_U = ω.pU true ∧ (proxRho.getD (d + 1) Fp2.zero).toK shdP_U = ω.pU false)
    (hpG : ∀ q : Fin g, ∀ b : Bool,
      (proxRho.getD (d + 2 + 2 * q.val + if b then 0 else 1) Fp2.zero).toK shdP_U = ω.pG (q, b))
    (hpa : (proxRho.getD (d + 2 + 2 * g) Fp2.zero).toK shdP_U = ω.pa)
    (hpb : (proxRho.getD (d + 2 + 2 * g + 1) Fp2.zero).toK shdP_U = ω.pb)
    (k : ℕ) (hk : k < n + Q) :
    (combAt proxRho rows k).toK shdP_U = rowAt ((Hiding.openingViewH E shdP_zsGen ω dat c).2.2.1) k := by
  have hsum2 : ∀ f : ℕ → shdP_K, ∑ x ∈ Finset.range 2, f x = f 0 + f 1 := fun f => by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [toK_combAt shdP_U proxRho rows (by rw [hproxLen, hrowsLen]) k, hrowsLen,
    show d + 2 + 2 * g + 2 = ((d + 2) + 2 * g) + 2 by omega,
    Finset.sum_range_add, Finset.sum_range_add, hsum2,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range]
  have hdat :
      ∑ i : Fin d, (proxRho.getD i.val Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD i.val []).getD k Fp.zero).toGF
      = ∑ i : Fin d, ω.pD i * algebraMap GF shdP_K (rowAt (Sum.elim (dat i) (c.1 i)) k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpD i, hrowsEq ⟨i.val, by omega⟩ k hk]
    have hs : hRowOfQ dat c ⟨i.val, by omega⟩ = Sum.elim (dat i) (c.1 i) := by
      unfold hRowOfQ; dsimp only; rw [dite_eq_left i.isLt]
    rw [hs]
  have hu0 : hRowOfQ dat c ⟨d, by omega⟩ = Hiding.zsRow shdP_zsGen (c.2.1 true) := by
    unfold hRowOfQ; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; simp
  have hu1 : hRowOfQ dat c ⟨d + 1, by omega⟩ = Hiding.zsRow shdP_zsGen (c.2.1 false) := by
    unfold hRowOfQ; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    simp
  have hsite :
      ∑ j ∈ Finset.range (2 * g),
        (proxRho.getD (d + 2 + j) Fp2.zero).toK shdP_U * algebraMap GF shdP_K ((rows.getD (d + 2 + j) []).getD k Fp.zero).toGF
      = ∑ gs : Fin g × Bool, ω.pG gs * algebraMap GF shdP_K (rowAt (c.2.2.1 gs) k) := by
    have hpairSum : ∀ (m : ℕ) (f : ℕ → shdP_K),
        ∑ j ∈ Finset.range (2 * m), f j = ∑ q : Fin m, (f (2 * q.val) + f (2 * q.val + 1)) := by
      intro m f; induction m with
      | zero => simp
      | succ m' ihm =>
        rw [show 2 * (m' + 1) = 2 * m' + 2 by omega, Finset.sum_range_add, Finset.sum_range_succ,
          Finset.sum_range_one, ihm, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.add_zero]
    rw [hpairSum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_bool]
    have ha := hpG q true; simp only [↓reduceIte, Nat.add_zero] at ha
    have hb := hpG q false; simp only [Bool.false_eq_true, ↓reduceIte] at hb
    rw [show d + 2 + (2 * q.val + 1) = d + 2 + 2 * q.val + 1 by omega,
      ha, hb, hrowsEq ⟨d + 2 + 2 * q.val, by omega⟩ k hk, hrowsEq ⟨d + 2 + 2 * q.val + 1, by omega⟩ k hk]
    have hs1 : hRowOfQ dat c ⟨d + 2 + 2 * q.val, by omega⟩ = c.2.2.1 (q, true) := by
      unfold hRowOfQ; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg c.2.2.1 (Prod.ext (Fin.ext (by dsimp only; omega)) (decide_eq_true (by omega)))
    have hs2 : hRowOfQ dat c ⟨d + 2 + 2 * q.val + 1, by omega⟩ = c.2.2.1 (q, false) := by
      unfold hRowOfQ; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg c.2.2.1 (Prod.ext (Fin.ext (by dsimp only; omega)) (decide_eq_false (by omega)))
    rw [hs1, hs2]
  have hp0 : hRowOfQ dat c ⟨d + 2 + 2 * g, by omega⟩ = c.2.2.2 true := by
    unfold hRowOfQ; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]; simp
  have hp1 : hRowOfQ dat c ⟨d + 2 + 2 * g + 1, by omega⟩ = c.2.2.2 false := by
    unfold hRowOfQ; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
    simp
  simp only [Nat.add_zero]
  rw [hdat, hpU.1, hpU.2, hpa, hpb,
    hrowsEq ⟨d, by omega⟩ k hk, hrowsEq ⟨d + 1, by omega⟩ k hk,
    hrowsEq ⟨d + 2 + 2 * g, by omega⟩ k hk, hrowsEq ⟨d + 2 + 2 * g + 1, by omega⟩ k hk,
    hu0, hu1, hp0, hp1, hsite]
  unfold Hiding.openingViewH rowAt; dsimp only
  by_cases h1 : k < n
  · simp only [dite_eq_left h1, Fintype.sum_bool]; ring
  · have h2 : k - n < Q := by omega
    simp only [dite_eq_right h1, dite_eq_left h2, Fintype.sum_bool]; ring

/-- **Parametric-`Q` `ClaimTrue` value recovery from a single claim vector `vec`** (1-line reuse of
`HonestShield.claimTrue_toK_of_vec`). -/
theorem claimTrue_toK_of_vecQ {lc Q : ℕ} (rows : List (List Fp)) (z : Block.ZClaim)
    (htrue : ClaimTrue shdP_U (2 ^ lc) lc rows (toZClaim z))
    (vec : Hiding.Row shdP_K (2 ^ lc) Q)
    (hvec : ∀ t : Fin (2 ^ lc),
      (combAt (claimWeights (toZClaim z) rows.length lc).1 rows t.val).toK shdP_U = vec (Sum.inl t)) :
    z.value.toK shdP_U =
      ∑ t : Fin (2 ^ lc), vec (Sum.inl t) *
        ((zkeyWeights (claimWeights (toZClaim z) rows.length lc).2 lc).getD t.val Fp2.zero).toK shdP_U :=
  claimTrue_toK_of_vec rows z htrue (Sum.elim (fun t => vec (Sum.inl t)) (fun _ => 0)) hvec

/-- Pure `parts`-only claim evaluation from an individual claim row vector `vec : Hiding.Row shdP_K (2^lc) Q`. -/
noncomputable def claimValFromVecQ (R lc Q : ℕ) (zRef : Block.ZClaim)
    (vec : Hiding.Row shdP_K (2 ^ lc) Q) : shdP_K :=
  ∑ t : Fin (2 ^ lc), vec (Sum.inl t) *
    ((zkeyWeights (claimWeights (toZClaim zRef) R lc).2 lc).getD t.val Fp2.zero).toK shdP_U

/-- **Parametric-`Q` `Link.claimSem` recovery directly from an individual claim vector `vec`** (1-line
reuse of `HonestShield.claimSem_of_vec`). -/
theorem claimSem_of_vecQ {R lc Q : ℕ} (rows : List (List Fp)) (hR : rows.length = R)
    (z zRef : Block.ZClaim) (hparts : z.parts = zRef.parts)
    (vec : Hiding.Row shdP_K (2 ^ lc) Q)
    (hvec : ∀ t : Fin (2 ^ lc),
      (combAt (claimWeights (toZClaim zRef) R lc).1 rows t.val).toK shdP_U = vec (Sum.inl t)) :
    Link.claimSem shdP_U R lc 0 (tabMat R lc rows) z = claimValFromVecQ R lc Q zRef vec :=
  claimSem_of_vec rows hR z zRef hparts (Sum.elim (fun t => vec (Sum.inl t)) (fun _ => 0)) hvec

/-- Parametric-`Q` pure `parts`-lookup claim evaluation from a `Fin clRef.length → Hiding.Row` family. -/
noncomputable def lookupClaimValQ (R lc Q : ℕ) (clRef : List Block.ZClaim)
    (vecOf : Fin clRef.length → Hiding.Row shdP_K (2 ^ lc) Q) (ps : List Block.ZPart) : shdP_K :=
  open Classical in
  if h : ∃ i : Fin clRef.length, clRef[i.val].parts = ps then
    let i := Classical.choose h
    claimValFromVecQ R lc Q clRef[i.val] (vecOf i)
  else 0

theorem lookupClaimValQ_eq_claimSem (R lc Q : ℕ) (rows : List (List Fp)) (hR : rows.length = R)
    (cl clRef : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = clRef.map Block.ZClaim.parts)
    (vecOf : Fin clRef.length → Hiding.Row shdP_K (2 ^ lc) Q)
    (hvec : ∀ (i : Fin clRef.length) (t : Fin (2 ^ lc)),
      (combAt (claimWeights (toZClaim clRef[i.val]) R lc).1 rows t.val).toK shdP_U = vecOf i (Sum.inl t))
    (z : Block.ZClaim) (hmem : ∃ z' ∈ cl, z'.parts = z.parts) :
    Link.claimSem shdP_U R lc 0 (tabMat R lc rows) z = lookupClaimValQ R lc Q clRef vecOf z.parts := by
  classical
  obtain ⟨z', hz'Mem, hz'Parts⟩ := hmem
  have hpMem : z.parts ∈ clRef.map Block.ZClaim.parts := by
    rw [← hparts]; exact List.mem_map.mpr ⟨z', hz'Mem, hz'Parts⟩
  obtain ⟨zRef, hzRefMem, hzRefParts⟩ := List.mem_map.mp hpMem
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hzRefMem
  have hex : ∃ i : Fin clRef.length, clRef[i.val].parts = z.parts := ⟨⟨idx, hidx⟩, hzRefParts⟩
  unfold lookupClaimValQ
  rw [dite_eq_left hex]
  exact claimSem_of_vecQ rows hR z clRef[(Classical.choose hex).val]
    (Classical.choose_spec hex).symm (vecOf (Classical.choose hex)) (hvec (Classical.choose hex))

open Classical in
/-- Helper recursion for `groupVecsReconQ`. -/
noncomputable def groupVecsReconGoQ (logN Q : ℕ) (rwVec : List Fp2 → Hiding.Row shdP_K (2 ^ logN) Q) :
    List (List Fp2 × List (List Fp2 × Fp2)) → List Fp2 → List (List Fp2)
  | [], _ => []
  | grp :: rest, rem =>
    let k := grp.2.length
    let ls := rem.take k
    let vec := (List.range (2 ^ logN + Q)).map fun j =>
      ofK shdP_U shdP_hbij ((grp.2.zip ls).map fun p => p.2.toK shdP_U * rowAt (rwVec p.1.1) j).sum
    vec :: groupVecsReconGoQ logN Q rwVec rest (rem.drop k)

open Classical in
/-- Parametric-`Q` reconstruction of all grouped PCS vectors (`OpeningZk.vecs`) as a pure function of
individual claim row vectors `claimVec : Fin clRef.length → Row shdP_K (2^logN) Q` and `v`-only data. -/
noncomputable def groupVecsReconQ (rows logN Q : ℕ) (clRef : List Block.ZClaim) (lams : List Fp2)
    (claimVec : Fin clRef.length → Hiding.Row shdP_K (2 ^ logN) Q) : List (List Fp2) :=
  let rwVec (rw : List Fp2) : Hiding.Row shdP_K (2 ^ logN) Q :=
    if h : ∃ i : Fin clRef.length, rw = (claimWeights (toZClaim clRef[i.val]) rows logN).1 then
      claimVec h.choose
    else fun _ => 0
  groupVecsReconGoQ logN Q rwVec (groupZclaims (clRef.map toZClaim) rows logN) lams

/-- **Exact parametric-`Q` `OpeningZk.vecs` reconstruction** from individual claim vectors `claimVec`:
matches `(groupRhosAux rows (groupZclaims (cl.map toZClaim) rows logN) lams).map (combVec (2^logN + Q) · Trows)`
whenever `cl.map ZClaim.parts = clRef.map ZClaim.parts` and every claim `i`'s `combAt` agrees with `claimVec i`. -/
theorem groupRhosAux_combVec_of_claimVecs_Q (rows logN Q : ℕ) (cl clRef : List Block.ZClaim)
    (hparts : cl.map Block.ZClaim.parts = clRef.map Block.ZClaim.parts)
    (Trows : List (List Fp)) (hTrows : Trows.length = rows)
    (lams : List Fp2)
    (hLamsLen : ((groupZclaims (clRef.map toZClaim) rows logN).map (fun x => x.2.length)).sum = lams.length)
    (claimVec : Fin clRef.length → Hiding.Row shdP_K (2 ^ logN) Q)
    (hClaimVec : ∀ (i : Fin clRef.length) (k : ℕ), k < 2 ^ logN + Q →
      (combAt (claimWeights (toZClaim clRef[i.val]) rows logN).1 Trows k).toK shdP_U = rowAt (claimVec i) k) :
    (groupRhosAux rows (groupZclaims (cl.map toZClaim) rows logN) lams).map
        (fun rho => combVec (2 ^ logN + Q) rho Trows)
      = groupVecsReconQ rows logN Q clRef lams claimVec := by
  classical
  rw [groupRhosAux_eq_of_parts rows logN hparts lams]
  have hmemAll := groupZclaims_mem_rw_eq rows logN clRef
  let rwVec (rw : List Fp2) : Hiding.Row shdP_K (2 ^ logN) Q :=
    if h : ∃ i : Fin clRef.length, rw = (claimWeights (toZClaim clRef[i.val]) rows logN).1 then
      claimVec h.choose
    else fun _ => 0
  have hrwVec : ∀ (rw : List Fp2), (∃ i : Fin clRef.length, rw = (claimWeights (toZClaim clRef[i.val]) rows logN).1) →
      ∀ k < 2 ^ logN + Q, (combAt rw Trows k).toK shdP_U = rowAt (rwVec rw) k := by
    intro rw hex k hk
    dsimp only [rwVec]
    rw [dite_eq_left hex]
    exact (congrArg (fun x => (combAt x Trows k).toK shdP_U) hex.choose_spec).trans (hClaimVec hex.choose k hk)
  have hrwLen : ∀ (rw : List Fp2), (∃ i : Fin clRef.length, rw = (claimWeights (toZClaim clRef[i.val]) rows logN).1) →
      rw.length = Trows.length := by
    rintro rw ⟨i, rfl⟩
    rw [claimWeights_length, hTrows]
  have hgo : ∀ (gs : List (List Fp2 × List (List Fp2 × Fp2))) (rem : List Fp2),
      (∀ grp ∈ gs, ∀ m ∈ grp.2, ∃ i : Fin clRef.length, m.1 = (claimWeights (toZClaim clRef[i.val]) rows logN).1) →
      (gs.map (fun x => x.2.length)).sum = rem.length →
      (groupRhosAux rows gs rem).map (fun rho => combVec (2 ^ logN + Q) rho Trows)
        = groupVecsReconGoQ logN Q rwVec gs rem := by
    intro gs
    induction gs with
    | nil => intro _ _ _; rfl
    | cons grp rest ih =>
      intro rem hmem hsum
      simp only [List.map_cons, List.sum_cons] at hsum
      unfold groupRhosAux groupVecsReconGoQ
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih (rem.drop grp.2.length) (fun g hg => hmem g (List.mem_cons_of_mem _ hg)) (by simp [List.length_drop]; omega)⟩
      have htakeLen : (rem.take grp.2.length).length = grp.2.length := by
        rw [List.length_take]; omega
      refine List.ext_getElem (by rw [combVec_length, List.length_map, List.length_range]) fun k hk1 _ => ?_
      rw [combVec_length] at hk1
      have hget1 : (combVec (2 ^ logN + Q) (groupComb rows grp.2 (rem.take grp.2.length)).1 Trows)[k]'(by rw [combVec_length]; exact hk1)
          = combAt (groupComb rows grp.2 (rem.take grp.2.length)).1 Trows k := by
        have h := combVec_getD (2 ^ logN + Q) (groupComb rows grp.2 (rem.take grp.2.length)).1 Trows k hk1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [combVec_length]; exact hk1), Option.getD_some] at h
        exact h
      rw [hget1]
      simp only [List.getElem_map, List.getElem_range]
      have hcan : (combAt (groupComb rows grp.2 (rem.take grp.2.length)).1 Trows k).Canon :=
        (combVec_canon_len (2 ^ logN + Q) (groupComb rows grp.2 (rem.take grp.2.length)).1 Trows).2 _
          (by rw [← hget1]; exact List.getElem_mem _)
      refine fp2_eq_ofK hcan ?_
      have hgc := groupComb_combAt_toK Trows k grp.2 (rem.take grp.2.length)
        (fun m hm => hrwLen m.1 (hmem grp List.mem_cons_self m hm)) htakeLen
      rw [hTrows] at hgc
      rw [hgc]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      have hm : p.1 ∈ grp.2 := (List.of_mem_zip hp).1
      rw [hrwVec p.1.1 (hmem grp List.mem_cons_self p.1 hm) k hk1]
  exact hgo (groupZclaims (clRef.map toZClaim) rows logN) lams hmemAll hLamsLen

private theorem list_map_eq_mem_u1 {α β : Type} (f g : α → β) :
    ∀ {l : List α}, l.map f = l.map g → ∀ a ∈ l, f a = g a
  | [], _, _, ha => by cases ha
  | x :: xs, h, a, ha => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact h.1
    · exact list_map_eq_mem_u1 f g h.2 a hmem

/-- Parametric-`Q` version of `openingAuditFixedProg_cols_eq` (works for `w16r2Prm` with `Q = 280`,
`depth = 15`, `(Q + 3) / 4 = 70`). -/
theorem openingAuditFixedProg_cols_eq_Q (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (prm : PcsPrm) (depth Q nClaims rows nGroups : ℕ) (hnn : prm.nn = 2 ^ depth) (hnQ : prm.nQ = Q)
    (g : OpenGeom) (T₁ T₂ : Table) (tree₁ tree₂ : MerkleLevels depth) (a₁ a₂ h₁ h₂ : Bool)
    (cl₁ cl₂ : List Exec.Block.ZClaim) (t : Tr) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    (o : Exec.Block.OpeningZk)
    (ho1 : ((openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T₁ tree₁ a₁ h₁ cl₁ t).res H v base).1 = some o)
    (ho2 : ((openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T₂ tree₂ a₂ h₂ cl₂ t).res H v base).1 = some o) :
    ∀ r ∈ idxOf (2 ^ depth) Q ((List.range ((Q + 3) / 4)).map (fun k => v (base + nClaims + rows + nGroups + 1 + k))),
      T₁.cols r = T₂.cols r ∧ T₁.salts r = T₂.salts r := by
  unfold openingAuditFixedProg at ho1 ho2
  rw [PProg.res_andThen H v _ _ nClaims base (trChallengeFp2VecKeyed_ptLen Lq (by omega) key _ t), trChallengeFp2VecKeyed_res,
      PProg.res_andThen H v _ _ rows (base + nClaims) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key _ _), trChallengeFp2VecKeyed_res,
      PProg.res_andThen H v _ _ nGroups (base + nClaims + rows) (trAbsorbVecsFixed_ptLen Lq hL20 key _ _ _), trAbsorbVecsFixed_res,
      PProg.res_andThen H v _ _ 1 (base + nClaims + rows + nGroups) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _), trAbsorbFp2Keyed_res,
      PProg.res_andThen H v _ _ ((prm.nQ + 3) / 4) (base + nClaims + rows + nGroups + 1) (trSqueezeVecKeyed_ptLen Lq (by omega) key _ _), trSqueezeVecKeyed_res] at ho1 ho2
  simp only [PProg.res] at ho1 ho2
  split at ho1; swap; · cases ho1
  simp only [Option.some.injEq] at ho1
  split at ho2; swap; · cases ho2
  simp only [Option.some.injEq] at ho2
  have hcolEq := (congrArg Exec.Block.OpeningZk.columns ho1).trans (congrArg Exec.Block.OpeningZk.columns ho2).symm
  dsimp only at hcolEq
  rw [hnn, hnQ] at hcolEq
  intro r hr
  have hmem := list_map_eq_mem_u1 _ _ hcolEq r hr
  exact ⟨congrArg Exec.Block.Column.col hmem, congrArg Exec.Block.Column.salt hmem⟩

end CombAtAndClaimReconQ

/-! ## 4. Parametric-`Q` & W16R2 (`Q = 280`) Standard PCS Tables (`B_0..26`, `Blk A`) -/

section StdPcsViewQ

private theorem list_getElem_eq_of_idx_u1 {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- Parametric-`Q` `PcsTableSpec` with `n = 2^logN, Q = Q, Dat = Fin d, Γ = Fin g, Salt = Fin (2^(logN+lr)) → Dig`. -/
def mkStdSpecQ (logN lr Q d g : ℕ) : PcsTableSpec where
  n := 2 ^ logN
  Q := Q
  Dat := Fin d
  Γ := Fin g
  Salt := Fin (2 ^ (logN + lr)) → Dig

/-- Definitional alignments between `mkStdSpecQ 14 1 280` and W16R2's concrete table specs in `HonestShieldU1ZKBase`. -/
theorem mkStdSpecQ_u1_bnd : mkStdSpecQ 14 1 280 32 2 = shdU1_bndSpec := rfl
theorem mkStdSpecQ_u1_blkA : mkStdSpecQ 14 1 280 2280 111 = shdU1_blkASpec := rfl
theorem mkStdSpecQ_u1_blkH : mkStdSpecQ 14 1 280 2514 44 = shdU1_blkHSpec := rfl

/-- Reconstruct a `(d + 2*g + 2)`-row standard PCS column at deduplicated index `q` from `Hiding.View`. -/
def stdColFromViewQ {n Q d g kOpen : ℕ} (vw : Hiding.View GF shdP_K n Q kOpen (Fin d) (Fin g))
    (q : Fin kOpen) : List Fp :=
  (List.range (d + 2 * g + 2)).map fun r =>
    if h1 : r < d then Fp.ofGF (vw.2.2.1 ⟨r, h1⟩ q)
    else if h2 : r < d + 2 * g then
      Fp.ofGF (vw.2.2.2.1 (⟨(r - d) / 2, by omega⟩, decide ((r - d) % 2 = 0)) q)
    else Fp.ofGF (vw.2.2.2.2 (decide (r = d + 2 * g)) q)

/-- Exact column-word agreement between a `ColsHonest` standard table and `stdColFromViewQ`. -/
theorem stdCol_eq_view_Q {logN lr Q d g kOpen : ℕ} (hkl : logN + lr ≤ 31)
    (idx : Fin kOpen → Fin (2 ^ (logN + lr)))
    (ω : Hiding.Weights shdP_K (Fin d) (Fin g))
    (dat : Fin d → Fin (2 ^ logN) → GF) (c : Hiding.Coins GF (2 ^ logN) Q (Fin d) (Fin g))
    (T : Table) (hrowsLen : T.rows.length = d + 2 * g + 2)
    (hrowsEq : ∀ (r : Fin (d + 2 * g + 2)) (k : ℕ), k < 2 ^ logN + Q →
      ((T.rows.getD r.val []).getD k Fp.zero).toGF = rowAt (stdRowOfQ dat c r) k)
    (hcols : ColsHonest shdP_U (lagK logN (by omega)) Q (cosetPt (rootFp (logN + lr))) (2 ^ (logN + lr)) T)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon) (q : Fin kOpen) :
    T.cols (idx q).val = stdColFromViewQ (Hiding.openingView (pcsEvalMatQ logN lr Q hkl idx) ω dat c) q := by
  have hclen : (T.cols (idx q).val).length = d + 2 * g + 2 := by rw [(hcols (idx q).val (idx q).isLt).1, hrowsLen]
  refine List.ext_getElem (by rw [hclen, stdColFromViewQ, List.length_map, List.length_range]) fun i hi1 _ => ?_
  rw [hclen] at hi1
  have hget : (T.cols (idx q).val)[i]'(by rw [hclen]; exact hi1) = (T.cols (idx q).val).getD i Fp.zero := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hclen]; exact hi1), Option.getD_some]
  rw [hget, colsHonest_col_eq_evalMatQ logN lr Q hkl idx T hcols hcan i (by omega) q]
  simp only [stdColFromViewQ, List.getElem_map, List.getElem_range]
  have hrowElim :
      Sum.elim (fun col : Fin (2 ^ logN) => ((T.rows.getD i []).getD col.val Fp.zero).toGF)
        (fun l : Fin Q => ((T.rows.getD i []).getD (2 ^ logN + l.val) Fp.zero).toGF)
        = stdRowOfQ dat c ⟨i, hi1⟩ := by
    funext u
    cases u with
    | inl col =>
      have h := hrowsEq ⟨i, hi1⟩ col.val (by omega)
      unfold rowAt at h; rw [dite_eq_left col.isLt] at h; exact h
    | inr l =>
      have h := hrowsEq ⟨i, hi1⟩ (2 ^ logN + l.val) (by omega)
      unfold rowAt at h
      rw [dite_eq_right (by omega), dite_eq_left (by omega)] at h
      simpa using h
  rw [hrowElim]
  unfold stdRowOfQ Hiding.openingView
  dsimp only
  split_ifs <;> rfl

/-- Build `PcsStdData` for ANY audited parametric-`Q` standard PCS table (`B_0..26`, `Blk A`) from `v`-only
`auditClaims ... none ... = .ok ()` and `openingAuditOk` determinant check. -/
noncomputable def stdPcsData_of_audit_Q {Dt : Type} (logN lr Q d g : ℕ) (hkl : logN + lr ≤ 31)
    (idxs : List ℕ) (hIdxsLen : idxs.length ≤ Q) (hIdxsLt : ∀ j ∈ idxs, j < 2 ^ (logN + lr))
    (cl : List Block.ZClaim)
    (haud : auditClaims cl (2 ^ logN) (d + 2 * g + 2) (List.range' d (2 * g)) none (d + 2 * g) = .ok ())
    (proxR : List Fp2)
    (hDet : (Exec.Block.det (proxR.getD (d + 2 * g) Fp2.zero) (proxR.getD (d + 2 * g + 1) Fp2.zero)).v ≠ 0)
    (dat : Dt → Fin d → Fin (2 ^ logN) → GF) :
    PcsStdData GF shdP_K Dt (mkStdSpecQ logN lr Q d g) (nodupCols idxs).length := by
  classical
  have hbij := auditClaims_std_bijection logN d g (d + 2 * g) (d + 2 * g + 2) le_rfl rfl cl haud
  let perm : Fin g ≃ Fin cl.length := hbij.choose_spec.choose
  exact
    { E := pcsEvalMatQ logN lr Q hkl (dedupIdx idxs hIdxsLt)
      ω :=
        { wD := fun p i => (claimWeight logN cl[(perm p).val] i.val).toK shdP_U
          a := fun p => (claimWeight logN cl[(perm p).val] (d + 2 * p.val)).toK shdP_U
          b := fun p => (claimWeight logN cl[(perm p).val] (d + 2 * p.val + 1)).toK shdP_U
          pD := fun i => (proxR.getD i.val Fp2.zero).toK shdP_U
          pG := fun gs => (proxR.getD (d + 2 * gs.1.val + if gs.2 then 0 else 1) Fp2.zero).toK shdP_U
          pa := (proxR.getD (d + 2 * g) Fp2.zero).toK shdP_U
          pb := (proxR.getD (d + 2 * g + 1) Fp2.zero).toK shdP_U }
      d := dat
      hab := fun p => (hbij.choose_spec.choose_spec p).2.2
      hp := shdP_proxPair_linInd_of_fp2Det _ _ hDet
      hE := pcsEvalMatQ_padSurj logN lr Q hkl (le_trans (nodupCols_length_le idxs) hIdxsLen)
        (dedupIdx idxs hIdxsLt) (dedupIdx_injective idxs hIdxsLt) }

/-- Every claim `i : Fin cl.length` of an audited parametric-`Q` standard PCS table has `combAt` matching
`(stdPcsData_of_audit_Q ...).view.1.1 (perm.symm i)` at every `k < 2^logN + Q`. -/
theorem stdClaim_combAt_eq_of_audit_Q {Dt : Type} (logN lr Q d g : ℕ) (hkl : logN + lr ≤ 31)
    (idxs : List ℕ) (hIdxsLen : idxs.length ≤ Q) (hIdxsLt : ∀ j ∈ idxs, j < 2 ^ (logN + lr))
    (cl : List Block.ZClaim)
    (haud : auditClaims cl (2 ^ logN) (d + 2 * g + 2) (List.range' d (2 * g)) none (d + 2 * g) = .ok ())
    (proxR : List Fp2)
    (hDet : (Exec.Block.det (proxR.getD (d + 2 * g) Fp2.zero) (proxR.getD (d + 2 * g + 1) Fp2.zero)).v ≠ 0)
    (dat : Dt → Fin d → Fin (2 ^ logN) → GF) (y : Dt) (c : PcsStdCoins GF (mkStdSpecQ logN lr Q d g))
    (Trows : List (List Fp)) (hTrows : Trows.length = d + 2 * g + 2)
    (hrowsEq : ∀ (r : Fin (d + 2 * g + 2)) (k : ℕ), k < 2 ^ logN + Q →
      ((Trows.getD r.val []).getD k Fp.zero).toGF = rowAt (stdRowOfQ (dat y) c.1 r) k)
    (i : Fin cl.length) (k : ℕ) (hk : k < 2 ^ logN + Q) :
    let D := stdPcsData_of_audit_Q logN lr Q d g hkl idxs hIdxsLen hIdxsLt cl haud proxR hDet dat
    let perm := stdAuditPerm logN d g cl haud
    (combAt (claimWeights (toZClaim cl[i.val]) (d + 2 * g + 2) logN).1 Trows k).toK shdP_U
      = rowAt ((D.view y c).1.1 (perm.symm i)) k := by
  intro D perm
  set p : Fin g := perm.symm i
  have hpi : perm p = i := perm.apply_symm_apply i
  have hspec := (auditClaims_std_bijection logN d g (d + 2 * g) (d + 2 * g + 2) le_rfl rfl cl haud).choose_spec.choose_spec p
  have hpiVal : (perm p).val = i.val := congrArg Fin.val hpi
  have hclEq : cl[(perm p).val] = cl[i.val] := list_getElem_eq_of_idx_u1 cl _ _ hpiVal
  have hcw : ∀ r < d + 2 * g + 2,
      ((claimWeights (toZClaim cl[i.val]) (d + 2 * g + 2) logN).1.getD r Fp2.zero).toK shdP_U
        = (claimWeight logN cl[i.val] r).toK shdP_U :=
    fun r hr => claimWeights_getD_toK cl[i.val] (d + 2 * g + 2) logN r hr
  refine stdClaim_combAt_eq_view_Q D.ω (dat y) c.1 Trows hTrows hrowsEq
    (claimWeights (toZClaim cl[i.val]) (d + 2 * g + 2) logN).1 (claimWeights_length _ _ _) p ?_ ?_ ?_ k hk
  · intro j
    rw [hcw j.val (by omega)]
    show (claimWeight logN cl[i.val] j.val).toK shdP_U = (claimWeight logN cl[(perm p).val] j.val).toK shdP_U
    rw [hclEq]
  · intro q b
    rw [hcw (d + 2 * q.val + if b then 0 else 1) (by have := q.isLt; cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega))]
    by_cases hqp : q = p
    · subst hqp
      rw [ite_eq_left rfl]
      cases b with
      | true =>
        simp only [↓reduceIte, Nat.add_zero]
        show (claimWeight logN cl[i.val] (d + 2 * p.val)).toK shdP_U
          = (claimWeight logN cl[(perm p).val] (d + 2 * p.val)).toK shdP_U
        rw [hclEq]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        show (claimWeight logN cl[i.val] (d + 2 * p.val + 1)).toK shdP_U
          = (claimWeight logN cl[(perm p).val] (d + 2 * p.val + 1)).toK shdP_U
        rw [hclEq]
    · rw [ite_eq_right hqp]
      have hmemSite : d + 2 * q.val + (if b then 0 else 1) ∈ List.range' d (2 * g) :=
        List.mem_range'.mpr ⟨2 * q.val + (if b then 0 else 1),
          by have := q.isLt; cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega), by omega⟩
      have hnotMem : d + 2 * q.val + (if b then 0 else 1) ∉
          cl[i.val].parts.flatMap (partSiteRows (2 ^ logN) (List.range' d (2 * g))) := by
        rw [← hclEq]
        change _ ∉ cl[((auditClaims_std_bijection logN d g (d + 2 * g) (d + 2 * g + 2) le_rfl rfl cl haud).choose_spec.choose p).val].parts.flatMap _
        rw [hspec.2.1]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        have hqne : q.val ≠ p.val := fun h => hqp (Fin.ext h)
        cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega)
      exact claimWeight_zero_of_not_mem_touched logN (List.range' d (2 * g)) cl[i.val] _ hmemSite hnotMem
  · refine ⟨(hcw (d + 2 * g) (by omega)).trans ?_, (hcw (d + 2 * g + 1) (by omega)).trans ?_⟩
    · exact claimWeight_zero_of_ge_prox logN (d + 2 * g) cl[i.val] (d + 2 * g)
        (by rw [← hclEq]; exact hspec.1) le_rfl
    · exact claimWeight_zero_of_ge_prox logN (d + 2 * g) cl[i.val] (d + 2 * g + 1)
        (by rw [← hclEq]; exact hspec.1) (by omega)

/-- Pure view-and-`v` reconstruction of ANY parametric-`Q` standard PCS table's `Exec.Block.OpeningZk`. -/
noncomputable def stdOpenReconQ (logN lr Q d g : ℕ) (idxs : List ℕ) (hIdxsLt : ∀ j ∈ idxs, j < 2 ^ (logN + lr))
    (clRef : List Block.ZClaim)
    (haud : auditClaims clRef (2 ^ logN) (d + 2 * g + 2) (List.range' d (2 * g)) none (d + 2 * g) = .ok ())
    (lams : List Fp2) (tree : MerkleLevels (logN + lr))
    (vw : PcsStdView GF shdP_K (mkStdSpecQ logN lr Q d g) (nodupCols idxs).length) : Exec.Block.OpeningZk :=
  let perm := stdAuditPerm logN d g clRef haud
  let vecs := groupVecsReconQ (d + 2 * g + 2) logN Q clRef lams (fun i => vw.1.1 (perm.symm i))
  let prox := (List.range (2 ^ logN + Q)).map fun k => ofK shdP_U shdP_hbij (rowAt vw.1.2.1 k)
  let cols := idxs.attach.map fun ⟨j, hj⟩ =>
    ofOCol (j, stdColFromViewQ vw.1 (dedupFind idxs j hj), vw.2 ⟨j, hIdxsLt j hj⟩, tree.pathD j)
  ⟨vecs, prox, cols⟩

/-- **Exact `openingAuditFixedProg` / `pcsProve` reconstruction for ANY parametric-`Q` standard PCS table**
(`B_0..26`, `Blk A`) from `(D.view y c)` and `v`-only data. -/
theorem stdOpen_of_view_Q {Dt : Type} (logN lr Q d g : ℕ) (hkl : logN + lr ≤ 31)
    (prm : PcsPrm) (hPrmN : prm.n = 2 ^ logN) (hPrmQ : prm.qPad = Q) (hPrmLC : prm.logCols = logN)
    (idxs : List ℕ) (hIdxsLen : idxs.length ≤ Q) (hIdxsLt : ∀ j ∈ idxs, j < 2 ^ (logN + lr))
    (cl clRef : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = clRef.map Block.ZClaim.parts)
    (haud : auditClaims clRef (2 ^ logN) (d + 2 * g + 2) (List.range' d (2 * g)) none (d + 2 * g) = .ok ())
    (lams proxR : List Fp2)
    (hLamsLen : ((groupZclaims (clRef.map toZClaim) (d + 2 * g + 2) logN).map (fun x => x.2.length)).sum = lams.length)
    (hProxLen : proxR.length = d + 2 * g + 2)
    (hDet : (Exec.Block.det (proxR.getD (d + 2 * g) Fp2.zero) (proxR.getD (d + 2 * g + 1) Fp2.zero)).v ≠ 0)
    (dat : Dt → Fin d → Fin (2 ^ logN) → GF) (y : Dt) (c : PcsStdCoins GF (mkStdSpecQ logN lr Q d g))
    (T : Table) (hTrows : T.rows.length = d + 2 * g + 2)
    (hrowsEq : ∀ (r : Fin (d + 2 * g + 2)) (k : ℕ), k < 2 ^ logN + Q →
      ((T.rows.getD r.val []).getD k Fp.zero).toGF = rowAt (stdRowOfQ (dat y) c.1 r) k)
    (hcols : ColsHonest shdP_U (lagK logN (by omega)) Q (cosetPt (rootFp (logN + lr))) (2 ^ (logN + lr)) T)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon)
    (hsalts : ∀ j (hj : j < 2 ^ (logN + lr)), T.salts j = c.2 ⟨j, hj⟩)
    (tree : MerkleLevels (logN + lr)) :
    let D := stdPcsData_of_audit_Q logN lr Q d g hkl idxs hIdxsLen hIdxsLt clRef haud proxR hDet dat
    let vecs := (groupRhosAux (d + 2 * g + 2) (pGroups prm T (cl.map toZClaim)) lams).map
      (fun rho => combVec (prm.n + prm.qPad) rho T.rows)
    let prox := combVec (prm.n + prm.qPad) proxR T.rows
    let cols := idxs.map (fun j => ofOCol (j, T.cols j, T.salts j, tree.pathD j))
    (⟨vecs, prox, cols⟩ : Exec.Block.OpeningZk)
      = stdOpenReconQ logN lr Q d g idxs hIdxsLt clRef haud lams tree (D.view y c) := by
  intro D vecs prox cols
  have hV : vecs = groupVecsReconQ (d + 2 * g + 2) logN Q clRef lams
      (fun i => (D.view y c).1.1 ((stdAuditPerm logN d g clRef haud).symm i)) := by
    dsimp only [vecs, pGroups]
    rw [hTrows, hPrmLC, hPrmN, hPrmQ]
    exact groupRhosAux_combVec_of_claimVecs_Q (d + 2 * g + 2) logN Q cl clRef hparts T.rows hTrows lams hLamsLen
      (fun i => (D.view y c).1.1 ((stdAuditPerm logN d g clRef haud).symm i))
      (fun i k hk => stdClaim_combAt_eq_of_audit_Q logN lr Q d g hkl idxs hIdxsLen hIdxsLt clRef haud proxR hDet dat y c T.rows hTrows hrowsEq i k hk)
  have hP : prox = (List.range (2 ^ logN + Q)).map fun k => ofK shdP_U shdP_hbij (rowAt (D.view y c).1.2.1 k) := by
    dsimp only [prox]; rw [hPrmN, hPrmQ]
    refine List.ext_getElem (by rw [combVec_length, List.length_map, List.length_range]) fun k hk1 _ => ?_
    rw [combVec_length] at hk1
    have hget : (combVec (2 ^ logN + Q) proxR T.rows)[k]'(by rw [combVec_length]; exact hk1)
        = combAt proxR T.rows k := by
      have h := combVec_getD (2 ^ logN + Q) proxR T.rows k hk1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [combVec_length]; exact hk1), Option.getD_some] at h
      exact h
    rw [hget]
    simp only [List.getElem_map, List.getElem_range]
    have hcanK : (combAt proxR T.rows k).Canon :=
      (combVec_canon_len (2 ^ logN + Q) proxR T.rows).2 _ (by rw [← hget]; exact List.getElem_mem _)
    refine fp2_eq_ofK hcanK ?_
    exact stdProx_combAt_eq_view_Q D.ω (dat y) c.1 T.rows hTrows hrowsEq proxR hProxLen
      (fun _ => rfl) (fun _ _ => rfl) rfl rfl k hk1
  have hC : cols = idxs.attach.map fun ⟨j, hj⟩ =>
      ofOCol (j, stdColFromViewQ (D.view y c).1 (dedupFind idxs j hj), (D.view y c).2 ⟨j, hIdxsLt j hj⟩, tree.pathD j) := by
    dsimp only [cols]
    rw [← List.attach_map_val]
    refine List.map_congr_left fun ⟨j, hj⟩ _ => ?_
    have hjEq := dedupIdx_dedupFind idxs hIdxsLt j hj
    have hcol := stdCol_eq_view_Q hkl (dedupIdx idxs hIdxsLt) D.ω (dat y) c.1 T hTrows hrowsEq hcols hcan (dedupFind idxs j hj)
    rw [hjEq] at hcol
    rw [hcol, hsalts j (hIdxsLt j hj)]
    rfl
  unfold stdOpenReconQ
  rw [hV, hP, hC]

/-- **W16R2 (`logN = 14, lr = 1, Q = 280`) `PcsStdData` builder** directly covering `B_0..26`
(`d = 32, g = 2`, `shdU1_bndSpec`) and `Blk A` (`d = 2280, g = 111`, `shdU1_blkASpec`). -/
noncomputable def stdPcsData_of_audit_u1 {Dt : Type} (d g : ℕ)
    (idxs : List ℕ) (hIdxsLen : idxs.length = 280) (hIdxsLt : ∀ j ∈ idxs, j < 2 ^ 15)
    (cl : List Block.ZClaim)
    (haud : auditClaims cl (2 ^ 14) (d + 2 * g + 2) (List.range' d (2 * g)) none (d + 2 * g) = .ok ())
    (proxR : List Fp2)
    (hDet : (Exec.Block.det (proxR.getD (d + 2 * g) Fp2.zero) (proxR.getD (d + 2 * g + 1) Fp2.zero)).v ≠ 0)
    (dat : Dt → Fin d → Fin (2 ^ 14) → GF) :
    PcsStdData GF shdP_K Dt (mkStdSpecQ 14 1 280 d g) (nodupCols idxs).length :=
  stdPcsData_of_audit_Q 14 1 280 d g (by norm_num) idxs hIdxsLen.le hIdxsLt cl haud proxR hDet dat

/-- Concrete W16R2 boundary (`B_0..26`) `PcsStdData` builder typed directly at `shdU1_bndSpec`. -/
noncomputable def bndPcsData_of_audit_u1 {Dt : Type}
    (idxs : List ℕ) (hIdxsLen : idxs.length = 280) (hIdxsLt : ∀ j ∈ idxs, j < 2 ^ 15)
    (cl : List Block.ZClaim)
    (haud : auditClaims cl (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (proxR : List Fp2)
    (hDet : (Exec.Block.det (proxR.getD 36 Fp2.zero) (proxR.getD 37 Fp2.zero)).v ≠ 0)
    (dat : Dt → Fin 32 → Fin (2 ^ 14) → GF) :
    PcsStdData GF shdP_K Dt shdU1_bndSpec (nodupCols idxs).length :=
  stdPcsData_of_audit_u1 32 2 idxs hIdxsLen hIdxsLt cl haud proxR hDet dat

/-- **W16R2 (`w16r2Prm`, `Q = 280`, `depth = 15`) standard-table opening reconstruction** (`B_0..26`, `Blk A`). -/
theorem stdOpen_of_view_u1 {Dt : Type} (d g : ℕ)
    (idxs : List ℕ) (hIdxsLen : idxs.length = 280) (hIdxsLt : ∀ j ∈ idxs, j < 2 ^ 15)
    (cl clRef : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = clRef.map Block.ZClaim.parts)
    (haud : auditClaims clRef (2 ^ 14) (d + 2 * g + 2) (List.range' d (2 * g)) none (d + 2 * g) = .ok ())
    (lams proxR : List Fp2)
    (hLamsLen : ((groupZclaims (clRef.map toZClaim) (d + 2 * g + 2) 14).map (fun x => x.2.length)).sum = lams.length)
    (hProxLen : proxR.length = d + 2 * g + 2)
    (hDet : (Exec.Block.det (proxR.getD (d + 2 * g) Fp2.zero) (proxR.getD (d + 2 * g + 1) Fp2.zero)).v ≠ 0)
    (dat : Dt → Fin d → Fin (2 ^ 14) → GF) (y : Dt) (c : PcsStdCoins GF (mkStdSpecQ 14 1 280 d g))
    (T : Table) (hTrows : T.rows.length = d + 2 * g + 2)
    (hrowsEq : ∀ (r : Fin (d + 2 * g + 2)) (k : ℕ), k < 2 ^ 14 + 280 →
      ((T.rows.getD r.val []).getD k Fp.zero).toGF = rowAt (stdRowOfQ (dat y) c.1 r) k)
    (hcols : ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) T)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon)
    (hsalts : ∀ j (hj : j < 2 ^ 15), T.salts j = c.2 ⟨j, hj⟩)
    (tree : MerkleLevels 15) :
    let D := stdPcsData_of_audit_u1 d g idxs hIdxsLen hIdxsLt clRef haud proxR hDet dat
    let vecs := (groupRhosAux (d + 2 * g + 2) (pGroups w16r2Prm T (cl.map toZClaim)) lams).map
      (fun rho => combVec (w16r2Prm.n + w16r2Prm.qPad) rho T.rows)
    let prox := combVec (w16r2Prm.n + w16r2Prm.qPad) proxR T.rows
    let cols := idxs.map (fun j => ofOCol (j, T.cols j, T.salts j, tree.pathD j))
    (⟨vecs, prox, cols⟩ : Exec.Block.OpeningZk)
      = stdOpenReconQ 14 1 280 d g idxs hIdxsLt clRef haud lams tree (D.view y c) :=
  stdOpen_of_view_Q 14 1 280 d g (by norm_num) w16r2Prm w16r2Prm_n w16r2Prm_qPad w16r2Prm_logCols
    idxs hIdxsLen.le hIdxsLt cl clRef hparts haud lams proxR hLamsLen hProxLen hDet
    dat y c T hTrows hrowsEq hcols hcan hsalts tree

end StdPcsViewQ

/-! ## 5. Parametric-`Q` & W16R2 (`Q = 280`) `H` Tables & Unified `PcsAHData` (`Blk A/H`) -/

section HPcsViewQ

private theorem claimWeights_key_of_empty_parts_u1 (R logN : ℕ) (z : Block.ZClaim)
    (hne : z.parts ≠ []) (hpts : ∀ p ∈ z.parts, p.point = [] ∧ logN ≤ p.logSize) :
    (claimWeights (toZClaim z) R logN).2 = ⟨[], 0, 2 ^ logN⟩ := by
  cases hp : z.parts with
  | nil => exact absurd hp hne
  | cons p0 ps =>
    have h0 := hpts p0 (by rw [hp]; exact List.mem_cons_self)
    simp only [claimWeights, toZClaim, hp, List.map_cons, zpartWeights, toZPart, h0.1,
      List.isEmpty_nil, ↓reduceIte, ite_eq_left h0.2]

/-- **Generic parametric-`Q` `hdH` discharge from `ClaimTrue ... (toZClaim logupSumClaim)`**:
for any `H` table matching `hRowOfQ dat c` whose sum claim `zSum` has `value = 0`, key `⟨[], 0, 2^logN⟩`
(all-ones column weights), and zero weights on rows `≥ d + 2`, the data-row sum vanishes. -/
theorem hdH_of_logupSumClaim_true_Q {logN Q d g : ℕ}
    (dat : Fin d → Fin (2 ^ logN) → GF) (c : Hiding.CoinsH GF (2 ^ logN) Q (Fin d) (Fin g))
    (rows : List (List Fp)) (hrowsLen : rows.length = d + 2 + 2 * g + 2)
    (hrowsEq : ∀ (r : Fin (d + 2 + 2 * g + 2)) (k : ℕ), k < 2 ^ logN + Q →
      ((rows.getD r.val []).getD k Fp.zero).toGF = rowAt (hRowOfQ dat c r) k)
    (zSum : Block.ZClaim) (hzVal : zSum.value = Fp2.zero)
    (hzKey : (claimWeights (toZClaim zSum) (d + 2 + 2 * g + 2) logN).2 = ⟨[], 0, 2 ^ logN⟩)
    (hzRest : ∀ r, d + 2 ≤ r → r < d + 2 + 2 * g + 2 → (claimWeight logN zSum r).toK shdP_U = 0)
    (htrue : ClaimTrue shdP_U (2 ^ logN) logN rows (toZClaim zSum)) :
    ∑ col : Fin (2 ^ logN), ∑ i : Fin d,
      (claimWeight logN zSum i.val).toK shdP_U * algebraMap GF shdP_K (dat i col) = 0 := by
  unfold ClaimTrue MemTrue tabVal at htrue
  dsimp only at htrue
  have hval0 : (toZClaim zSum).value.toK shdP_U = 0 := by simp [toZClaim, hzVal, Fp2.toK_zero]
  rw [hval0, hrowsLen] at htrue
  have hzw : ∀ t : ℕ, t < 2 ^ logN →
      ((zkeyWeights (claimWeights (toZClaim zSum) (d + 2 + 2 * g + 2) logN).2 logN).getD t Fp2.zero).toK shdP_U = 1 := by
    intro t ht
    rw [hzKey]
    unfold zkeyWeights
    rw [getD_map_lt' _ (List.range (2 ^ logN)) t (by rw [List.length_range]; exact ht) 0 Fp2.zero,
      List.getD_eq_getElem?_getD, List.getElem?_range ht, Option.getD_some]
    simp [ht, Fp2.toK_one]
  have hcw : ∀ r < d + 2 + 2 * g + 2,
      (((claimWeights (toZClaim zSum) (d + 2 + 2 * g + 2) logN).1).getD r Fp2.zero).toK shdP_U
        = (claimWeight logN zSum r).toK shdP_U :=
    fun r hr => claimWeights_getD_toK zSum (d + 2 + 2 * g + 2) logN r hr
  have hsum :
      ∑ i ∈ Finset.range (d + 2 + 2 * g + 2),
        (((claimWeights (toZClaim zSum) (d + 2 + 2 * g + 2) logN).1).getD i Fp2.zero).toK shdP_U *
          ∑ t ∈ Finset.range (2 ^ logN),
            algebraMap GF shdP_K ((rows.getD i []).getD t Fp.zero).toGF *
              ((zkeyWeights (claimWeights (toZClaim zSum) (d + 2 + 2 * g + 2) logN).2 logN).getD t Fp2.zero).toK shdP_U
      = ∑ i : Fin d, (claimWeight logN zSum i.val).toK shdP_U *
          ∑ col : Fin (2 ^ logN), algebraMap GF shdP_K (dat i col) := by
    rw [show Finset.range (d + 2 + 2 * g + 2) = Finset.range ((d + 2) + (2 * g + 2)) from congrArg Finset.range (by omega),
      Finset.sum_range_add]
    have htail : ∑ j ∈ Finset.range (2 * g + 2),
        (((claimWeights (toZClaim zSum) (d + 2 + 2 * g + 2) logN).1).getD (d + 2 + j) Fp2.zero).toK shdP_U *
          ∑ t ∈ Finset.range (2 ^ logN),
            algebraMap GF shdP_K ((rows.getD (d + 2 + j) []).getD t Fp.zero).toGF *
              ((zkeyWeights (claimWeights (toZClaim zSum) (d + 2 + 2 * g + 2) logN).2 logN).getD t Fp2.zero).toK shdP_U = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hjlt := Finset.mem_range.mp hj
        rw [hcw (d + 2 + j) (by omega), hzRest (d + 2 + j) (by omega) (by omega), zero_mul]
    rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ]
    have hU0 : ∑ t ∈ Finset.range (2 ^ logN),
        algebraMap GF shdP_K ((rows.getD d []).getD t Fp.zero).toGF *
          ((zkeyWeights (claimWeights (toZClaim zSum) (d + 2 + 2 * g + 2) logN).2 logN).getD t Fp2.zero).toK shdP_U = 0 := by
      rw [Finset.sum_range]
      have h1 : ∀ col : Fin (2 ^ logN),
          algebraMap GF shdP_K ((rows.getD d []).getD col.val Fp.zero).toGF *
            ((zkeyWeights (claimWeights (toZClaim zSum) (d + 2 + 2 * g + 2) logN).2 logN).getD col.val Fp2.zero).toK shdP_U
          = algebraMap GF shdP_K (shdP_zsGen (fun j => c.2.1 true (Sum.inl j)) col) := by
        intro col
        rw [hzw col.val col.isLt, mul_one, hrowsEq ⟨d, by omega⟩ col.val (by omega)]
        unfold hRowOfQ rowAt Hiding.zsRow
        dsimp only
        rw [dite_eq_left col.isLt, dite_eq_right (by omega), dite_eq_left (by omega)]
        simp
      simp_rw [h1, ← map_sum, shdP_zsGen_sum_zero (Nat.two_pow_pos logN), map_zero]
    have hU1 : ∑ t ∈ Finset.range (2 ^ logN),
        algebraMap GF shdP_K ((rows.getD (d + 1) []).getD t Fp.zero).toGF *
          ((zkeyWeights (claimWeights (toZClaim zSum) (d + 2 + 2 * g + 2) logN).2 logN).getD t Fp2.zero).toK shdP_U = 0 := by
      rw [Finset.sum_range]
      have h1 : ∀ col : Fin (2 ^ logN),
          algebraMap GF shdP_K ((rows.getD (d + 1) []).getD col.val Fp.zero).toGF *
            ((zkeyWeights (claimWeights (toZClaim zSum) (d + 2 + 2 * g + 2) logN).2 logN).getD col.val Fp2.zero).toK shdP_U
          = algebraMap GF shdP_K (shdP_zsGen (fun j => c.2.1 false (Sum.inl j)) col) := by
        intro col
        rw [hzw col.val col.isLt, mul_one, hrowsEq ⟨d + 1, by omega⟩ col.val (by omega)]
        unfold hRowOfQ rowAt Hiding.zsRow
        dsimp only
        rw [dite_eq_left col.isLt, dite_eq_right (by omega), dite_eq_left (by omega)]
        simp
      simp_rw [h1, ← map_sum, shdP_zsGen_sum_zero (Nat.two_pow_pos logN), map_zero]
    rw [hU0, hU1, mul_zero, mul_zero, add_zero, add_zero, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcw i.val (by omega), Finset.sum_range]
    congr 1
    refine Finset.sum_congr rfl fun col _ => ?_
    rw [hzw col.val col.isLt, mul_one, hrowsEq ⟨i.val, by omega⟩ col.val (by omega)]
    unfold hRowOfQ rowAt; dsimp only
    rw [dite_eq_left i.isLt, dite_eq_left col.isLt]; rfl
  rw [hsum] at htrue
  rw [Finset.sum_comm]
  have : ∑ i : Fin d, ∑ col : Fin (2 ^ logN),
      (claimWeight logN zSum i.val).toK shdP_U * algebraMap GF shdP_K (dat i col) = 0 := by
    simp_rw [← Finset.mul_sum]
    exact htrue.symm
  exact this

/-- Unified parametric-`Q` `hdH` discharge from `auditClaims ... (some (d, d+1)) ... = .ok ()` + `ClaimTrue` on `clH[g]`. -/
theorem hdH_of_audit_logupSum_Q {logN Q d g : ℕ}
    (dat : Fin d → Fin (2 ^ logN) → GF) (c : Hiding.CoinsH GF (2 ^ logN) Q (Fin d) (Fin g))
    (rows : List (List Fp)) (hrowsLen : rows.length = d + 2 + 2 * g + 2)
    (hrowsEq : ∀ (r : Fin (d + 2 + 2 * g + 2)) (k : ℕ), k < 2 ^ logN + Q →
      ((rows.getD r.val []).getD k Fp.zero).toGF = rowAt (hRowOfQ dat c r) k)
    (clH : List Block.ZClaim) (hLen : clH.length = g + 1)
    (haud : auditClaims clH (2 ^ logN) (d + 2 + 2 * g + 2) (List.range' (d + 2) (2 * g))
      (some (d, d + 1)) (d + 2 + 2 * g) = .ok ())
    (hzVal : clH[g].value = Fp2.zero)
    (hzNe : clH[g].parts ≠ [])
    (hzPts : ∀ p ∈ clH[g].parts, p.point = [] ∧ logN ≤ p.logSize)
    (htrue : ClaimTrue shdP_U (2 ^ logN) logN rows (toZClaim clH[g])) :
    ∑ col : Fin (2 ^ logN), ∑ i : Fin d,
      (claimWeight logN clH[g] i.val).toK shdP_U * algebraMap GF shdP_K (dat i col) = 0 := by
  have hbij := (auditClaims_h_bijection logN d (d + 1) (d + 2) g (d + 2 + 2 * g) (d + 2 + 2 * g + 2)
    le_rfl rfl clH hLen haud).choose_spec.1
  refine hdH_of_logupSumClaim_true_Q dat c rows hrowsLen hrowsEq clH[g] hzVal
    (claimWeights_key_of_empty_parts_u1 (d + 2 + 2 * g + 2) logN clH[g] hzNe hzPts) ?_ htrue
  intro r hr1 hr2
  by_cases hltP : r < d + 2 + 2 * g
  · have hmemSite : r ∈ List.range' (d + 2) (2 * g) :=
      List.mem_range'.mpr ⟨r - (d + 2), by omega, by omega⟩
    have hnotMem : r ∉ clH[g].parts.flatMap (partSiteRows (2 ^ logN) (List.range' (d + 2) (2 * g))) := by
      rw [hbij.2.1]; simp
    exact claimWeight_zero_of_not_mem_touched logN (List.range' (d + 2) (2 * g)) clH[g] r hmemSite hnotMem
  · exact claimWeight_zero_of_ge_prox logN (d + 2 + 2 * g) clH[g] r hbij.1 (by omega)

/-- Reconstruct a `(d + 2 + 2*g + 2)`-row `H` PCS column at deduplicated index `q` from `Hiding.ViewH`. -/
def hColFromViewQ {n Q d g kOpen : ℕ} (vw : Hiding.ViewH GF shdP_K n Q kOpen (Fin d) (Fin g))
    (q : Fin kOpen) : List Fp :=
  (List.range (d + 2 + 2 * g + 2)).map fun r =>
    if h1 : r < d then Fp.ofGF (vw.2.2.2.1 ⟨r, h1⟩ q)
    else if h2 : r < d + 2 then Fp.ofGF (vw.2.2.2.2.1 (decide (r = d)) q)
    else if h3 : r < d + 2 + 2 * g then
      Fp.ofGF (vw.2.2.2.2.2.1 (⟨(r - (d + 2)) / 2, by omega⟩, decide ((r - (d + 2)) % 2 = 0)) q)
    else Fp.ofGF (vw.2.2.2.2.2.2 (decide (r = d + 2 + 2 * g)) q)

/-- Exact column-word agreement between a `ColsHonest` `H` table and `hColFromViewQ`. -/
theorem hCol_eq_view_Q {logN lr Q d g kOpen : ℕ} (hkl : logN + lr ≤ 31)
    (idx : Fin kOpen → Fin (2 ^ (logN + lr)))
    (ω : Hiding.WeightsH shdP_K (Fin d) (Fin g))
    (dat : Fin d → Fin (2 ^ logN) → GF) (c : Hiding.CoinsH GF (2 ^ logN) Q (Fin d) (Fin g))
    (T : Table) (hrowsLen : T.rows.length = d + 2 + 2 * g + 2)
    (hrowsEq : ∀ (r : Fin (d + 2 + 2 * g + 2)) (k : ℕ), k < 2 ^ logN + Q →
      ((T.rows.getD r.val []).getD k Fp.zero).toGF = rowAt (hRowOfQ dat c r) k)
    (hcols : ColsHonest shdP_U (lagK logN (by omega)) Q (cosetPt (rootFp (logN + lr))) (2 ^ (logN + lr)) T)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon) (q : Fin kOpen) :
    T.cols (idx q).val
      = hColFromViewQ (Hiding.openingViewH (pcsEvalMatQ logN lr Q hkl idx) shdP_zsGen ω dat c) q := by
  have hclen : (T.cols (idx q).val).length = d + 2 + 2 * g + 2 := by rw [(hcols (idx q).val (idx q).isLt).1, hrowsLen]
  refine List.ext_getElem (by rw [hclen, hColFromViewQ, List.length_map, List.length_range]) fun i hi1 _ => ?_
  rw [hclen] at hi1
  have hget : (T.cols (idx q).val)[i]'(by rw [hclen]; exact hi1) = (T.cols (idx q).val).getD i Fp.zero := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hclen]; exact hi1), Option.getD_some]
  rw [hget, colsHonest_col_eq_evalMatQ logN lr Q hkl idx T hcols hcan i (by omega) q]
  simp only [hColFromViewQ, List.getElem_map, List.getElem_range]
  have hrowElim :
      Sum.elim (fun col : Fin (2 ^ logN) => ((T.rows.getD i []).getD col.val Fp.zero).toGF)
        (fun l : Fin Q => ((T.rows.getD i []).getD (2 ^ logN + l.val) Fp.zero).toGF)
        = hRowOfQ dat c ⟨i, hi1⟩ := by
    funext u
    cases u with
    | inl col =>
      have h := hrowsEq ⟨i, hi1⟩ col.val (by omega)
      unfold rowAt at h; rw [dite_eq_left col.isLt] at h; exact h
    | inr l =>
      have h := hrowsEq ⟨i, hi1⟩ (2 ^ logN + l.val) (by omega)
      unfold rowAt at h
      rw [dite_eq_right (by omega), dite_eq_left (by omega)] at h
      simpa using h
  rw [hrowElim]
  unfold hRowOfQ Hiding.openingViewH
  dsimp only
  split_ifs <;> rfl

/-- Extracted `Hiding.WeightsH` for an audited `H` table (`clH.length = gH + 1`, reusing `hAuditPerm`). -/
noncomputable def hWeightsOfAudit (logN dH gH : ℕ) (clH : List Block.ZClaim) (hLenH : clH.length = gH + 1)
    (haudH : auditClaims clH (2 ^ logN) (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH))
      (some (dH, dH + 1)) (dH + 2 + 2 * gH) = .ok ())
    (proxRH : List Fp2) : Hiding.WeightsH shdP_K (Fin dH) (Fin gH) :=
  let permH := hAuditPerm logN dH gH clH hLenH haudH
  { sD := fun i => (claimWeight logN clH[gH] i.val).toK shdP_U
    sa := (claimWeight logN clH[gH] dH).toK shdP_U
    sb := (claimWeight logN clH[gH] (dH + 1)).toK shdP_U
    wD := fun p i => (claimWeight logN clH[(permH p).val] i.val).toK shdP_U
    wU := fun p b => (claimWeight logN clH[(permH p).val] (if b then dH else dH + 1)).toK shdP_U
    a := fun p => (claimWeight logN clH[(permH p).val] (dH + 2 + 2 * p.val)).toK shdP_U
    b := fun p => (claimWeight logN clH[(permH p).val] (dH + 2 + 2 * p.val + 1)).toK shdP_U
    pD := fun i => (proxRH.getD i.val Fp2.zero).toK shdP_U
    pU := fun b => (proxRH.getD (if b then dH else dH + 1) Fp2.zero).toK shdP_U
    pG := fun gs => (proxRH.getD (dH + 2 + 2 * gs.1.val + if gs.2 then 0 else 1) Fp2.zero).toK shdP_U
    pa := (proxRH.getD (dH + 2 + 2 * gH) Fp2.zero).toK shdP_U
    pb := (proxRH.getD (dH + 2 + 2 * gH + 1) Fp2.zero).toK shdP_U }

/-- Build `PcsAHData` for one segment's parametric-`Q` `(A, H)` pair
(`⟨mkStdSpecQ logN lr Q dA gA, mkStdSpecQ logN lr Q dH gH⟩`). -/
noncomputable def pcsAHData_of_audit_Q {Dt : Type} (logN lr Q dA gA dH gH : ℕ) (hkl : logN + lr ≤ 31)
    (idxsA : List ℕ) (hIdxsALen : idxsA.length ≤ Q) (hIdxsALt : ∀ j ∈ idxsA, j < 2 ^ (logN + lr))
    (clA : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ logN) (dA + 2 * gA + 2) (List.range' dA (2 * gA)) none (dA + 2 * gA) = .ok ())
    (proxRA : List Fp2)
    (hDetA : (Exec.Block.det (proxRA.getD (dA + 2 * gA) Fp2.zero) (proxRA.getD (dA + 2 * gA + 1) Fp2.zero)).v ≠ 0)
    (datA : Dt → Fin dA → Fin (2 ^ logN) → GF)
    (idxsH : List ℕ) (hIdxsHLen : idxsH.length ≤ Q) (hIdxsHLt : ∀ j ∈ idxsH, j < 2 ^ (logN + lr))
    (clH : List Block.ZClaim) (hLenH : clH.length = gH + 1)
    (haudH : auditClaims clH (2 ^ logN) (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH))
      (some (dH, dH + 1)) (dH + 2 + 2 * gH) = .ok ())
    (proxRH : List Fp2)
    (hDetH : (Exec.Block.det (proxRH.getD (dH + 2 + 2 * gH) Fp2.zero) (proxRH.getD (dH + 2 + 2 * gH + 1) Fp2.zero)).v ≠ 0)
    (datH : Dt → Fin dH → Fin (2 ^ logN) → GF)
    (hdH : ∀ y, ∑ col : Fin (2 ^ logN), ∑ i : Fin dH,
      (claimWeight logN clH[gH] i.val).toK shdP_U * algebraMap GF shdP_K (datH y i col) = 0) :
    PcsAHData GF shdP_K Dt ⟨mkStdSpecQ logN lr Q dA gA, mkStdSpecQ logN lr Q dH gH⟩
      (nodupCols idxsA).length (nodupCols idxsH).length :=
  let DA := stdPcsData_of_audit_Q logN lr Q dA gA hkl idxsA hIdxsALen hIdxsALt clA haudA proxRA hDetA datA
  let hbij := auditClaims_h_bijection logN dH (dH + 1) (dH + 2) gH (dH + 2 + 2 * gH) (dH + 2 + 2 * gH + 2)
    le_rfl rfl clH hLenH haudH
  { EA := DA.E
    ωA := DA.ω
    habA := DA.hab
    hpA := DA.hp
    hEA := DA.hE
    EH := pcsEvalMatQ logN lr Q hkl (dedupIdx idxsH hIdxsHLt)
    Z := shdP_zsGen
    hZadd := shdP_zsGen_add
    hZ := shdP_zsGen_surj (Nat.two_pow_pos logN)
    ωH := hWeightsOfAudit logN dH gH clH hLenH haudH proxRH
    hsH := hbij.choose_spec.1.2.2
    habH := fun p => (hbij.choose_spec.2 p).2.2
    hpH := shdP_proxPair_linInd_of_fp2Det _ _ hDetH
    hEH := pcsEvalMatQ_padSurj logN lr Q hkl (le_trans (nodupCols_length_le idxsH) hIdxsHLen)
      (dedupIdx idxsH hIdxsHLt) (dedupIdx_injective idxsH hIdxsHLt)
    dA := datA
    dH := datH
    hdH := hdH }

/-- Alias for `pcsAHData_of_audit_Q` matching the `(stdPcsData_of_audit_Q, hPcsData_of_audit_Q)` naming. -/
noncomputable abbrev hPcsData_of_audit_Q := @pcsAHData_of_audit_Q

/-- Definitional `A`-component projection of `(pcsAHData_of_audit_Q ...).view`. -/
theorem pcsAHData_of_audit_Q_view_A {Dt : Type} {logN lr Q dA gA dH gH : ℕ} {hkl : logN + lr ≤ 31}
    {idxsA : List ℕ} {hIdxsALen : idxsA.length ≤ Q} {hIdxsALt : ∀ j ∈ idxsA, j < 2 ^ (logN + lr)}
    {clA : List Block.ZClaim}
    {haudA : auditClaims clA (2 ^ logN) (dA + 2 * gA + 2) (List.range' dA (2 * gA)) none (dA + 2 * gA) = .ok ()}
    {proxRA : List Fp2}
    {hDetA : (Exec.Block.det (proxRA.getD (dA + 2 * gA) Fp2.zero) (proxRA.getD (dA + 2 * gA + 1) Fp2.zero)).v ≠ 0}
    {datA : Dt → Fin dA → Fin (2 ^ logN) → GF}
    {idxsH : List ℕ} {hIdxsHLen : idxsH.length ≤ Q} {hIdxsHLt : ∀ j ∈ idxsH, j < 2 ^ (logN + lr)}
    {clH : List Block.ZClaim} {hLenH : clH.length = gH + 1}
    {haudH : auditClaims clH (2 ^ logN) (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH))
      (some (dH, dH + 1)) (dH + 2 + 2 * gH) = .ok ()}
    {proxRH : List Fp2}
    {hDetH : (Exec.Block.det (proxRH.getD (dH + 2 + 2 * gH) Fp2.zero) (proxRH.getD (dH + 2 + 2 * gH + 1) Fp2.zero)).v ≠ 0}
    {datH : Dt → Fin dH → Fin (2 ^ logN) → GF}
    {hdH : ∀ y, ∑ col : Fin (2 ^ logN), ∑ i : Fin dH,
      (claimWeight logN clH[gH] i.val).toK shdP_U * algebraMap GF shdP_K (datH y i col) = 0}
    {y : Dt} {cAH : PcsAHCoins GF ⟨mkStdSpecQ logN lr Q dA gA, mkStdSpecQ logN lr Q dH gH⟩} :
    let D := pcsAHData_of_audit_Q logN lr Q dA gA dH gH hkl idxsA hIdxsALen hIdxsALt clA haudA proxRA hDetA datA
      idxsH hIdxsHLen hIdxsHLt clH hLenH haudH proxRH hDetH datH hdH
    let DA := stdPcsData_of_audit_Q logN lr Q dA gA hkl idxsA hIdxsALen hIdxsALt clA haudA proxRA hDetA datA
    ((D.view y cAH).1.1, (D.view y cAH).2.1) = DA.view y (cAH.1.1, cAH.2.1) := rfl

/-- Definitional `H`-component projection of `(pcsAHData_of_audit_Q ...).view`. -/
theorem pcsAHData_of_audit_Q_view_H {Dt : Type} {logN lr Q dA gA dH gH : ℕ} {hkl : logN + lr ≤ 31}
    {idxsA : List ℕ} {hIdxsALen : idxsA.length ≤ Q} {hIdxsALt : ∀ j ∈ idxsA, j < 2 ^ (logN + lr)}
    {clA : List Block.ZClaim}
    {haudA : auditClaims clA (2 ^ logN) (dA + 2 * gA + 2) (List.range' dA (2 * gA)) none (dA + 2 * gA) = .ok ()}
    {proxRA : List Fp2}
    {hDetA : (Exec.Block.det (proxRA.getD (dA + 2 * gA) Fp2.zero) (proxRA.getD (dA + 2 * gA + 1) Fp2.zero)).v ≠ 0}
    {datA : Dt → Fin dA → Fin (2 ^ logN) → GF}
    {idxsH : List ℕ} {hIdxsHLen : idxsH.length ≤ Q} {hIdxsHLt : ∀ j ∈ idxsH, j < 2 ^ (logN + lr)}
    {clH : List Block.ZClaim} {hLenH : clH.length = gH + 1}
    {haudH : auditClaims clH (2 ^ logN) (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH))
      (some (dH, dH + 1)) (dH + 2 + 2 * gH) = .ok ()}
    {proxRH : List Fp2}
    {hDetH : (Exec.Block.det (proxRH.getD (dH + 2 + 2 * gH) Fp2.zero) (proxRH.getD (dH + 2 + 2 * gH + 1) Fp2.zero)).v ≠ 0}
    {datH : Dt → Fin dH → Fin (2 ^ logN) → GF}
    {hdH : ∀ y, ∑ col : Fin (2 ^ logN), ∑ i : Fin dH,
      (claimWeight logN clH[gH] i.val).toK shdP_U * algebraMap GF shdP_K (datH y i col) = 0}
    {y : Dt} {cAH : PcsAHCoins GF ⟨mkStdSpecQ logN lr Q dA gA, mkStdSpecQ logN lr Q dH gH⟩} :
    let D := pcsAHData_of_audit_Q logN lr Q dA gA dH gH hkl idxsA hIdxsALen hIdxsALt clA haudA proxRA hDetA datA
      idxsH hIdxsHLen hIdxsHLt clH hLenH haudH proxRH hDetH datH hdH
    (D.view y cAH).1.2 = Hiding.openingViewH (pcsEvalMatQ logN lr Q hkl (dedupIdx idxsH hIdxsHLt))
      shdP_zsGen (hWeightsOfAudit logN dH gH clH hLenH haudH proxRH) (datH y) cAH.1.2 := rfl

/-- Map each claim `i : Fin clH.length` (`clH.length = gH + 1`) to its individual claim row vector
inside `Hiding.ViewH GF shdP_K n Q`: `i < gH ↦ vwH.2.1 (permH.symm ⟨i, _⟩)` and `i = gH ↦ vwH.1`. -/
def hClaimVecOfViewQ {n Q dH gH kOpen : ℕ} (clH : List Block.ZClaim) (_hLenH : clH.length = gH + 1)
    (permH : Fin gH ≃ Fin gH) (vwH : Hiding.ViewH GF shdP_K n Q kOpen (Fin dH) (Fin gH))
    (i : Fin clH.length) : Hiding.Row shdP_K n Q :=
  if h : i.val < gH then vwH.2.1 (permH.symm ⟨i.val, h⟩) else vwH.1

/-- Every claim `i : Fin clH.length` of an audited parametric-`Q` `H` table matches `hClaimVecOfViewQ`
at every `k < 2^logN + Q`. -/
theorem hClaim_combAt_eq_of_audit_Q {logN Q dH gH kOpen : ℕ}
    {E : Matrix (Fin kOpen) (Fin (2 ^ logN) ⊕ Fin Q) GF}
    (clH : List Block.ZClaim) (hLenH : clH.length = gH + 1)
    (haudH : auditClaims clH (2 ^ logN) (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH))
      (some (dH, dH + 1)) (dH + 2 + 2 * gH) = .ok ())
    (proxRH : List Fp2)
    (datH : Fin dH → Fin (2 ^ logN) → GF) (cH : Hiding.CoinsH GF (2 ^ logN) Q (Fin dH) (Fin gH))
    (Trows : List (List Fp)) (hTrows : Trows.length = dH + 2 + 2 * gH + 2)
    (hrowsEq : ∀ (r : Fin (dH + 2 + 2 * gH + 2)) (k : ℕ), k < 2 ^ logN + Q →
      ((Trows.getD r.val []).getD k Fp.zero).toGF = rowAt (hRowOfQ datH cH r) k)
    (i : Fin clH.length) (k : ℕ) (hk : k < 2 ^ logN + Q) :
    let permH := hAuditPerm logN dH gH clH hLenH haudH
    let ωH := hWeightsOfAudit logN dH gH clH hLenH haudH proxRH
    (combAt (claimWeights (toZClaim clH[i.val]) (dH + 2 + 2 * gH + 2) logN).1 Trows k).toK shdP_U
      = rowAt (hClaimVecOfViewQ clH hLenH permH (Hiding.openingViewH E shdP_zsGen ωH datH cH) i) k := by
  intro permH ωH
  have hbij := auditClaims_h_bijection logN dH (dH + 1) (dH + 2) gH (dH + 2 + 2 * gH)
    (dH + 2 + 2 * gH + 2) le_rfl rfl clH hLenH haudH
  have hcw : ∀ r < dH + 2 + 2 * gH + 2,
      ((claimWeights (toZClaim clH[i.val]) (dH + 2 + 2 * gH + 2) logN).1.getD r Fp2.zero).toK shdP_U
        = (claimWeight logN clH[i.val] r).toK shdP_U :=
    fun r hr => claimWeights_getD_toK clH[i.val] (dH + 2 + 2 * gH + 2) logN r hr
  unfold hClaimVecOfViewQ
  by_cases hi : i.val < gH
  · rw [dite_eq_left hi]
    set p : Fin gH := permH.symm ⟨i.val, hi⟩
    have hpiVal : (permH p).val = i.val := congrArg Fin.val (permH.apply_symm_apply ⟨i.val, hi⟩)
    have hclEq : clH[(permH p).val]'(by omega) = clH[i.val] := list_getElem_eq_of_idx_u1 clH _ _ hpiVal
    have hspec := hbij.choose_spec.2 p
    refine hEvalClaim_combAt_eq_view_Q ωH datH cH Trows hTrows hrowsEq
      (claimWeights (toZClaim clH[i.val]) (dH + 2 + 2 * gH + 2) logN).1 (claimWeights_length _ _ _) p ?_ ?_ ?_ ?_ k hk
    · intro j
      rw [hcw j.val (by omega)]
      dsimp only [ωH, hWeightsOfAudit]
      exact congrArg (fun c => (claimWeight logN c j.val).toK shdP_U) hclEq.symm
    · exact ⟨by
        rw [hcw dH (by omega)]
        dsimp only [ωH, hWeightsOfAudit]
        simp only [↓reduceIte]
        exact congrArg (fun c => (claimWeight logN c dH).toK shdP_U) hclEq.symm,
       by
        rw [hcw (dH + 1) (by omega)]
        dsimp only [ωH, hWeightsOfAudit]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact congrArg (fun c => (claimWeight logN c (dH + 1)).toK shdP_U) hclEq.symm⟩
    · intro q b
      rw [hcw (dH + 2 + 2 * q.val + if b then 0 else 1) (by have := q.isLt; cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega))]
      by_cases hqp : q = p
      · subst hqp
        rw [ite_eq_left rfl]
        cases b
        · dsimp only [ωH, hWeightsOfAudit]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact congrArg (fun c => (claimWeight logN c (dH + 2 + 2 * p.val + 1)).toK shdP_U) hclEq.symm
        · dsimp only [ωH, hWeightsOfAudit]
          simp only [↓reduceIte, Nat.add_zero]
          exact congrArg (fun c => (claimWeight logN c (dH + 2 + 2 * p.val)).toK shdP_U) hclEq.symm
      · rw [ite_eq_right hqp]
        have hmemSite : dH + 2 + 2 * q.val + (if b then 0 else 1) ∈ List.range' (dH + 2) (2 * gH) :=
          List.mem_range'.mpr ⟨2 * q.val + (if b then 0 else 1),
            by have := q.isLt; cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega), by omega⟩
        have hnotMem : dH + 2 + 2 * q.val + (if b then 0 else 1) ∉
            clH[i.val].parts.flatMap (partSiteRows (2 ^ logN) (List.range' (dH + 2) (2 * gH))) := by
          rw [← hclEq]
          change _ ∉ (clH[(hbij.choose p).val]'(by omega)).parts.flatMap _
          rw [hspec.2.1]
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          have hqne : q.val ≠ p.val := fun h => hqp (Fin.ext h)
          cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega)
        exact claimWeight_zero_of_not_mem_touched logN (List.range' (dH + 2) (2 * gH)) clH[i.val] _ hmemSite hnotMem
    · refine ⟨(hcw (dH + 2 + 2 * gH) (by omega)).trans ?_, (hcw (dH + 2 + 2 * gH + 1) (by omega)).trans ?_⟩
      · exact claimWeight_zero_of_ge_prox logN (dH + 2 + 2 * gH) clH[i.val] (dH + 2 + 2 * gH)
          (by rw [← hclEq]; exact hspec.1) le_rfl
      · exact claimWeight_zero_of_ge_prox logN (dH + 2 + 2 * gH) clH[i.val] (dH + 2 + 2 * gH + 1)
          (by rw [← hclEq]; exact hspec.1) (by omega)
  · rw [dite_eq_right hi]
    have hig : i.val = gH := by have := i.isLt; omega
    have hclEqG : clH[i.val] = clH[gH]'(by omega) := list_getElem_eq_of_idx_u1 clH _ _ hig
    have hsumSpec := hbij.choose_spec.1
    refine hSumClaim_combAt_eq_view_Q ωH datH cH Trows hTrows hrowsEq
      (claimWeights (toZClaim clH[i.val]) (dH + 2 + 2 * gH + 2) logN).1 (claimWeights_length _ _ _) ?_ ?_ ?_ ?_ k hk
    · intro j; rw [hcw j.val (by omega)]; dsimp only [ωH, hWeightsOfAudit]; rw [hclEqG]
    · rw [hcw dH (by omega)]; dsimp only [ωH, hWeightsOfAudit]; rw [hclEqG]
    · rw [hcw (dH + 1) (by omega)]; dsimp only [ωH, hWeightsOfAudit]; rw [hclEqG]
    · intro r hr1 hr2
      rw [hcw r hr2]
      by_cases hltP : r < dH + 2 + 2 * gH
      · have hmemSite : r ∈ List.range' (dH + 2) (2 * gH) :=
          List.mem_range'.mpr ⟨r - (dH + 2), by omega, by omega⟩
        have hnotMem : r ∉ clH[i.val].parts.flatMap (partSiteRows (2 ^ logN) (List.range' (dH + 2) (2 * gH))) := by
          rw [hclEqG, hsumSpec.2.1]; exact List.not_mem_nil
        exact claimWeight_zero_of_not_mem_touched logN (List.range' (dH + 2) (2 * gH)) clH[i.val] r hmemSite hnotMem
      · exact claimWeight_zero_of_ge_prox logN (dH + 2 + 2 * gH) clH[i.val] r
          (by rw [hclEqG]; exact hsumSpec.1) (by omega)

/-- Pure view-and-`v` reconstruction of ANY parametric-`Q` `H` PCS table's `Exec.Block.OpeningZk`. -/
noncomputable def hOpenReconQ (logN lr Q dH gH : ℕ) (idxsH : List ℕ) (hIdxsHLt : ∀ j ∈ idxsH, j < 2 ^ (logN + lr))
    (clHRef : List Block.ZClaim) (hLenH : clHRef.length = gH + 1)
    (haudH : auditClaims clHRef (2 ^ logN) (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH))
      (some (dH, dH + 1)) (dH + 2 + 2 * gH) = .ok ())
    (lamsH : List Fp2) (treeH : MerkleLevels (logN + lr))
    (vwH : Hiding.ViewH GF shdP_K (2 ^ logN) Q (nodupCols idxsH).length (Fin dH) (Fin gH))
    (saltH : Fin (2 ^ (logN + lr)) → Dig) : Exec.Block.OpeningZk :=
  let permH := hAuditPerm logN dH gH clHRef hLenH haudH
  let vecs := groupVecsReconQ (dH + 2 + 2 * gH + 2) logN Q clHRef lamsH
    (hClaimVecOfViewQ clHRef hLenH permH vwH)
  let prox := (List.range (2 ^ logN + Q)).map fun k => ofK shdP_U shdP_hbij (rowAt vwH.2.2.1 k)
  let cols := idxsH.attach.map fun ⟨j, hj⟩ =>
    ofOCol (j, hColFromViewQ vwH (dedupFind idxsH j hj), saltH ⟨j, hIdxsHLt j hj⟩, treeH.pathD j)
  ⟨vecs, prox, cols⟩

/-- **Exact `openingAuditFixedProg` / `pcsProve` reconstruction for ANY parametric-`Q` `H` PCS table**
(`Blk H`) from `(vwH, saltH)` and `v`-only data. -/
theorem hOpen_of_view_Q (logN lr Q dH gH : ℕ) (hkl : logN + lr ≤ 31)
    (prm : PcsPrm) (hPrmN : prm.n = 2 ^ logN) (hPrmQ : prm.qPad = Q) (hPrmLC : prm.logCols = logN)
    (idxsH : List ℕ) (hIdxsHLt : ∀ j ∈ idxsH, j < 2 ^ (logN + lr))
    (clH clHRef : List Block.ZClaim) (hparts : clH.map Block.ZClaim.parts = clHRef.map Block.ZClaim.parts)
    (hLenH : clHRef.length = gH + 1)
    (haudH : auditClaims clHRef (2 ^ logN) (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH))
      (some (dH, dH + 1)) (dH + 2 + 2 * gH) = .ok ())
    (lamsH proxRH : List Fp2)
    (hLamsLen : ((groupZclaims (clHRef.map toZClaim) (dH + 2 + 2 * gH + 2) logN).map (fun x => x.2.length)).sum = lamsH.length)
    (hProxLen : proxRH.length = dH + 2 + 2 * gH + 2)
    (datH : Fin dH → Fin (2 ^ logN) → GF) (cH : Hiding.CoinsH GF (2 ^ logN) Q (Fin dH) (Fin gH))
    (saltH : Fin (2 ^ (logN + lr)) → Dig)
    (T : Table) (hTrows : T.rows.length = dH + 2 + 2 * gH + 2)
    (hrowsEq : ∀ (r : Fin (dH + 2 + 2 * gH + 2)) (k : ℕ), k < 2 ^ logN + Q →
      ((T.rows.getD r.val []).getD k Fp.zero).toGF = rowAt (hRowOfQ datH cH r) k)
    (hcols : ColsHonest shdP_U (lagK logN (by omega)) Q (cosetPt (rootFp (logN + lr))) (2 ^ (logN + lr)) T)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon)
    (hsalts : ∀ j (hj : j < 2 ^ (logN + lr)), T.salts j = saltH ⟨j, hj⟩)
    (treeH : MerkleLevels (logN + lr)) :
    let ωH := hWeightsOfAudit logN dH gH clHRef hLenH haudH proxRH
    let vwH := Hiding.openingViewH (pcsEvalMatQ logN lr Q hkl (dedupIdx idxsH hIdxsHLt)) shdP_zsGen ωH datH cH
    let vecs := (groupRhosAux (dH + 2 + 2 * gH + 2) (pGroups prm T (clH.map toZClaim)) lamsH).map
      (fun rho => combVec (prm.n + prm.qPad) rho T.rows)
    let prox := combVec (prm.n + prm.qPad) proxRH T.rows
    let cols := idxsH.map (fun j => ofOCol (j, T.cols j, T.salts j, treeH.pathD j))
    (⟨vecs, prox, cols⟩ : Exec.Block.OpeningZk)
      = hOpenReconQ logN lr Q dH gH idxsH hIdxsHLt clHRef hLenH haudH lamsH treeH vwH saltH := by
  intro ωH vwH vecs prox cols
  have hV : vecs = groupVecsReconQ (dH + 2 + 2 * gH + 2) logN Q clHRef lamsH
      (hClaimVecOfViewQ clHRef hLenH (hAuditPerm logN dH gH clHRef hLenH haudH) vwH) := by
    dsimp only [vecs, pGroups]
    rw [hTrows, hPrmLC, hPrmN, hPrmQ]
    exact groupRhosAux_combVec_of_claimVecs_Q (dH + 2 + 2 * gH + 2) logN Q clH clHRef hparts T.rows hTrows lamsH hLamsLen
      (hClaimVecOfViewQ clHRef hLenH (hAuditPerm logN dH gH clHRef hLenH haudH) vwH)
      (fun i k hk => hClaim_combAt_eq_of_audit_Q clHRef hLenH haudH proxRH datH cH T.rows hTrows hrowsEq i k hk)
  have hP : prox = (List.range (2 ^ logN + Q)).map fun k => ofK shdP_U shdP_hbij (rowAt vwH.2.2.1 k) := by
    dsimp only [prox]; rw [hPrmN, hPrmQ]
    refine List.ext_getElem (by rw [combVec_length, List.length_map, List.length_range]) fun k hk1 _ => ?_
    rw [combVec_length] at hk1
    have hget : (combVec (2 ^ logN + Q) proxRH T.rows)[k]'(by rw [combVec_length]; exact hk1)
        = combAt proxRH T.rows k := by
      have h := combVec_getD (2 ^ logN + Q) proxRH T.rows k hk1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [combVec_length]; exact hk1), Option.getD_some] at h
      exact h
    rw [hget]
    simp only [List.getElem_map, List.getElem_range]
    have hcanK : (combAt proxRH T.rows k).Canon :=
      (combVec_canon_len (2 ^ logN + Q) proxRH T.rows).2 _ (by rw [← hget]; exact List.getElem_mem _)
    refine fp2_eq_ofK hcanK ?_
    exact hProx_combAt_eq_view_Q ωH datH cH T.rows hTrows hrowsEq proxRH hProxLen
      (fun _ => rfl) ⟨rfl, rfl⟩ (fun _ _ => rfl) rfl rfl k hk1
  have hC : cols = idxsH.attach.map fun ⟨j, hj⟩ =>
      ofOCol (j, hColFromViewQ vwH (dedupFind idxsH j hj), saltH ⟨j, hIdxsHLt j hj⟩, treeH.pathD j) := by
    dsimp only [cols]
    rw [← List.attach_map_val]
    refine List.map_congr_left fun ⟨j, hj⟩ _ => ?_
    have hjEq := dedupIdx_dedupFind idxsH hIdxsHLt j hj
    have hcol := hCol_eq_view_Q hkl (dedupIdx idxsH hIdxsHLt) ωH datH cH T hTrows hrowsEq hcols hcan (dedupFind idxsH j hj)
    rw [hjEq] at hcol
    rw [hcol, hsalts j (hIdxsHLt j hj)]
  unfold hOpenReconQ
  rw [hV, hP, hC]

/-- **W16R2 (`logN = 14, lr = 1, Q = 280`) `PcsAHData` builder** directly covering interior W16R2 blocks
(`dA = 2280, gA = 111, dH = 2514, gH = 44`, `⟨shdU1_blkASpec, shdU1_blkHSpec⟩`). -/
noncomputable def pcsAHData_of_audit_u1 {Dt : Type} (dA gA dH gH : ℕ)
    (idxsA : List ℕ) (hIdxsALen : idxsA.length = 280) (hIdxsALt : ∀ j ∈ idxsA, j < 2 ^ 15)
    (clA : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ 14) (dA + 2 * gA + 2) (List.range' dA (2 * gA)) none (dA + 2 * gA) = .ok ())
    (proxRA : List Fp2)
    (hDetA : (Exec.Block.det (proxRA.getD (dA + 2 * gA) Fp2.zero) (proxRA.getD (dA + 2 * gA + 1) Fp2.zero)).v ≠ 0)
    (datA : Dt → Fin dA → Fin (2 ^ 14) → GF)
    (idxsH : List ℕ) (hIdxsHLen : idxsH.length = 280) (hIdxsHLt : ∀ j ∈ idxsH, j < 2 ^ 15)
    (clH : List Block.ZClaim) (hLenH : clH.length = gH + 1)
    (haudH : auditClaims clH (2 ^ 14) (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH))
      (some (dH, dH + 1)) (dH + 2 + 2 * gH) = .ok ())
    (proxRH : List Fp2)
    (hDetH : (Exec.Block.det (proxRH.getD (dH + 2 + 2 * gH) Fp2.zero) (proxRH.getD (dH + 2 + 2 * gH + 1) Fp2.zero)).v ≠ 0)
    (datH : Dt → Fin dH → Fin (2 ^ 14) → GF)
    (hdH : ∀ y, ∑ col : Fin (2 ^ 14), ∑ i : Fin dH,
      (claimWeight 14 clH[gH] i.val).toK shdP_U * algebraMap GF shdP_K (datH y i col) = 0) :
    PcsAHData GF shdP_K Dt ⟨mkStdSpecQ 14 1 280 dA gA, mkStdSpecQ 14 1 280 dH gH⟩
      (nodupCols idxsA).length (nodupCols idxsH).length :=
  pcsAHData_of_audit_Q 14 1 280 dA gA dH gH (by norm_num)
    idxsA hIdxsALen.le hIdxsALt clA haudA proxRA hDetA datA
    idxsH hIdxsHLen.le hIdxsHLt clH hLenH haudH proxRH hDetH datH hdH

/-- Alias for `pcsAHData_of_audit_u1` matching the `(stdPcsData_of_audit_u1, hPcsData_of_audit_u1)` naming. -/
noncomputable abbrev hPcsData_of_audit_u1 := @pcsAHData_of_audit_u1

/-- Concrete W16R2 interior block `(Blk A, Blk H)` `PcsAHData` builder typed directly at
`⟨shdU1_blkASpec, shdU1_blkHSpec⟩` (`2504` / `2606` rows, `Q = 280`, `depth = 15`). -/
noncomputable def blkAHPcsData_of_audit_u1 {Dt : Type}
    (idxsA : List ℕ) (hIdxsALen : idxsA.length = 280) (hIdxsALt : ∀ j ∈ idxsA, j < 2 ^ 15)
    (clA : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ 14) 2504 (List.range' 2280 222) none 2502 = .ok ())
    (proxRA : List Fp2)
    (hDetA : (Exec.Block.det (proxRA.getD 2502 Fp2.zero) (proxRA.getD 2503 Fp2.zero)).v ≠ 0)
    (datA : Dt → Fin 2280 → Fin (2 ^ 14) → GF)
    (idxsH : List ℕ) (hIdxsHLen : idxsH.length = 280) (hIdxsHLt : ∀ j ∈ idxsH, j < 2 ^ 15)
    (clH : List Block.ZClaim) (hLenH : clH.length = 45)
    (haudH : auditClaims clH (2 ^ 14) 2606 (List.range' 2516 88) (some (2514, 2515)) 2604 = .ok ())
    (proxRH : List Fp2)
    (hDetH : (Exec.Block.det (proxRH.getD 2604 Fp2.zero) (proxRH.getD 2605 Fp2.zero)).v ≠ 0)
    (datH : Dt → Fin 2514 → Fin (2 ^ 14) → GF)
    (hdH : ∀ y, ∑ col : Fin (2 ^ 14), ∑ i : Fin 2514,
      (claimWeight 14 clH[44] i.val).toK shdP_U * algebraMap GF shdP_K (datH y i col) = 0) :
    PcsAHData GF shdP_K Dt ⟨shdU1_blkASpec, shdU1_blkHSpec⟩
      (nodupCols idxsA).length (nodupCols idxsH).length :=
  pcsAHData_of_audit_u1 2280 111 2514 44
    idxsA hIdxsALen hIdxsALt clA haudA proxRA hDetA datA
    idxsH hIdxsHLen hIdxsHLt clH hLenH haudH proxRH hDetH datH hdH

/-- **W16R2 (`w16r2Prm`, `Q = 280`, `depth = 15`) `H`-table opening reconstruction** (`Blk H`). -/
theorem hOpen_of_view_u1 (dH gH : ℕ)
    (idxsH : List ℕ) (hIdxsHLt : ∀ j ∈ idxsH, j < 2 ^ 15)
    (clH clHRef : List Block.ZClaim) (hparts : clH.map Block.ZClaim.parts = clHRef.map Block.ZClaim.parts)
    (hLenH : clHRef.length = gH + 1)
    (haudH : auditClaims clHRef (2 ^ 14) (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH))
      (some (dH, dH + 1)) (dH + 2 + 2 * gH) = .ok ())
    (lamsH proxRH : List Fp2)
    (hLamsLen : ((groupZclaims (clHRef.map toZClaim) (dH + 2 + 2 * gH + 2) 14).map (fun x => x.2.length)).sum = lamsH.length)
    (hProxLen : proxRH.length = dH + 2 + 2 * gH + 2)
    (datH : Fin dH → Fin (2 ^ 14) → GF) (cH : Hiding.CoinsH GF (2 ^ 14) 280 (Fin dH) (Fin gH))
    (saltH : Fin (2 ^ 15) → Dig)
    (T : Table) (hTrows : T.rows.length = dH + 2 + 2 * gH + 2)
    (hrowsEq : ∀ (r : Fin (dH + 2 + 2 * gH + 2)) (k : ℕ), k < 2 ^ 14 + 280 →
      ((T.rows.getD r.val []).getD k Fp.zero).toGF = rowAt (hRowOfQ datH cH r) k)
    (hcols : ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) T)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon)
    (hsalts : ∀ j (hj : j < 2 ^ 15), T.salts j = saltH ⟨j, hj⟩)
    (treeH : MerkleLevels 15) :
    let ωH := hWeightsOfAudit 14 dH gH clHRef hLenH haudH proxRH
    let vwH := Hiding.openingViewH (pcsEvalMatQ 14 1 280 (by norm_num) (dedupIdx idxsH hIdxsHLt)) shdP_zsGen ωH datH cH
    let vecs := (groupRhosAux (dH + 2 + 2 * gH + 2) (pGroups w16r2Prm T (clH.map toZClaim)) lamsH).map
      (fun rho => combVec (w16r2Prm.n + w16r2Prm.qPad) rho T.rows)
    let prox := combVec (w16r2Prm.n + w16r2Prm.qPad) proxRH T.rows
    let cols := idxsH.map (fun j => ofOCol (j, T.cols j, T.salts j, treeH.pathD j))
    (⟨vecs, prox, cols⟩ : Exec.Block.OpeningZk)
      = hOpenReconQ 14 1 280 dH gH idxsH hIdxsHLt clHRef hLenH haudH lamsH treeH vwH saltH :=
  hOpen_of_view_Q 14 1 280 dH gH (by norm_num) w16r2Prm w16r2Prm_n w16r2Prm_qPad w16r2Prm_logCols
    idxsH hIdxsHLt clH clHRef hparts hLenH haudH lamsH proxRH hLamsLen hProxLen
    datH cH saltH T hTrows hrowsEq hcols hcan hsalts treeH

end HPcsViewQ

end ZK60.HonestShieldU1
