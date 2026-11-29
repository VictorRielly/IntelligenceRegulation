/-
D63 Item (7), Wave 2A (`HonestShieldU1BlockTables.lean`):
Part 2 of the W16R2 Shieldstral-1.0-3B T128 (`export_u1`, `w16r2Prm = ⟨14, 2, 280, 280⟩`, depth `15`,
`Q = 280`, `A = 2504` rows, `H = 2606` rows) honest block completeness pipeline
(`HonestShieldU1BlockWitness.lean` → `HonestShieldU1BlockTables.lean` → `HonestShieldU1BlockArith.lean`).

Constructs the concrete W16R2 Shieldstral-1.0-3B T128 block prover tables `(TA, TH, TM, TB)` directly
on `RunBlkU1Spec.lean` / `HonestShieldU1BlockBase.lean` / `HonestShieldU1BlockWitness.lean` (reusing
every generic helper from `HonestShieldBlockTables.lean` without duplication), and proves:
1. **`BlkU1Rand`, `blkU1AlphaBad`, `blkU1HUVal`:**
   - Prover randomness bundle `BlkU1Rand`, computable pole guard `blkU1AlphaBad` across all 16 `SC_TAB`
     columns (`u8`, `exp`, `act`, 13 range sub-planes), `blkU1Alpha_ne_fold` (active entries),
     `blkU1Alpha_ne_fold_all` (all `2^18` entries when `1 ≤ Ly.nG`), `blkU1AlphaBad_eq_true_imp`,
     `blkU1Lk_denom_ne_zero_of_alphaBad`, and zero-sum blinding plane `blkU1HUVal` (`_sum_re/im`).
2. **Closed-form W16R2 (`c0`) layout offsets & `H`-row decoder:**
   - Exact closed-form `A` (`aDataRows = 2280`, 72 planes) and `H` (`hDataRows = 2516`, 44 planes,
     `H_U` at rows `2514, 2515`) offsets (`aOff_c0`, `hOff_c0`, `aDataRows_c0`, `hDataRows_c0`) and
     6-region row decoder `shdU1HRowDecode` (`_re`, `_im`), uniform across all 26 layers.
3. **Concrete W16R2 tables (`blkU1TA`, `blkU1TH`, `blkU1TM`, `blkU1TB`):**
   - `2504 × 16384` `A` table, `2606 × 16384` `H` table, `S = 23` (`50`-row) `M` table,
     `38 × 16384` `B` table (`shdU1_bndTable`), with `rows_len`, `cols_len`, `cols_canon`,
     `ColsHonest` at `(lagK 14, 280, cosetPt (rootFp 15), 2^15)`, `MHonest`, and `FullBndTableSpecU1`.
4. **`blkU1CmData`, `blkU1Cs`, `blkU1SlotPolyK`, `blkU1SlotData`, `blkU1CoreTables`, `shdU1_blkTables`,
   `shdU1_blkSegP_guarded`:**
   - Full `CmData` bridge (`blkU1CmData_base`, `blkU1Cs_eq_claimSem`), unmasked slot polynomial
     `blkU1SlotPolyK` (reusing `blkSlotPolyK` and its `_vecK_eq`/`_eq_irEval`/`_eq_polyS`/`_indDeg`),
     and `blkU1AlphaBad`-guarded segment prover `shdU1_blkSegP_guarded` (depth `15`, `w16r2Prm`).
5. **Universal `planeZ` / `aPl` / `hPl` evaluators, `xtU1` bridge, and `blkU1_AlkU1_eq_blkU1LkTup`:**
   - Exact evaluators for all 72 `A` planes, `plL` sub-slices, all 44 `H` planes, `blkU1_xtU1_eq_trimE`,
     `blkU1_xtU1_eq_E` (under `BlkU1SingleHiZero`), unconditional `blkU1_xtU1_hRels`, and
     `blkU1_AlkU1_eq_blkU1LkTup`.
6. **Zero-vanishing theorems for `formAt_hosts_u1_raw` and standalone slots:**
   - `blkU1_xcTzc/Dzc/Qzc/Kvzc/Szc/Fzc_eq_zero`, `blkU1_xcU1_eq_zero`,
     `blkU1_pwDzc/Fzc_eq_zero`, `blkU1_pwcU1_eq_zero`, `blkU1_cLzcU1/wLzcU1_eq_zero`,
     `blkU1_cTabU1/wTabU1_eq_zero`, `blkU1_hU_sum_eq_zero`, `blkU1_ioIn_eq`, `blkU1_ioOut_eq`.
7. **LogUp sum-claim truth:**
   - `blkU1_logupSumClaim_true` (on `w : BlkU1Witness`) and `blkU1_logupSumClaim_true_of_spec`.

Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); complete proofs.
-/
import ZK60Formal.HonestShieldBlockTables
import ZK60Formal.HonestShieldU1BlockBase
import ZK60Formal.HonestShieldU1BlockWitness

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open Polynomial
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.TokenRun ZK60.StageX
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestRun
open ZK60.HonestShield
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape
open ZK60.RunShape.Shield (ShieldLayer shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (shieldExportU1 shieldExportU1_uniform)
open ZK60.Circuit (gP GF tagW tagExp tagAct)
open ZK60.Block (BlockPublic blockSpec i16)
open ZK60.Layout (W16Data W16Rels RemP remVal)
open ZK60.Exec.Block (BlockParams Hist SlotDef Acc Claims4 Cm CmData Tab SlotRec Seen Segment SegGeom
  tupK polyS)
open ZK60.Exec.Block.DefW16 (W16Cfg)
open ZK60.Exec.Block.Join (castB planeZ privZ baseR lkRels padPls lkRels_length)
open ZK60.Exec.Block.Join.W16 (aPl piB piB_alg hPl cstK remR)
open ZK60.Exec.Block.Join.W16.Tab (tabSubS supW foldWd toK_foldWd)
open ZK60.Exec.Block.Join.R13H (splitD splitQ splitK splitS splitF splitHt
  splitD_append splitQ_append splitK_append splitS_append splitHt_append splitF_append
  plT plD plQ plK plS plH plF plL)
open ZK60.Exec.Block.Join.W16U1 (cfgU1 c0 shU1 CtU1 CwU1 CgU1 CjU1 CdU1 CfU1 offU1 hOffU1
  xtU1 tauU1 mpadU1 xcU1 pwcU1 precR_shieldU1 remVal_le16 logupSumW16_cfgU1)
open ZK60.Exec.Block.Join.W16U1.Tab (tabTupEU1 tabTupU1 gateLU1 tabNarrowU1 tabNarrowU1_eq
  gateTabU1 helpTabU1 multTabU1 cTabU1 tabPadIxU1 wTabU1)
open ZK60.Exec.Block.Join.W16U1.Help (cLzcU1 wLzcU1)
open ZK60.Exec.Block.Join.W16U1.Look (LkDomU1 SgKindU1 SgIxU1 PrIxU1 TbIxU1
  lkDomU1_len sum_sgKindU1 sum_lkDomU1 hd12 lkTupU1 lkAtU1 expTupU1 actTupU1 sgTupU1
  AlkU1 TU1 tabRangeU1_ok lkOK_u1 plAU1
  dzcU1_planes dzcU1_help qzcU1_planes qzcU1_help kvzcU1_planes kvzcU1_help
  szcU1_planes szcU1_help fzcU1_planes fzcU1_help lzcU1_planes lzcU1_help
  getD_rep8 lenRelS_u1 lsWU1 sgWU1 lsTU1 lsWU1_eq sgWU1_eq PSpU1 logupSumU1_planes)
open ZK60.Exec.Slot.W16R2 (Dom)
open ZK60.Exec.Slot.Build.Lay (LkW)

/-! ## 1. `BlkU1Rand`, `blkU1AlphaBad`, and `blkU1HUVal` -/

section BlockRandAndGuardsU1

/-- Prover blinding randomness for one W16R2 Shieldstral-1.0-3B T128 block
(`A = 2504`, `H = 2606`, `M`: `S = 23`, `B = 38`, `Q = 280`). -/
structure BlkU1Rand where
  aMask : Fin 222 → Fin 16384 → GF
  aProx : Fin 2 → Fin 16384 → GF
  aPads : Fin 2504 → Fin 280 → Fp
  aSalts : ℕ → Dig
  hMask : Fin 88 → Fin 16384 → GF
  hProx : Fin 2 → Fin 16384 → GF
  hURaw : Fin 16384 → GF × GF
  hPads : Fin 2606 → Fin 280 → Fp
  hSalts : ℕ → Dig
  mA : Fin 23 → Fin 512 → Fp2
  mBRe : Fin 1024 → GF
  mBIm : Fin 1024 → GF
  mURe : Fin 1024 → GF
  mUIm : Fin 1024 → GF
  mSalts : ℕ → Dig
  bnd : BndRandU1

/-- Computable pole guard: `true` iff `α` hits any active folded `SC_TAB` entry `fold(β, γ, T_k[i])`
across all 16 W16U1 table columns (`u8`, `exp`, `act`, 13 range sub-planes). -/
def blkU1AlphaBad (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) (bga : Fp2 × Fp2 × Fp2) : Bool :=
  (List.finRange 16).any fun k =>
    (List.range (blkU1TabActiveLen Ly.nG k)).any fun i =>
      (bga.2.2.sub (foldWd bga.1 bga.2.1 (tabTupEU1 Pb.exp Pb.act Ly.nG k.val i))).isZero

/-- When `blkU1AlphaBad Ly Pb bga = false` and `α` is canonical, every active `SC_TAB` entry has
`α - fold(β, γ, TU1 Pb Ly.nG j) ≠ 0`. -/
theorem blkU1Alpha_ne_fold (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (bga : Fp2 × Fp2 × Fp2) (hα : bga.2.2.Canon) (hbad : blkU1AlphaBad Ly Pb bga = false)
    (j : TbIxU1) (hj : tabActiveU1 Ly.nG j) :
    bga.2.2.toK shdP_U - fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U) (TU1 Pb Ly.nG j) ≠ 0 := by
  intro hEq
  let u : Tup GF := tabTupEU1 Pb.exp Pb.act Ly.nG j.1.val (msbIndex 14 j.2)
  have hcanF : (foldWd bga.1 bga.2.1 u).Canon := Fp2.canon_add _ _
  have hsub0 : (bga.2.2.sub (foldWd bga.1 bga.2.1 u)).toK shdP_U = 0 := by
    rw [Fp2.toK_sub shdP_U _ _ hα hcanF, toK_foldWd shdP_U shdP_hU]
    exact hEq
  have hsubZ : (bga.2.2.sub (foldWd bga.1 bga.2.1 u)).isZero = true :=
    (isZero_iff_toK shdP_U shdP_hU _ (Fp2.canon_sub _ _ hα hcanF)).mpr hsub0
  have hanyInner : ((List.range (blkU1TabActiveLen Ly.nG j.1)).any fun i =>
      (bga.2.2.sub (foldWd bga.1 bga.2.1 (tabTupEU1 Pb.exp Pb.act Ly.nG j.1.val i))).isZero) = true :=
    List.any_eq_true.mpr ⟨msbIndex 14 j.2, List.mem_range.mpr hj, hsubZ⟩
  have hany : blkU1AlphaBad Ly Pb bga = true :=
    List.any_eq_true.mpr ⟨j.1, List.mem_finRange j.1, hanyInner⟩
  rw [hany] at hbad
  cases hbad

/-- When `1 ≤ Ly.nG`, `blkU1AlphaBad Ly Pb bga = false`, and `α` is canonical, EVERY `SC_TAB` entry
`j : TbIxU1` (active OR inactive!) has `α - fold(β, γ, TU1 Pb Ly.nG j) ≠ 0`, because every inactive
entry wraps to an active entry (on `k = 2`, the padding row equals active entry `i = 2048 < 4096 ≤ nG * 4096`). -/
theorem blkU1Alpha_ne_fold_all (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (hnG : 1 ≤ Ly.nG) (bga : Fp2 × Fp2 × Fp2) (hα : bga.2.2.Canon)
    (hbad : blkU1AlphaBad Ly Pb bga = false) (j : TbIxU1) :
    bga.2.2.toK shdP_U - fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U) (TU1 Pb Ly.nG j) ≠ 0 := by
  by_cases hact : tabActiveU1 Ly.nG j
  · exact blkU1Alpha_ne_fold Ly Pb bga hα hbad j hact
  · by_cases h0 : j.1.val = 0
    · let j' : TbIxU1 := (j.1, msbBits 14 (msbIndex 14 j.2 % 256))
      have hact' : tabActiveU1 Ly.nG j' := by
        unfold tabActiveU1 blkU1TabActiveLen; dsimp only [j']
        rw [ite_eq_left (by omega), msbIndex_msbBits 14 _ (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num))]
        exact Nat.mod_lt _ (by norm_num)
      have heq : TU1 (K := shdP_K) Pb Ly.nG j = TU1 Pb Ly.nG j' := by
        unfold TU1 tabTupU1 tabTupEU1; dsimp only [j']
        rw [ite_eq_left h0, ite_eq_left h0,
          msbIndex_msbBits 14 _ (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num)), Nat.mod_mod]
      rw [heq]; exact blkU1Alpha_ne_fold Ly Pb bga hα hbad j' hact'
    · by_cases h1 : j.1.val = 1
      · let j' : TbIxU1 := (j.1, msbBits 14 (msbIndex 14 j.2 % 256))
        have hact' : tabActiveU1 Ly.nG j' := by
          unfold tabActiveU1 blkU1TabActiveLen; dsimp only [j']
          rw [ite_eq_left (by omega), msbIndex_msbBits 14 _ (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num))]
          exact Nat.mod_lt _ (by norm_num)
        have heq : TU1 (K := shdP_K) Pb Ly.nG j = TU1 Pb Ly.nG j' := by
          unfold TU1 tabTupU1 tabTupEU1; dsimp only [j']
          rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1,
            msbIndex_msbBits 14 _ (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num)), Nat.mod_mod]
        rw [heq]; exact blkU1Alpha_ne_fold Ly Pb bga hα hbad j' hact'
      · by_cases h2 : j.1.val = 2
        · have hnotlt : ¬ msbIndex 14 j.2 < Ly.nG * 4096 := by
            intro hlt; apply hact; unfold tabActiveU1 blkU1TabActiveLen
            rw [ite_eq_right (by omega), ite_eq_left h2]; exact hlt
          let j' : TbIxU1 := (j.1, msbBits 14 2048)
          have hact' : tabActiveU1 Ly.nG j' := by
            unfold tabActiveU1 blkU1TabActiveLen; dsimp only [j']
            rw [ite_eq_right (by omega), ite_eq_left h2, msbIndex_msbBits 14 2048 (by norm_num)]; omega
          have heq : TU1 (K := shdP_K) Pb Ly.nG j = TU1 Pb Ly.nG j' := by
            unfold TU1 tabTupU1 tabTupEU1; dsimp only [j']
            rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right hnotlt,
              ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, msbIndex_msbBits 14 2048 (by norm_num),
              ite_eq_left (by omega : 2048 < Ly.nG * 4096)]
          rw [heq]; exact blkU1Alpha_ne_fold Ly Pb bga hα hbad j' hact'
        · have hk3 : j.1.val - 3 < 13 := by have := j.1.isLt; omega
          obtain ⟨-, -, hpos⟩ := tabRangeU1_ok (j.1.val - 3) hk3
          set sw := supW ((Exec.Block.DefW16.subW c0).getD (j.1.val - 3) 0)
          have hlt14 : msbIndex 14 j.2 % sw < 2 ^ 14 :=
            lt_of_lt_of_le (Nat.mod_lt _ hpos) (Nat.min_le_right _ _)
          let j' : TbIxU1 := (j.1, msbBits 14 (msbIndex 14 j.2 % sw))
          have hact' : tabActiveU1 Ly.nG j' := by
            unfold tabActiveU1 blkU1TabActiveLen; dsimp only [j']
            rw [ite_eq_right (by omega), ite_eq_right h2, msbIndex_msbBits 14 _ hlt14]
            exact Nat.mod_lt _ hpos
          have heq : TU1 (K := shdP_K) Pb Ly.nG j = TU1 Pb Ly.nG j' := by
            unfold TU1 tabTupU1 tabTupEU1; dsimp only [j']
            rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
              ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, msbIndex_msbBits 14 _ hlt14, Nat.mod_mod]
          rw [heq]; exact blkU1Alpha_ne_fold Ly Pb bga hα hbad j' hact'

/-- Converse of `blkU1Alpha_ne_fold` (when `Ly.nG ≤ 4`, e.g., every `export_u1` layer):
if `blkU1AlphaBad Ly Pb bga = true` and `α` is canonical, then `α` hits some active folded `TU1` entry. -/
theorem blkU1AlphaBad_eq_true_imp (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (hnG : Ly.nG ≤ 4) (bga : Fp2 × Fp2 × Fp2) (hα : bga.2.2.Canon)
    (hbad : blkU1AlphaBad Ly Pb bga = true) :
    ∃ j : TbIxU1, tabActiveU1 Ly.nG j
      ∧ bga.2.2.toK shdP_U = fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U) (TU1 Pb Ly.nG j) := by
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hbad
  obtain ⟨i, hiMem, hiZ⟩ := List.any_eq_true.mp hk
  have hiLt : i < blkU1TabActiveLen Ly.nG k := List.mem_range.mp hiMem
  have hi14 : i < 2 ^ 14 := lt_of_lt_of_le hiLt (blkU1TabActiveLen_le Ly.nG hnG k)
  let j : TbIxU1 := (k, msbBits 14 i)
  have hact : tabActiveU1 Ly.nG j := by
    unfold tabActiveU1; dsimp only [j]; rw [msbIndex_msbBits 14 i hi14]; exact hiLt
  refine ⟨j, hact, ?_⟩
  have hcanF : (foldWd bga.1 bga.2.1 (tabTupEU1 Pb.exp Pb.act Ly.nG k.val i)).Canon := Fp2.canon_add _ _
  have hsub0 : (bga.2.2.sub (foldWd bga.1 bga.2.1 (tabTupEU1 Pb.exp Pb.act Ly.nG k.val i))).toK shdP_U = 0 :=
    (isZero_iff_toK shdP_U shdP_hU _ (Fp2.canon_sub _ _ hα hcanF)).mp hiZ
  rw [Fp2.toK_sub shdP_U _ _ hα hcanF, toK_foldWd shdP_U shdP_hU] at hsub0
  have hTU : TU1 (K := shdP_K) Pb Ly.nG j = tupK (tabTupEU1 Pb.exp Pb.act Ly.nG k.val i) := by
    unfold TU1 tabTupU1; dsimp only [j]; rw [msbIndex_msbBits 14 i hi14]
  rw [hTU]
  exact sub_eq_zero.mp hsub0

/-- Non-pole propagation from `blkU1AlphaBad = false` to all `34,897,920` W16U1 lookups `l : BlkU1LkIx`. -/
theorem blkU1Lk_denom_ne_zero_of_alphaBad {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut)
    (bga : Fp2 × Fp2 × Fp2) (hα : bga.2.2.Canon) (hbad : blkU1AlphaBad Ly Pb bga = false)
    (l : BlkU1LkIx) :
    bga.2.2.toK shdP_U - fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U) (tupK (blkU1LkTup w l)) ≠ 0 :=
  blkU1Lk_denom_ne_zero w (bga.1.toK shdP_U) (bga.2.1.toK shdP_U) (bga.2.2.toK shdP_U)
    (blkU1Alpha_ne_fold Ly Pb bga hα hbad) l

/-- Zero-sum blinding helper `H_U` (`col = 0` set to `-∑_{j=1}^{16383} rnd.hURaw j`). -/
def blkU1HUVal (rnd : BlkU1Rand) (col : Fin 16384) : GF × GF :=
  if col.val = 0 then
    (- ∑ j : Fin 16383, (rnd.hURaw ⟨j.val + 1, by omega⟩).1,
     - ∑ j : Fin 16383, (rnd.hURaw ⟨j.val + 1, by omega⟩).2)
  else
    rnd.hURaw col

theorem blkU1HUVal_sum_re (rnd : BlkU1Rand) : ∑ col : Fin 16384, (blkU1HUVal rnd col).1 = 0 := by
  rw [Fin.sum_univ_succ]
  have h0 : (blkU1HUVal rnd 0).1 = - ∑ j : Fin 16383, (rnd.hURaw ⟨j.val + 1, by omega⟩).1 := by
    unfold blkU1HUVal; rw [ite_eq_left (show ((0 : Fin 16384) : ℕ) = 0 from rfl)]
  have hs : ∀ j : Fin 16383, (blkU1HUVal rnd j.succ).1 = (rnd.hURaw ⟨j.val + 1, by omega⟩).1 := fun j => by
    unfold blkU1HUVal
    rw [ite_eq_right (by rw [Fin.val_succ]; omega)]
    rfl
  simp_rw [hs]
  rw [h0, neg_add_cancel]

theorem blkU1HUVal_sum_im (rnd : BlkU1Rand) : ∑ col : Fin 16384, (blkU1HUVal rnd col).2 = 0 := by
  rw [Fin.sum_univ_succ]
  have h0 : (blkU1HUVal rnd 0).2 = - ∑ j : Fin 16383, (rnd.hURaw ⟨j.val + 1, by omega⟩).2 := by
    unfold blkU1HUVal; rw [ite_eq_left (show ((0 : Fin 16384) : ℕ) = 0 from rfl)]
  have hs : ∀ j : Fin 16383, (blkU1HUVal rnd j.succ).2 = (rnd.hURaw ⟨j.val + 1, by omega⟩).2 := fun j => by
    unfold blkU1HUVal
    rw [ite_eq_right (by rw [Fin.val_succ]; omega)]
    rfl
  simp_rw [hs]
  rw [h0, neg_add_cancel]

end BlockRandAndGuardsU1

/-! ## 2. W16R2 (`c0`) Layout Offsets (`aOff_c0`, `hOff_c0`, `shdU1HRowDecode`) -/

section ShieldU1LayoutOffsets

/-- First `A`-plane id of each domain at W16R2 Shieldstral (`c0`, 72 planes). -/
def shdU1DomStart : Dom → ℕ
  | .T => 0 | .Ht => 4 | .L => 6 | .D => 8 | .Q => 27 | .Kv => 33 | .S => 39 | .F => 47 | .Tab => 56

/-- Exclusive upper bound of `A`-plane ids of each domain at W16R2 Shieldstral (`c0`). -/
def shdU1DomEnd : Dom → ℕ
  | .T => 4 | .Ht => 6 | .L => 8 | .D => 27 | .Q => 33 | .Kv => 39 | .S => 47 | .F => 56 | .Tab => 72

/-- First row in `TA` of each domain at W16R2 Shieldstral (`c0`, `aDataRows = 2280`). -/
def shdU1DomRow : Dom → ℕ
  | .T => 0 | .Ht => 4 | .L => 6 | .D => 8 | .Q => 616 | .Kv => 808 | .S => 856 | .F => 1112 | .Tab => 2264

/-- Domain of `A`-plane id `q` at W16R2 Shieldstral (`c0`). -/
def shdU1PlaneDom (q : ℕ) : Dom :=
  if q < 4 then .T else if q < 6 then .Ht else if q < 8 then .L else if q < 27 then .D
  else if q < 33 then .Q else if q < 39 then .Kv else if q < 47 then .S else if q < 56 then .F else .Tab

/-- First row in `TA` of `A`-plane `q` at W16R2 Shieldstral (`c0`). -/
def shdU1ARow (q : ℕ) : ℕ :=
  shdU1DomRow (shdU1PlaneDom q) + (q - shdU1DomStart (shdU1PlaneDom q)) * shdRowsOfDom (shdU1PlaneDom q)

theorem rowsOf_c0 (d : Dom) : Exec.Block.DefW16.rowsOf c0 d = shdRowsOfDom d := by
  cases d <;> decide

theorem domStart_c0 (d : Dom) : Exec.Block.DefW16.domStart c0 d = shdU1DomStart d := by
  cases d <;> decide

theorem domEnd_c0 (d : Dom) : Exec.Block.DefW16.domEnd c0 d = shdU1DomEnd d := by
  cases d <;> decide

theorem domRow_c0 (d : Dom) : Exec.Block.DefW16.domRow c0 d = shdU1DomRow d := by
  cases d <;> decide

theorem aDataRows_c0 : Exec.Block.DefW16.aDataRows c0 = 2280 :=
  Exec.Block.Join.W16U1.aDataRows_cfgU1 0 0

theorem planeDom_c0 (q : ℕ) : Exec.Block.DefW16.planeDom c0 q = shdU1PlaneDom q := by
  unfold Exec.Block.DefW16.planeDom Exec.Block.DefW16.allDoms shdU1PlaneDom
  simp only [domEnd_c0]
  by_cases h1 : q < 4
  · simp [shdU1DomEnd, h1]
  · by_cases h2 : q < 6
    · simp [shdU1DomEnd, h1, h2]
    · by_cases h3 : q < 8
      · simp [shdU1DomEnd, h1, h2, h3]
      · by_cases h4 : q < 27
        · simp [shdU1DomEnd, h1, h2, h3, h4]
        · by_cases h5 : q < 33
          · simp [shdU1DomEnd, h1, h2, h3, h4, h5]
          · by_cases h6 : q < 39
            · simp [shdU1DomEnd, h1, h2, h3, h4, h5, h6]
            · by_cases h7 : q < 47
              · simp [shdU1DomEnd, h1, h2, h3, h4, h5, h6, h7]
              · by_cases h8 : q < 56
                · simp [shdU1DomEnd, h1, h2, h3, h4, h5, h6, h7, h8]
                · by_cases h9 : q < 72 <;> simp [shdU1DomEnd, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Exact closed-form `A`-plane offset across all 72 planes of W16R2 Shieldstral (`c0`),
uniform across all 26 `export_u1` layers (`aOff (cfgU1 cnA cnM) q = offU1 q`). -/
theorem aOff_c0 (q : ℕ) : offU1 q = shdU1ARow q * 2 ^ 14 := by
  unfold offU1 Exec.Block.DefW16.aOff shdU1ARow
  rw [planeDom_c0, domRow_c0, domStart_c0, rowsOf_c0]
  rfl

/-- Domain of `H` plane `hp` (`0..43`) at W16R2 Shieldstral (`c0`). -/
def shdU1HDom (hp : ℕ) : Dom :=
  if hp < 1 then .L
  else if hp < 11 then .D
  else if hp < 14 then .Q
  else if hp < 17 then .Kv
  else if hp < 22 then .S
  else if hp < 27 then .F
  else .Tab

/-- First row of the real half of `H` plane `hp` (`0..43`) in `TH` (`hDataRows = 2516`). -/
def shdU1HReRow (hp : ℕ) : ℕ :=
  if hp < 1 then 0
  else if hp < 14 then 2 + (hp - 1) * 64
  else if hp < 17 then 834 + (hp - 14) * 16
  else if hp < 22 then 882 + (hp - 17) * 64
  else if hp < 27 then 1202 + (hp - 22) * 256
  else if hp < 44 then 2482 + (hp - 27) * 2
  else 2516

/-- Number of rows in each half (real / imaginary) of `H` plane `hp` at W16R2 Shieldstral (`c0`). -/
def shdU1HRowsHalf (hp : ℕ) : ℕ := shdRowsOfDom (shdU1HDom hp)

/-- Log size of `H` plane `hp` (`14, 17, 19,` or `21`) at W16R2 Shieldstral (`c0`). -/
def shdU1HLog (hp : ℕ) : ℕ := shU1.logs (shdU1HDom hp)

theorem shdU1HLog_ge14 (hp : ℕ) : 14 ≤ shdU1HLog hp := by
  unfold shdU1HLog shdU1HDom
  split_ifs <;> decide

theorem shdU1HRowsHalf_eq_pow (hp : ℕ) : shdU1HRowsHalf hp = 2 ^ (shdU1HLog hp - 14) := by
  unfold shdU1HRowsHalf shdU1HLog shdU1HDom
  split_ifs <;> decide

theorem shdU1HLog_eq_lsTU1 (hp : ℕ) : shdU1HLog hp = lsTU1 hp := by
  unfold shdU1HLog shdU1HDom lsTU1
  by_cases h1 : hp < 1
  · simp [h1]; decide
  · by_cases h11 : hp < 11
    · have h14 : hp < 14 := by omega
      simp [h1, h11, h14]; decide
    · by_cases h14 : hp < 14
      · simp [h1, h11, h14]; decide
      · by_cases h17 : hp < 17
        · simp [h1, h11, h14, h17]; decide
        · by_cases h22 : hp < 22
          · simp [h1, h11, h14, h17, h22]; decide
          · by_cases h27 : hp < 27
            · simp [h1, h11, h14, h17, h22, h27]; decide
            · simp [h1, h11, h14, h17, h22, h27]; decide

private theorem hDoms_c0_length : (Exec.Block.DefW16.hDoms c0).length = 44 :=
  (Exec.Block.DefW16.helpers_shieldU1 0 0).2

private theorem hDoms_c0_getD (hp : ℕ) :
    (Exec.Block.DefW16.hDoms c0).getD hp .Tab = shdU1HDom hp := by
  by_cases h44 : hp < 44
  · have hall : ∀ i : Fin 44, (Exec.Block.DefW16.hDoms c0).getD i.val .Tab = shdU1HDom i.val := by
      decide +kernel
    exact hall ⟨hp, h44⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hDoms_c0_length]; omega)]
    unfold shdU1HDom
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

private theorem shdU1HReRow_sum (hp : ℕ) :
    (((Exec.Block.DefW16.hDoms c0).take hp).map fun d => 2 * Exec.Block.DefW16.rowsOf c0 d).sum
      = shdU1HReRow hp := by
  by_cases h44 : hp < 44
  · have hall : ∀ i : Fin 44,
        (((Exec.Block.DefW16.hDoms c0).take i.val).map fun d => 2 * Exec.Block.DefW16.rowsOf c0 d).sum
          = shdU1HReRow i.val := by decide +kernel
    exact hall ⟨hp, h44⟩
  · have htake : (Exec.Block.DefW16.hDoms c0).take hp = Exec.Block.DefW16.hDoms c0 :=
      List.take_of_length_le (by rw [hDoms_c0_length]; omega)
    rw [htake]
    have hfull : ((Exec.Block.DefW16.hDoms c0).map fun d => 2 * Exec.Block.DefW16.rowsOf c0 d).sum = 2516 :=
      Exec.Block.Join.W16U1.hDataRows_cfgU1 0 0
    rw [hfull]
    unfold shdU1HReRow
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem hDataRows_c0 : Exec.Block.DefW16.hDataRows c0 = 2516 :=
  Exec.Block.Join.W16U1.hDataRows_cfgU1 0 0

/-- Exact closed-form `H`-plane real/imaginary offsets across all 44 `H` planes of W16R2 Shieldstral (`c0`),
uniform across all 26 `export_u1` layers (`hOff (cfgU1 cnA cnM) hp = hOffU1 hp`). -/
theorem hOff_c0 (hp : ℕ) :
    hOffU1 hp = (shdU1HReRow hp * 2 ^ 14, (shdU1HReRow hp + shdU1HRowsHalf hp) * 2 ^ 14) := by
  unfold hOffU1 Exec.Block.DefW16.hOff shdU1HRowsHalf
  dsimp only
  rw [shdU1HReRow_sum, hDoms_c0_getD, rowsOf_c0]
  rfl

/-- Decode any `TH` data row `r < 2516` into `(hp, isImag, dr)` where `dr < shdU1HRowsHalf hp`. -/
def shdU1HRowDecode (r : ℕ) : ℕ × Bool × ℕ :=
  if r < 2 then (0, decide (1 ≤ r), 0)
  else if r < 834 then
    let off := r - 2
    (1 + off / 64, decide (32 ≤ off % 64), (off % 64) % 32)
  else if r < 882 then
    let off := r - 834
    (14 + off / 16, decide (8 ≤ off % 16), (off % 16) % 8)
  else if r < 1202 then
    let off := r - 882
    (17 + off / 64, decide (32 ≤ off % 64), (off % 64) % 32)
  else if r < 2482 then
    let off := r - 1202
    (22 + off / 256, decide (128 ≤ off % 256), (off % 256) % 128)
  else
    let off := r - 2482
    (27 + off / 2, decide (1 ≤ off % 2), 0)

theorem shdU1HReRow_bounds (hp : ℕ) (hhp : hp < 44) :
    shdU1HReRow hp + 2 * shdU1HRowsHalf hp ≤ 2516 := by
  unfold shdU1HReRow shdU1HRowsHalf shdU1HDom
  by_cases h1 : hp < 1
  · simp only [h1, ↓reduceIte, shdRowsOfDom]; omega
  · by_cases h11 : hp < 11
    · have h14 : hp < 14 := by omega
      simp only [h1, h11, h14, ↓reduceIte, shdRowsOfDom]; omega
    · by_cases h14 : hp < 14
      · simp only [h1, h11, h14, ↓reduceIte, shdRowsOfDom]; omega
      · by_cases h17 : hp < 17
        · simp only [h1, h11, h14, h17, ↓reduceIte, shdRowsOfDom]; omega
        · by_cases h22 : hp < 22
          · simp only [h1, h11, h14, h17, h22, ↓reduceIte, shdRowsOfDom]; omega
          · by_cases h27 : hp < 27
            · simp only [h1, h11, h14, h17, h22, h27, ↓reduceIte, shdRowsOfDom]; omega
            · simp only [h1, h11, h14, h17, h22, h27, hhp, ↓reduceIte, shdRowsOfDom]; omega

theorem shdU1HRowDecode_re (hp dr : ℕ) (hhp : hp < 44) (hdr : dr < shdU1HRowsHalf hp) :
    shdU1HReRow hp + dr < 2516 ∧ shdU1HRowDecode (shdU1HReRow hp + dr) = (hp, false, dr) := by
  have hbd : shdU1HReRow hp + dr < 2516 := by have := shdU1HReRow_bounds hp hhp; omega
  refine ⟨hbd, ?_⟩
  unfold shdU1HReRow
  unfold shdU1HRowsHalf shdU1HDom at hdr
  unfold shdU1HRowDecode
  by_cases h1 : hp < 1
  · simp only [h1, ↓reduceIte, shdRowsOfDom] at hdr ⊢
    rw [ite_eq_left (by omega)]
    simp only [Prod.mk.injEq]
    exact ⟨by omega, decide_eq_false (by omega), by omega⟩
  · by_cases h11 : hp < 11
    · have h14 : hp < 14 := by omega
      simp only [h1, h11, h14, ↓reduceIte, shdRowsOfDom] at hdr ⊢
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [Prod.mk.injEq]
      exact ⟨by omega, decide_eq_false (by omega), by omega⟩
    · by_cases h14 : hp < 14
      · simp only [h1, h11, h14, ↓reduceIte, shdRowsOfDom] at hdr ⊢
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [Prod.mk.injEq]
        exact ⟨by omega, decide_eq_false (by omega), by omega⟩
      · by_cases h17 : hp < 17
        · simp only [h1, h11, h14, h17, ↓reduceIte, shdRowsOfDom] at hdr ⊢
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          simp only [Prod.mk.injEq]
          exact ⟨by omega, decide_eq_false (by omega), by omega⟩
        · by_cases h22 : hp < 22
          · simp only [h1, h11, h14, h17, h22, ↓reduceIte, shdRowsOfDom] at hdr ⊢
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left (by omega)]
            simp only [Prod.mk.injEq]
            exact ⟨by omega, decide_eq_false (by omega), by omega⟩
          · by_cases h27 : hp < 27
            · simp only [h1, h11, h14, h17, h22, h27, ↓reduceIte, shdRowsOfDom] at hdr ⊢
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_left (by omega)]
              simp only [Prod.mk.injEq]
              exact ⟨by omega, decide_eq_false (by omega), by omega⟩
            · simp only [h1, h11, h14, h17, h22, h27, hhp, ↓reduceIte, shdRowsOfDom] at hdr ⊢
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega)]
              simp only [Prod.mk.injEq]
              exact ⟨by omega, decide_eq_false (by omega), by omega⟩

theorem shdU1HRowDecode_im (hp dr : ℕ) (hhp : hp < 44) (hdr : dr < shdU1HRowsHalf hp) :
    shdU1HReRow hp + shdU1HRowsHalf hp + dr < 2516
      ∧ shdU1HRowDecode (shdU1HReRow hp + shdU1HRowsHalf hp + dr) = (hp, true, dr) := by
  have hbd : shdU1HReRow hp + shdU1HRowsHalf hp + dr < 2516 := by have := shdU1HReRow_bounds hp hhp; omega
  refine ⟨hbd, ?_⟩
  unfold shdU1HReRow shdU1HRowsHalf shdU1HDom
  unfold shdU1HRowsHalf shdU1HDom at hdr
  unfold shdU1HRowDecode
  by_cases h1 : hp < 1
  · simp only [h1, ↓reduceIte, shdRowsOfDom] at hdr ⊢
    rw [ite_eq_left (by omega)]
    simp only [Prod.mk.injEq]
    exact ⟨by omega, decide_eq_true (by omega), by omega⟩
  · by_cases h11 : hp < 11
    · have h14 : hp < 14 := by omega
      simp only [h1, h11, h14, ↓reduceIte, shdRowsOfDom] at hdr ⊢
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [Prod.mk.injEq]
      exact ⟨by omega, decide_eq_true (by omega), by omega⟩
    · by_cases h14 : hp < 14
      · simp only [h1, h11, h14, ↓reduceIte, shdRowsOfDom] at hdr ⊢
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [Prod.mk.injEq]
        exact ⟨by omega, decide_eq_true (by omega), by omega⟩
      · by_cases h17 : hp < 17
        · simp only [h1, h11, h14, h17, ↓reduceIte, shdRowsOfDom] at hdr ⊢
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          simp only [Prod.mk.injEq]
          exact ⟨by omega, decide_eq_true (by omega), by omega⟩
        · by_cases h22 : hp < 22
          · simp only [h1, h11, h14, h17, h22, ↓reduceIte, shdRowsOfDom] at hdr ⊢
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left (by omega)]
            simp only [Prod.mk.injEq]
            exact ⟨by omega, decide_eq_true (by omega), by omega⟩
          · by_cases h27 : hp < 27
            · simp only [h1, h11, h14, h17, h22, h27, ↓reduceIte, shdRowsOfDom] at hdr ⊢
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_left (by omega)]
              simp only [Prod.mk.injEq]
              exact ⟨by omega, decide_eq_true (by omega), by omega⟩
            · simp only [h1, h11, h14, h17, h22, h27, hhp, ↓reduceIte, shdRowsOfDom] at hdr ⊢
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega)]
              simp only [Prod.mk.injEq]
              exact ⟨by omega, decide_eq_true (by omega), by omega⟩

end ShieldU1LayoutOffsets

/-! ## 3. Concrete Honest W16R2 Block Tables (`blkU1TA`, `blkU1TH`, `blkU1TM`, `blkU1TB`) -/

section ConcreteBlockTablesU1

/-- Base-field data entries of `TA` (`2504 × 16384`) for W16R2 Shieldstral-1.0-3B T128. -/
noncomputable def blkU1TAData {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) :
    Fin 2504 → Fin 16384 → Fp :=
  fun r col =>
    if r.val = 0 then
      if col.val < 128 then Fp.ofGF (w.E.dA (msbBits 7 col.val)) else Fp.zero
    else if r.val = 1 then
      if col.val < 128 then Fp.ofGF (w.E.dsqA (msbBits 7 col.val)) else Fp.zero
    else if r.val = 2 then
      if col.val < 128 then Fp.ofGF (w.E.dM (msbBits 7 col.val)) else Fp.zero
    else if r.val = 3 then
      if col.val < 128 then Fp.ofGF (w.E.dsqM (msbBits 7 col.val)) else Fp.zero
    else if r.val = 4 then
      if col.val < 4096 then Fp.ofGF (w.E.MX (splitHt c0 (msbBits 12 col.val))) else Fp.zero
    else if r.val = 5 then
      if col.val < 4096 then Fp.ofGF (w.E.SUM (splitHt c0 (msbBits 12 col.val))) else Fp.zero
    else if r.val = 6 then
      Fp.ofGF (w.limbA (msbBits 14 col.val))
    else if r.val = 7 then
      Fp.ofGF (w.limbM (msbBits 14 col.val))
    else if r.val < 616 then
      let q := 8 + (r.val - 8) / 32
      let idx := ((r.val - 8) % 32) * 16384 + col.val
      Fp.ofGF (blkU1DomPlane w q .D (msbBits 19 idx))
    else if r.val < 808 then
      let q := 27 + (r.val - 616) / 32
      let idx := ((r.val - 616) % 32) * 16384 + col.val
      Fp.ofGF (blkU1DomPlane w q .Q (msbBits 19 idx))
    else if r.val < 856 then
      let q := 33 + (r.val - 808) / 8
      let idx := ((r.val - 808) % 8) * 16384 + col.val
      Fp.ofGF (blkU1DomPlane w q .Kv (msbBits 17 idx))
    else if r.val < 1112 then
      let q := 39 + (r.val - 856) / 32
      let idx := ((r.val - 856) % 32) * 16384 + col.val
      Fp.ofGF (blkU1DomPlane w q .S (msbBits 19 idx))
    else if r.val < 2264 then
      let q := 47 + (r.val - 1112) / 128
      let idx := ((r.val - 1112) % 128) * 16384 + col.val
      Fp.ofGF (blkU1DomPlane w q .F (msbBits 21 idx))
    else if htab : r.val < 2280 then
      Fp.ofGF (blkU1MultTab w ⟨r.val - 2264, by omega⟩ col : GF)
    else if hm : r.val < 2502 then
      Fp.ofGF (rnd.aMask ⟨r.val - 2280, by omega⟩ col)
    else
      Fp.ofGF (rnd.aProx ⟨r.val - 2502, by omega⟩ col)

/-- Honest W16R2 `TA` PCS table (`2504` rows, `logN = 14`, `lr = 1`, `Q = 280`, depth `15`). -/
noncomputable def blkU1TA {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) : Table :=
  mkPcsTable 14 1 280 (by norm_num) (mkRows 2504 16384 280 (blkU1TAData w rnd) rnd.aPads) rnd.aSalts

/-- Field value of W16R2 `H` plane `hp ∈ 0..43` at flat cube index `idx`. -/
noncomputable def blkU1HValK {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand)
    (bga : Fp2 × Fp2 × Fp2) (hp idx : ℕ) : shdP_K :=
  if hp < 1 then
    let b := msbBits 14 idx
    blkInvK bga (blkU1LkAtGF w .L 0 b) + blkInvK bga (blkU1LkAtGF w .L 1 b)
  else if hp < 10 then
    let j := hp - 1
    let b := msbBits 19 idx
    blkInvK bga (blkU1LkAtGF w .D (2 * j) b) + blkInvK bga (blkU1LkAtGF w .D (2 * j + 1) b)
  else if hp = 10 then
    blkInvK bga (blkU1SgTupGF w .D (msbBits 19 idx))
  else if hp < 14 then
    let j := hp - 11
    let b := msbBits 19 idx
    blkInvK bga (blkU1LkAtGF w .Q (2 * j) b) + blkInvK bga (blkU1LkAtGF w .Q (2 * j + 1) b)
  else if hp < 17 then
    let j := hp - 14
    let b := msbBits 17 idx
    blkInvK bga (blkU1LkAtGF w .Kv (2 * j) b) + blkInvK bga (blkU1LkAtGF w .Kv (2 * j + 1) b)
  else if hp < 20 then
    let j := hp - 17
    let b := msbBits 19 idx
    blkInvK bga (blkU1LkAtGF w .S (2 * j) b) + blkInvK bga (blkU1LkAtGF w .S (2 * j + 1) b)
  else if hp = 20 then
    blkInvK bga (blkU1SgTupGF w .S (msbBits 19 idx))
  else if hp = 21 then
    blkInvK bga (blkU1SgTupGF w .Exp (msbBits 19 idx))
  else if hp < 25 then
    let j := hp - 22
    let b := msbBits 21 idx
    blkInvK bga (blkU1LkAtGF w .F (2 * j) b) + blkInvK bga (blkU1LkAtGF w .F (2 * j + 1) b)
  else if hp = 25 then
    blkInvK bga (blkU1SgTupGF w .F (msbBits 21 idx))
  else if hp = 26 then
    blkInvK bga (blkU1SgTupGF w .Act (msbBits 21 idx))
  else if h43 : hp < 43 then
    (blkU1Mult w (⟨hp - 27, by omega⟩, msbBits 14 idx) : shdP_K)
      * blkInvK bga (tabTupEU1 Pb.exp Pb.act Ly.nG (hp - 27) idx)
  else if hp = 43 then
    let hu := blkU1HUVal rnd ⟨idx % 16384, Nat.mod_lt idx (by norm_num)⟩
    algebraMap GF shdP_K hu.1 + shdP_U * algebraMap GF shdP_K hu.2
  else 0

/-- Base-field data entries of `TH` (`2606 × 16384`) at LogUp challenges `bga = (β, γ, α)`. -/
noncomputable def blkU1THData {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand)
    (bga : Fp2 × Fp2 × Fp2) : Fin 2606 → Fin 16384 → Fp :=
  fun r col =>
    if r.val < 2516 then
      let dec := shdU1HRowDecode r.val
      let v := ofK shdP_U shdP_hbij (blkU1HValK w rnd bga dec.1 (dec.2.2 * 16384 + col.val))
      if dec.2.1 then v.c1 else v.c0
    else if hm : r.val < 2604 then
      Fp.ofGF (rnd.hMask ⟨r.val - 2516, by omega⟩ col)
    else
      Fp.ofGF (rnd.hProx ⟨r.val - 2604, by omega⟩ col)

/-- Honest W16R2 `TH` PCS table (`2606` rows, `logN = 14`, `lr = 1`, `Q = 280`, depth `15`). -/
noncomputable def blkU1TH {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand)
    (bga : Fp2 × Fp2 × Fp2) : Table :=
  mkPcsTable 14 1 280 (by norm_num) (mkRows 2606 16384 280 (blkU1THData w rnd bga) rnd.hPads) rnd.hSalts

/-- Honest W16R2 `TM` mask table (`S = 23`, `50 = 2 * 23 + 4` rows) via shared `mkMTable`. -/
noncomputable def blkU1TM (rnd : BlkU1Rand) : MTable :=
  mkMTable 23 rnd.mA rnd.mBRe rnd.mBIm rnd.mURe rnd.mUIm rnd.mSalts

/-- Honest W16R2 boundary table `TB` (`38` rows, `logN = 14`, `lr = 1`, `Q = 280`, depth `15`). -/
noncomputable def blkU1TB (y : shieldS0.Pos → ℤ) (rnd : BlkU1Rand) : Table :=
  shdU1_bndTable y rnd.bnd

/-! ### Row-length, column-shape, canonicity, `ColsHonest`, `MHonest`, and `FullBndTableSpecU1` lemmas -/

theorem blkU1TA_rows_len {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) :
    (blkU1TA w rnd).rows.length = 2504 := by
  unfold blkU1TA mkPcsTable; dsimp only
  exact mkRows_length 2504 16384 280 (blkU1TAData w rnd) rnd.aPads

theorem tabMat_blkU1TA {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand)
    (i : Fin 2504) (t : Fin (2 ^ 14 + 0)) :
    tabMat (K := shdP_K) 2504 14 (blkU1TA w rnd).rows i t =
      algebraMap GF shdP_K (blkU1TAData w rnd i ⟨t.val, by omega⟩).toGF := by
  unfold blkU1TA mkPcsTable; dsimp only
  exact tabMat_mkRows 2504 14 280 (blkU1TAData w rnd) rnd.aPads i t

theorem blkU1TA_cols_len {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (j : ℕ) :
    ((blkU1TA w rnd).cols j).length = (blkU1TA w rnd).rows.length :=
  mkPcsTable_cols_length 14 1 280 (by norm_num) _ _ j

theorem blkU1TA_cols_canon {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) :
    ∀ j, ∀ x ∈ (blkU1TA w rnd).cols j, x.Canon :=
  mkPcsTable_cols_canon 14 1 280 (by norm_num) _ _

theorem blkU1TA_colsHonest {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) :
    ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) (blkU1TA w rnd) := by
  have h := mkPcsTable_colsHonest shdP_U 14 1 280 (by norm_num)
    (mkRows 2504 16384 280 (blkU1TAData w rnd) rnd.aPads) rnd.aSalts
  rwa [show (2 : ℕ) ^ 14 * 2 ^ 1 = 2 ^ 15 by norm_num] at h

theorem blkU1TH_rows_len {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand)
    (bga : Fp2 × Fp2 × Fp2) :
    (blkU1TH w rnd bga).rows.length = 2606 := by
  unfold blkU1TH mkPcsTable; dsimp only
  exact mkRows_length 2606 16384 280 (blkU1THData w rnd bga) rnd.hPads

theorem tabMat_blkU1TH {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand)
    (bga : Fp2 × Fp2 × Fp2) (i : Fin 2606) (t : Fin (2 ^ 14 + 0)) :
    tabMat (K := shdP_K) 2606 14 (blkU1TH w rnd bga).rows i t =
      algebraMap GF shdP_K (blkU1THData w rnd bga i ⟨t.val, by omega⟩).toGF := by
  unfold blkU1TH mkPcsTable; dsimp only
  exact tabMat_mkRows 2606 14 280 (blkU1THData w rnd bga) rnd.hPads i t

theorem blkU1TH_cols_len {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand)
    (bga : Fp2 × Fp2 × Fp2) (j : ℕ) :
    ((blkU1TH w rnd bga).cols j).length = (blkU1TH w rnd bga).rows.length :=
  mkPcsTable_cols_length 14 1 280 (by norm_num) _ _ j

theorem blkU1TH_cols_canon {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand)
    (bga : Fp2 × Fp2 × Fp2) :
    ∀ j, ∀ x ∈ (blkU1TH w rnd bga).cols j, x.Canon :=
  mkPcsTable_cols_canon 14 1 280 (by norm_num) _ _

theorem blkU1TH_colsHonest {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand)
    (bga : Fp2 × Fp2 × Fp2) :
    ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) (blkU1TH w rnd bga) := by
  have h := mkPcsTable_colsHonest shdP_U 14 1 280 (by norm_num)
    (mkRows 2606 16384 280 (blkU1THData w rnd bga) rnd.hPads) rnd.hSalts
  rwa [show (2 : ℕ) ^ 14 * 2 ^ 1 = 2 ^ 15 by norm_num] at h

theorem blkU1TM_honest (rnd : BlkU1Rand) :
    MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) (blkU1TM rnd) 23 :=
  mkMTable_honest 23 rnd.mA rnd.mBRe rnd.mBIm rnd.mURe rnd.mUIm rnd.mSalts

theorem blkU1TB_spec (y : shieldS0.Pos → ℤ) (rnd : BlkU1Rand) :
    FullBndTableSpecU1 y (blkU1TB y rnd) :=
  shdU1_bndTable_spec y rnd.bnd

theorem blkU1TB_rows_len (y : shieldS0.Pos → ℤ) (rnd : BlkU1Rand) :
    (blkU1TB y rnd).rows.length = 38 :=
  (blkU1TB_spec y rnd).rows_len

theorem blkU1TB_cols_len (y : shieldS0.Pos → ℤ) (rnd : BlkU1Rand) (j : ℕ) :
    ((blkU1TB y rnd).cols j).length = (blkU1TB y rnd).rows.length := by
  rw [(blkU1TB_spec y rnd).rows_len]
  exact (blkU1TB_spec y rnd).cols_len j

theorem blkU1TB_cols_canon (y : shieldS0.Pos → ℤ) (rnd : BlkU1Rand) :
    ∀ j, ∀ x ∈ (blkU1TB y rnd).cols j, x.Canon :=
  (blkU1TB_spec y rnd).cols_canon

theorem blkU1TB_colsHonest (y : shieldS0.Pos → ℤ) (rnd : BlkU1Rand) :
    ColsHonest shdP_U (lagK 14 (by norm_num)) 280 (cosetPt (rootFp 15)) (2 ^ 15) (blkU1TB y rnd) :=
  (blkU1TB_spec y rnd).cols_honest

end ConcreteBlockTablesU1

/-! ## 4. `blkU1CmData`, `blkU1Cs`, `blkU1SlotPolyK`, `blkU1SlotData`, `blkU1CoreTables`, `shdU1_blkSegP_guarded` -/

section BlockSlotAndCmDataU1

/-- `CmData shdP_K P` backed by the honest W16R2 tables `(TA, TH, TB_prev, TB_next)` with `Q = 0`. -/
noncomputable def blkU1CmData (P : BlockParams) (hlc : P.logCols = 14) (hep : P.endpointLogN = 14)
    (TA TH TB_prev TB_next : Table) : CmData shdP_K P where
  rows := shdU1_rowsOf
  Q := fun _ => 0
  X := fun cm =>
    match cm with
    | .a => fun i t => tabMat 2504 14 TA.rows i (Fin.cast (by rw [blkRowLog_eq P hlc hep .a]) t)
    | .h => fun i t => tabMat 2606 14 TH.rows i (Fin.cast (by rw [blkRowLog_eq P hlc hep .h]) t)
    | .inp => fun i t => tabMat 38 14 TB_prev.rows i (Fin.cast (by rw [blkRowLog_eq P hlc hep .inp]) t)
    | .out => fun i t => tabMat 38 14 TB_next.rows i (Fin.cast (by rw [blkRowLog_eq P hlc hep .out]) t)

/-- Every entry of `blkU1CmData`'s `A` matrix lies in the base field `GF`. -/
theorem blkU1CmData_base (P : BlockParams) (hlc : P.logCols = 14) (hep : P.endpointLogN = 14)
    (TA TH TB_prev TB_next : Table) (i : Fin ((blkU1CmData P hlc hep TA TH TB_prev TB_next).rows .a))
    (t : Fin (2 ^ Block.rowLog P .a + (blkU1CmData P hlc hep TA TH TB_prev TB_next).Q .a)) :
    (blkU1CmData P hlc hep TA TH TB_prev TB_next).X .a i t ∈ baseR shdP_K :=
  ⟨_, rfl⟩

/-- Four-commitment claim evaluator for a W16R2 Shieldstral-1.0-3B T128 block. -/
noncomputable def blkU1Cs (TA TH TB_prev TB_next : Table) : Cm → Block.ZClaim → shdP_K
  | .a, z => Link.claimSem shdP_U 2504 14 0 (tabMat 2504 14 TA.rows) z
  | .h, z => Link.claimSem shdP_U 2606 14 0 (tabMat 2606 14 TH.rows) z
  | .inp, z => Link.claimSem shdP_U 38 14 0 (tabMat 38 14 TB_prev.rows) z
  | .out, z => Link.claimSem shdP_U 38 14 0 (tabMat 38 14 TB_next.rows) z

private theorem claimSem_lc_cast_u1 {K : Type} [Field K] [Algebra GF K] (U : K)
    {R lc₁ lc₂ : ℕ} (hlc : lc₁ = lc₂) (X : Fin R → Fin (2 ^ lc₂ + 0) → K) (z : Block.ZClaim) :
    Link.claimSem U R lc₁ 0 (fun i t => X i (Fin.cast (by rw [hlc]) t)) z
      = Link.claimSem U R lc₂ 0 X z := by
  subst hlc; rfl

theorem blkU1Cs_eq_claimSem (P : BlockParams) (hlc : P.logCols = 14) (hep : P.endpointLogN = 14)
    (TA TH TB_prev TB_next : Table) (cm : Cm) (z : Block.ZClaim) :
    blkU1Cs TA TH TB_prev TB_next cm z =
      Link.claimSem shdP_U ((blkU1CmData P hlc hep TA TH TB_prev TB_next).rows cm) (Block.rowLog P cm)
        ((blkU1CmData P hlc hep TA TH TB_prev TB_next).Q cm)
        ((blkU1CmData P hlc hep TA TH TB_prev TB_next).X cm) z := by
  cases cm <;> exact (claimSem_lc_cast_u1 shdP_U (blkRowLog_eq P hlc hep _) _ z).symm

/-- Unmasked extended slot polynomial in `shdP_K` (reusing `HonestShield.blkSlotPolyK`). -/
noncomputable abbrev blkU1SlotPolyK := @blkSlotPolyK

theorem blkU1SlotPolyK_vecK_eq (P : BlockParams) (cs : Cm → Block.ZClaim → shdP_K)
    (s : ℕ) (df : SlotDef) (rhoFull vals : List Fp2)
    (hlen : rhoFull.length = slotN P s) (hcan : ∀ a ∈ rhoFull, a.Canon)
    (htab : Block.tabVals (Block.oneMinusProd (rhoFull.drop (Block.slotShape P s).1))
      (rhoFull.take (Block.slotShape P s).1)
      (stgPrivVals shdP_U shdP_hbij P cs
        (rhoFull.take (Block.slotShape P s).1) (rhoFull.drop (Block.slotShape P s).1) df.tabs)
      df.tabs 0 = .ok vals) :
    blkU1SlotPolyK P cs s df (vecK shdP_U (slotN P s) rhoFull) = (df.poly vals).toK shdP_U :=
  blkSlotPolyK_vecK_eq P cs s df rhoFull vals hlen hcan htab

theorem blkU1SlotPolyK_eq_irEval (P : BlockParams) (D : CmData shdP_K P) (cs : Cm → Block.ZClaim → shdP_K)
    (hcs : ∀ cm z, cs cm z = Link.claimSem shdP_U (D.rows cm) (Block.rowLog P cm) (D.Q cm) (D.X cm) z)
    (prog : List Block.SlotS) (pubs : Block.PubTabs)
    (hdef : P.define = Block.defineS prog pubs)
    (hprog : Block.progOKb (Block.rowLog P) prog P.geom.slots = true)
    (s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdf : P.define s hist dr = .ok df) (hlen : TabsLenOk (Block.slotShape P s).1 df.tabs)
    (x : Fin (slotN P s) → shdP_K) :
    blkU1SlotPolyK P cs s df x =
      Slot.irEval (((prog.getD s Block.SlotS.empty).ir.map (Block.Sym.eval hist s dr)).map (Fp2.toK shdP_U))
        (df.tabs.map (Block.tabK shdP_U P D (Block.slotShape P s).1 (Block.slotShape P s).2.1 x)) :=
  blkSlotPolyK_eq_irEval P D cs hcs prog pubs hdef hprog s hist dr df hdf hlen x

theorem blkU1SlotPolyK_eq_polyS (P : BlockParams) (D : CmData shdP_K P) (cs : Cm → Block.ZClaim → shdP_K)
    (hcs : ∀ cm z, cs cm z = Link.claimSem shdP_U (D.rows cm) (Block.rowLog P cm) (D.Q cm) (D.X cm) z)
    (prog : List Block.SlotS) (pubs : Block.PubTabs)
    (hdef : P.define = Block.defineS prog pubs)
    (hprog : Block.progOKb (Block.rowLog P) prog P.geom.slots = true)
    (s : ℕ) (sn : Seen) (df : SlotDef)
    (hdf : P.define s (Block.histSeen sn s) (Block.drSeen sn s) = .ok df)
    (hlen : TabsLenOk (Block.slotShape P s).1 df.tabs)
    (x : Fin (slotN P s) → shdP_K) :
    blkU1SlotPolyK P cs s df x = polyS shdP_U P D prog pubs s sn x :=
  blkSlotPolyK_eq_polyS P D cs hcs prog pubs hdef hprog s sn df hdf hlen x

theorem blkU1SlotPolyK_indDeg (P : BlockParams) (D : CmData shdP_K P) (cs : Cm → Block.ZClaim → shdP_K)
    (hcs : ∀ cm z, cs cm z = Link.claimSem shdP_U (D.rows cm) (Block.rowLog P cm) (D.Q cm) (D.X cm) z)
    (prog : List Block.SlotS) (pubs : Block.PubTabs)
    (hdef : P.define = Block.defineS prog pubs)
    (hprog : Block.progOKb (Block.rowLog P) prog P.geom.slots = true)
    (s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdf : P.define s hist dr = .ok df) (hlen : TabsLenOk (Block.slotShape P s).1 df.tabs) :
    IndDegLE (slotD P s) (blkU1SlotPolyK P cs s df) :=
  blkSlotPolyK_indDeg P D cs hcs prog pubs hdef hprog s hist dr df hdf hlen

/-- Honest `SlotData` for one W16R2 Shieldstral block, handling `.standalone`, `.priv`, and `.host` uniformly. -/
noncomputable def blkU1SlotData {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (P : BlockParams) (w : BlkU1Witness Ly Pb xIn xOut)
    (TA TB_prev TB_next : Table) (rnd : BlkU1Rand) : SlotData P :=
  let mRow := mRowKOf 23 rnd.mA
  let G : ℕ → shdP_K := fun s => cubeSum (Link.maskPoly mRow s (slotN P s) (slotD P s))
  polySlotData P shdP_U shdP_hbij
    (fun s hist acc df ch0 =>
      let TH := blkU1TH w rnd (hist.beta, hist.gamma, hist.alpha)
      let cs := blkU1Cs TA TH TB_prev TB_next
      match P.kind s with
      | .standalone => ofK shdP_U shdP_hbij (ch0.toK shdP_U * G s)
      | .priv => ofK shdP_U shdP_hbij (cubeSum (blkU1SlotPolyK P cs s df) + ch0.toK shdP_U * G s)
      | .host =>
        ofK shdP_U shdP_hbij (ch0.toK shdP_U * G s
          - (df.hosted.map fun hk =>
              hk.2.toK shdP_U * (acc.cs.getD hk.1 Fp2.zero).toK shdP_U * G hk.1).sum))
    (fun s hist _ df ch0 x =>
      let TH := blkU1TH w rnd (hist.beta, hist.gamma, hist.alpha)
      blkU1SlotPolyK P (blkU1Cs TA TH TB_prev TB_next) s df x
        + ch0.toK shdP_U * Link.maskPoly mRow s (slotN P s) (slotD P s) x)
    (fun s hist _ df _ rho =>
      let n := (Block.slotShape P s).1
      let TH := blkU1TH w rnd (hist.beta, hist.gamma, hist.alpha)
      stgPrivVals shdP_U shdP_hbij P (blkU1Cs TA TH TB_prev TB_next) (rho.take n) (rho.drop n) df.tabs)

theorem blkU1SlotData_scalar_canon {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (P : BlockParams) (w : BlkU1Witness Ly Pb xIn xOut)
    (TA TB_prev TB_next : Table) (rnd : BlkU1Rand) (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (ch0 : Fp2) :
    ((blkU1SlotData P w TA TB_prev TB_next rnd).scalar s hist acc df ch0).Canon := by
  dsimp only [blkU1SlotData, polySlotData]
  cases P.kind s <;> exact ofK_canon shdP_U shdP_hbij _

theorem blkU1SlotData_terms_canon {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (P : BlockParams) (w : BlkU1Witness Ly Pb xIn xOut)
    (TA TB_prev TB_next : Table) (rnd : BlkU1Rand) (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef)
    (ch0 : Fp2) (rho : List Fp2) :
    ∀ v ∈ (blkU1SlotData P w TA TB_prev TB_next rnd).terms s hist acc df ch0 rho, v.Canon :=
  stgPrivVals_canon shdP_U shdP_hbij P _ _ _ df.tabs

theorem blkU1SlotData_terms_length {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (P : BlockParams) (w : BlkU1Witness Ly Pb xIn xOut)
    (TA TB_prev TB_next : Table) (rnd : BlkU1Rand) (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef)
    (ch0 : Fp2) (rho : List Fp2) :
    ((blkU1SlotData P w TA TB_prev TB_next rnd).terms s hist acc df ch0 rho).length
      = (df.tabs.filter Tab.isPriv).length :=
  stgPrivVals_length shdP_U shdP_hbij P _ _ _ df.tabs

/-- Honest `CoreTables` bundle for one W16R2 Shieldstral block. -/
noncomputable def blkU1CoreTables {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (P : BlockParams) (w : BlkU1Witness Ly Pb xIn xOut)
    (TB_prev TB_next : Table) (rnd : BlkU1Rand) : CoreTables P where
  TA := blkU1TA w rnd
  M := blkU1TM rnd
  TH b g a := blkU1TH w rnd (b, g, a)
  slot := blkU1SlotData P w (blkU1TA w rnd) TB_prev TB_next rnd

/-- Honest `ShdBlkTables` bundle for W16R2 block `k`, plugging directly into `shdU1_blkSegP` /
`shdU1_blk_segComplete`. -/
noncomputable def shdU1_blkTables {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (Pk : ℕ → BlockParams) (k : ℕ)
    (w : BlkU1Witness Ly Pb xIn xOut) (TB_prev TB_next : Table) (rnd : BlkU1Rand) :
    ShdBlkTables Pk k where
  TB_prev := TB_prev
  TB_next := TB_next
  coreT := blkU1CoreTables (Pk k) w TB_prev TB_next rnd

/-- `blkU1AlphaBad`-guarded W16R2 block segment prover wrapping `shdU1_blkSegP` (depth `15`, `w16r2Prm`). -/
noncomputable def shdU1_blkSegP_guarded {St X Coins : Type} (tag : MTag) (Pk : ℕ → BlockParams)
    (sgeom : St → ℕ → SegGeom) (check : St → ℕ → Except String Unit)
    (paths : St → Segment → Except String Unit) (digest : St → ℕ → Dig)
    (bRows bLogN : ℕ → ℕ)
    (bndCheck : St → ℕ → List Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)
    (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (W : (HIn → Dig) → St → X → Coins → (k : ℕ) → ShdBlkTables Pk k)
    (k : ℕ) : SegP St X Coins where
  run H s x c bnd start cr t :=
    let w := W H s x c k
    let bRoot := rootOf H tag 15 w.TB_next
    let tFrame := blockFrame (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) H s k bRoot t
    let aRoot := rootOf H tag 15 w.coreT.TA
    let mRoot := rootOf H tag 12 (mTab 23 (cosetPt (rootFp 12)) w.coreT.M)
    if blkU1AlphaBad Ly Pb (bgaOf H (Pk k) aRoot mRoot tFrame) then .error ()
    else (shdU1_blkSegP tag Pk sgeom check paths digest bRows bLogN bndCheck bndOpen W k).run H s x c bnd start cr t

/-- Extracting `blkU1AlphaBad = false` and underlying `shdU1_blkSegP` acceptance from `shdU1_blkSegP_guarded`. -/
theorem shdU1_blkSegP_guarded_run_ok {St X Coins : Type} (tag : MTag) (Pk : ℕ → BlockParams)
    (sgeom : St → ℕ → SegGeom) (check : St → ℕ → Except String Unit)
    (paths : St → Segment → Except String Unit) (digest : St → ℕ → Dig)
    (bRows bLogN : ℕ → ℕ)
    (bndCheck : St → ℕ → List Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)
    (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (W : (HIn → Dig) → St → X → Coins → (k : ℕ) → ShdBlkTables Pk k)
    (k : ℕ) (H : HIn → Dig) (s : St) (x : X) (c : Coins) (bnd start : Dig) (cr : Carry) (t : Tr)
    (res : (Dig → List UInt8) × Carry × Tr)
    (hrun : (shdU1_blkSegP_guarded tag Pk sgeom check paths digest bRows bLogN bndCheck bndOpen Ly Pb W k).run
      H s x c bnd start cr t = .ok res) :
    let w := W H s x c k
    let bRoot := rootOf H tag 15 w.TB_next
    let tFrame := blockFrame (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) H s k bRoot t
    let aRoot := rootOf H tag 15 w.coreT.TA
    let mRoot := rootOf H tag 12 (mTab 23 (cosetPt (rootFp 12)) w.coreT.M)
    blkU1AlphaBad Ly Pb (bgaOf H (Pk k) aRoot mRoot tFrame) = false
      ∧ (shdU1_blkSegP tag Pk sgeom check paths digest bRows bLogN bndCheck bndOpen W k).run
          H s x c bnd start cr t = .ok res := by
  dsimp only [shdU1_blkSegP_guarded] at hrun ⊢
  by_cases hbad : blkU1AlphaBad Ly Pb (bgaOf H (Pk k) (rootOf H tag 15 (W H s x c k).coreT.TA)
      (rootOf H tag 12 (mTab 23 (cosetPt (rootFp 12)) (W H s x c k).coreT.M))
      (blockFrame (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) H s k
        (rootOf H tag 15 (W H s x c k).TB_next) t)) = true
  · rw [ite_eq_left hbad] at hrun; cases hrun
  · rw [ite_eq_right hbad] at hrun; exact ⟨ff_of_not hbad, hrun⟩

end BlockSlotAndCmDataU1

/-! ## 5. Universal `planeZ` / `aPl` / `hPl` Evaluators, `xtU1` Bridge, and `blkU1_AlkU1_eq_blkU1LkTup` -/

section PlaneEvaluatorsU1

private theorem planeZ_lc_cast_u1 {R lc₁ lc₂ : ℕ} (hlc : lc₁ = lc₂)
    (X : Fin R → Fin (2 ^ lc₂ + 0) → shdP_K) (p : Block.Priv) (b : Fin p.log → Bool) :
    planeZ shdP_U lc₁ R 0 (fun i t => X i (Fin.cast (by rw [hlc]) t)) p b
      = planeZ shdP_U lc₂ R 0 X p b := by
  subst hlc; rfl

private theorem planeZ_blkU1CmData_a (P : BlockParams) (hlc : P.logCols = 14) (hep : P.endpointLogN = 14)
    (TA TH TB_prev TB_next : Table) (p : Block.Priv) (b : Fin p.log → Bool) :
    planeZ shdP_U (Block.rowLog P .a)
        ((blkU1CmData P hlc hep TA TH TB_prev TB_next).rows .a)
        ((blkU1CmData P hlc hep TA TH TB_prev TB_next).Q .a)
        ((blkU1CmData P hlc hep TA TH TB_prev TB_next).X .a) p b
      = planeZ shdP_U 14 2504 0 (tabMat 2504 14 TA.rows) p b :=
  planeZ_lc_cast_u1 (blkRowLog_eq P hlc hep .a) (tabMat 2504 14 TA.rows) p b

private theorem planeZ_blkU1CmData_h (P : BlockParams) (hlc : P.logCols = 14) (hep : P.endpointLogN = 14)
    (TA TH TB_prev TB_next : Table) (p : Block.Priv) (b : Fin p.log → Bool) :
    planeZ shdP_U (Block.rowLog P .h)
        ((blkU1CmData P hlc hep TA TH TB_prev TB_next).rows .h)
        ((blkU1CmData P hlc hep TA TH TB_prev TB_next).Q .h)
        ((blkU1CmData P hlc hep TA TH TB_prev TB_next).X .h) p b
      = planeZ shdP_U 14 2606 0 (tabMat 2606 14 TH.rows) p b :=
  planeZ_lc_cast_u1 (blkRowLog_eq P hlc hep .h) (tabMat 2606 14 TH.rows) p b

private theorem planeZ_blkU1CmData_inp (P : BlockParams) (hlc : P.logCols = 14) (hep : P.endpointLogN = 14)
    (TA TH TB_prev TB_next : Table) (p : Block.Priv) (b : Fin p.log → Bool) :
    planeZ shdP_U (Block.rowLog P .inp)
        ((blkU1CmData P hlc hep TA TH TB_prev TB_next).rows .inp)
        ((blkU1CmData P hlc hep TA TH TB_prev TB_next).Q .inp)
        ((blkU1CmData P hlc hep TA TH TB_prev TB_next).X .inp) p b
      = planeZ shdP_U 14 38 0 (tabMat 38 14 TB_prev.rows) p b :=
  planeZ_lc_cast_u1 (blkRowLog_eq P hlc hep .inp) (tabMat 38 14 TB_prev.rows) p b

private theorem planeZ_blkU1CmData_out (P : BlockParams) (hlc : P.logCols = 14) (hep : P.endpointLogN = 14)
    (TA TH TB_prev TB_next : Table) (p : Block.Priv) (b : Fin p.log → Bool) :
    planeZ shdP_U (Block.rowLog P .out)
        ((blkU1CmData P hlc hep TA TH TB_prev TB_next).rows .out)
        ((blkU1CmData P hlc hep TA TH TB_prev TB_next).Q .out)
        ((blkU1CmData P hlc hep TA TH TB_prev TB_next).X .out) p b
      = planeZ shdP_U 14 38 0 (tabMat 38 14 TB_next.rows) p b :=
  planeZ_lc_cast_u1 (blkRowLog_eq P hlc hep .out) (tabMat 38 14 TB_next.rows) p b

/-! ### Exact `aPl` and `hPl` evaluators on `blkU1CmData` -/

section ConcretePlaneAccessorsU1

variable {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
variable (P : BlockParams) (hlc : P.logCols = 14) (hep : P.endpointLogN = 14)
variable (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (bga : Fp2 × Fp2 × Fp2) (TB_prev TB_next : Table)

local notation "DS" => blkU1CmData P hlc hep (blkU1TA w rnd) (blkU1TH w rnd bga) TB_prev TB_next

theorem blkU1_aPl_T0 (b : Fin 7 → Bool) :
    aPl shdP_U P DS (offU1 0) 7 b = algebraMap GF shdP_K (w.E.dA b) := by
  unfold aPl
  rw [aOff_c0, show shdU1ARow 0 = 0 from rfl, planeZ_blkU1CmData_a,
    planeZ_single_eq 2504 14 0 7 .a (by norm_num) (tabMat 2504 14 (blkU1TA w rnd).rows) b,
    tabMat_blkU1TA]
  have hb := msbIndex_lt 7 b
  have hmod : msbIndex 7 b % 2 ^ 14 = msbIndex 7 b := by omega
  unfold blkU1TAData; dsimp only
  rw [ite_eq_left (by omega), ite_eq_left (by omega), Fp.toGF_ofGF]
  exact congrArg (fun f : Fin 7 → Bool => algebraMap GF shdP_K (w.E.dA f))
    ((congrArg (msbBits 7) hmod).trans (msbBits_msbIndex 7 b))

theorem blkU1_aPl_T1 (b : Fin 7 → Bool) :
    aPl shdP_U P DS (offU1 1) 7 b = algebraMap GF shdP_K (w.E.dsqA b) := by
  unfold aPl
  rw [aOff_c0, show shdU1ARow 1 = 1 from rfl, planeZ_blkU1CmData_a,
    planeZ_single_eq 2504 14 1 7 .a (by norm_num) (tabMat 2504 14 (blkU1TA w rnd).rows) b,
    tabMat_blkU1TA]
  have hb := msbIndex_lt 7 b
  have hmod : msbIndex 7 b % 2 ^ 14 = msbIndex 7 b := by omega
  unfold blkU1TAData; dsimp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), Fp.toGF_ofGF]
  exact congrArg (fun f : Fin 7 → Bool => algebraMap GF shdP_K (w.E.dsqA f))
    ((congrArg (msbBits 7) hmod).trans (msbBits_msbIndex 7 b))

theorem blkU1_aPl_T2 (b : Fin 7 → Bool) :
    aPl shdP_U P DS (offU1 2) 7 b = algebraMap GF shdP_K (w.E.dM b) := by
  unfold aPl
  rw [aOff_c0, show shdU1ARow 2 = 2 from rfl, planeZ_blkU1CmData_a,
    planeZ_single_eq 2504 14 2 7 .a (by norm_num) (tabMat 2504 14 (blkU1TA w rnd).rows) b,
    tabMat_blkU1TA]
  have hb := msbIndex_lt 7 b
  have hmod : msbIndex 7 b % 2 ^ 14 = msbIndex 7 b := by omega
  unfold blkU1TAData; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), Fp.toGF_ofGF]
  exact congrArg (fun f : Fin 7 → Bool => algebraMap GF shdP_K (w.E.dM f))
    ((congrArg (msbBits 7) hmod).trans (msbBits_msbIndex 7 b))

theorem blkU1_aPl_T3 (b : Fin 7 → Bool) :
    aPl shdP_U P DS (offU1 3) 7 b = algebraMap GF shdP_K (w.E.dsqM b) := by
  unfold aPl
  rw [aOff_c0, show shdU1ARow 3 = 3 from rfl, planeZ_blkU1CmData_a,
    planeZ_single_eq 2504 14 3 7 .a (by norm_num) (tabMat 2504 14 (blkU1TA w rnd).rows) b,
    tabMat_blkU1TA]
  have hb := msbIndex_lt 7 b
  have hmod : msbIndex 7 b % 2 ^ 14 = msbIndex 7 b := by omega
  unfold blkU1TAData; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega), Fp.toGF_ofGF]
  exact congrArg (fun f : Fin 7 → Bool => algebraMap GF shdP_K (w.E.dsqM f))
    ((congrArg (msbBits 7) hmod).trans (msbBits_msbIndex 7 b))

theorem blkU1_aPl_MX (b : Fin 12 → Bool) :
    aPl shdP_U P DS (offU1 4) 12 b = algebraMap GF shdP_K (w.E.MX (splitHt c0 b)) := by
  unfold aPl
  rw [aOff_c0, show shdU1ARow 4 = 4 from rfl, planeZ_blkU1CmData_a,
    planeZ_single_eq 2504 14 4 12 .a (by norm_num) (tabMat 2504 14 (blkU1TA w rnd).rows) b,
    tabMat_blkU1TA]
  have hb := msbIndex_lt 12 b
  have hmod : msbIndex 12 b % 2 ^ 14 = msbIndex 12 b := by omega
  unfold blkU1TAData; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), ite_eq_left (by omega), Fp.toGF_ofGF]
  exact congrArg (fun f : Fin 12 → Bool => algebraMap GF shdP_K (w.E.MX (splitHt c0 f)))
    ((congrArg (msbBits 12) hmod).trans (msbBits_msbIndex 12 b))

theorem blkU1_aPl_SUM (b : Fin 12 → Bool) :
    aPl shdP_U P DS (offU1 5) 12 b = algebraMap GF shdP_K (w.E.SUM (splitHt c0 b)) := by
  unfold aPl
  rw [aOff_c0, show shdU1ARow 5 = 5 from rfl, planeZ_blkU1CmData_a,
    planeZ_single_eq 2504 14 5 12 .a (by norm_num) (tabMat 2504 14 (blkU1TA w rnd).rows) b,
    tabMat_blkU1TA]
  have hb := msbIndex_lt 12 b
  have hmod : msbIndex 12 b % 2 ^ 14 = msbIndex 12 b := by omega
  unfold blkU1TAData; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), Fp.toGF_ofGF]
  exact congrArg (fun f : Fin 12 → Bool => algebraMap GF shdP_K (w.E.SUM (splitHt c0 f)))
    ((congrArg (msbBits 12) hmod).trans (msbBits_msbIndex 12 b))

theorem blkU1_aPl_limbA (b : Fin 14 → Bool) :
    aPl shdP_U P DS (offU1 6) 14 b = algebraMap GF shdP_K (w.limbA b) := by
  unfold aPl
  rw [aOff_c0, show shdU1ARow 6 = 6 from rfl, planeZ_blkU1CmData_a,
    planeZ_single_eq 2504 14 6 14 .a (by norm_num) (tabMat 2504 14 (blkU1TA w rnd).rows) b,
    tabMat_blkU1TA]
  have hb := msbIndex_lt 14 b
  have hmod : msbIndex 14 b % 2 ^ 14 = msbIndex 14 b := by omega
  unfold blkU1TAData; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hmod, Fp.toGF_ofGF, msbBits_msbIndex 14 b]

theorem blkU1_aPl_limbM (b : Fin 14 → Bool) :
    aPl shdP_U P DS (offU1 7) 14 b = algebraMap GF shdP_K (w.limbM b) := by
  unfold aPl
  rw [aOff_c0, show shdU1ARow 7 = 7 from rfl, planeZ_blkU1CmData_a,
    planeZ_single_eq 2504 14 7 14 .a (by norm_num) (tabMat 2504 14 (blkU1TA w rnd).rows) b,
    tabMat_blkU1TA]
  have hb := msbIndex_lt 14 b
  have hmod : msbIndex 14 b % 2 ^ 14 = msbIndex 14 b := by omega
  unfold blkU1TAData; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    hmod, Fp.toGF_ofGF, msbBits_msbIndex 14 b]

theorem blkU1_aPl_plLA (i k : Fin 3) (t : Fin 7 → Bool) :
    aPl shdP_U P DS (offU1 6 + (3 * i.val + k.val) * 2 ^ 7) 7 t
      = algebraMap GF shdP_K (w.E.la i k t) := by
  have hi := i.isLt; have hk := k.isLt
  unfold aPl
  rw [aOff_c0, show shdU1ARow 6 = 6 from rfl, show (2 : ℕ) ^ 7 = 128 by norm_num,
    planeZ_blkU1CmData_a,
    planeZ_subrow_eq 2504 14 6 ((3 * i.val + k.val) * 128) 7 .a (by norm_num) (by norm_num) (by omega)
      (tabMat 2504 14 (blkU1TA w rnd).rows) t,
    tabMat_blkU1TA]
  unfold blkU1TAData; dsimp only
  rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_left rfl, Fp.toGF_ofGF, w.hLimbA i k t]

theorem blkU1_aPl_plLM (i k : Fin 3) (t : Fin 7 → Bool) :
    aPl shdP_U P DS (offU1 7 + (3 * i.val + k.val) * 2 ^ 7) 7 t
      = algebraMap GF shdP_K (w.E.lm i k t) := by
  have hi := i.isLt; have hk := k.isLt
  unfold aPl
  rw [aOff_c0, show shdU1ARow 7 = 7 from rfl, show (2 : ℕ) ^ 7 = 128 by norm_num,
    planeZ_blkU1CmData_a,
    planeZ_subrow_eq 2504 14 7 ((3 * i.val + k.val) * 128) 7 .a (by norm_num) (by norm_num) (by omega)
      (tabMat 2504 14 (blkU1TA w rnd).rows) t,
    tabMat_blkU1TA]
  unfold blkU1TAData; dsimp only
  rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_left rfl, Fp.toGF_ofGF, w.hLimbM i k t]

theorem blkU1_aPl_D (q : ℕ) (h1 : 8 ≤ q) (h2 : q < 27) (b : Fin 19 → Bool) :
    aPl shdP_U P DS (offU1 q) 19 b = algebraMap GF shdP_K (blkU1DomPlane w q .D b) := by
  have hrow : shdU1ARow q = 8 + (q - 8) * 32 := by
    unfold shdU1ARow shdU1PlaneDom
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
    rfl
  unfold aPl
  rw [aOff_c0, hrow, planeZ_blkU1CmData_a,
    planeZ_single_eq 2504 14 (8 + (q - 8) * 32) 19 .a (by show 8 + (q - 8) * 32 + 32 ≤ 2504; omega)
      (tabMat 2504 14 (blkU1TA w rnd).rows) b,
    tabMat_blkU1TA]
  have hb := msbIndex_lt 19 b
  unfold blkU1TAData; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Fp.toGF_ofGF]
  have hq : 8 + (8 + (q - 8) * 32 + msbIndex 19 b / 2 ^ 14 - 8) / 32 = q := by omega
  have hidx : (8 + (q - 8) * 32 + msbIndex 19 b / 2 ^ 14 - 8) % 32 * 16384 + msbIndex 19 b % 2 ^ 14
      = msbIndex 19 b := by omega
  exact congrArg (algebraMap GF shdP_K)
    (congrArg₂ (fun q' b' => blkU1DomPlane w q' .D b') hq ((congrArg (msbBits 19) hidx).trans (msbBits_msbIndex 19 b)))

theorem blkU1_aPl_Q (q : ℕ) (h1 : 27 ≤ q) (h2 : q < 33) (b : Fin 19 → Bool) :
    aPl shdP_U P DS (offU1 q) 19 b = algebraMap GF shdP_K (blkU1DomPlane w q .Q b) := by
  have hrow : shdU1ARow q = 616 + (q - 27) * 32 := by
    unfold shdU1ARow shdU1PlaneDom
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left h2]
    rfl
  unfold aPl
  rw [aOff_c0, hrow, planeZ_blkU1CmData_a,
    planeZ_single_eq 2504 14 (616 + (q - 27) * 32) 19 .a (by show 616 + (q - 27) * 32 + 32 ≤ 2504; omega)
      (tabMat 2504 14 (blkU1TA w rnd).rows) b,
    tabMat_blkU1TA]
  have hb := msbIndex_lt 19 b
  unfold blkU1TAData; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Fp.toGF_ofGF]
  have hq : 27 + (616 + (q - 27) * 32 + msbIndex 19 b / 2 ^ 14 - 616) / 32 = q := by omega
  have hidx : (616 + (q - 27) * 32 + msbIndex 19 b / 2 ^ 14 - 616) % 32 * 16384 + msbIndex 19 b % 2 ^ 14
      = msbIndex 19 b := by omega
  exact congrArg (algebraMap GF shdP_K)
    (congrArg₂ (fun q' b' => blkU1DomPlane w q' .Q b') hq ((congrArg (msbBits 19) hidx).trans (msbBits_msbIndex 19 b)))

theorem blkU1_aPl_Kv (q : ℕ) (h1 : 33 ≤ q) (h2 : q < 39) (b : Fin 17 → Bool) :
    aPl shdP_U P DS (offU1 q) 17 b = algebraMap GF shdP_K (blkU1DomPlane w q .Kv b) := by
  have hrow : shdU1ARow q = 808 + (q - 33) * 8 := by
    unfold shdU1ARow shdU1PlaneDom
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
    rfl
  unfold aPl
  rw [aOff_c0, hrow, planeZ_blkU1CmData_a,
    planeZ_single_eq 2504 14 (808 + (q - 33) * 8) 17 .a (by show 808 + (q - 33) * 8 + 8 ≤ 2504; omega)
      (tabMat 2504 14 (blkU1TA w rnd).rows) b,
    tabMat_blkU1TA]
  have hb := msbIndex_lt 17 b
  unfold blkU1TAData; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Fp.toGF_ofGF]
  have hq : 33 + (808 + (q - 33) * 8 + msbIndex 17 b / 2 ^ 14 - 808) / 8 = q := by omega
  have hidx : (808 + (q - 33) * 8 + msbIndex 17 b / 2 ^ 14 - 808) % 8 * 16384 + msbIndex 17 b % 2 ^ 14
      = msbIndex 17 b := by omega
  exact congrArg (algebraMap GF shdP_K)
    (congrArg₂ (fun q' b' => blkU1DomPlane w q' .Kv b') hq ((congrArg (msbBits 17) hidx).trans (msbBits_msbIndex 17 b)))

theorem blkU1_aPl_S (q : ℕ) (h1 : 39 ≤ q) (h2 : q < 47) (b : Fin 19 → Bool) :
    aPl shdP_U P DS (offU1 q) 19 b = algebraMap GF shdP_K (blkU1DomPlane w q .S b) := by
  have hrow : shdU1ARow q = 856 + (q - 39) * 32 := by
    unfold shdU1ARow shdU1PlaneDom
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
    rfl
  unfold aPl
  rw [aOff_c0, hrow, planeZ_blkU1CmData_a,
    planeZ_single_eq 2504 14 (856 + (q - 39) * 32) 19 .a (by show 856 + (q - 39) * 32 + 32 ≤ 2504; omega)
      (tabMat 2504 14 (blkU1TA w rnd).rows) b,
    tabMat_blkU1TA]
  have hb := msbIndex_lt 19 b
  unfold blkU1TAData; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Fp.toGF_ofGF]
  have hq : 39 + (856 + (q - 39) * 32 + msbIndex 19 b / 2 ^ 14 - 856) / 32 = q := by omega
  have hidx : (856 + (q - 39) * 32 + msbIndex 19 b / 2 ^ 14 - 856) % 32 * 16384 + msbIndex 19 b % 2 ^ 14
      = msbIndex 19 b := by omega
  exact congrArg (algebraMap GF shdP_K)
    (congrArg₂ (fun q' b' => blkU1DomPlane w q' .S b') hq ((congrArg (msbBits 19) hidx).trans (msbBits_msbIndex 19 b)))

theorem blkU1_aPl_F (q : ℕ) (h1 : 47 ≤ q) (h2 : q < 56) (b : Fin 21 → Bool) :
    aPl shdP_U P DS (offU1 q) 21 b = algebraMap GF shdP_K (blkU1DomPlane w q .F b) := by
  have hrow : shdU1ARow q = 1112 + (q - 47) * 128 := by
    unfold shdU1ARow shdU1PlaneDom
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left h2]
    rfl
  unfold aPl
  rw [aOff_c0, hrow, planeZ_blkU1CmData_a,
    planeZ_single_eq 2504 14 (1112 + (q - 47) * 128) 21 .a (by show 1112 + (q - 47) * 128 + 128 ≤ 2504; omega)
      (tabMat 2504 14 (blkU1TA w rnd).rows) b,
    tabMat_blkU1TA]
  have hb := msbIndex_lt 21 b
  unfold blkU1TAData; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Fp.toGF_ofGF]
  have hq : 47 + (1112 + (q - 47) * 128 + msbIndex 21 b / 2 ^ 14 - 1112) / 128 = q := by omega
  have hidx : (1112 + (q - 47) * 128 + msbIndex 21 b / 2 ^ 14 - 1112) % 128 * 16384 + msbIndex 21 b % 2 ^ 14
      = msbIndex 21 b := by omega
  exact congrArg (algebraMap GF shdP_K)
    (congrArg₂ (fun q' b' => blkU1DomPlane w q' .F b') hq ((congrArg (msbBits 21) hidx).trans (msbBits_msbIndex 21 b)))

theorem blkU1_multTabU1_eq (k : Fin 16) (b : Fin 14 → Bool) :
    multTabU1 shdP_U P DS k.val b = (blkU1Mult w (k, b) : shdP_K) := by
  have hk := k.isLt
  have hrow : shdU1ARow (56 + k.val) = 2264 + k.val := by
    unfold shdU1ARow shdU1PlaneDom
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    show 2264 + (56 + k.val - 56) * 1 = 2264 + k.val; omega
  unfold multTabU1 aPl
  rw [aOff_c0, hrow, planeZ_blkU1CmData_a,
    planeZ_single_eq 2504 14 (2264 + k.val) 14 .a (by show 2264 + k.val + 1 ≤ 2504; omega)
      (tabMat 2504 14 (blkU1TA w rnd).rows) b,
    tabMat_blkU1TA]
  have hb := msbIndex_lt 14 b
  have hdiv : msbIndex 14 b / 2 ^ 14 = 0 := Nat.div_eq_of_lt hb
  have hmod : msbIndex 14 b % 2 ^ 14 = msbIndex 14 b := Nat.mod_eq_of_lt hb
  unfold blkU1TAData; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), dite_eq_left (by omega), Fp.toGF_ofGF, map_natCast]
  unfold blkU1MultTab; dsimp only
  rw [show (⟨2264 + k.val + msbIndex 14 b / 2 ^ 14 - 2264, by omega⟩ : Fin 16) = k from
      Fin.ext (by dsimp only; omega),
    hmod, msbBits_msbIndex 14 b]

/-- Unified `A`-plane evaluator for all 6 W16U1 lookup domains `d : LkDomU1`. -/
theorem blkU1_aPl_dom (d : LkDomU1) (q : ℕ) (h1 : shdU1DomStart d.dom ≤ q) (h2 : q < shdU1DomEnd d.dom)
    (b : Fin d.log → Bool) :
    aPl shdP_U P DS (offU1 q) d.log b = algebraMap GF shdP_K (blkU1DomPlane w q d b) := by
  cases d with
  | L =>
    change 6 ≤ q at h1; change q < 8 at h2
    have hcases : q = 6 ∨ q = 7 := by omega
    rcases hcases with rfl | rfl
    · exact blkU1_aPl_limbA P hlc hep w rnd bga TB_prev TB_next b
    · exact blkU1_aPl_limbM P hlc hep w rnd bga TB_prev TB_next b
  | D => exact blkU1_aPl_D P hlc hep w rnd bga TB_prev TB_next q h1 h2 b
  | Q => exact blkU1_aPl_Q P hlc hep w rnd bga TB_prev TB_next q h1 h2 b
  | Kv => exact blkU1_aPl_Kv P hlc hep w rnd bga TB_prev TB_next q h1 h2 b
  | S => exact blkU1_aPl_S P hlc hep w rnd bga TB_prev TB_next q h1 h2 b
  | F => exact blkU1_aPl_F P hlc hep w rnd bga TB_prev TB_next q h1 h2 b

/-- **Universal `H`-plane evaluator** covering all 44 W16U1 `H` planes (`hp < 44`), including `H_U` (`hp = 43`). -/
theorem blkU1_hPl_eq (hp : ℕ) (hhp : hp < 44) {log : ℕ} (hlog : log = shdU1HLog hp) (b : Fin log → Bool) :
    hPl shdP_U P DS (hOffU1 hp).1 (hOffU1 hp).2 log b
      = blkU1HValK w rnd bga hp (msbIndex log b) := by
  subst hlog
  have hge := shdU1HLog_ge14 hp
  have hpow : 2 ^ shdU1HLog hp / 2 ^ 14 = shdU1HRowsHalf hp := by
    rw [shdU1HRowsHalf_eq_pow]
    have hsplit : 2 ^ shdU1HLog hp = 2 ^ (shdU1HLog hp - 14) * 2 ^ 14 := by
      rw [← pow_add, show shdU1HLog hp - 14 + 14 = shdU1HLog hp by omega]
    rw [hsplit, Nat.mul_div_cancel _ (Nat.two_pow_pos 14)]
  have hpos : 1 ≤ shdU1HRowsHalf hp := by
    rw [shdU1HRowsHalf_eq_pow]; exact Nat.one_le_two_pow
  have hmax : max 1 (2 ^ shdU1HLog hp / 2 ^ 14) = shdU1HRowsHalf hp := by
    rw [hpow, max_eq_right hpos]
  have hbd := shdU1HReRow_bounds hp hhp
  have hre : shdU1HReRow hp + max 1 (2 ^ shdU1HLog hp / 2 ^ 14) ≤ 2606 := by omega
  have him : shdU1HReRow hp + shdU1HRowsHalf hp + max 1 (2 ^ shdU1HLog hp / 2 ^ 14) ≤ 2606 := by omega
  unfold hPl
  rw [hOff_c0, planeZ_blkU1CmData_h]
  dsimp only
  rw [planeZ_pair_eq 2606 14 (shdU1HReRow hp) (shdU1HReRow hp + shdU1HRowsHalf hp) (shdU1HLog hp) .h hge hre him
      (tabMat 2606 14 (blkU1TH w rnd bga).rows) b,
    tabMat_blkU1TH, tabMat_blkU1TH]
  have hdr : msbIndex (shdU1HLog hp) b / 2 ^ 14 < shdU1HRowsHalf hp := by
    have h := msbIndex_div_lt 14 (shdU1HLog hp) b; rwa [hmax] at h
  obtain ⟨hreLt, hreDec⟩ := shdU1HRowDecode_re hp (msbIndex (shdU1HLog hp) b / 2 ^ 14) hhp hdr
  obtain ⟨himLt, himDec⟩ := shdU1HRowDecode_im hp (msbIndex (shdU1HLog hp) b / 2 ^ 14) hhp hdr
  unfold blkU1THData; dsimp only
  rw [ite_eq_left hreLt, ite_eq_left himLt, hreDec, himDec]
  dsimp only
  rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
  have hflat : msbIndex (shdU1HLog hp) b / 2 ^ 14 * 16384 + msbIndex (shdU1HLog hp) b % 2 ^ 14
      = msbIndex (shdU1HLog hp) b := by
    rw [show (2 : ℕ) ^ 14 = 16384 by norm_num, Nat.mul_comm, Nat.div_add_mod]
  rw [hflat]
  exact toK_ofK shdP_U shdP_hbij _

theorem blkU1_hPl_pair (d : LkDomU1) (j : Fin d.np) (b : Fin d.log → Bool) :
    hPl shdP_U P DS (hOffU1 (d.fh + j.val)).1 (hOffU1 (d.fh + j.val)).2 d.log b
      = blkInvK bga (blkU1LkAtGF w d (2 * j.val) b) + blkInvK bga (blkU1LkAtGF w d (2 * j.val + 1) b) := by
  have hj := j.isLt
  cases d with
  | L =>
    have hj0 : j.val = 0 := by change j.val < 1 at hj; omega
    rw [blkU1_hPl_eq P hlc hep w rnd bga TB_prev TB_next (LkDomU1.L.fh + j.val) (by show 0 + j.val < 44; omega)
      (by unfold shdU1HLog shdU1HDom; rw [ite_eq_left (by show 0 + j.val < 1; omega)]; rfl) b]
    unfold blkU1HValK
    rw [ite_eq_left (by show 0 + j.val < 1; omega)]
    dsimp only
    have hb : msbBits 14 (msbIndex LkDomU1.L.log b) = b := msbBits_msbIndex 14 b
    rw [hb, hj0, Nat.mul_zero, Nat.zero_add]
  | D =>
    change j.val < 9 at hj
    rw [blkU1_hPl_eq P hlc hep w rnd bga TB_prev TB_next (LkDomU1.D.fh + j.val) (by show 1 + j.val < 44; omega)
      (by unfold shdU1HLog shdU1HDom; rw [ite_eq_right (by show ¬ (1 + j.val < 1); omega),
            ite_eq_left (by show 1 + j.val < 11; omega)]; rfl) b]
    unfold blkU1HValK
    rw [ite_eq_right (by show ¬ (1 + j.val < 1); omega), ite_eq_left (by show 1 + j.val < 10; omega)]
    dsimp only
    have hb : msbBits 19 (msbIndex LkDomU1.D.log b) = b := msbBits_msbIndex 19 b
    rw [hb, show LkDomU1.D.fh + j.val - 1 = j.val by show 1 + j.val - 1 = j.val; omega]
  | Q =>
    change j.val < 3 at hj
    rw [blkU1_hPl_eq P hlc hep w rnd bga TB_prev TB_next (LkDomU1.Q.fh + j.val) (by show 11 + j.val < 44; omega)
      (by unfold shdU1HLog shdU1HDom; rw [ite_eq_right (by show ¬ (11 + j.val < 1); omega),
            ite_eq_right (by show ¬ (11 + j.val < 11); omega),
            ite_eq_left (by show 11 + j.val < 14; omega)]; rfl) b]
    unfold blkU1HValK
    rw [ite_eq_right (by show ¬ (11 + j.val < 1); omega), ite_eq_right (by show ¬ (11 + j.val < 10); omega),
      ite_eq_right (by show ¬ (11 + j.val = 10); omega), ite_eq_left (by show 11 + j.val < 14; omega)]
    dsimp only
    have hb : msbBits 19 (msbIndex LkDomU1.Q.log b) = b := msbBits_msbIndex 19 b
    rw [hb, show LkDomU1.Q.fh + j.val - 11 = j.val by show 11 + j.val - 11 = j.val; omega]
  | Kv =>
    change j.val < 3 at hj
    rw [blkU1_hPl_eq P hlc hep w rnd bga TB_prev TB_next (LkDomU1.Kv.fh + j.val) (by show 14 + j.val < 44; omega)
      (by unfold shdU1HLog shdU1HDom; rw [ite_eq_right (by show ¬ (14 + j.val < 1); omega),
            ite_eq_right (by show ¬ (14 + j.val < 11); omega),
            ite_eq_right (by show ¬ (14 + j.val < 14); omega),
            ite_eq_left (by show 14 + j.val < 17; omega)]; rfl) b]
    unfold blkU1HValK
    rw [ite_eq_right (by show ¬ (14 + j.val < 1); omega), ite_eq_right (by show ¬ (14 + j.val < 10); omega),
      ite_eq_right (by show ¬ (14 + j.val = 10); omega), ite_eq_right (by show ¬ (14 + j.val < 14); omega),
      ite_eq_left (by show 14 + j.val < 17; omega)]
    dsimp only
    have hb : msbBits 17 (msbIndex LkDomU1.Kv.log b) = b := msbBits_msbIndex 17 b
    rw [hb, show LkDomU1.Kv.fh + j.val - 14 = j.val by show 14 + j.val - 14 = j.val; omega]
  | S =>
    change j.val < 3 at hj
    rw [blkU1_hPl_eq P hlc hep w rnd bga TB_prev TB_next (LkDomU1.S.fh + j.val) (by show 17 + j.val < 44; omega)
      (by unfold shdU1HLog shdU1HDom; rw [ite_eq_right (by show ¬ (17 + j.val < 1); omega),
            ite_eq_right (by show ¬ (17 + j.val < 11); omega),
            ite_eq_right (by show ¬ (17 + j.val < 14); omega),
            ite_eq_right (by show ¬ (17 + j.val < 17); omega),
            ite_eq_left (by show 17 + j.val < 22; omega)]; rfl) b]
    unfold blkU1HValK
    rw [ite_eq_right (by show ¬ (17 + j.val < 1); omega), ite_eq_right (by show ¬ (17 + j.val < 10); omega),
      ite_eq_right (by show ¬ (17 + j.val = 10); omega), ite_eq_right (by show ¬ (17 + j.val < 14); omega),
      ite_eq_right (by show ¬ (17 + j.val < 17); omega), ite_eq_left (by show 17 + j.val < 20; omega)]
    dsimp only
    have hb : msbBits 19 (msbIndex LkDomU1.S.log b) = b := msbBits_msbIndex 19 b
    rw [hb, show LkDomU1.S.fh + j.val - 17 = j.val by show 17 + j.val - 17 = j.val; omega]
  | F =>
    change j.val < 3 at hj
    rw [blkU1_hPl_eq P hlc hep w rnd bga TB_prev TB_next (LkDomU1.F.fh + j.val) (by show 22 + j.val < 44; omega)
      (by unfold shdU1HLog shdU1HDom; rw [ite_eq_right (by show ¬ (22 + j.val < 1); omega),
            ite_eq_right (by show ¬ (22 + j.val < 11); omega),
            ite_eq_right (by show ¬ (22 + j.val < 14); omega),
            ite_eq_right (by show ¬ (22 + j.val < 17); omega),
            ite_eq_right (by show ¬ (22 + j.val < 22); omega),
            ite_eq_left (by show 22 + j.val < 27; omega)]; rfl) b]
    unfold blkU1HValK
    rw [ite_eq_right (by show ¬ (22 + j.val < 1); omega), ite_eq_right (by show ¬ (22 + j.val < 10); omega),
      ite_eq_right (by show ¬ (22 + j.val = 10); omega), ite_eq_right (by show ¬ (22 + j.val < 14); omega),
      ite_eq_right (by show ¬ (22 + j.val < 17); omega), ite_eq_right (by show ¬ (22 + j.val < 20); omega),
      ite_eq_right (by show ¬ (22 + j.val = 20); omega), ite_eq_right (by show ¬ (22 + j.val = 21); omega),
      ite_eq_left (by show 22 + j.val < 25; omega)]
    dsimp only
    have hb : msbBits 21 (msbIndex LkDomU1.F.log b) = b := msbBits_msbIndex 21 b
    rw [hb, show LkDomU1.F.fh + j.val - 22 = j.val by show 22 + j.val - 22 = j.val; omega]

theorem blkU1_hPl_sg (s : SgKindU1) (b : Fin s.log → Bool) :
    hPl shdP_U P DS (hOffU1 s.hp).1 (hOffU1 s.hp).2 s.log b
      = blkInvK bga (blkU1SgTupGF w s b) := by
  cases s with
  | D =>
    rw [show SgKindU1.D.hp = 10 from rfl,
      blkU1_hPl_eq P hlc hep w rnd bga TB_prev TB_next 10 (by norm_num) (log := SgKindU1.D.log) rfl b]
    unfold blkU1HValK
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
    have hb : msbBits 19 (msbIndex SgKindU1.D.log b) = b := msbBits_msbIndex 19 b
    rw [hb]
  | S =>
    rw [show SgKindU1.S.hp = 20 from rfl,
      blkU1_hPl_eq P hlc hep w rnd bga TB_prev TB_next 20 (by norm_num) (log := SgKindU1.S.log) rfl b]
    unfold blkU1HValK
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
    have hb : msbBits 19 (msbIndex SgKindU1.S.log b) = b := msbBits_msbIndex 19 b
    rw [hb]
  | F =>
    rw [show SgKindU1.F.hp = 25 from rfl,
      blkU1_hPl_eq P hlc hep w rnd bga TB_prev TB_next 25 (by norm_num) (log := SgKindU1.F.log) rfl b]
    unfold blkU1HValK
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
    have hb : msbBits 21 (msbIndex SgKindU1.F.log b) = b := msbBits_msbIndex 21 b
    rw [hb]
  | Exp =>
    rw [show SgKindU1.Exp.hp = 21 from rfl,
      blkU1_hPl_eq P hlc hep w rnd bga TB_prev TB_next 21 (by norm_num) (log := SgKindU1.Exp.log) rfl b]
    unfold blkU1HValK
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_left rfl]
    have hb : msbBits 19 (msbIndex SgKindU1.Exp.log b) = b := msbBits_msbIndex 19 b
    rw [hb]
  | Act =>
    rw [show SgKindU1.Act.hp = 26 from rfl,
      blkU1_hPl_eq P hlc hep w rnd bga TB_prev TB_next 26 (by norm_num) (log := SgKindU1.Act.log) rfl b]
    unfold blkU1HValK
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_left rfl]
    have hb : msbBits 21 (msbIndex SgKindU1.Act.log b) = b := msbBits_msbIndex 21 b
    rw [hb]

theorem blkU1_helpTabU1_eq (k : Fin 16) (b : Fin 14 → Bool) :
    helpTabU1 shdP_U P DS k.val b
      = (blkU1Mult w (k, b) : shdP_K) * blkInvK bga (tabTupEU1 Pb.exp Pb.act Ly.nG k.val (msbIndex 14 b)) := by
  unfold helpTabU1
  have hk := k.isLt
  rw [blkU1_hPl_eq P hlc hep w rnd bga TB_prev TB_next (27 + k.val) (by omega)
    (by unfold shdU1HLog shdU1HDom; rw [ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]; rfl) b]
  unfold blkU1HValK
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left (by omega), msbBits_msbIndex 14 b]
  rw [show (⟨27 + k.val - 27, by omega⟩ : Fin 16) = k from Fin.ext (by dsimp only; omega),
    show 27 + k.val - 27 = k.val by omega]

theorem blkU1_hPl_hU (b : Fin 14 → Bool) :
    hPl shdP_U P DS (hOffU1 43).1 (hOffU1 43).2 14 b
      = algebraMap GF shdP_K (blkU1HUVal rnd ⟨msbIndex 14 b, msbIndex_lt 14 b⟩).1
        + shdP_U * algebraMap GF shdP_K (blkU1HUVal rnd ⟨msbIndex 14 b, msbIndex_lt 14 b⟩).2 := by
  rw [blkU1_hPl_eq P hlc hep w rnd bga TB_prev TB_next 43 (by norm_num) (log := 14) rfl b]
  unfold blkU1HValK
  rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    dite_eq_right (by norm_num), ite_eq_left rfl]
  dsimp only
  have hm : (⟨msbIndex 14 b % 16384, Nat.mod_lt _ (by norm_num)⟩ : Fin 16384)
      = ⟨msbIndex 14 b, msbIndex_lt 14 b⟩ := Fin.ext (Nat.mod_eq_of_lt (msbIndex_lt 14 b))
  rw [hm]

/-! ### `xtU1` extraction bridge (`blkU1_xtU1_eq_trimE`, `blkU1_xtU1_eq_E`, `blkU1_xtU1_hRels`)
and `blkU1_AlkU1_eq_blkU1LkTup` -/

private theorem plD_blkU1 (q : ℕ) (h1 : 8 ≤ q) (h2 : q < 27) (x : CtU1 × CwU1) :
    plD shdP_U c0 P DS (offU1 q) x = blkU1DomPlane w q .D (Fin.append x.1 x.2) := by
  unfold plD
  exact (congrArg (piB shdP_K) (blkU1_aPl_D P hlc hep w rnd bga TB_prev TB_next q h1 h2 (Fin.append x.1 x.2))).trans
    (piB_alg _)

private theorem plQ_blkU1 (q : ℕ) (h1 : 27 ≤ q) (h2 : q < 33) (x : CtU1 × ((CgU1 × CjU1) × CdU1)) :
    plQ shdP_U c0 P DS (offU1 q) x = blkU1DomPlane w q .Q (Fin.append x.1 (Fin.append (Fin.append x.2.1.1 x.2.1.2) x.2.2)) := by
  unfold plQ
  exact (congrArg (piB shdP_K)
    (blkU1_aPl_Q P hlc hep w rnd bga TB_prev TB_next q h1 h2
      (Fin.append x.1 (Fin.append (Fin.append x.2.1.1 x.2.1.2) x.2.2)))).trans (piB_alg _)

private theorem plK_blkU1 (q : ℕ) (h1 : 33 ≤ q) (h2 : q < 39) (x : CtU1 × (CgU1 × CdU1)) :
    Exec.Block.Join.R13H.plK shdP_U c0 P DS (offU1 q) x = blkU1DomPlane w q .Kv (Fin.append x.1 (Fin.append x.2.1 x.2.2)) := by
  unfold Exec.Block.Join.R13H.plK
  exact (congrArg (piB shdP_K)
    (blkU1_aPl_Kv P hlc hep w rnd bga TB_prev TB_next q h1 h2
      (Fin.append x.1 (Fin.append x.2.1 x.2.2)))).trans (piB_alg _)

private theorem plS_blkU1 (q : ℕ) (h1 : 39 ≤ q) (h2 : q < 47) (x : (CgU1 × CjU1) × CtU1 × CtU1) :
    plS shdP_U c0 P DS (offU1 q) x = blkU1DomPlane w q .S (Fin.append (Fin.append x.1.1 x.1.2) (Fin.append x.2.1 x.2.2)) := by
  unfold plS
  exact (congrArg (piB shdP_K)
    (blkU1_aPl_S P hlc hep w rnd bga TB_prev TB_next q h1 h2
      (Fin.append (Fin.append x.1.1 x.1.2) (Fin.append x.2.1 x.2.2)))).trans (piB_alg _)

private theorem plF_blkU1 (q : ℕ) (h1 : 47 ≤ q) (h2 : q < 56) (x : CtU1 × CfU1) :
    plF shdP_U c0 P DS (offU1 q) x = blkU1DomPlane w q .F (Fin.append x.1 x.2) := by
  unfold plF
  exact (congrArg (piB shdP_K) (blkU1_aPl_F P hlc hep w rnd bga TB_prev TB_next q h1 h2 (Fin.append x.1 x.2))).trans
    (piB_alg _)

/-- Predicate asserting that all 10 single-limb (`bits ≤ 16`) remainders in `W16Data` have `.hi = 0`
(automatically satisfied by `mkRemU1` inside `blkU1Witness_of_spec`). -/
def BlkU1SingleHiZero (E : W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) : Prop :=
  E.rq.hi = (fun _ => 0) ∧ E.rqr.hi = (fun _ => 0) ∧ E.ro.hi = (fun _ => 0)
    ∧ E.rk.hi = (fun _ => 0) ∧ E.rkr.hi = (fun _ => 0) ∧ E.rv.hi = (fun _ => 0)
    ∧ E.sr.hi = (fun _ => 0) ∧ E.sg.hi = (fun _ => 0) ∧ E.ru.hi = (fun _ => 0) ∧ E.rh.hi = (fun _ => 0)

/-- Trim the 10 unused `.hi` fields of single-limb (`bits ≤ 16`) remainders in `W16Data` to `0`,
matching `xtU1`'s `remR pl [off]` construction identically. -/
def blkU1TrimE (E : W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) : W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1 :=
  { E with
    rq := ⟨E.rq.lo, fun _ => 0⟩,
    rqr := ⟨E.rqr.lo, fun _ => 0⟩,
    ro := ⟨E.ro.lo, fun _ => 0⟩,
    rk := ⟨E.rk.lo, fun _ => 0⟩,
    rkr := ⟨E.rkr.lo, fun _ => 0⟩,
    rv := ⟨E.rv.lo, fun _ => 0⟩,
    sr := ⟨E.sr.lo, fun _ => 0⟩,
    sg := ⟨E.sg.lo, fun _ => 0⟩,
    ru := ⟨E.ru.lo, fun _ => 0⟩,
    rh := ⟨E.rh.lo, fun _ => 0⟩ }

theorem blkU1TrimE_eq_self (E : W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (hhi : BlkU1SingleHiZero E) :
    blkU1TrimE E = E := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hhi
  cases E with
  | mk dA dsqA dM dsqM la lm X Y AO X1 YM Z X2 nr ns mr ms rao rd
      Q QR O rq rqr ro K KR V rk rkr rv S8 ZSEL E_s PP rs sr sg MX SUM G A U H Htop rg ru rh =>
    dsimp only [blkU1TrimE] at *
    cases rq; cases rqr; cases ro; cases rk; cases rkr; cases rv; cases sr; cases sg; cases ru; cases rh
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; subst h9; subst h10
    rfl

private theorem remP_ext {C : Type} {r₁ r₂ : RemP C} (hlo : r₁.lo = r₂.lo) (hhi : r₁.hi = r₂.hi) : r₁ = r₂ := by
  cases r₁; cases r₂; simp only at hlo hhi; subst hlo; subst hhi; rfl

/-- **Unconditional witness extraction**: `xtU1` read off `blkU1CmData` equals `blkU1TrimE w.E` on all 48 fields! -/
theorem blkU1_xtU1_eq_trimE : xtU1 shdP_U P DS = blkU1TrimE w.E := by
  have hE : blkU1TrimE w.E =
      { dA := w.E.dA, dsqA := w.E.dsqA, dM := w.E.dM, dsqM := w.E.dsqM, la := w.E.la, lm := w.E.lm,
        X := w.E.X, Y := w.E.Y, AO := w.E.AO, X1 := w.E.X1, YM := w.E.YM, Z := w.E.Z, X2 := w.E.X2,
        nr := w.E.nr, ns := w.E.ns, mr := w.E.mr, ms := w.E.ms, rao := w.E.rao, rd := w.E.rd,
        Q := w.E.Q, QR := w.E.QR, O := w.E.O,
        rq := ⟨w.E.rq.lo, fun _ => 0⟩, rqr := ⟨w.E.rqr.lo, fun _ => 0⟩, ro := ⟨w.E.ro.lo, fun _ => 0⟩,
        K := w.E.K, KR := w.E.KR, V := w.E.V,
        rk := ⟨w.E.rk.lo, fun _ => 0⟩, rkr := ⟨w.E.rkr.lo, fun _ => 0⟩, rv := ⟨w.E.rv.lo, fun _ => 0⟩,
        S8 := w.E.S8, ZSEL := w.E.ZSEL, E := w.E.E, PP := w.E.PP, rs := w.E.rs,
        sr := ⟨w.E.sr.lo, fun _ => 0⟩, sg := ⟨w.E.sg.lo, fun _ => 0⟩,
        MX := w.E.MX, SUM := w.E.SUM,
        G := w.E.G, A := w.E.A, U := w.E.U, H := w.E.H, Htop := w.E.Htop,
        rg := w.E.rg, ru := ⟨w.E.ru.lo, fun _ => 0⟩, rh := ⟨w.E.rh.lo, fun _ => 0⟩ } := rfl
  rw [hE]
  unfold xtU1
  rw [W16Data.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext t; unfold plT; exact (congrArg (piB shdP_K) (blkU1_aPl_T0 P hlc hep w rnd bga TB_prev TB_next t)).trans (piB_alg _)
  · funext t; unfold plT; exact (congrArg (piB shdP_K) (blkU1_aPl_T1 P hlc hep w rnd bga TB_prev TB_next t)).trans (piB_alg _)
  · funext t; unfold plT; exact (congrArg (piB shdP_K) (blkU1_aPl_T2 P hlc hep w rnd bga TB_prev TB_next t)).trans (piB_alg _)
  · funext t; unfold plT; exact (congrArg (piB shdP_K) (blkU1_aPl_T3 P hlc hep w rnd bga TB_prev TB_next t)).trans (piB_alg _)
  · funext i k t; unfold plL; exact (congrArg (piB shdP_K) (blkU1_aPl_plLA P hlc hep w rnd bga TB_prev TB_next i k t)).trans (piB_alg _)
  · funext i k t; unfold plL; exact (congrArg (piB shdP_K) (blkU1_aPl_plLM P hlc hep w rnd bga TB_prev TB_next i k t)).trans (piB_alg _)
  · funext x; rw [plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 8 (by norm_num) (by norm_num)]; exact congrArg w.E.X (splitD_append c0 x)
  · funext x; rw [plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 9 (by norm_num) (by norm_num)]; exact congrArg w.E.Y (splitD_append c0 x)
  · funext x; rw [plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 14 (by norm_num) (by norm_num)]; exact congrArg w.E.AO (splitD_append c0 x)
  · funext x; rw [plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 17 (by norm_num) (by norm_num)]; exact congrArg w.E.X1 (splitD_append c0 x)
  · funext x; rw [plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 18 (by norm_num) (by norm_num)]; exact congrArg w.E.YM (splitD_append c0 x)
  · funext x; rw [plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 23 (by norm_num) (by norm_num)]; exact congrArg w.E.Z (splitD_append c0 x)
  · funext x; rw [plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 26 (by norm_num) (by norm_num)]; exact congrArg w.E.X2 (splitD_append c0 x)
  · exact remP_ext
      (funext fun x => (plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 10 (by norm_num) (by norm_num) x).trans (congrArg w.E.nr.lo (splitD_append c0 x)))
      (funext fun x => (plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 11 (by norm_num) (by norm_num) x).trans (congrArg w.E.nr.hi (splitD_append c0 x)))
  · exact remP_ext
      (funext fun x => (plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 12 (by norm_num) (by norm_num) x).trans (congrArg w.E.ns.lo (splitD_append c0 x)))
      (funext fun x => (plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 13 (by norm_num) (by norm_num) x).trans (congrArg w.E.ns.hi (splitD_append c0 x)))
  · exact remP_ext
      (funext fun x => (plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 19 (by norm_num) (by norm_num) x).trans (congrArg w.E.mr.lo (splitD_append c0 x)))
      (funext fun x => (plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 20 (by norm_num) (by norm_num) x).trans (congrArg w.E.mr.hi (splitD_append c0 x)))
  · exact remP_ext
      (funext fun x => (plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 21 (by norm_num) (by norm_num) x).trans (congrArg w.E.ms.lo (splitD_append c0 x)))
      (funext fun x => (plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 22 (by norm_num) (by norm_num) x).trans (congrArg w.E.ms.hi (splitD_append c0 x)))
  · exact remP_ext
      (funext fun x => (plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 15 (by norm_num) (by norm_num) x).trans (congrArg w.E.rao.lo (splitD_append c0 x)))
      (funext fun x => (plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 16 (by norm_num) (by norm_num) x).trans (congrArg w.E.rao.hi (splitD_append c0 x)))
  · exact remP_ext
      (funext fun x => (plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 24 (by norm_num) (by norm_num) x).trans (congrArg w.E.rd.lo (splitD_append c0 x)))
      (funext fun x => (plD_blkU1 P hlc hep w rnd bga TB_prev TB_next 25 (by norm_num) (by norm_num) x).trans (congrArg w.E.rd.hi (splitD_append c0 x)))
  · funext x; rw [plQ_blkU1 P hlc hep w rnd bga TB_prev TB_next 27 (by norm_num) (by norm_num)]; exact congrArg w.E.Q (splitQ_append c0 x)
  · funext x; rw [plQ_blkU1 P hlc hep w rnd bga TB_prev TB_next 29 (by norm_num) (by norm_num)]; exact congrArg w.E.QR (splitQ_append c0 x)
  · funext x; rw [plQ_blkU1 P hlc hep w rnd bga TB_prev TB_next 31 (by norm_num) (by norm_num)]; exact congrArg w.E.O (splitQ_append c0 x)
  · exact remP_ext
      (funext fun x => (plQ_blkU1 P hlc hep w rnd bga TB_prev TB_next 28 (by norm_num) (by norm_num) x).trans (congrArg w.E.rq.lo (splitQ_append c0 x))) rfl
  · exact remP_ext
      (funext fun x => (plQ_blkU1 P hlc hep w rnd bga TB_prev TB_next 30 (by norm_num) (by norm_num) x).trans (congrArg w.E.rqr.lo (splitQ_append c0 x))) rfl
  · exact remP_ext
      (funext fun x => (plQ_blkU1 P hlc hep w rnd bga TB_prev TB_next 32 (by norm_num) (by norm_num) x).trans (congrArg w.E.ro.lo (splitQ_append c0 x))) rfl
  · funext x; rw [plK_blkU1 P hlc hep w rnd bga TB_prev TB_next 33 (by norm_num) (by norm_num)]; exact congrArg w.E.K (splitK_append c0 x)
  · funext x; rw [plK_blkU1 P hlc hep w rnd bga TB_prev TB_next 37 (by norm_num) (by norm_num)]; exact congrArg w.E.KR (splitK_append c0 x)
  · funext x; rw [plK_blkU1 P hlc hep w rnd bga TB_prev TB_next 35 (by norm_num) (by norm_num)]; exact congrArg w.E.V (splitK_append c0 x)
  · exact remP_ext
      (funext fun x => (plK_blkU1 P hlc hep w rnd bga TB_prev TB_next 34 (by norm_num) (by norm_num) x).trans (congrArg w.E.rk.lo (splitK_append c0 x))) rfl
  · exact remP_ext
      (funext fun x => (plK_blkU1 P hlc hep w rnd bga TB_prev TB_next 38 (by norm_num) (by norm_num) x).trans (congrArg w.E.rkr.lo (splitK_append c0 x))) rfl
  · exact remP_ext
      (funext fun x => (plK_blkU1 P hlc hep w rnd bga TB_prev TB_next 36 (by norm_num) (by norm_num) x).trans (congrArg w.E.rv.lo (splitK_append c0 x))) rfl
  · funext x; rw [plS_blkU1 P hlc hep w rnd bga TB_prev TB_next 39 (by norm_num) (by norm_num)]; exact congrArg w.E.S8 (splitS_append c0 x)
  · funext x; rw [plS_blkU1 P hlc hep w rnd bga TB_prev TB_next 42 (by norm_num) (by norm_num)]; exact congrArg w.E.ZSEL (splitS_append c0 x)
  · funext x; rw [plS_blkU1 P hlc hep w rnd bga TB_prev TB_next 43 (by norm_num) (by norm_num)]; exact congrArg w.E.E (splitS_append c0 x)
  · funext x; rw [plS_blkU1 P hlc hep w rnd bga TB_prev TB_next 44 (by norm_num) (by norm_num)]; exact congrArg w.E.PP (splitS_append c0 x)
  · exact remP_ext
      (funext fun x => (plS_blkU1 P hlc hep w rnd bga TB_prev TB_next 40 (by norm_num) (by norm_num) x).trans (congrArg w.E.rs.lo (splitS_append c0 x)))
      (funext fun x => (plS_blkU1 P hlc hep w rnd bga TB_prev TB_next 41 (by norm_num) (by norm_num) x).trans (congrArg w.E.rs.hi (splitS_append c0 x)))
  · exact remP_ext
      (funext fun x => (plS_blkU1 P hlc hep w rnd bga TB_prev TB_next 45 (by norm_num) (by norm_num) x).trans (congrArg w.E.sr.lo (splitS_append c0 x))) rfl
  · exact remP_ext
      (funext fun x => (plS_blkU1 P hlc hep w rnd bga TB_prev TB_next 46 (by norm_num) (by norm_num) x).trans (congrArg w.E.sg.lo (splitS_append c0 x))) rfl
  · funext x; unfold plH
    exact ((congrArg (piB shdP_K)
      (blkU1_aPl_MX P hlc hep w rnd bga TB_prev TB_next (Fin.append (Fin.append x.1.1 x.1.2) x.2))).trans
      (piB_alg _)).trans (congrArg w.E.MX (splitHt_append c0 x))
  · funext x; unfold plH
    exact ((congrArg (piB shdP_K)
      (blkU1_aPl_SUM P hlc hep w rnd bga TB_prev TB_next (Fin.append (Fin.append x.1.1 x.1.2) x.2))).trans
      (piB_alg _)).trans (congrArg w.E.SUM (splitHt_append c0 x))
  · funext x; rw [plF_blkU1 P hlc hep w rnd bga TB_prev TB_next 47 (by norm_num) (by norm_num)]; exact congrArg w.E.G (splitF_append c0 x)
  · funext x; rw [plF_blkU1 P hlc hep w rnd bga TB_prev TB_next 50 (by norm_num) (by norm_num)]; exact congrArg w.E.A (splitF_append c0 x)
  · funext x; rw [plF_blkU1 P hlc hep w rnd bga TB_prev TB_next 51 (by norm_num) (by norm_num)]; exact congrArg w.E.U (splitF_append c0 x)
  · funext x; rw [plF_blkU1 P hlc hep w rnd bga TB_prev TB_next 53 (by norm_num) (by norm_num)]; exact congrArg w.E.H (splitF_append c0 x)
  · funext x; rw [plF_blkU1 P hlc hep w rnd bga TB_prev TB_next 54 (by norm_num) (by norm_num)]; exact congrArg w.E.Htop (splitF_append c0 x)
  · exact remP_ext
      (funext fun x => (plF_blkU1 P hlc hep w rnd bga TB_prev TB_next 48 (by norm_num) (by norm_num) x).trans (congrArg w.E.rg.lo (splitF_append c0 x)))
      (funext fun x => (plF_blkU1 P hlc hep w rnd bga TB_prev TB_next 49 (by norm_num) (by norm_num) x).trans (congrArg w.E.rg.hi (splitF_append c0 x)))
  · exact remP_ext
      (funext fun x => (plF_blkU1 P hlc hep w rnd bga TB_prev TB_next 52 (by norm_num) (by norm_num) x).trans (congrArg w.E.ru.lo (splitF_append c0 x))) rfl
  · exact remP_ext
      (funext fun x => (plF_blkU1 P hlc hep w rnd bga TB_prev TB_next 55 (by norm_num) (by norm_num) x).trans (congrArg w.E.rh.lo (splitF_append c0 x))) rfl

/-- **Exact witness extraction**: when `BlkU1SingleHiZero w.E`, `xtU1` read off `blkU1CmData` equals `w.E` verbatim! -/
theorem blkU1_xtU1_eq_E (hhi : BlkU1SingleHiZero w.E) : xtU1 shdP_U P DS = w.E :=
  (blkU1_xtU1_eq_trimE P hlc hep w rnd bga TB_prev TB_next).trans (blkU1TrimE_eq_self w.E hhi)

/-- **Unconditional `W16Rels` for `xtU1`**: `xtU1 shdP_U P DS` satisfies `W16Rels` for EVERY `w : BlkU1Witness`
(single-limb remainders enter `W16Rels` only through `remVal b lo hi` with `b ≤ 16`, which ignores `hi`). -/
theorem blkU1_xtU1_hRels :
    W16Rels (shieldShape Ly) Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (xtU1 shdP_U P DS) := by
  rw [blkU1_xtU1_eq_trimE P hlc hep w rnd bga TB_prev TB_next]
  have hP := precR_shieldU1 Ly w.hLy
  have hsq : (shieldShape Ly).sq ≤ 16 := by rw [hP.sq]; show (15 : ℕ) ≤ 16; norm_num
  have hspv : (shieldShape Ly).spv ≤ 16 := by rw [hP.spv]; show (12 : ℕ) ≤ 16; norm_num
  have hsk : (shieldShape Ly).sk ≤ 16 := by rw [hP.sk]; show (15 : ℕ) ≤ 16; norm_num
  have hsv : (shieldShape Ly).sv ≤ 16 := by rw [hP.sv]; show (16 : ℕ) ≤ 16; norm_num
  have hwrho : (shieldShape Ly).wrho ≤ 16 := by rw [hP.wrho]; show (16 : ℕ) ≤ 16; norm_num
  have hsup : (shieldShape Ly).sup ≤ 16 := by rw [hP.sup]; show (12 : ℕ) ≤ 16; norm_num
  have hsprod : (shieldShape Ly).sprod ≤ 16 := by rw [hP.sprod]; show (16 : ℕ) ≤ 16; norm_num
  refine
    { tzc_sq := w.hRels.tzc_sq
      tzc_d := w.hRels.tzc_d
      tzc_a := w.hRels.tzc_a
      tzc_sqm := w.hRels.tzc_sqm
      tzc_dm := w.hRels.tzc_dm
      tzc_am := w.hRels.tzc_am
      ss := w.hRels.ss
      ssm := w.hRels.ssm
      d0 := w.hRels.d0
      d1 := w.hRels.d1
      d2 := w.hRels.d2
      d3 := w.hRels.d3
      d4 := w.hRels.d4
      d5 := w.hRels.d5
      wo := w.hRels.wo
      dmm := w.hRels.dmm
      qrope := fun x => by
        dsimp only [blkU1TrimE]
        have h := w.hRels.qrope x
        rwa [remVal_le16 7 (by norm_num)] at h ⊢
      qmm := fun x => by
        dsimp only [blkU1TrimE]
        have h := w.hRels.qmm x
        rwa [remVal_le16 _ hsq] at h ⊢
      pv := fun x => by
        dsimp only [blkU1TrimE]
        have h := w.hRels.pv x
        rwa [remVal_le16 _ hspv] at h ⊢
      krope := fun x => by
        dsimp only [blkU1TrimE]
        have h := w.hRels.krope x
        rwa [remVal_le16 7 (by norm_num)] at h ⊢
      kmm := fun x => by
        dsimp only [blkU1TrimE]
        have h := w.hRels.kmm x
        rwa [remVal_le16 _ hsk] at h ⊢
      vmm := fun x => by
        dsimp only [blkU1TrimE]
        have h := w.hRels.vmm x
        rwa [remVal_le16 _ hsv] at h ⊢
      s0 := w.hRels.s0
      s1 := w.hRels.s1
      s2 := fun x => by
        dsimp only [blkU1TrimE]
        have h := w.hRels.s2 x
        rwa [remVal_le16 _ hwrho] at h ⊢
      s3 := fun x => by
        dsimp only [blkU1TrimE]
        have h := w.hRels.s3 x
        rwa [remVal_le16 _ hwrho, remVal_le16 _ hwrho] at h ⊢
      rsE := w.hRels.rsE
      rsZ := w.hRels.rsZ
      score := w.hRels.score
      f0 := fun x => by
        dsimp only [blkU1TrimE]
        have h := w.hRels.f0 x
        rwa [remVal_le16 _ hsprod] at h ⊢
      gmm := w.hRels.gmm
      umm := fun x => by
        dsimp only [blkU1TrimE]
        have h := w.hRels.umm x
        rwa [remVal_le16 _ hsup] at h ⊢
      pp_pad := w.hRels.pp_pad
      kr_pad := w.hRels.kr_pad }

private theorem blkU1_lk_term_bounds (d : LkDomU1) (l : LkW) (hl : l ∈ Exec.Block.DefW16.lookupsN c0 d.dom)
    (t : ℕ × ℤ) (ht : t ∈ l.terms) : shdU1DomStart d.dom ≤ t.1 ∧ t.1 < shdU1DomEnd d.dom := by
  have hall : ∀ d' : LkDomU1, ∀ l' ∈ Exec.Block.DefW16.lookupsN c0 d'.dom, ∀ t' ∈ l'.terms,
      shdU1DomStart d'.dom ≤ t'.1 ∧ t'.1 < shdU1DomEnd d'.dom := by
    intro d'; cases d' <;> decide +kernel
  exact hall d l hl t ht

/-- **Exact bridge `AlkU1 = tupK ∘ blkU1LkTup`** on `blkU1CmData`. -/
theorem blkU1_AlkU1_eq_blkU1LkTup (l : BlkU1LkIx) :
    AlkU1 (L := 0) shdP_U P Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (fun _ => DS) [] l
      = tupK (blkU1LkTup w l) := by
  symm
  refine blkU1LkTup_eq_AlkU1 w P DS
    (fun d i hi t ht b => ?_)
    (blkU1_aPl_MX P hlc hep w rnd bga TB_prev TB_next)
    (blkU1_aPl_S P hlc hep w rnd bga TB_prev TB_next 39 (by norm_num) (by norm_num))
    (blkU1_aPl_S P hlc hep w rnd bga TB_prev TB_next 43 (by norm_num) (by norm_num))
    (blkU1_aPl_F P hlc hep w rnd bga TB_prev TB_next 47 (by norm_num) (by norm_num))
    (blkU1_aPl_F P hlc hep w rnd bga TB_prev TB_next 50 (by norm_num) (by norm_num))
    l
  have hmem : (Exec.Block.DefW16.lookupsN c0 d.dom).getD i ⟨[], 0, 0⟩
      ∈ Exec.Block.DefW16.lookupsN c0 d.dom := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  obtain ⟨h1, h2⟩ := blkU1_lk_term_bounds d _ hmem t ht
  exact blkU1_aPl_dom P hlc hep w rnd bga TB_prev TB_next d t.1 h1 h2 b

theorem blkU1_lkAtU1_eq (d : LkDomU1) (i : ℕ) (hi : i < (Exec.Block.DefW16.lookupsN c0 d.dom).length)
    (b : Fin d.log → Bool) :
    lkAtU1 shdP_U P DS d i b = tupK (blkU1LkAtGF w d i b) := by
  have hlen := lkDomU1_len d
  by_cases hlt : i / 2 < d.np
  · by_cases heven : i % 2 = 0
    · have h := blkU1_AlkU1_eq_blkU1LkTup P hlc hep w rnd bga TB_prev TB_next (.inr (.inl ⟨d, ⟨i / 2, hlt⟩, b⟩))
      dsimp only [AlkU1, blkU1LkTup] at h
      rwa [show 2 * (i / 2) = i by omega] at h
    · have h := blkU1_AlkU1_eq_blkU1LkTup P hlc hep w rnd bga TB_prev TB_next (.inr (.inr ⟨d, ⟨i / 2, hlt⟩, b⟩))
      dsimp only [AlkU1, blkU1LkTup] at h
      rwa [show 2 * (i / 2) + 1 = i by omega] at h
  · cases d with
    | L | Q | Kv =>
      simp [LkDomU1.np] at hlen hlt; omega
    | D =>
      have hiEq : i = 18 := by simp [LkDomU1.np] at hlen hlt; omega
      rw [hiEq]
      exact blkU1_AlkU1_eq_blkU1LkTup P hlc hep w rnd bga TB_prev TB_next (.inl ⟨.D, b⟩)
    | S =>
      have hiEq : i = 6 := by simp [LkDomU1.np] at hlen hlt; omega
      rw [hiEq]
      exact blkU1_AlkU1_eq_blkU1LkTup P hlc hep w rnd bga TB_prev TB_next (.inl ⟨.S, b⟩)
    | F =>
      have hiEq : i = 6 := by simp [LkDomU1.np] at hlen hlt; omega
      rw [hiEq]
      exact blkU1_AlkU1_eq_blkU1LkTup P hlc hep w rnd bga TB_prev TB_next (.inl ⟨.F, b⟩)

theorem blkU1_expTupU1_eq (b : Fin 19 → Bool) :
    expTupU1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b
      = tupK (blkU1ExpTupGF w b) :=
  blkU1_AlkU1_eq_blkU1LkTup P hlc hep w rnd bga TB_prev TB_next (.inl ⟨.Exp, b⟩)

theorem blkU1_actTupU1_eq (b : Fin 21 → Bool) :
    actTupU1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b
      = tupK (blkU1ActTupGF w b) :=
  blkU1_AlkU1_eq_blkU1LkTup P hlc hep w rnd bga TB_prev TB_next (.inl ⟨.Act, b⟩)

end ConcretePlaneAccessorsU1

end PlaneEvaluatorsU1

/-! ## 6. Zero-Vanishing Theorems (`xcU1`, `pwcU1`, `SC_LZC`, `SC_TAB`, `SC_ZS`, `SC_IOIN`, `SC_IOOUT`) -/

section HostAndStandaloneVanishingU1

private theorem pair_inv_eq_u1 {a b : shdP_K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a⁻¹ + b⁻¹) * (a * b) = a + b := by
  calc (a⁻¹ + b⁻¹) * (a * b) = (a⁻¹ * a) * b + a * (b⁻¹ * b) := by ring
    _ = 1 * b + a * 1 := by rw [inv_mul_cancel₀ ha, inv_mul_cancel₀ hb]
    _ = a + b := by ring

private theorem lenL_u1 : (Exec.Block.DefW16.lookupsN c0 .L).length = 2 := by decide
private theorem lenD_u1 : (Exec.Block.DefW16.lookupsN c0 .D).length = 19 := by decide
private theorem lenQ_u1 : (Exec.Block.DefW16.lookupsN c0 .Q).length = 6 := by decide
private theorem lenK_u1 : (Exec.Block.DefW16.lookupsN c0 .Kv).length = 6 := by decide
private theorem lenS_u1 : (Exec.Block.DefW16.lookupsN c0 .S).length = 7 := by decide
private theorem lenF_u1 : (Exec.Block.DefW16.lookupsN c0 .F).length = 7 := by decide

private theorem valsXS_u1_getD_3 {S : ZK60.Block.BlockShape} (Pb : BlockPublic S)
    (Lay : Layout.W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (B : Layout.W16Pub S Pb Lay)
    (P : BlockParams) (D : CmData shdP_K P) (b : Fin 19 → Bool) :
    (Exec.Block.Join.W16U1.Szc.valsXS_u1 shdP_U P D Pb Lay B b).getD 3 0
      = algebraMap GF shdP_K (B.mask (splitS c0 b)) := rfl

private theorem valsXS_u1_getD_4 {S : ZK60.Block.BlockShape} (Pb : BlockPublic S)
    (Lay : Layout.W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (B : Layout.W16Pub S Pb Lay)
    (P : BlockParams) (D : CmData shdP_K P) (b : Fin 19 → Bool) :
    (Exec.Block.Join.W16U1.Szc.valsXS_u1 shdP_U P D Pb Lay B b).getD 4 0
      = aPl shdP_U P D (offU1 39) 19 b := rfl

private theorem valsXS_u1_getD_8 {S : ZK60.Block.BlockShape} (Pb : BlockPublic S)
    (Lay : Layout.W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (B : Layout.W16Pub S Pb Lay)
    (P : BlockParams) (D : CmData shdP_K P) (b : Fin 19 → Bool) :
    (Exec.Block.Join.W16U1.Szc.valsXS_u1 shdP_U P D Pb Lay B b).getD 8 0
      = aPl shdP_U P D (offU1 43) 19 b := rfl

private theorem valsXS_u1_getD_12 {S : ZK60.Block.BlockShape} (Pb : BlockPublic S)
    (Lay : Layout.W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (B : Layout.W16Pub S Pb Lay)
    (P : BlockParams) (D : CmData shdP_K P) (b : Fin 19 → Bool) :
    (Exec.Block.Join.W16U1.Szc.valsXS_u1 shdP_U P D Pb Lay B b).getD 12 0
      = aPl shdP_U P D (offU1 4) 12 (hd12 b) := rfl

private theorem valsXS_u1_getD_18 {S : ZK60.Block.BlockShape} (Pb : BlockPublic S)
    (Lay : Layout.W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (B : Layout.W16Pub S Pb Lay)
    (P : BlockParams) (D : CmData shdP_K P) (b : Fin 19 → Bool) :
    (Exec.Block.Join.W16U1.Szc.valsXS_u1 shdP_U P D Pb Lay B b).getD 18 0
      = hPl shdP_U P D (hOffU1 21).1 (hOffU1 21).2 19 b := rfl

private theorem valsXF_u1_getD_3 {S : ZK60.Block.BlockShape} (Pb : BlockPublic S)
    (Lay : Layout.W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (B : Layout.W16Pub S Pb Lay)
    (P : BlockParams) (D : CmData shdP_K P) (b : Fin 21 → Bool) :
    (Exec.Block.Join.W16U1.Fzc.valsXF_u1 shdP_U P D Pb Lay B b).getD 3 0
      = aPl shdP_U P D (offU1 47) 21 b := rfl

private theorem valsXF_u1_getD_6 {S : ZK60.Block.BlockShape} (Pb : BlockPublic S)
    (Lay : Layout.W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (B : Layout.W16Pub S Pb Lay)
    (P : BlockParams) (D : CmData shdP_K P) (b : Fin 21 → Bool) :
    (Exec.Block.Join.W16U1.Fzc.valsXF_u1 shdP_U P D Pb Lay B b).getD 6 0
      = aPl shdP_U P D (offU1 50) 21 b := rfl

private theorem valsXF_u1_getD_16 {S : ZK60.Block.BlockShape} (Pb : BlockPublic S)
    (Lay : Layout.W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (B : Layout.W16Pub S Pb Lay)
    (P : BlockParams) (D : CmData shdP_K P) (b : Fin 21 → Bool) :
    (Exec.Block.Join.W16U1.Fzc.valsXF_u1 shdP_U P D Pb Lay B b).getD 16 0
      = hPl shdP_U P D (hOffU1 26).1 (hOffU1 26).2 21 b := rfl

private theorem valsXF_u1_getD_17 {S : ZK60.Block.BlockShape} (Pb : BlockPublic S)
    (Lay : Layout.W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (B : Layout.W16Pub S Pb Lay)
    (P : BlockParams) (D : CmData shdP_K P) (b : Fin 21 → Bool) :
    (Exec.Block.Join.W16U1.Fzc.valsXF_u1 shdP_U P D Pb Lay B b).getD 17 0
      = algebraMap GF shdP_K (B.grpCol (splitF c0 b)) := rfl

section ConcreteVanishingU1

variable {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
variable (P : BlockParams) (hlc : P.logCols = 14) (hep : P.endpointLogN = 14)
variable (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (bga : Fp2 × Fp2 × Fp2) (TB_prev TB_next : Table)

local notation "DS" => blkU1CmData P hlc hep (blkU1TA w rnd) (blkU1TH w rnd bga) TB_prev TB_next

private theorem blkU1_pair_eq (d : LkDomU1) (j : Fin d.np) (b : Fin d.log → Bool)
    (hα : bga.2.2.Canon) (hbad : blkU1AlphaBad Ly Pb bga = false)
    (h1 : lkAtU1 shdP_U P DS d (2 * j.val) b = tupK (blkU1LkAtGF w d (2 * j.val) b))
    (h2 : lkAtU1 shdP_U P DS d (2 * j.val + 1) b = tupK (blkU1LkAtGF w d (2 * j.val + 1) b)) :
    hPl shdP_U P DS (hOffU1 (d.fh + j.val)).1 (hOffU1 (d.fh + j.val)).2 d.log b
      * ((bga.2.2.toK shdP_U - fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U)
            (Exec.Block.Join.W16.Look.lkTupP (plAU1 shdP_U P DS d.log b)
              ((Exec.Block.DefW16.lookupsN c0 d.dom).getD (2 * j.val) ⟨[], 0, 0⟩)))
        * (bga.2.2.toK shdP_U - fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U)
            (Exec.Block.Join.W16.Look.lkTupP (plAU1 shdP_U P DS d.log b)
              ((Exec.Block.DefW16.lookupsN c0 d.dom).getD (2 * j.val + 1) ⟨[], 0, 0⟩))))
      = (bga.2.2.toK shdP_U - fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U)
            (Exec.Block.Join.W16.Look.lkTupP (plAU1 shdP_U P DS d.log b)
              ((Exec.Block.DefW16.lookupsN c0 d.dom).getD (2 * j.val) ⟨[], 0, 0⟩)))
        + (bga.2.2.toK shdP_U - fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U)
            (Exec.Block.Join.W16.Look.lkTupP (plAU1 shdP_U P DS d.log b)
              ((Exec.Block.DefW16.lookupsN c0 d.dom).getD (2 * j.val + 1) ⟨[], 0, 0⟩))) := by
  have hl1 : Exec.Block.Join.W16.Look.lkTupP (plAU1 shdP_U P DS d.log b)
        ((Exec.Block.DefW16.lookupsN c0 d.dom).getD (2 * j.val) ⟨[], 0, 0⟩)
      = tupK (blkU1LkAtGF w d (2 * j.val) b) := h1
  have hl2 : Exec.Block.Join.W16.Look.lkTupP (plAU1 shdP_U P DS d.log b)
        ((Exec.Block.DefW16.lookupsN c0 d.dom).getD (2 * j.val + 1) ⟨[], 0, 0⟩)
      = tupK (blkU1LkAtGF w d (2 * j.val + 1) b) := h2
  rw [blkU1_hPl_pair P hlc hep w rnd bga TB_prev TB_next d j b, hl1, hl2]
  unfold blkInvK
  exact pair_inv_eq_u1
    (blkU1Lk_denom_ne_zero_of_alphaBad w bga hα hbad (.inr (.inl ⟨d, j, b⟩)))
    (blkU1Lk_denom_ne_zero_of_alphaBad w bga hα hbad (.inr (.inr ⟨d, j, b⟩)))

theorem blkU1_xcTzc_eq_zero {L : ℕ} (Dof : Block.Cuts3 L → Block.RootsO → CmData shdP_K P)
    (cu : Block.Cuts3 L) (rt : Block.RootsO) (κ : ℕ) (b : Fin (tauU1 2) → Bool) :
    xcU1 shdP_U P Dof Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) 2 cu rt bga κ b = 0 := rfl

theorem blkU1_xcDzc_eq_zero (hα : bga.2.2.Canon) (hbad : blkU1AlphaBad Ly Pb bga = false)
    (κ : ℕ) (b : Fin 19 → Bool) :
    Exec.Block.Join.W16U1.Dzc.xcDzcU1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) bga κ b = 0 := by
  unfold Exec.Block.Join.W16U1.Dzc.xcDzcU1
  by_cases hj : κ - 6 < 9
  · let j : Fin LkDomU1.D.np := ⟨κ - 6, hj⟩
    have hjv : j.val = κ - 6 := rfl
    have h1 := blkU1_lkAtU1_eq P hlc hep w rnd bga TB_prev TB_next .D (2 * j.val)
      (by rw [show LkDomU1.D.dom = Dom.D from rfl, lenD_u1]; show 2 * j.val < 19; omega) b
    have h2 := blkU1_lkAtU1_eq P hlc hep w rnd bga TB_prev TB_next .D (2 * j.val + 1)
      (by rw [show LkDomU1.D.dom = Dom.D from rfl, lenD_u1]; show 2 * j.val + 1 < 19; omega) b
    exact host_pair_eq_zero shdP_U bga hα 14 Exec.Block.Join.W16U1.Dzc.shD
      (Exec.Block.DefW16.lookupsN c0 .D) _ (plAU1 shdP_U P DS 19 b) 26 _ j.val
      (by rw [lenD_u1]; omega)
      (lkOK_u1 .D)
      (dzcU1_planes shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b)
      (dzcU1_help shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b j.val (by omega))
      (blkU1_pair_eq P hlc hep w rnd bga TB_prev TB_next .D j b hα hbad h1 h2)
  · by_cases h9 : κ - 6 = 9
    · rw [h9]
      have h1 := blkU1_lkAtU1_eq P hlc hep w rnd bga TB_prev TB_next .D (2 * 9)
        (by rw [show LkDomU1.D.dom = Dom.D from rfl, lenD_u1]; norm_num) b
      have hh := dzcU1_help shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b 9 (by norm_num)
      rw [show (1 : ℕ) + 9 = SgKindU1.D.hp from rfl] at hh
      have hne := blkU1Lk_denom_ne_zero_of_alphaBad w bga hα hbad (.inl ⟨.D, b⟩)
      refine host_single_eq_zero shdP_U bga hα 14 Exec.Block.Join.W16U1.Dzc.shD
        (Exec.Block.DefW16.lookupsN c0 .D) _ (plAU1 shdP_U P DS 19 b) 26 _ 9 lenD_u1
        (lkOK_u1 .D)
        (dzcU1_planes shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b) hh ?_
      have hl1 : Exec.Block.Join.W16.Look.lkTupP (plAU1 shdP_U P DS 19 b)
            ((Exec.Block.DefW16.lookupsN c0 .D).getD (2 * 9) ⟨[], 0, 0⟩)
          = tupK (blkU1LkAtGF w .D (2 * 9) b) := h1
      have hsg := blkU1_hPl_sg P hlc hep w rnd bga TB_prev TB_next .D b
      refine (congrArg₂ (· * ·) hsg
        (congrArg (fun t => bga.2.2.toK shdP_U - fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U) t) hl1)).trans ?_
      unfold blkU1SgTupGF blkInvK
      exact inv_mul_cancel₀ hne
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
      · rfl
      · rw [lkRels_length]
        unfold Exec.Block.Join.W16U1.Dzc.lksX_u1
        rw [List.length_map, List.length_map, Exec.Block.Join.W16U1.Dzc.lks14_u1_length]
        omega

theorem blkU1_xcQzc_eq_zero (hα : bga.2.2.Canon) (hbad : blkU1AlphaBad Ly Pb bga = false)
    (κ : ℕ) (b : Fin 19 → Bool) :
    Exec.Block.Join.W16U1.Qkv.xcQzcU1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) bga κ b = 0 := by
  unfold Exec.Block.Join.W16U1.Qkv.xcQzcU1
  by_cases h0 : κ = 0
  · subst h0; rfl
  · by_cases h4 : κ < 4
    · let j : Fin LkDomU1.Q.np := ⟨κ - 1, by show κ - 1 < 3; omega⟩
      have hjv : j.val = κ - 1 := rfl
      have hκ : κ = j.val + 1 := by omega
      rw [hκ, List.getD_cons_succ]
      have h1 := blkU1_lkAtU1_eq P hlc hep w rnd bga TB_prev TB_next .Q (2 * j.val)
        (by rw [show LkDomU1.Q.dom = Dom.Q from rfl, lenQ_u1]; show 2 * j.val < 6; omega) b
      have h2 := blkU1_lkAtU1_eq P hlc hep w rnd bga TB_prev TB_next .Q (2 * j.val + 1)
        (by rw [show LkDomU1.Q.dom = Dom.Q from rfl, lenQ_u1]; show 2 * j.val + 1 < 6; omega) b
      exact host_pair_eq_zero shdP_U bga hα 15 Exec.Block.Join.W16.Qkv.shQ
        (Exec.Block.DefW16.lookupsN c0 .Q) _ (plAU1 shdP_U P DS 19 b) 12 _ j.val
        (by rw [lenQ_u1]; omega)
        (lkOK_u1 .Q)
        (qzcU1_planes shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b)
        (qzcU1_help shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b j.val j.isLt)
        (blkU1_pair_eq P hlc hep w rnd bga TB_prev TB_next .Q j b hα hbad h1 h2)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
      · rfl
      · simp only [List.length_cons, lkRels_length, Exec.Block.Join.W16U1.Qkv.lksQ_u1_length]
        omega

theorem blkU1_xcKvzc_eq_zero (hα : bga.2.2.Canon) (hbad : blkU1AlphaBad Ly Pb bga = false)
    (κ : ℕ) (b : Fin 17 → Bool) :
    Exec.Block.Join.W16U1.Qkv.xcKvzcU1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) bga κ b = 0 := by
  unfold Exec.Block.Join.W16U1.Qkv.xcKvzcU1
  by_cases h0 : κ = 0
  · subst h0; rfl
  · by_cases h4 : κ < 4
    · let j : Fin LkDomU1.Kv.np := ⟨κ - 1, by show κ - 1 < 3; omega⟩
      have hjv : j.val = κ - 1 := rfl
      have hκ : κ = j.val + 1 := by omega
      rw [hκ, List.getD_cons_succ]
      have h1 := blkU1_lkAtU1_eq P hlc hep w rnd bga TB_prev TB_next .Kv (2 * j.val)
        (by rw [show LkDomU1.Kv.dom = Dom.Kv from rfl, lenK_u1]; show 2 * j.val < 6; omega) b
      have h2 := blkU1_lkAtU1_eq P hlc hep w rnd bga TB_prev TB_next .Kv (2 * j.val + 1)
        (by rw [show LkDomU1.Kv.dom = Dom.Kv from rfl, lenK_u1]; show 2 * j.val + 1 < 6; omega) b
      exact host_pair_eq_zero shdP_U bga hα 16 Exec.Block.Join.W16.Qkv.shK
        (Exec.Block.DefW16.lookupsN c0 .Kv) _ (plAU1 shdP_U P DS 17 b) 12 _ j.val
        (by rw [lenK_u1]; omega)
        (lkOK_u1 .Kv)
        (kvzcU1_planes shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b)
        (kvzcU1_help shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b j.val j.isLt)
        (blkU1_pair_eq P hlc hep w rnd bga TB_prev TB_next .Kv j b hα hbad h1 h2)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
      · rfl
      · simp only [List.length_cons, lkRels_length, Exec.Block.Join.W16U1.Qkv.lksK_u1_length]
        omega

theorem blkU1_xcSzc_eq_zero (hβ : bga.1.Canon) (hα : bga.2.2.Canon)
    (hbad : blkU1AlphaBad Ly Pb bga = false) (κ : ℕ) (b : Fin 19 → Bool) :
    Exec.Block.Join.W16U1.Szc.xcSzcU1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) bga κ b = 0 := by
  have hlenR := lenRelS_u1 shdP_U bga (Exec.Block.Join.W16U1.Szc.valsXS_u1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b)
  by_cases h4 : κ < 4
  · unfold Exec.Block.Join.W16U1.Szc.xcSzcU1
    rw [Exec.Block.Join.R13H.Look.getD_appL _ _ _ _ (by rw [List.length_append, List.length_replicate]; omega),
      Exec.Block.Join.R13H.Look.getD_appL _ _ _ _ (by rw [List.length_replicate]; exact h4),
      List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left h4, Option.getD_some]
  · by_cases h7 : κ < 7
    · let j : Fin LkDomU1.S.np := ⟨κ - 4, by show κ - 4 < 3; omega⟩
      have hjv : j.val = κ - 4 := rfl
      have hκ : κ = 4 + j.val := by omega
      unfold Exec.Block.Join.W16U1.Szc.xcSzcU1
      rw [hκ, Exec.Block.Join.W16.Look.getD_rep4 _ _ j.val (by rw [hlenR]; omega)]
      have h1 := blkU1_lkAtU1_eq P hlc hep w rnd bga TB_prev TB_next .S (2 * j.val)
        (by rw [show LkDomU1.S.dom = Dom.S from rfl, lenS_u1]; show 2 * j.val < 7; omega) b
      have h2 := blkU1_lkAtU1_eq P hlc hep w rnd bga TB_prev TB_next .S (2 * j.val + 1)
        (by rw [show LkDomU1.S.dom = Dom.S from rfl, lenS_u1]; show 2 * j.val + 1 < 7; omega) b
      exact host_pair_eq_zero shdP_U bga hα 17 Exec.Block.Join.W16.Szc.shapedS
        (Exec.Block.DefW16.lookupsN c0 .S) _ (plAU1 shdP_U P DS 19 b) 14 _ j.val
        (by rw [lenS_u1]; omega)
        (lkOK_u1 .S)
        (szcU1_planes shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b)
        (szcU1_help shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b j.val (by omega))
        (blkU1_pair_eq P hlc hep w rnd bga TB_prev TB_next .S j b hα hbad h1 h2)
    · by_cases h7eq : κ = 7
      · unfold Exec.Block.Join.W16U1.Szc.xcSzcU1
        rw [h7eq, show (7 : ℕ) = 4 + 3 by norm_num,
          Exec.Block.Join.W16.Look.getD_rep4 _ _ 3 (by rw [hlenR]; norm_num)]
        have hh := szcU1_help shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b 3 (by norm_num)
        rw [show (17 : ℕ) + 3 = SgKindU1.S.hp from rfl] at hh
        have h1 := blkU1_lkAtU1_eq P hlc hep w rnd bga TB_prev TB_next .S (2 * 3)
          (by rw [show LkDomU1.S.dom = Dom.S from rfl, lenS_u1]; norm_num) b
        have hne := blkU1Lk_denom_ne_zero_of_alphaBad w bga hα hbad (.inl ⟨.S, b⟩)
        refine host_single_eq_zero shdP_U bga hα 17 Exec.Block.Join.W16.Szc.shapedS
          (Exec.Block.DefW16.lookupsN c0 .S) _ (plAU1 shdP_U P DS 19 b) 14 _ 3 lenS_u1
          (lkOK_u1 .S)
          (szcU1_planes shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b) hh ?_
        have hl1 : Exec.Block.Join.W16.Look.lkTupP (plAU1 shdP_U P DS 19 b)
              ((Exec.Block.DefW16.lookupsN c0 .S).getD (2 * 3) ⟨[], 0, 0⟩)
            = tupK (blkU1LkAtGF w .S (2 * 3) b) := h1
        have hsg := blkU1_hPl_sg P hlc hep w rnd bga TB_prev TB_next .S b
        refine (congrArg₂ (· * ·) hsg
          (congrArg (fun t => bga.2.2.toK shdP_U - fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U) t) hl1)).trans ?_
        unfold blkU1SgTupGF blkInvK
        exact inv_mul_cancel₀ hne
      · by_cases h8 : κ = 8
        · unfold Exec.Block.Join.W16U1.Szc.xcSzcU1
          rw [h8, getD_rep8 _ _ hlenR]
          have hamd : (Block.Sym.eval (Block.histOf bga.1 bga.2.1 bga.2.2 []) 17 [] Exec.Block.Join.W16.Szc.amdS).toK shdP_U
              = bga.2.2.toK shdP_U - bga.2.1.toK shdP_U * 129 := by
            show (Fp2.sub bga.2.2 (bga.2.1.mulBase (Fp.new (UInt64.ofNat 129)))).toK shdP_U = _
            rw [Fp2.toK_sub shdP_U _ _ hα (Fp2.canon_mulBase _ _), Fp2.toK_mulBase,
              Fp.new_toGF_ofNat 129 (by norm_num), map_natCast]
            norm_num
          have hnb : (Block.Sym.eval (Block.histOf bga.1 bga.2.1 bga.2.2 []) 17 [] Exec.Block.Join.W16.Szc.nbS).toK shdP_U
              = -bga.1.toK shdP_U := by
            show (Fp2.neg bga.1).toK shdP_U = _
            rw [Fp2.toK_neg shdP_U _ hβ]
          have hb1 : (cstK shdP_U).base (-127) = -127 := by
            rw [Exec.Block.Join.W16.cstK_base shdP_U (-127) (by norm_num) (by norm_num)]
            exact (map_intCast (algebraMap GF shdP_K) (-127)).trans (by norm_num)
          have hb2 : (cstK shdP_U).base 127 = 127 := by
            rw [Exec.Block.Join.W16.cstK_base shdP_U 127 (by norm_num) (by norm_num)]
            exact (map_intCast (algebraMap GF shdP_K) 127).trans (by norm_num)
          have e3 := valsXS_u1_getD_3 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) P DS b
          have e4 := valsXS_u1_getD_4 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) P DS b
          have e8 := valsXS_u1_getD_8 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) P DS b
          have e12 := valsXS_u1_getD_12 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) P DS b
          have e18 := valsXS_u1_getD_18 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) P DS b
          have hsingle : hPl shdP_U P DS (hOffU1 21).1 (hOffU1 21).2 19 b
              * (bga.2.2.toK shdP_U - fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U)
                  (expTupU1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b)) = 1 :=
            (congrArg₂ (· * ·) (blkU1_hPl_sg P hlc hep w rnd bga TB_prev TB_next .Exp b)
              (congrArg (fun t => bga.2.2.toK shdP_U - fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U) t)
                (blkU1_expTupU1_eq P hlc hep w rnd bga TB_prev TB_next b))).trans
              (inv_mul_cancel₀ (blkU1Lk_denom_ne_zero_of_alphaBad w bga hα hbad (.inl ⟨.Exp, b⟩)))
          unfold Exec.Slot.Build.szcExp Exec.Slot.Build.szcDelta
          simp only [Exec.Block.Join.W16U1.Szc.RSzU1, Exec.Block.Join.W16U1.Szc.KSzU1]
          rw [hamd, hnb, hb1, hb2, e3, e4, e8, e12, e18]
          unfold expTupU1 fold at hsingle
          have ht : ((tagExp : ℕ) : shdP_K) = 129 := by norm_num
          rw [ht] at hsingle
          linear_combination hsingle
        · unfold Exec.Block.Join.W16U1.Szc.xcSzcU1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
          · rfl
          · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, hlenR]
            omega

theorem blkU1_xcFzc_eq_zero (hβ : bga.1.Canon) (hα : bga.2.2.Canon)
    (hbad : blkU1AlphaBad Ly Pb bga = false) (κ : ℕ) (b : Fin 21 → Bool) :
    Exec.Block.Join.W16U1.Fzc.xcFzcU1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) bga κ b = 0 := by
  unfold Exec.Block.Join.W16U1.Fzc.xcFzcU1
  by_cases h1 : κ = 1
  · rw [ite_eq_left h1]
    have hamq : (Block.Sym.eval (Block.histOf bga.1 bga.2.1 bga.2.2 []) 18 [] Exec.Block.Join.W16.Fzc.amqS).toK shdP_U
        = bga.2.2.toK shdP_U - 2048 - bga.2.1.toK shdP_U * 134 := by
      show (Fp2.sub (Fp2.sub bga.2.2 (Fp2.fromBase (Fp.fromI64 2048)))
        (bga.2.1.mulBase (Fp.new (UInt64.ofNat 134)))).toK shdP_U = _
      rw [Fp2.toK_sub shdP_U _ _ (Fp2.canon_sub _ _ hα (Fp2.canon_fromBase _ (Exec.Block.Join.W16.Look.fromI64_canon _)))
          (Fp2.canon_mulBase _ _),
        Fp2.toK_sub shdP_U _ _ hα (Fp2.canon_fromBase _ (Exec.Block.Join.W16.Look.fromI64_canon _)), Fp2.toK_fromBase,
        Fp.toGF_fromI64 2048 (by norm_num) (by norm_num), Fp2.toK_mulBase,
        Fp.new_toGF_ofNat 134 (by norm_num), map_natCast, map_intCast]
      norm_num
    have hnb : (Block.Sym.eval (Block.histOf bga.1 bga.2.1 bga.2.2 []) 18 [] Exec.Block.Join.W16.Fzc.nbS).toK shdP_U
        = -bga.1.toK shdP_U := by
      show (Fp2.neg bga.1).toK shdP_U = _
      rw [Fp2.toK_neg shdP_U _ hβ]
    have hnb2 : (Block.Sym.eval (Block.histOf bga.1 bga.2.1 bga.2.2 []) 18 [] Exec.Block.Join.W16.Fzc.nb2S).toK shdP_U
        = -(bga.1.toK shdP_U * bga.1.toK shdP_U) := by
      show (Fp2.neg (Fp2.mul bga.1 bga.1)).toK shdP_U = _
      rw [Fp2.toK_neg shdP_U _ (Fp2.canon_mul _ _), Fp2.toK_mul shdP_U shdP_hU]
    have e3 := valsXF_u1_getD_3 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) P DS b
    have e6 := valsXF_u1_getD_6 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) P DS b
    have e16 := valsXF_u1_getD_16 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) P DS b
    have e17 := valsXF_u1_getD_17 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) P DS b
    have hsingle : hPl shdP_U P DS (hOffU1 26).1 (hOffU1 26).2 21 b
        * (bga.2.2.toK shdP_U - fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U)
            (actTupU1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b)) = 1 :=
      (congrArg₂ (· * ·) (blkU1_hPl_sg P hlc hep w rnd bga TB_prev TB_next .Act b)
        (congrArg (fun t => bga.2.2.toK shdP_U - fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U) t)
          (blkU1_actTupU1_eq P hlc hep w rnd bga TB_prev TB_next b))).trans
        (inv_mul_cancel₀ (blkU1Lk_denom_ne_zero_of_alphaBad w bga hα hbad (.inl ⟨.Act, b⟩)))
    unfold Exec.Slot.Build.fzcAct
    simp only [Exec.Block.Join.W16.Fzc.rrF]
    rw [hamq, hnb, hnb2, e3, e6, e16, e17]
    unfold actTupU1 fold at hsingle
    have ht : ((tagAct : ℕ) : shdP_K) = 134 := by norm_num
    rw [ht] at hsingle
    linear_combination hsingle
  · rw [ite_eq_right h1]
    by_cases hj : κ - 2 < 3
    · let j : Fin LkDomU1.F.np := ⟨κ - 2, hj⟩
      have hjv : j.val = κ - 2 := rfl
      have h1' := blkU1_lkAtU1_eq P hlc hep w rnd bga TB_prev TB_next .F (2 * j.val)
        (by rw [show LkDomU1.F.dom = Dom.F from rfl, lenF_u1]; show 2 * j.val < 7; omega) b
      have h2' := blkU1_lkAtU1_eq P hlc hep w rnd bga TB_prev TB_next .F (2 * j.val + 1)
        (by rw [show LkDomU1.F.dom = Dom.F from rfl, lenF_u1]; show 2 * j.val + 1 < 7; omega) b
      exact host_pair_eq_zero shdP_U bga hα 18 Exec.Block.Join.W16U1.Fzc.shF_u1
        (Exec.Block.DefW16.lookupsN c0 .F) _ (plAU1 shdP_U P DS 21 b) 12 _ j.val
        (by rw [lenF_u1]; omega)
        (lkOK_u1 .F)
        (fzcU1_planes shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b)
        (fzcU1_help shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b j.val (by omega))
        (blkU1_pair_eq P hlc hep w rnd bga TB_prev TB_next .F j b hα hbad h1' h2')
    · by_cases h3 : κ - 2 = 3
      · rw [h3]
        have hh := fzcU1_help shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b 3 (by norm_num)
        rw [show (22 : ℕ) + 3 = SgKindU1.F.hp from rfl] at hh
        have h1' := blkU1_lkAtU1_eq P hlc hep w rnd bga TB_prev TB_next .F (2 * 3)
          (by rw [show LkDomU1.F.dom = Dom.F from rfl, lenF_u1]; norm_num) b
        have hne := blkU1Lk_denom_ne_zero_of_alphaBad w bga hα hbad (.inl ⟨.F, b⟩)
        refine host_single_eq_zero shdP_U bga hα 18 Exec.Block.Join.W16U1.Fzc.shF_u1
          (Exec.Block.DefW16.lookupsN c0 .F) _ (plAU1 shdP_U P DS 21 b) 12 _ 3 lenF_u1
          (lkOK_u1 .F)
          (fzcU1_planes shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b) hh ?_
        have hl1 : Exec.Block.Join.W16.Look.lkTupP (plAU1 shdP_U P DS 21 b)
              ((Exec.Block.DefW16.lookupsN c0 .F).getD (2 * 3) ⟨[], 0, 0⟩)
            = tupK (blkU1LkAtGF w .F (2 * 3) b) := h1'
        have hsg := blkU1_hPl_sg P hlc hep w rnd bga TB_prev TB_next .F b
        refine (congrArg₂ (· * ·) hsg
          (congrArg (fun t => bga.2.2.toK shdP_U - fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U) t) hl1)).trans ?_
        unfold blkU1SgTupGF blkInvK
        exact inv_mul_cancel₀ hne
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
        · rfl
        · rw [lkRels_length]
          unfold Exec.Block.Join.W16U1.Fzc.lksK_u1
          rw [List.length_map, List.length_map, Exec.Block.Join.W16U1.Fzc.lksF_u1_length]
          omega

/-- **All 6 hosts' extra batch entries `xcU1` vanish identically** on `blkU1CmData`. -/
theorem blkU1_xcU1_eq_zero {L : ℕ} (Dof : Block.Cuts3 L → Block.RootsO → CmData shdP_K P)
    (cu : Block.Cuts3 L) (rt : Block.RootsO) (hD : Dof cu rt = DS)
    (hβ : bga.1.Canon) (hα : bga.2.2.Canon) (hbad : blkU1AlphaBad Ly Pb bga = false)
    (k κ : ℕ) (b : Fin (tauU1 k) → Bool) :
    xcU1 shdP_U P Dof Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) k cu rt bga κ b = 0 := by
  match k, b with
  | 2, _ => rfl
  | 14, b =>
    show Exec.Block.Join.W16U1.Dzc.xcDzcU1 shdP_U P (Dof cu rt) Pb (shdP_bitLay Ly)
      (shdP_w16Pub Ly Pb) bga κ b = 0
    rw [hD]; exact blkU1_xcDzc_eq_zero P hlc hep w rnd bga TB_prev TB_next hα hbad κ b
  | 15, b =>
    show Exec.Block.Join.W16U1.Qkv.xcQzcU1 shdP_U P (Dof cu rt) Pb (shdP_bitLay Ly)
      (shdP_w16Pub Ly Pb) bga κ b = 0
    rw [hD]; exact blkU1_xcQzc_eq_zero P hlc hep w rnd bga TB_prev TB_next hα hbad κ b
  | 16, b =>
    show Exec.Block.Join.W16U1.Qkv.xcKvzcU1 shdP_U P (Dof cu rt) Pb (shdP_bitLay Ly)
      (shdP_w16Pub Ly Pb) bga κ b = 0
    rw [hD]; exact blkU1_xcKvzc_eq_zero P hlc hep w rnd bga TB_prev TB_next hα hbad κ b
  | 17, b =>
    show Exec.Block.Join.W16U1.Szc.xcSzcU1 shdP_U P (Dof cu rt) Pb (shdP_bitLay Ly)
      (shdP_w16Pub Ly Pb) bga κ b = 0
    rw [hD]; exact blkU1_xcSzc_eq_zero P hlc hep w rnd bga TB_prev TB_next hβ hα hbad κ b
  | 18, b =>
    show Exec.Block.Join.W16U1.Fzc.xcFzcU1 shdP_U P (Dof cu rt) Pb (shdP_bitLay Ly)
      (shdP_w16Pub Ly Pb) bga κ b = 0
    rw [hD]; exact blkU1_xcFzc_eq_zero P hlc hep w rnd bga TB_prev TB_next hβ hα hbad κ b
  | 0, _ | 1, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | _ + 19, _ => rfl

theorem blkU1_pwDzc_eq_zero (j : Fin 19) (b : Fin 19 → Bool) :
    Exec.Block.Join.W16U1.Dzc.pwDzcU1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) j b = 0 := by
  unfold Exec.Block.Join.W16U1.Dzc.pwDzcU1
  rw [Exec.Block.Join.W16U1.Dzc.grp14_u1_eq]
  simp only [padPls, List.append_nil]
  rw [Exec.Block.Join.R13H.Look.getD_mapRange _ 5 19 j.val 0 j.isLt]
  have hg : (Exec.Block.Join.W16U1.Dzc.valsXD_u1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b).getD 36 0
      = algebraMap GF shdP_K ((shdP_w16Pub Ly Pb).gD (splitD c0 b)) := rfl
  rw [hg]
  by_cases hlt : msbIndex 12 (splitD c0 b).2 < 3072
  · have hg1 : (shdP_w16Pub Ly Pb).gD (splitD c0 b) = 1 :=
      let p := splitD c0 b
      (congrArg (shdP_w16Pub Ly Pb).gD
        (Prod.ext (emb_blkTokInv Ly p.1).symm (Exec.msbBits_msbIndex 12 p.2).symm :
          p = (shdP_bitLay Ly).dPos (blkTokInv p.1, ⟨msbIndex 12 p.2, hlt⟩))).trans
        ((shdP_w16Pub Ly Pb).gD_one _)
    rw [hg1, map_one, sub_self, zero_mul]
  · have hp : (Exec.Block.Join.W16U1.Dzc.valsXD_u1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b).getD (5 + j.val) 0
        = aPl shdP_U P DS (offU1 (8 + j.val)) 19 b := by
      rcases j with ⟨jv, hjv⟩
      dsimp only
      generalize DS = D0
      interval_cases jv <;> rfl
    rw [hp, blkU1_aPl_D P hlc hep w rnd bga TB_prev TB_next (8 + j.val) (by omega) (by have := j.isLt; omega) b,
      blkU1DomPlane_pad_D w (8 + j.val) b hlt, map_zero, mul_zero]

theorem blkU1_pwFzc_eq_zero (j : Fin 9) (b : Fin 21 → Bool) :
    Exec.Block.Join.W16U1.Fzc.pwFzcU1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) j b = 0 := by
  unfold Exec.Block.Join.W16U1.Fzc.pwFzcU1 Exec.Block.Join.W16.Fzc.grpF
  simp only [padPls, List.append_nil]
  have hget : ([3, 4, 5, 6, 7, 8, 9, 10, 11].map fun p =>
      (1 - (Exec.Block.Join.W16U1.Fzc.valsXF_u1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b).getD 18 0)
        * (Exec.Block.Join.W16U1.Fzc.valsXF_u1 shdP_U P DS Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b).getD p 0).getD j.val 0
      = (1 - algebraMap GF shdP_K ((shdP_w16Pub Ly Pb).gF (splitF c0 b)))
        * aPl shdP_U P DS (offU1 (47 + j.val)) 21 b := by
    rcases j with ⟨jv, hjv⟩
    dsimp only
    generalize DS = D0
    interval_cases jv <;> rfl
  rw [hget]
  by_cases hlt : msbIndex 14 (splitF c0 b).2 < 9216
  · have hg1 : (shdP_w16Pub Ly Pb).gF (splitF c0 b) = 1 :=
      let p := splitF c0 b
      (congrArg (shdP_w16Pub Ly Pb).gF
        (Prod.ext (emb_blkTokInv Ly p.1).symm (Exec.msbBits_msbIndex 14 p.2).symm :
          p = (shdP_bitLay Ly).fPos (blkTokInv p.1, ⟨msbIndex 14 p.2, hlt⟩))).trans
        ((shdP_w16Pub Ly Pb).gF_one _)
    rw [hg1, map_one, sub_self, zero_mul]
  · rw [blkU1_aPl_F P hlc hep w rnd bga TB_prev TB_next (47 + j.val) (by omega) (by have := j.isLt; omega) b,
      blkU1DomPlane_pad_F w (47 + j.val) b hlt, map_zero, mul_zero]

/-- **All host pad planes `pwcU1` vanish identically** on `blkU1CmData`. -/
theorem blkU1_pwcU1_eq_zero {L : ℕ} (Dof : Block.Cuts3 L → Block.RootsO → CmData shdP_K P)
    (cu : Block.Cuts3 L) (rt : Block.RootsO) (hD : Dof cu rt = DS)
    (k : ℕ) (j : Fin (mpadU1 k)) (b : Fin (tauU1 k) → Bool) :
    pwcU1 shdP_U P Dof Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) k cu rt j b = 0 := by
  match k, j, b with
  | 14, j, b =>
    show Exec.Block.Join.W16U1.Dzc.pwDzcU1 shdP_U P (Dof cu rt) Pb (shdP_bitLay Ly)
      (shdP_w16Pub Ly Pb) j b = 0
    rw [hD]; exact blkU1_pwDzc_eq_zero P hlc hep w rnd bga TB_prev TB_next j b
  | 18, j, b =>
    show Exec.Block.Join.W16U1.Fzc.pwFzcU1 shdP_U P (Dof cu rt) Pb (shdP_bitLay Ly)
      (shdP_w16Pub Ly Pb) j b = 0
    rw [hD]; exact blkU1_pwFzc_eq_zero P hlc hep w rnd bga TB_prev TB_next j b
  | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _
  | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 15, _, _ | 16, _, _ | 17, _, _ | _ + 19, _, _ => rfl

/-- **Slot 3 (`SC_LZC`) helper relation `cLzcU1` vanishes** on `blkU1CmData`. -/
theorem blkU1_cLzcU1_eq_zero (hα : bga.2.2.Canon)
    (hbad : blkU1AlphaBad Ly Pb bga = false) (b : Fin 14 → Bool) :
    cLzcU1 shdP_U P DS bga b = 0 := by
  unfold cLzcU1
  have hlen : (Exec.Block.Join.W16.Lk.lksLK shdP_U bga).length = 2 := by
    unfold Exec.Block.Join.W16.Lk.lksLK; simp only [List.length_map]; decide
  rw [Exec.Block.Join.W16.Look.logupSem_two _ _ _ _ _ hlen]
  simp only [(Exec.Slot.Compose.cstW_map_std shdP_U).one, one_mul]
  have hlks : Exec.Block.Join.W16.Lk.lksLK shdP_U bga
      = Exec.Block.Join.W16.Look.lksAt shdP_U 3 Exec.Block.Join.W16.Lk.shapedL
          (Exec.Block.DefW16.lookupsN c0 .L) bga := rfl
  rw [hlks]
  have h0 := blkU1_lkAtU1_eq P hlc hep w rnd bga TB_prev TB_next .L 0 (by rw [show LkDomU1.L.dom = Dom.L from rfl, lenL_u1]; norm_num) b
  have h1 := blkU1_lkAtU1_eq P hlc hep w rnd bga TB_prev TB_next .L 1 (by rw [show LkDomU1.L.dom = Dom.L from rfl, lenL_u1]; norm_num) b
  exact host_pair_eq_zero shdP_U bga hα 3 Exec.Block.Join.W16.Lk.shapedL
    (Exec.Block.DefW16.lookupsN c0 .L)
    (Exec.Block.Join.W16U1.Help.valsLU1 shdP_U P DS b)
    (plAU1 shdP_U P DS 14 b) 3
    (hPl shdP_U P DS (hOffU1 (0 + 0)).1 (hOffU1 (0 + 0)).2 14 b) 0
    (by rw [lenL_u1]; norm_num)
    (lkOK_u1 .L)
    (lzcU1_planes shdP_U P DS b)
    (lzcU1_help shdP_U P DS b)
    (blkU1_pair_eq P hlc hep w rnd bga TB_prev TB_next .L ⟨0, by decide⟩ b hα hbad h0 h1)

/-- **Slot 3 (`SC_LZC`) pad planes `wLzcU1` vanish** on `blkU1CmData`. -/
theorem blkU1_wLzcU1_eq_zero (j : Fin 2) (b : Fin 14 → Bool) :
    wLzcU1 shdP_U P DS j b = 0 := by
  unfold wLzcU1 gateLU1 Exec.Block.Join.R13H.Pub.gateLS
  by_cases h9 : msbIndex 14 b / 128 < 9
  · have h9' : msbIndex (shU1.logs .L) b / 2 ^ shU1.lt < 9 := h9
    rw [ite_eq_left h9', map_one, sub_self, zero_mul]
  · rcases j with ⟨jv, hjv⟩
    dsimp only
    interval_cases jv
    · rw [ite_eq_left (rfl : (0 : ℕ) = 0), blkU1_aPl_limbA P hlc hep w rnd bga TB_prev TB_next b,
        w.hPadL.limbA b h9, map_zero, mul_zero]
    · rw [ite_eq_right (by norm_num : ¬ (1 : ℕ) = 0), blkU1_aPl_limbM P hlc hep w rnd bga TB_prev TB_next b,
        w.hPadL.limbM b h9, map_zero, mul_zero]

/-- **Slot 19 (`SC_TAB`) table relations `cTabU1` vanish** on `blkU1CmData`. -/
theorem blkU1_cTabU1_eq_zero (hα : bga.2.2.Canon) (hbad : blkU1AlphaBad Ly Pb bga = false)
    (k : Fin 16) (b : Fin 14 → Bool) :
    cTabU1 shdP_U P DS Pb Ly.nG bga k b = 0 := by
  unfold cTabU1
  rw [blkU1_helpTabU1_eq P hlc hep w rnd bga TB_prev TB_next k b,
    blkU1_multTabU1_eq P hlc hep w rnd bga TB_prev TB_next k b]
  by_cases hact : tabActiveU1 Ly.nG (k, b)
  · have hne := blkU1Alpha_ne_fold Ly Pb bga hα hbad (k, b) hact
    unfold TU1 tabTupU1 at hne; dsimp only at hne
    unfold blkInvK tabTupU1
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, sub_self]
  · rw [blkU1Mult_eq_zero_of_not_active w (k, b) hact, Nat.cast_zero, zero_mul, zero_mul, sub_self]

private theorem tabPadIxU1_table_lt (j : Fin 20) : (tabPadIxU1 j.val).2.2 < 16 :=
  (Exec.Block.Join.W16U1.Tab.tabPadIxU1_lt j.val j.isLt).2

private theorem gateTabU1_tabPadIxU1_eq_one (nG : ℕ) (j : Fin 20) (b : Fin 14 → Bool)
    (hact : tabActiveU1 nG (⟨(tabPadIxU1 j.val).2.2, tabPadIxU1_table_lt j⟩, b)) :
    gateTabU1 nG (tabPadIxU1 j.val).1 b = 1 := by
  unfold tabActiveU1 blkU1TabActiveLen at hact
  dsimp only at hact
  rcases j with ⟨jv, hjv⟩
  dsimp only at hact ⊢
  interval_cases jv <;>
    (simp only [tabPadIxU1, tabNarrowU1_eq, gateTabU1, subW_c0_eq, supW] at hact ⊢;
     norm_num at hact ⊢;
     exact hact)

/-- **Slot 19 (`SC_TAB`) pad planes `wTabU1` vanish** on `blkU1CmData` across all 20 pad planes. -/
theorem blkU1_wTabU1_eq_zero (j : Fin 20) (b : Fin 14 → Bool) :
    wTabU1 shdP_U P DS Ly.nG j b = 0 := by
  unfold wTabU1
  let k : Fin 16 := ⟨(tabPadIxU1 j.val).2.2, tabPadIxU1_table_lt j⟩
  by_cases hact : tabActiveU1 Ly.nG (k, b)
  · rw [gateTabU1_tabPadIxU1_eq_one Ly.nG j b hact, map_one, sub_self, zero_mul]
  · cases hH : (tabPadIxU1 j.val).2.1
    · rw [ite_eq_right Bool.false_ne_true,
        show multTabU1 shdP_U P DS (tabPadIxU1 j.val).2.2 b = multTabU1 shdP_U P DS k.val b from rfl,
        blkU1_multTabU1_eq P hlc hep w rnd bga TB_prev TB_next k b,
        blkU1Mult_eq_zero_of_not_active w (k, b) hact, Nat.cast_zero, mul_zero]
    · rw [ite_eq_left rfl,
        show helpTabU1 shdP_U P DS (tabPadIxU1 j.val).2.2 b = helpTabU1 shdP_U P DS k.val b from rfl,
        blkU1_helpTabU1_eq P hlc hep w rnd bga TB_prev TB_next k b,
        blkU1Mult_eq_zero_of_not_active w (k, b) hact, Nat.cast_zero, zero_mul, mul_zero]

/-- **Slot 20 (`SC_ZS`) zero-sum blinding plane `H_U` (`hp = 43`) sums to `0`** over the `2^14` cube. -/
theorem blkU1_hU_sum_eq_zero :
    ∑ b : Fin 14 → Bool,
      hPl shdP_U P DS (hOffU1 43).1 (hOffU1 43).2 14 b = 0 := by
  simp_rw [blkU1_hPl_hU P hlc hep w rnd bga TB_prev TB_next]
  let e14 : (Fin 14 → Bool) ≃ Fin 16384 :=
    { toFun := fun b => ⟨msbIndex 14 b, msbIndex_lt 14 b⟩,
      invFun := fun idx => msbBits 14 idx.val,
      left_inv := fun b => msbBits_msbIndex 14 b,
      right_inv := fun idx => Fin.ext (msbIndex_msbBits 14 idx.val idx.isLt) }
  exact (Equiv.sum_comp e14 (fun col : Fin 16384 =>
      algebraMap GF shdP_K (blkU1HUVal rnd col).1 + shdP_U * algebraMap GF shdP_K (blkU1HUVal rnd col).2)).trans
    (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, ← map_sum,
        blkU1HUVal_sum_re rnd, blkU1HUVal_sum_im rnd, map_zero, mul_zero, add_zero])

private theorem blkU1_ioBnd_eq (cm : Cm) (y : shieldS0.Pos → ℤ) (TB : Table)
    (hTB : FullBndTableSpecU1 y TB) (hy : ∀ p, i16 (y p)) (b : Fin 19 → Bool) :
    planeZ shdP_U 14 38 0 (tabMat 38 14 TB.rows) ⟨cm, [(0, Fp2.one)], 19, [], 0, 0⟩ b
      = algebraMap GF shdP_K (if h : msbIndex 12 (splitD c0 b).2 < 3072
          then (y (blkTokInv (splitD c0 b).1, ⟨msbIndex 12 (splitD c0 b).2, h⟩) : GF) else 0) := by
  have hb := msbIndex_lt 19 b
  have hlhs := planeZ_single_eq 38 14 0 19 cm (by norm_num) (tabMat 38 14 TB.rows) b
  rw [Nat.zero_mul] at hlhs
  rw [hlhs]
  have hrLt : msbIndex 19 b / 2 ^ 14 < 32 := by omega
  have hcolLt : msbIndex 19 b % 2 ^ 14 < 16384 := by omega
  have hrEq : (⟨0 + msbIndex 19 b / 2 ^ 14, by omega⟩ : Fin 38) = ⟨msbIndex 19 b / 2 ^ 14, by omega⟩ :=
    Fin.ext (Nat.zero_add _)
  have htm := hTB.tabMat_at hy ⟨msbIndex 19 b / 2 ^ 14, hrLt⟩ ⟨msbIndex 19 b % 2 ^ 14, hcolLt⟩
  dsimp only at htm
  rw [hrEq, htm]
  have hflat : (msbIndex 19 b / 2 ^ 14) * 16384 + msbIndex 19 b % 2 ^ 14 = msbIndex 19 b := by
    rw [show (2 : ℕ) ^ 14 = 16384 by norm_num, Nat.mul_comm, Nat.div_add_mod]
  have hsplit := msbIndex_split 7 12 b
  have htok : (fun a : Fin 7 => b ⟨a.val, by omega⟩) = (splitD c0 b).1 := rfl
  have hwid : (fun a : Fin 12 => b ⟨7 + a.val, by omega⟩) = (splitD c0 b).2 := rfl
  rw [htok, hwid, show (2 : ℕ) ^ 12 = 4096 by norm_num] at hsplit
  have hwidLt : msbIndex 12 (splitD c0 b).2 < 4096 := by
    have h := msbIndex_lt 12 (splitD c0 b).2; omega
  have hdiv4 : msbIndex 19 b / 4096 = msbIndex 7 (splitD c0 b).1 := by
    rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hwidLt, Nat.zero_add]
  have hmod4 : msbIndex 19 b % 4096 = msbIndex 12 (splitD c0 b).2 := by
    rw [hsplit, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwidLt]
  have hcond : ((msbIndex 19 b / 2 ^ 14) * 16384 + msbIndex 19 b % 2 ^ 14) % 4096
      = msbIndex 12 (splitD c0 b).2 := by rw [hflat, hmod4]
  by_cases hc : msbIndex 12 (splitD c0 b).2 < 3072
  · have hc' : ((msbIndex 19 b / 2 ^ 14) * 16384 + msbIndex 19 b % 2 ^ 14) % 4096 < 3072 := by
      rw [hcond]; exact hc
    rw [dite_eq_left hc', dite_eq_left hc]
    exact congrArg (fun p : shieldS0.Pos => algebraMap GF shdP_K (y p : GF))
      (Prod.ext (Fin.ext (by dsimp only [blkTokInv]; rw [hflat, hdiv4])) (Fin.ext hcond))
  · have hc' : ¬ ((msbIndex 19 b / 2 ^ 14) * 16384 + msbIndex 19 b % 2 ^ 14) % 4096 < 3072 := by
      rw [hcond]; exact hc
    rw [dite_eq_right hc', dite_eq_right hc, map_zero]

/-- **Slot 21 (`SC_IOIN`) input-boundary continuity**: `TB_prev` equals `A` plane `X` (`q = 8`) pointwise on `2^19`. -/
theorem blkU1_ioIn_eq (hTB : FullBndTableSpecU1 xIn TB_prev) (hxIn : ∀ p, i16 (xIn p)) (b : Fin 19 → Bool) :
    planeZ shdP_U (Block.rowLog P .inp) ((DS).rows .inp) ((DS).Q .inp) ((DS).X .inp)
        ⟨.inp, [(0, Fp2.one)], 19, [], 0, 0⟩ b
      = aPl shdP_U P DS (offU1 8) 19 b := by
  rw [planeZ_blkU1CmData_inp,
    blkU1_ioBnd_eq .inp xIn TB_prev hTB hxIn b,
    blkU1_aPl_D P hlc hep w rnd bga TB_prev TB_next 8 (by norm_num) (by norm_num) b,
    show blkU1DomPlane w 8 .D b = w.E.X ((splitD c0 b).1, (splitD c0 b).2) from rfl,
    w.X_eq (splitD c0 b).1 (splitD c0 b).2]

/-- **Slot 22 (`SC_IOOUT`) output-boundary continuity**: `TB_next` equals `A` plane `X2` (`q = 26`) pointwise on `2^19`. -/
theorem blkU1_ioOut_eq (hTB : FullBndTableSpecU1 xOut TB_next) (hxOut : ∀ p, i16 (xOut p)) (b : Fin 19 → Bool) :
    planeZ shdP_U (Block.rowLog P .out) ((DS).rows .out) ((DS).Q .out) ((DS).X .out)
        ⟨.out, [(0, Fp2.one)], 19, [], 0, 0⟩ b
      = aPl shdP_U P DS (offU1 26) 19 b := by
  rw [planeZ_blkU1CmData_out,
    blkU1_ioBnd_eq .out xOut TB_next hTB hxOut b,
    blkU1_aPl_D P hlc hep w rnd bga TB_prev TB_next 26 (by norm_num) (by norm_num) b,
    show blkU1DomPlane w 26 .D b = w.E.X2 ((splitD c0 b).1, (splitD c0 b).2) from rfl,
    w.X2_eq (splitD c0 b).1 (splitD c0 b).2]

end ConcreteVanishingU1

end HostAndStandaloneVanishingU1

/-! ## 7. LogUp Sum-Claim Truth (`blkU1_logupSumClaim_true` & `blkU1_logupSumClaim_true_of_spec`) -/

section BlockLogUpSumClaimU1

private theorem logupSumW16_eq_sub (P : BlockParams) (D : CmData shdP_K P) (hln : Block.rowLog P .h = 14)
    (hzs : ∑ b : Fin 14 → Bool, hPl shdP_U P D (hOffU1 43).1 (hOffU1 43).2 14 b = 0) :
    Link.claimSem shdP_U (D.rows .h) (Block.rowLog P .h) (D.Q .h) (D.X .h) (Exec.Block.DefW16.logupSumW16 c0)
      = (∑ i : SgIxU1, hPl shdP_U P D (hOffU1 i.1.hp).1 (hOffU1 i.1.hp).2 i.1.log i.2)
        + (∑ k : PrIxU1, hPl shdP_U P D (hOffU1 (k.1.fh + k.2.1)).1 (hOffU1 (k.1.fh + k.2.1)).2 k.1.log k.2.2)
        - (∑ j : TbIxU1, helpTabU1 shdP_U P D j.1 j.2) := by
  rw [logupSumU1_planes shdP_U shdP_hU P D hln]
  have hcl : ((List.range 44).map fun hp => (sgWU1 hp).toK shdP_U * PSpU1 shdP_U P D hp (lsWU1 hp)).sum
      = ((List.range 44).map fun hp =>
          (if 27 ≤ hp ∧ hp < 43 then (-1 : shdP_K) else 1) * PSpU1 shdP_U P D hp (lsTU1 hp)).sum := by
    congr 1
    refine List.map_congr_left (fun hp hhp => ?_)
    rw [lsWU1_eq hp (List.mem_range.mp hhp), sgWU1_eq]
    split_ifs
    · rw [Exec.Block.Join.W16.Look.toK_negOne]
    · rw [Fp2.toK_one]
  rw [hcl]
  have hzs' : PSpU1 shdP_U P D 43 14 = 0 := hzs
  simp only [List.sum_range_succ, List.range_zero, List.map_nil, List.sum_nil, zero_add]
  norm_num
  simp only [lsTU1]
  norm_num
  have hS : ∑ i : SgIxU1, hPl shdP_U P D (hOffU1 i.1.hp).1 (hOffU1 i.1.hp).2 i.1.log i.2
      = PSpU1 shdP_U P D 10 19 + (PSpU1 shdP_U P D 20 19 + (PSpU1 shdP_U P D 25 21
        + (PSpU1 shdP_U P D 21 19 + PSpU1 shdP_U P D 26 21))) := by
    rw [Fintype.sum_sigma, sum_sgKindU1]
    rfl
  have hPr : ∑ k : PrIxU1, hPl shdP_U P D (hOffU1 (k.1.fh + k.2.1)).1 (hOffU1 (k.1.fh + k.2.1)).2 k.1.log k.2.2
      = ∑ d : LkDomU1, ∑ j ∈ Finset.range d.np, PSpU1 shdP_U P D (d.fh + j) d.log := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Fintype.sum_prod_type]
    exact Fin.sum_univ_eq_sum_range (fun j => PSpU1 shdP_U P D (d.fh + j) d.log) d.np
  have hTb : ∑ j : TbIxU1, helpTabU1 shdP_U P D j.1 j.2 = ∑ k ∈ Finset.range 16, PSpU1 shdP_U P D (27 + k) 14 := by
    rw [Fintype.sum_prod_type]
    exact Fin.sum_univ_eq_sum_range (fun k => PSpU1 shdP_U P D (27 + k) 14) 16
  rw [hS, hPr, hTb, sum_lkDomU1]
  simp only [LkDomU1.np, LkDomU1.fh, LkDomU1.log, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num
  rw [hzs']
  ring

private theorem blkU1_logupSumClaim_true_aux {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (P0 : BlockParams) (hlc : P0.logCols = 14) (hep : P0.endpointLogN = 14)
    (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (bga : Fp2 × Fp2 × Fp2) :
    ClaimTrue shdP_U (2 ^ 14) 14 (blkU1TH w rnd bga).rows
      (toZClaim (Exec.Block.DefW16.logupSumW16 c0)) := by
  let D0 := blkU1CmData P0 hlc hep (blkU1TA w rnd) (blkU1TH w rnd bga) (blkU1TA w rnd) (blkU1TA w rnd)
  rw [claimTrue_iff_claimSem shdP_U 2606 14 (blkU1TH w rnd bga).rows (blkU1TH_rows_len w rnd bga),
    show (Exec.Block.DefW16.logupSumW16 c0).value = Fp2.zero from rfl, Fp2.toK_zero,
    show Link.claimSem shdP_U 2606 14 0 (tabMat 2606 14 (blkU1TH w rnd bga).rows)
        (Exec.Block.DefW16.logupSumW16 c0)
      = blkU1Cs (blkU1TA w rnd) (blkU1TH w rnd bga) (blkU1TA w rnd) (blkU1TA w rnd) .h
        (Exec.Block.DefW16.logupSumW16 c0) from rfl,
    blkU1Cs_eq_claimSem P0 hlc hep (blkU1TA w rnd) (blkU1TH w rnd bga) (blkU1TA w rnd) (blkU1TA w rnd) .h
      (Exec.Block.DefW16.logupSumW16 c0),
    logupSumW16_eq_sub P0 D0 (blkRowLog_eq P0 hlc hep .h)
      (blkU1_hU_sum_eq_zero P0 hlc hep w rnd bga (blkU1TA w rnd) (blkU1TA w rnd))]
  have hS_val : (∑ i : SgIxU1, hPl shdP_U P0 D0 (hOffU1 i.1.hp).1 (hOffU1 i.1.hp).2 i.1.log i.2)
      = ∑ i : SgIxU1, blkInvK bga (blkU1SgTupGF w i.1 i.2) :=
    Fintype.sum_congr _ _ (fun i => blkU1_hPl_sg P0 hlc hep w rnd bga (blkU1TA w rnd) (blkU1TA w rnd) i.1 i.2)
  have hP_val : (∑ k : PrIxU1, hPl shdP_U P0 D0 (hOffU1 (k.1.fh + k.2.1)).1 (hOffU1 (k.1.fh + k.2.1)).2 k.1.log k.2.2)
      = (∑ k : PrIxU1, blkInvK bga (blkU1LkAtGF w k.1 (2 * k.2.1.val) k.2.2))
        + (∑ k : PrIxU1, blkInvK bga (blkU1LkAtGF w k.1 (2 * k.2.1.val + 1) k.2.2)) := by
    rw [← Finset.sum_add_distrib]
    exact Fintype.sum_congr _ _ (fun k => blkU1_hPl_pair P0 hlc hep w rnd bga (blkU1TA w rnd) (blkU1TA w rnd) k.1 k.2.1 k.2.2)
  have hT_val : (∑ j : TbIxU1, helpTabU1 shdP_U P0 D0 j.1 j.2)
      = ∑ j : TbIxU1, (blkU1Mult w j : shdP_K) * blkInvK bga (tabTupEU1 Pb.exp Pb.act Ly.nG j.1.val (msbIndex 14 j.2)) :=
    Fintype.sum_congr _ _ (fun j => blkU1_helpTabU1_eq P0 hlc hep w rnd bga (blkU1TA w rnd) (blkU1TA w rnd) j.1 j.2)
  have hLk : (∑ i : SgIxU1, blkInvK bga (blkU1SgTupGF w i.1 i.2))
        + ((∑ k : PrIxU1, blkInvK bga (blkU1LkAtGF w k.1 (2 * k.2.1.val) k.2.2))
          + (∑ k : PrIxU1, blkInvK bga (blkU1LkAtGF w k.1 (2 * k.2.1.val + 1) k.2.2)))
      = ∑ l : BlkU1LkIx, blkInvK bga (blkU1LkTup w l) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·)
      (Fintype.sum_congr _ _ fun ⟨_, _⟩ => rfl)
      (congrArg₂ (· + ·)
        (Fintype.sum_congr _ _ fun ⟨_, _, _⟩ => rfl)
        (Fintype.sum_congr _ _ fun ⟨_, _, _⟩ => rfl))
  have hfib : ∑ l : BlkU1LkIx, blkInvK bga (blkU1LkTup w l)
      = ∑ j : TbIxU1, (blkU1Mult w j : shdP_K) * blkInvK bga (tabTupEU1 Pb.exp Pb.act Ly.nG j.1.val (msbIndex 14 j.2)) :=
    blkU1Mult_sum_fiber_all w
      (fun q => (bga.2.2.toK shdP_U - fold (bga.1.toK shdP_U) (bga.2.1.toK shdP_U) q)⁻¹)
  rw [hS_val, hP_val, hT_val, hLk]
  exact (sub_eq_zero.mpr hfib).symm

/-- **W16R2 Block `logupSumClaim` is `ClaimTrue` on `blkU1TH w rnd bga`** (for any `w : BlkU1Witness`,
which carries `w.hAct0 : Pb.act 0 2048 = 0`, and any `bga`). Note `logupSumW16 (cfgU1 Ly.cnA Ly.cnM) = logupSumW16 c0`
definitionally (`rfl`). -/
theorem blkU1_logupSumClaim_true {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand)
    (bga : Fp2 × Fp2 × Fp2) :
    ClaimTrue shdP_U (2 ^ 14) 14 (blkU1TH w rnd bga).rows
      (toZClaim (Exec.Block.DefW16.logupSumW16 c0)) :=
  blkU1_logupSumClaim_true_aux (shdU1_blkParams MTag.legacy 0 0 (fun _ _ _ _ => .ok ()) Ly Pb) rfl rfl w rnd bga

/-- Explicit-`hAct0` specialization of `blkU1_logupSumClaim_true` directly from `blockSpec Pb xIn = some xOut`. -/
theorem blkU1_logupSumClaim_true_of_spec (Ly : ShieldLayer) (hLy : Ly ∈ shieldExportU1)
    (Pb : BlockPublic (shieldShape Ly)) (hPb : Pb.Valid) (hAct0 : Pb.act 0 2048 = 0)
    (xIn xOut : shieldS0.Pos → ℤ) (hxIn : ∀ p, i16 (xIn p)) (hspec : blockSpec Pb xIn = some xOut)
    (rnd : BlkU1Rand) (bga : Fp2 × Fp2 × Fp2) :
    ClaimTrue shdP_U (2 ^ 14) 14
      (blkU1TH (blkU1Witness_of_spec Ly hLy Pb hPb hAct0 xIn xOut hxIn hspec) rnd bga).rows
      (toZClaim (Exec.Block.DefW16.logupSumW16 c0)) :=
  blkU1_logupSumClaim_true (blkU1Witness_of_spec Ly hLy Pb hPb hAct0 xIn xOut hxIn hspec) rnd bga

end BlockLogUpSumClaimU1

end ZK60.HonestShieldU1
