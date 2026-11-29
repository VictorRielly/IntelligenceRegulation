/-
D63 Item (7), Wave 3A-part1 (`HonestShieldU1SegRefusal.lean`):
per-segment `startSite` refusal covers for Stage IN-C (depth 15 `TB`), W16R2 Block `k` (`k < 26`),
and Stage OUT-C on the installed W16R2 Shieldstral-1.0-3B T128 (`export_u1`, `w16r2Prm`, depth `15`,
`Q = 280`, `A = 2504`, `H = 2606`) profile, together with exact per-kind site counts proving that
`1 IN-C + 26 Blocks + 1 OUT-C` fits strictly inside `shdP_siteCount`:
- Kind 0 (opening dep-pair, `k = gP`): `3 + 26 * 3 + 3 = 84 ≤ 128`
- Kind 1 (opening zero draws + `openingGroupsAt` pairwise `ZKey` collisions, `k ≤ 1`):
  `20 + 26 * 828 + 175 = 21,723 ≤ 1,048,576`
  (`A`: `111 + 1 + 630 = 742`; `H`: `45 + 1 + 36 = 82`; `B`: `2 + 1 + 1 = 4`; total `828` per block)
- Kind 2 (CFS `c = 0`, `k = 1`): `4 + 26 * 23 + 8 = 610 ≤ 4,096`
- Kind 3 (degenerate extension `e ∈ {0, 1}`, exact `ext` rounds only, `k = 2`):
  `4 + 26 * 25 + 8 = 662 ≤ 4,096`
- Kind 4 (`define` zero draws, `k = 1`): `8 + 26 * 16 + 23 = 447 ≤ 4,096`
- Kind 5 (LogUp `α` + IN-C `r_emb`, `k ≤ 2^17`): `13 + 26 * 1 + 1 = 40 ≤ 141`
  (W16R2 `blkU1AlphaBadSet` has cardinality `≤ 127,736 ≤ 2^17 = 131,072` across all 16 `SC_TAB`
  columns, covering EVERY `j : TbIxU1` unconditionally)
- Kind 6 (D66(3) dictionaries): `0 ≤ 32`.

Exported main definitions & theorems (in `ZK60.HonestShieldU1`):
- `blkU1SegCount`, `shdU1_runUsedCount`, `shdU1_runUsedCount_eq`, `shdU1_runUsedCount_le`,
  `shdU1_runUsedCount_lt`, `shdU1_runDomain_ne_35`
- `incU1SlotEndProg`, `incU1MaskProg`, `incU1OpenAProg`, `incU1OpenHProg` (+ public `*_sep_sq`),
  `incU1SegSite`, `incU1SegSite_k_delta`, **`incU1Seg_refuse_cover`** (depth 15 `TB`)
- `blkU1AlphaBadSet`, `blkU1AlphaBadSet_card`, `blkU1AlphaBadSet_mem_TU1`, `blkU1AlphaBadP`,
  `shdU1_blkAlphaStartSite`, **`shdU1_blkAlphaBad_cover`**
- `blkU1NzOf`, `blkU1NzList`, `shdU1_blkDefine_refuses`, `shdU1_blk_slotChecks_ok`,
  `shdU1_blk_nFunctionals`
- `blkU1HeadProg`, `blkU1SlotEndProg`, `blkU1MaskProg`, `blkU1OpenAProg`, `blkU1OpenHProg`
  (+ public `*_sep_sq`), `blkU1SegSite`, `blkU1SegSite_k_delta`, **`blkU1Seg_refuse_cover`**,
  **`shdU1_blkSegP_refuse_cover`**
- `outcU1SegSite`, `outcU1SegSite_k_delta`, **`outcU1Seg_refuse_cover`** (direct reuse of
  `outcSegSite` / `outcSeg_refuse_cover` via `outcDataToR13`).

Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); complete proof.
-/
import ZK60Formal.HonestShieldSegRefusal
import ZK60Formal.HonestShieldU1BlockBase
import ZK60Formal.HonestShieldU1BlockWitness

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Exec.StageCheck ZK60.Sound ZK60.TokenRun
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestOracle ZK60.HonestRun
open ZK60.HonestShield
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifySpecP)
open ZK60.RunShape.Shield (ShieldLayer shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (shieldExportU1 ShieldU1Run)
open ZK60.Circuit (gP GF)
open ZK60.Block (BlockPublic)
open ZK60.Exec.Block (BlockParams Cm Hist Acc SlotDef SlotProof SlotRec SlotKind SlotS Tab TabS Priv PrivS
  histOf slotShape slotTerms slotDefChecks hostedSum tabVals tupK labA labH labM
  absorbRoot defineS defineS_ok)
open ZK60.Exec.Block.Join.W16 (cubeTab foldTab)
open ZK60.Exec.Block.Join.W16.Tab (tabSubS supW)
open ZK60.Exec.Block.Join.W16U1 (cfgU1 c0 progW16_slot)
open ZK60.Exec.Block.Join.W16U1.Tab (tabTupEU1 tabTupU1 restEU1 restU1 pubsU1 pubsU1_rest)
open ZK60.Exec.Block.Join.W16U1.Look (TbIxU1 TU1 tabRangeU1_ok)

/-! ## 1. Exact Per-Segment & Full-Run Site Counts (`blkU1SegCount`, `shdU1_runUsedCount`) -/

section CountsU1

/-- Exact per-kind site counts for one W16R2 Shieldstral T128 (`export_u1`) Block
(`3, 828, 23, 25, 16, 1, 0`):
- Kind 0: `3` (`A`, `H`, `B`)
- Kind 1: `(111 + 1 + 630) + (45 + 1 + 36) + (2 + 1 + 1) = 742 + 82 + 4 = 828`
- Kind 2: `23` slots
- Kind 3: `25` ext rounds
- Kind 4: `16` `defineS` nonzero checks
- Kind 5: `1` LogUp `α` (`k = 127,736 ≤ 2^17`)
- Kind 6: `0`. -/
def blkU1SegCount : Fin 7 → ℕ
  | 0 => 3 | 1 => 828 | 2 => 23 | 3 => 25 | 4 => 16 | 5 => 1 | 6 => 0

/-- Total refusal sites used across 1 Stage IN-C + 26 W16R2 Blocks + 1 Stage OUT-C, by kind. -/
def shdU1_runUsedCount (j : Fin 7) : ℕ :=
  incSegCount j + 26 * blkU1SegCount j + outcSegCount j

/-- Exact per-kind totals across the 28-segment W16R2 Shieldstral T128 (`export_u1`) run. -/
theorem shdU1_runUsedCount_eq :
    shdU1_runUsedCount 0 = 84 ∧ shdU1_runUsedCount 1 = 21723 ∧ shdU1_runUsedCount 2 = 610
      ∧ shdU1_runUsedCount 3 = 662 ∧ shdU1_runUsedCount 4 = 447
      ∧ shdU1_runUsedCount 5 = 40 ∧ shdU1_runUsedCount 6 = 0 := by decide

/-- Every kind's total across 1 IN-C + 26 W16R2 Blocks + 1 OUT-C fits inside `shdP_siteCount`. -/
theorem shdU1_runUsedCount_le : ∀ j : Fin 7, shdU1_runUsedCount j ≤ shdP_siteCount j := by decide

/-- Every kind's total fits strictly inside `shdP_siteCount`. -/
theorem shdU1_runUsedCount_lt : ∀ j : Fin 7, shdU1_runUsedCount j < shdP_siteCount j := by decide

/-- The W16R2 run domain length (`73` bytes) is not `35`. -/
theorem shdU1_runDomain_ne_35 : shdU1_runDomain.length ≠ 35 := by
  rw [shdU1_runDomain_length]; omega

end CountsU1

/-! ## 2. Stage IN-C Per-Segment `startSite` Family at Depth 15 (`incU1SegSite`, `incU1Seg_refuse_cover`) -/

section StageInU1SegRefusal

private theorem incU1_draws_eq (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (s : ℕ) :
    incDraws (shdP_incPub Rp embDigest (embFoldL Rp.inp)) s =
      match s with | 0 => 8 | 1 => 17 | 2 => 20 | _ => 0 := by
  obtain ⟨hti, hvoc, hep, -, -⟩ := shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)
  match s with
  | 0 => unfold incDraws; rw [hep, shdP_clog2_256]; rfl
  | 1 => unfold incDraws; rw [hti]; rfl
  | 2 => unfold incDraws; rw [hvoc]; rfl
  | _ + 3 => rfl

private theorem incU1_draws_le_20 (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (s : ℕ) :
    incDraws (shdP_incPub Rp embDigest (embFoldL Rp.inp)) s ≤ 20 := by
  rw [incU1_draws_eq]
  match s with | 0 | 1 | 2 => decide | _ + 3 => exact Nat.zero_le _

private theorem incU1_slotShape_eq (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig)
    (bInRow : ℕ) (cx : IncCtx) (s : ℕ) :
    slotShape ((shdVi tag Rp embDigest bInRow).bp cx) s =
      match s with | 0 => (8, 1, 3) | 1 => (12, 1, 4) | 2 => (17, 1, 4) | 3 => (12, 1, 2) | _ => (0, 0, 0) := by
  have hgs' : ((shdVi tag Rp embDigest bInRow).bp cx).geom.slots = [(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)] :=
    (shdP_incLay_nums Rp embDigest (embFoldL Rp.inp)).2.2.2
  unfold slotShape; rw [hgs']; match s with | 0 | 1 | 2 | 3 | _ + 4 => rfl

private theorem incU1_famSqBound_le {Coins : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (x : Coins × List Fp2) (i : ℕ) (hi : i ≤ 4) :
    famSqBound (incPf (shdVi tag Rp embDigest bInRow) x) i 0 ≤ 102 := by
  have hd : ∀ s, ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub x.2)).draws s
      = incDraws (shdP_incPub Rp embDigest (embFoldL Rp.inp)) s := fun _ => rfl
  have hs : ∀ s, slotN (incPf (shdVi tag Rp embDigest bInRow) x s) s =
      match s with | 0 => 9 | 1 => 13 | 2 => 18 | 3 => 13 | _ => 0 := by
    intro s; unfold slotN
    change (slotShape ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdP_incPub Rp embDigest (embFoldL Rp.inp)) x.2)) s).1
      + (slotShape ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdP_incPub Rp embDigest (embFoldL Rp.inp)) x.2)) s).2.1 = _
    rw [incU1_slotShape_eq]; match s with | 0 | 1 | 2 | 3 | _ + 4 => rfl
  have h4 : famSqBound (incPf (shdVi tag Rp embDigest bInRow) x) 4 0 = 102 := by
    simp only [famSqBound, hd, hs, incU1_draws_eq]
  exact (famSqBound_mono _ hi).trans h4.le

/-- W16R2 Stage IN-C `TProg` chain (`TB` at depth `15` for `w16r2Prm`):
`incU1SlotEndProg` → `incU1MaskProg` → `incU1OpenAProg` → `incU1OpenHProg`. -/
noncomputable def incU1SlotEndProg {α Coins : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (pre : Coins → TProg α)
    (TB TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (Dc : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
      (incCtx (shdVi tag Rp embDigest bInRow).pub ch))) (i : ℕ) (c : Coins) :
    TProg ((Coins × List Fp2) × List SlotRec × Acc) :=
  let V := shdVi tag Rp embDigest bInRow
  famPre (incPf V) (incDf V Dc) incBga
    (incHeadProg V c (pre c) (rootOfP tag 15 (TB c)) (rootOfP tag 14 (TA c))
      (rootOfP tag 12 (mTab 4 (cosetPt (rootFp 12)) (M c))) (fun ch => rootOfP tag 14 (TH c ch))) i

noncomputable def incU1MaskProg {α Coins : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (pre : Coins → TProg α)
    (TB TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (Dc : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
      (incCtx (shdVi tag Rp embDigest bInRow).pub ch))) (c : Coins) :=
  bMaskProg 4 (fun y => M y.1.1) (fun y => y.2.2.fs ++ y.2.2.hostFs)
    (incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc 4 c)

noncomputable def incU1OpenAProg {α Coins : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (pre : Coins → TProg α)
    (TB TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (Dc : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
      (incCtx (shdVi tag Rp embDigest bInRow).pub ch))) (c : Coins) :=
  bOpenProg ⟨12, 4, 256, 256⟩ 3 (fun y => TA y.1.1.1) (fun y => y.1.2.2.claims.a)
    (incU1MaskProg tag Rp embDigest bInRow pre TB TA M TH Dc c)

noncomputable def incU1OpenHProg {α Coins : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (pre : Coins → TProg α)
    (TB TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (Dc : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
      (incCtx (shdVi tag Rp embDigest bInRow).pub ch))) (c : Coins) :=
  let V := shdVi tag Rp embDigest bInRow
  bOpenProg ⟨12, 4, 256, 256⟩ 4 (fun y => TH y.1.1.1.1 y.1.1.1.2)
    (fun y => y.1.1.2.2.claims.h ++ [V.lay.logupSumClaim])
    (incU1OpenAProg tag Rp embDigest bInRow pre TB TA M TH Dc c)

theorem incU1SlotEndProg_sep_sq {α Coins : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow mPre : ℕ) (key : Option Dig) (pre : Coins → TProg α)
    (TB TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (Dc : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
      (incCtx (shdVi tag Rp embDigest bInRow).pub ch)))
    (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c)) (i : ℕ) (hi : i ≤ 4) (c : Coins) :
    TProg.Sep key (incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc i c)
      ∧ SqLE (mPre + 117) (incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc i c) := by
  let V := shdVi tag Rp embDigest bInRow
  have hhdSq : SqLE (mPre + 15) (incHeadProg V c (pre c) (rootOfP tag 15 (TB c)) (rootOfP tag 14 (TA c))
      (rootOfP tag 12 (mTab 4 (cosetPt (rootFp 12)) (M c))) (fun ch => rootOfP tag 14 (TH c ch))) := by
    have h := sqLE_incHeadProg V c (pre c) (rootOfP tag 15 (TB c)) (rootOfP tag 14 (TA c))
      (rootOfP tag 12 (mTab 4 (cosetPt (rootFp 12)) (M c))) (fun ch => rootOfP tag 14 (TH c ch)) mPre (hsq c)
    have hhd : incHeadDraws V.pub = 15 := (shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)).2.2.2.2
    rwa [hhd] at h
  exact ⟨sep_famPre _ _ _ key _ (sep_incHeadProg V key c (pre c) _ _ _ _ (hs c)) i,
    sqLE_mono _ ((mPre + 15) + 102) (mPre + 117)
      (sqLE_famPre (incPf V) (incDf V Dc) incBga _ i (mPre + 15) 102 hhdSq
        (fun x => incU1_famSqBound_le tag Rp embDigest bInRow x i hi)) (by omega)⟩

theorem incU1MaskProg_sep_sq {α Coins : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow mPre : ℕ) (key : Option Dig) (pre : Coins → TProg α)
    (TB TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (Dc : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
      (incCtx (shdVi tag Rp embDigest bInRow).pub ch)))
    (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c)) (c : Coins) :
    TProg.Sep key (incU1MaskProg tag Rp embDigest bInRow pre TB TA M TH Dc c)
      ∧ SqLE (mPre + 192) (incU1MaskProg tag Rp embDigest bInRow pre TB TA M TH Dc c) :=
  let hS := incU1SlotEndProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH Dc hs hsq 4 le_rfl c
  ⟨sep_bMaskProg key 4 _ _ _ hS.1,
   sqLE_mono _ _ (mPre + 192) (sqLE_bMaskProg 4 (mPre + 117) _ _ _ hS.2) (by norm_num [mQ])⟩

theorem incU1OpenAProg_sep_sq {α Coins : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow mPre : ℕ) (key : Option Dig) (pre : Coins → TProg α)
    (TB TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (hrA : ∀ c, (TA c).rows.length ≤ 41)
    (Dc : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
      (incCtx (shdVi tag Rp embDigest bInRow).pub ch)))
    (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c)) (c : Coins) :
    TProg.Sep key (incU1OpenAProg tag Rp embDigest bInRow pre TB TA M TH Dc c)
      ∧ SqLE (mPre + 300) (incU1OpenAProg tag Rp embDigest bInRow pre TB TA M TH Dc c) :=
  let hM := incU1MaskProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH Dc hs hsq c
  ⟨sep_bOpenProg key _ 3 _ _ _ hM.1,
   sqLE_mono _ _ (mPre + 300)
     (sqLE_bOpenProg ⟨12, 4, 256, 256⟩ 3 41 (mPre + 192) _ _ _ hM.2 (fun y => hrA y.1.1.1)) (by dsimp only; omega)⟩

theorem incU1OpenHProg_sep_sq {α Coins : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow mPre : ℕ) (key : Option Dig) (pre : Coins → TProg α)
    (TB TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (hrA : ∀ c, (TA c).rows.length ≤ 41) (hrH : ∀ c ch, (TH c ch).rows.length ≤ 76)
    (Dc : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
      (incCtx (shdVi tag Rp embDigest bInRow).pub ch)))
    (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c)) (c : Coins) :
    TProg.Sep key (incU1OpenHProg tag Rp embDigest bInRow pre TB TA M TH Dc c)
      ∧ SqLE (mPre + 444) (incU1OpenHProg tag Rp embDigest bInRow pre TB TA M TH Dc c) :=
  let hA := incU1OpenAProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH hrA Dc hs hsq c
  ⟨sep_bOpenProg key _ 4 _ _ _ hA.1,
   sqLE_mono _ _ (mPre + 444)
     (sqLE_bOpenProg ⟨12, 4, 256, 256⟩ 4 76 (mPre + 300) _ _ _ hA.2 (fun y => hrH y.1.1.1.1 y.1.1.1.2)) (by dsimp only; omega)⟩

/-- **Concrete W16R2 Stage IN-C per-segment `startSite` family** (`SiteIdx incSegCount`,
`3/20/4/4/8/13/0`, with `TB` hashed at depth `15` for `w16r2Prm`). -/
noncomputable def incU1SegSite {α Coins : Type} [Fintype Coins] [Nonempty Coins]
    (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hdom : domain.length ≠ 35)
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hV : Rp.inp.V = 131072) (embDigest : Dig) (bInRow : ℕ)
    (pre : Coins → TProg α) (mPre : ℕ) (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c))
    (hmPre : mPre + 1000 < 2 ^ 64)
    (TB TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (hrA : ∀ c, (TA c).rows.length ≤ 41) (hrH : ∀ c ch, (TH c ch).rows.length ≤ 76)
    (Dc : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
      (incCtx (shdVi tag Rp embDigest bInRow).pub ch)))
    (collA : OpenCollFamily Lq Coins 3) (collH : OpenCollFamily Lq Coins 6) :
    SiteIdx incSegCount → ProtocolClassify.Site (QB Lq) Coins shdP_K :=
  let V := shdVi tag Rp embDigest bInRow
  let preS := incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc
  let preM := incU1MaskProg tag Rp embDigest bInRow pre TB TA M TH Dc
  let preA := incU1OpenAProg tag Rp embDigest bInRow pre TB TA M TH Dc
  let preH := incU1OpenHProg tag Rp embDigest bInRow pre TB TA M TH Dc
  let hS := fun i (hi : i ≤ 4) c => incU1SlotEndProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH Dc hs hsq i hi c
  let hM := fun c => incU1MaskProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH Dc hs hsq c
  let hA := fun c => incU1OpenAProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH hrA Dc hs hsq c
  let hH := fun c => incU1OpenHProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH hrA hrH Dc hs hsq c
  fun ⟨kind, idx⟩ =>
    match kind, idx with
    | ⟨0, _⟩, ⟨0, _⟩ => openDepStartSite Lq hLq key domain hdom 3 39 preM (fun c => (hM c).1)
        (fun c dg => noWrap_start_of_sqLE (sqLE_drawProg 43 (mPre + 192) (preM c) (hM c).2) (by omega) dg)
    | ⟨0, _⟩, ⟨1, _⟩ => openDepStartSite Lq hLq key domain hdom 4 74 preA (fun c => (hA c).1)
        (fun c dg => noWrap_start_of_sqLE (sqLE_drawProg 79 (mPre + 300) (preA c) (hA c).2) (by omega) dg)
    | ⟨0, _⟩, ⟨2, _⟩ => openDepStartSite Lq hLq key domain hdom 1 3 preH (fun c => (hH c).1)
        (fun c dg => noWrap_start_of_sqLE (sqLE_drawProg 5 (mPre + 444) (preH c) (hH c).2) (by omega) dg)
    | ⟨0, _⟩, ⟨n + 3, h⟩ => by have hf : False := Nat.not_lt.mpr (Nat.le_add_left 3 n) h; cases hf
    | ⟨1, _⟩, idx =>
      finApp3
        (openK1Site Lq hLq key domain hdom 3 39 3 preM (fun c => (hM c).1)
          (fun j hj c dg => noWrap_start_of_sqLE (sqLE_drawProg j (mPre + 192) (preM c) (hM c).2) (by omega) dg) collA)
        (openK1Site Lq hLq key domain hdom 4 74 6 preA (fun c => (hA c).1)
          (fun j hj c dg => noWrap_start_of_sqLE (sqLE_drawProg j (mPre + 300) (preA c) (hA c).2) (by omega) dg) collH)
        (openZeroStartSite Lq hLq key domain hdom 1 3 preH (fun c => (hH c).1)
          (fun j hj c dg => noWrap_start_of_sqLE (sqLE_drawProg j (mPre + 444) (preH c) (hH c).2) (by omega) dg)) idx
    | ⟨2, _⟩, idx =>
      depCStartSite Lq hLq key domain hdom (incPf V) (preS idx.val) idx.val
        (fun c => (hS idx.val (Nat.le_of_lt idx.isLt) c).1)
        (fun c dg => noWrap_start_of_sqLE
          (sqLE_depCProg (incPf V) (preS idx.val c) idx.val (mPre + 117) 20 (hS idx.val (Nat.le_of_lt idx.isLt) c).2
            (fun _ => incU1_draws_le_20 Rp embDigest _))
          (by omega) dg)
    | ⟨3, _⟩, idx =>
      listPairSite incExtList (fun s r =>
        if h4 : s < 4 then
          depEStartSite Lq hLq key domain hdom (incPf V) (incDf V Dc) incBga (preS s) s (min r 20)
            (fun c => (hS s (Nat.le_of_lt h4) c).1)
            (fun c dg => noWrap_start_of_sqLE
              (sqLE_depEProg (incPf V) (incDf V Dc) incBga (preS s c) s (min r 20) (mPre + 117) 20 (hS s (Nat.le_of_lt h4) c).2
                (fun _ => incU1_draws_le_20 Rp embDigest _))
              (by omega) dg)
        else shdP_emptySite Lq) idx
    | ⟨4, _⟩, idx =>
      listPairSite incNzList (fun s j =>
        if h4 : s < 4 then
          drawZeroStartSite Lq hLq key domain hdom (min j 20) (preS s)
            (fun c => (hS s (Nat.le_of_lt h4) c).1)
            (fun c dg => noWrap_start_of_sqLE
              (sqLE_drawProg (min j 20) (mPre + 117) (preS s c) (hS s (Nat.le_of_lt h4) c).2) (by omega) dg)
        else shdP_emptySite Lq) idx
    | ⟨5, _⟩, idx =>
      shdP_incAlphaStartSite Lq hLq key domain hdom tag Rp hV embDigest bInRow pre
        (fun c => rootOfP tag 15 (TB c)) (fun c => rootOfP tag 14 (TA c))
        (fun c => rootOfP tag 12 (mTab 4 (cosetPt (rootFp 12)) (M c))) hs
        (fun j c dg => noWrap_start_of_sqLE
          (sqLE_incHeadDrawProg V (pre c) _ _ _ (2 + j.val) mPre (hsq c)) (by have := j.isLt; omega) dg) idx
    | ⟨6, _⟩, idx => by have hf : False := Nat.not_lt_zero idx.val idx.isLt; cases hf
    | ⟨k + 7, h⟩, _ => by have hf : False := Nat.not_lt.mpr (Nat.le_add_left 7 k) h; cases hf

theorem incU1SegSite_k_delta {α Coins : Type} [Fintype Coins] [Nonempty Coins]
    (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hdom : domain.length ≠ 35)
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hV : Rp.inp.V = 131072) (embDigest : Dig) (bInRow : ℕ)
    (pre : Coins → TProg α) (mPre : ℕ) (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c))
    (hmPre : mPre + 1000 < 2 ^ 64)
    (TB TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (hrA : ∀ c, (TA c).rows.length ≤ 41) (hrH : ∀ c ch, (TH c ch).rows.length ≤ 76)
    (Dc : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
      (incCtx (shdVi tag Rp embDigest bInRow).pub ch)))
    (collA : OpenCollFamily Lq Coins 3) (collH : OpenCollFamily Lq Coins 6)
    (i : SiteIdx incSegCount) :
    (incU1SegSite Lq hLq key domain hdom tag Rp hV embDigest bInRow pre mPre hs hsq hmPre TB TA M TH hrA hrH Dc collA collH i).k
      ≤ kPer gP (2 ^ 17) (2 ^ 20) i.1
    ∧ (incU1SegSite Lq hLq key domain hdom tag Rp hV embDigest bInRow pre mPre hs hsq hmPre TB TA M TH hrA hrH Dc collA collH i).δ = 0 := by
  rcases i with ⟨kind, idx⟩
  match kind, idx with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨le_rfl, rfl⟩
  | ⟨0, _⟩, ⟨n + 3, h⟩ => have hf : False := Nat.not_lt.mpr (Nat.le_add_left 3 n) h; cases hf
  | ⟨1, _⟩, idx =>
    exact finApp3_prop _ _ _ (fun (s : ProtocolClassify.Site (QB Lq) Coins shdP_K) => s.k ≤ 1 ∧ s.δ = 0)
      (fun j => openK1Site_k_delta Lq hLq key domain hdom 3 39 3 _ _ _ collA j)
      (fun j => openK1Site_k_delta Lq hLq key domain hdom 4 74 6 _ _ _ collH j)
      (fun j => let hk := openZeroStartSite_k_delta Lq hLq key domain hdom 1 3 _ _ _ j; ⟨hk.1.le, hk.2⟩) idx
  | ⟨2, _⟩, _ => exact ⟨le_rfl, rfl⟩
  | ⟨3, _⟩, idx =>
    exact listPairSite_prop incExtList _ (fun (s : ProtocolClassify.Site (QB Lq) Coins shdP_K) => s.k ≤ 2 ∧ s.δ = 0) (fun s _ => by
      by_cases h4 : s < 4
      · rw [dite_eq_left h4]; exact ⟨le_rfl, rfl⟩
      · rw [dite_eq_right h4]; exact ⟨by change 0 ≤ 2; omega, rfl⟩) idx
  | ⟨4, _⟩, idx =>
    exact listPairSite_prop incNzList _ (fun (s : ProtocolClassify.Site (QB Lq) Coins shdP_K) => s.k ≤ 1 ∧ s.δ = 0) (fun s _ => by
      by_cases h4 : s < 4
      · rw [dite_eq_left h4]; exact ⟨le_rfl, rfl⟩
      · rw [dite_eq_right h4]; exact ⟨by change 0 ≤ 1; omega, rfl⟩) idx
  | ⟨5, _⟩, _ => exact ⟨le_rfl, rfl⟩
  | ⟨6, _⟩, idx => have hf : False := Nat.not_lt_zero idx.val idx.isLt; cases hf
  | ⟨k + 7, h⟩, _ => have hf : False := Nat.not_lt.mpr (Nat.le_add_left 7 k) h; cases hf

/-- **W16R2 Stage IN-C per-segment refusal cover** (depth `15` `TB`): whenever `incProve` refuses on
`shdVi`, one of the `incSegCount` (`3/20/4/4/8/13/0`) `startSite`s in `incU1SegSite` fires. -/
theorem incU1Seg_refuse_cover {α Coins : Type} [Fintype Coins] [Nonempty Coins]
    (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hdom : domain.length ≠ 35)
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hIn : Rp.inp.Valid) (hV : Rp.inp.V = 131072)
    (embDigest : Dig) (bInRow : ℕ)
    (pre : Coins → TProg α) (mPre : ℕ) (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c))
    (hmPre : mPre + 1000 < 2 ^ 64)
    (TB TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (hrA : ∀ c, (TA c).rows.length ≤ 41) (hrH : ∀ c ch, (TH c ch).rows.length ≤ 76)
    (Dc : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
      (incCtx (shdVi tag Rp embDigest bInRow).pub ch)))
    (collA : OpenCollFamily Lq Coins 3) (collH : OpenCollFamily Lq Coins 6)
    (G : QB Lq → Dig) (c : Coins) (D : IncData (shdVi tag Rp embDigest bInRow))
    (hB : D.bRoot = rootOf (liftH G) tag 15 (TB c))
    (hA : D.aRoot = rootOf (liftH G) tag 14 (TA c))
    (hM : D.maskRoot = rootOf (liftH G) tag 12 (mTab 4 (cosetPt (rootFp 12)) (M c)))
    (hH : ∀ ch, D.hRoot ch = rootOf (liftH G) tag 14 (TH c ch))
    (hD : D.slot = Dc c)
    (hMO : D.mOpen = bMask (liftH G) tag shdP_U shdP_hbij (M c) 4)
    (hAO : D.aOpen = bOpen (liftH G) tag ⟨12, 4, 256, 256⟩ 14 (TA c))
    (hHO : D.hOpen = bOpen (liftH G) tag ⟨12, 4, 256, 256⟩ 14
      (TH c (incCh (liftH G) (shdVi tag Rp embDigest bInRow) D ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).1))
    (hAudA : ∀ sps recs acc t4,
      let V := shdVi tag Rp embDigest bInRow
      let ch := (incCh (liftH G) V D ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).1
      stSlotsProve (liftH G) (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN) (D.slot ch) Fp2.zero Fp2.zero Fp2.zero 4 [] 0 {}
        (absorbRoot (liftH G) (incCh (liftH G) V D ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).2 labH (D.hRoot ch) V.lay.hRows V.lay.logN)
        = .ok (sps, recs, acc, t4) →
      OpenAuditOk ⟨V.lay.aRows, V.lay.aSiteRows, none, V.lay.aProx, incAGroups⟩ 12 3 3 collA G c acc.claims.a)
    (hAudH : ∀ sps recs acc t4,
      let V := shdVi tag Rp embDigest bInRow
      let ch := (incCh (liftH G) V D ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).1
      stSlotsProve (liftH G) (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN) (D.slot ch) Fp2.zero Fp2.zero Fp2.zero 4 [] 0 {}
        (absorbRoot (liftH G) (incCh (liftH G) V D ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).2 labH (D.hRoot ch) V.lay.hRows V.lay.logN)
        = .ok (sps, recs, acc, t4) →
      OpenAuditOk ⟨V.lay.hRows, V.lay.hSiteRows, some V.lay.hURows, V.lay.hProx, incHGroups⟩ 12 4 6 collH G c (acc.claims.h ++ [V.lay.logupSumClaim]))
    (href : incProve (liftH G) (shdVi tag Rp embDigest bInRow) D
      ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1 = .error ()) :
    ∃ i : SiteIdx incSegCount,
      (incU1SegSite Lq hLq key domain hdom tag Rp hV embDigest bInRow pre mPre hs hsq hmPre
        TB TA M TH hrA hrH Dc collA collH i).fires shdP_U G c := by
  let V := shdVi tag Rp embDigest bInRow
  let t0 := Tr.newKeyed (liftH G) domain key
  let tStart := ((pre c).final (liftH G) t0).1
  let ch := (incCh (liftH G) V D tStart).1
  let hd := fun c' => incHeadProg V c' (pre c') (rootOfP tag 15 (TB c')) (rootOfP tag 14 (TA c'))
    (rootOfP tag 12 (mTab 4 (cosetPt (rootFp 12)) (M c'))) (fun ch' => rootOfP tag 14 (TH c' ch'))
  have hF : (hd c).final (liftH G) t0
      = (absorbRoot (liftH G) (incCh (liftH G) V D tStart).2 labH (D.hRoot ch) V.lay.hRows V.lay.logN, (c, ch)) := by
    rw [final_incHeadProg]; dsimp only [tStart, ch]; unfold incCh; rw [hB, hA, hM, hH]
  have hS := fun i (hi : i ≤ 4) c' => incU1SlotEndProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH Dc hs hsq i hi c'
  unfold incProve at href
  split_ifs at href with hbad
  · obtain ⟨j, hj⟩ := shdP_incAlphaBad_cover Lq hLq key domain hdom tag Rp hIn hV embDigest bInRow pre
      (fun c' => rootOfP tag 15 (TB c')) (fun c' => rootOfP tag 14 (TA c'))
      (fun c' => rootOfP tag 12 (mTab 4 (cosetPt (rootFp 12)) (M c'))) hs
      (fun j c' dg => noWrap_start_of_sqLE (sqLE_incHeadDrawProg V (pre c') _ _ _ (2 + j.val) mPre (hsq c'))
        (by have := j.isLt; omega) dg) G c D hB hA hM hbad
    exact ⟨⟨⟨5, by norm_num⟩, j⟩, hj⟩
  · split at href
    · rename_i e he; cases e
      rw [stSlotsProve_eq_fam, hD] at he
      have hrB : ∀ i, i < 4 → slotN (incPf V (c, ch) i) i ≤ 20 := fun i hi => by
        have hsh := incU1_slotShape_eq tag Rp embDigest bInRow (incCtx V.pub ch) i
        change (slotShape ((shdVi tag Rp embDigest bInRow).bp (incCtx V.pub ch)) i).1
          + (slotShape ((shdVi tag Rp embDigest bInRow).bp (incCtx V.pub ch)) i).2.1 ≤ 20
        rw [hsh]; interval_cases i <;> decide
      have hchLen : ch.length = 15 := by
        unfold ch incCh
        rw [chalVec_length]; exact (shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)).2.2.2.2
      obtain ⟨i, hi, ti, recs, acc, hY, hcs, _, _, hcase⟩ :=
        fam_startCover_ext Lq hLq key domain hdom (incPf V) (incDf V Dc) incBga hd
          (fun c' => sep_incHeadProg V key c' (pre c') _ _ _ _ (hs c')) 4 20
          (fun i hi c' dg => noWrap_start_of_sqLE
            (sqLE_depCProg (incPf V) (incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc i c') i (mPre + 117) 20
              (hS i (Nat.le_of_lt hi) c').2
              (fun _ => incU1_draws_le_20 Rp embDigest _))
            (by omega) dg)
          (fun i hi m hm c' dg => noWrap_start_of_sqLE
            (sqLE_depEProg (incPf V) (incDf V Dc) incBga (incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc i c') i m (mPre + 117) 20
              (hS i (Nat.le_of_lt hi) c').2
              (fun _ => incU1_draws_le_20 Rp embDigest _))
            (by omega) dg) G c (c, ch) _ hrB hF he
      rcases hcase with ⟨e', hdefErr⟩ | hC | ⟨j, hm, hE⟩ | ⟨df, hdf, hdet⟩
      · obtain ⟨p, hpMem, hp1, hp0⟩ := shdP_incDefine_refuses Rp embDigest bInRow (incCtx V.pub ch) i hi
          (histOf (incBga (c, ch)).1 (incBga (c, ch)).2.1 (incBga (c, ch)).2.2 recs)
          (Tr.challengeFp2Vec (liftH G) ti ((incPf V (c, ch) i).draws i)).1
          (chalVec_length (liftH G) _ _) (chalVec_canon (liftH G) _ _) e' hdefErr
        have hp2Lt : p.2 < incDraws (shdP_incPub Rp embDigest (embFoldL Rp.inp)) i := by
          rw [incU1_draws_eq, ← hp1]
          exact (show ∀ q ∈ incNzList, q.2 < (match q.1 with | 0 => 8 | 1 => 17 | 2 => 20 | _ => 0) by decide) p hpMem
        have hp2Le : p.2 ≤ 20 := (show ∀ q ∈ incNzList, q.2 ≤ 20 by decide) p hpMem
        have hfire : (drawZeroStartSite Lq hLq key domain hdom (min p.2 20)
            (incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc i)
            (fun c' => (hS i (Nat.le_of_lt hi) c').1)
            (fun c' dg => noWrap_start_of_sqLE
              (sqLE_drawProg (min p.2 20) (mPre + 117) _ (hS i (Nat.le_of_lt hi) c').2) (by omega) dg)).fires shdP_U G c := by
          rw [drawZeroStartSite_fires_congr Lq hLq key domain hdom (min p.2 20) p.2 (Nat.min_eq_left hp2Le) _ _
            (fun c' => (hS i (Nat.le_of_lt hi) c').1) _
            (fun c' dg => noWrap_start_of_sqLE (sqLE_drawProg p.2 (mPre + 117) _ (hS i (Nat.le_of_lt hi) c').2) (by omega) dg)]
          rw [drawZeroStartSite_fires_at Lq hLq key domain hdom (incDraws (shdP_incPub Rp embDigest (embFoldL Rp.inp)) i) p.2 hp2Lt]
          change ((((incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc i c).final (liftH G) t0).1.challengeFp2Vec (liftH G) _).1.getD p.2 Fp2.zero).isZero = true
          rw [show (incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc i c).final (liftH G) t0 = (ti, ((c, ch), recs, acc)) from hY]
          exact hp0
        obtain ⟨idx, hidx⟩ := listPairSite_of_mem incNzList
          (fun s j => if h4 : s < 4 then drawZeroStartSite Lq hLq key domain hdom (min j 20)
            (incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc s) (fun c' => (hS s (Nat.le_of_lt h4) c').1)
            (fun c' dg => noWrap_start_of_sqLE (sqLE_drawProg (min j 20) (mPre + 117) _ (hS s (Nat.le_of_lt h4) c').2) (by omega) dg)
            else shdP_emptySite Lq)
          (fun site => site.fires shdP_U G c) p.1 p.2 hpMem (by rw [hp1, dite_eq_left hi]; exact hfire)
        exact ⟨⟨⟨4, by norm_num⟩, idx⟩, hidx⟩
      · refine ⟨⟨⟨2, by norm_num⟩, ⟨i, hi⟩⟩, ?_⟩
        exact (depCStartSite_fires_irrel Lq hLq key domain hdom (incPf V)
          (incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc i) i
          _ (fun c' => (hS i (Nat.le_of_lt hi) c').1) _ _ G c).mp hC
      · have hshape := incU1_slotShape_eq tag Rp embDigest bInRow (incCtx V.pub ch) i
        have hj0 : j.val = 0 := by
          have hlt := j.isLt
          change j.val < (slotShape ((shdVi tag Rp embDigest bInRow).bp (incCtx V.pub ch)) i).2.1 at hlt
          rw [hshape] at hlt
          have hlt1 : j.val < 1 := by interval_cases i <;> exact hlt
          omega
        let r := (slotShape (incPf V (c, ch) i) i).1 + j.val
        have hmem : (i, r) ∈ incExtList := by
          change (i, (slotShape ((shdVi tag Rp embDigest bInRow).bp (incCtx V.pub ch)) i).1 + j.val) ∈ incExtList
          rw [hshape, hj0]; interval_cases i <;> decide
        have hrLe : r ≤ 20 := Nat.le_of_lt hm
        obtain ⟨idx, hidx⟩ := listPairSite_of_mem incExtList
          (fun s r' => if h4 : s < 4 then depEStartSite Lq hLq key domain hdom (incPf V) (incDf V Dc) incBga
            (incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc s) s (min r' 20)
            (fun c' => (hS s (Nat.le_of_lt h4) c').1)
            (fun c' dg => noWrap_start_of_sqLE (sqLE_depEProg (incPf V) (incDf V Dc) incBga _ s (min r' 20) (mPre + 117) 20
              (hS s (Nat.le_of_lt h4) c').2 (fun _ => incU1_draws_le_20 Rp embDigest _))
              (by omega) dg) else shdP_emptySite Lq)
          (fun site => site.fires shdP_U G c) i r hmem (by
            rw [dite_eq_left hi]
            exact (depEStartSite_fires_congr Lq hLq key domain hdom (incPf V) (incDf V Dc) incBga _ i r (min r 20)
              (Nat.min_eq_left hrLe).symm _ _ _ _ G c).mp hE)
        exact ⟨⟨⟨3, by norm_num⟩, idx⟩, hidx⟩
      · let histI := histOf Fp2.zero Fp2.zero Fp2.zero recs
        let drI := (ti.challengeFp2Vec (liftH G) ((incPf V (c, ch) i).draws i)).1
        let rhoAll := slotRho (liftH G) (incPf V (c, ch) i) (incDf V Dc (c, ch) i) i histI acc ti df
        let selI := Block.oneMinusProd (rhoAll.drop (slotShape (incPf V (c, ch) i) i).1)
        let scI := (slotSP (liftH G) (incPf V (c, ch) i) (incDf V Dc (c, ch) i) i histI acc ti df).scalar
        let rhoI := rhoAll.take (slotShape (incPf V (c, ch) i) i).1
        let termsI := (slotSP (liftH G) (incPf V (c, ch) i) (incDf V Dc (c, ch) i) i histI acc ti df).terms
        have hrhoLen : rhoI.length = (slotShape (V.bp (incCtx V.pub ch)) i).1 := by
          dsimp only [rhoI, rhoAll]; rw [List.length_take, slotRho_length]; unfold slotN; exact Nat.min_eq_left (by omega)
        obtain ⟨hchk, ⟨_, hv⟩, ⟨_, hvs⟩⟩ := shdP_inc_slotChecks_ok tag Rp embDigest bInRow ch hchLen i hi histI acc hcs drI
          (chalVec_length (liftH G) _ _) (chalVec_canon (liftH G) _ _) df hdf selI scI rhoI termsI hrhoLen
        rcases hdet with ⟨_, he1⟩ | ⟨_, he2⟩ | ⟨_, he3⟩
        · have hf : (Except.ok () : Except String Unit) = .error _ := hchk.symm.trans he1; cases hf
        · have hf : (Except.ok _ : Except String Fp2) = .error _ := hv.symm.trans he2; cases hf
        · have hf : (Except.ok _ : Except String (List Fp2)) = .error _ := hvs.symm.trans he3; cases hf
    · rename_i sps recs acc t4 hsl
      have hPost := shdP_inc_postSlots (liftH G) tag Rp embDigest bInRow ch (D.slot ch) _ sps recs acc t4 hsl
      rw [ite_eq_right (not_not.mpr hPost.1)] at href
      have hEnd : (incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc 4 c).final (liftH G) t0 = (t4, ((c, ch), recs, acc)) := by
        rw [incU1SlotEndProg, final_famPre (liftH G) (incPf V) (incDf V Dc) incBga (hd c) 4 t0 sps recs acc t4
          (by rw [hF, ← stSlotsProve_eq_fam, ← hD]; exact hsl), hF]
      have hMask : ((incU1MaskProg tag Rp embDigest bInRow pre TB TA M TH Dc c).final (liftH G) t0).1
            = (bMask (liftH G) tag shdP_U shdP_hbij (M c) 4 (acc.fs ++ acc.hostFs) t4).2
          ∧ ((incU1MaskProg tag Rp embDigest bInRow pre TB TA M TH Dc c).final (liftH G) t0).2.1 = ((c, ch), recs, acc) := by
        have h := final_bMaskProg (liftH G) tag 4 (fun y => M y.1.1) (fun y => y.2.2.fs ++ y.2.2.hostFs)
          (incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc 4 c) t0
        rw [hEnd] at h; exact h
      have ht5 : ((incU1MaskProg tag Rp embDigest bInRow pre TB TA M TH Dc c).final (liftH G) t0).1
          = (D.mOpen (acc.fs ++ acc.hostFs) t4).2 := by rw [hMO]; exact hMask.1
      have haRows : V.lay.aRows = 41 := (shdP_incLay_nums Rp embDigest (embFoldL Rp.inp)).1
      have hhRows : V.lay.hRows = 76 := (shdP_incLay_nums Rp embDigest (embFoldL Rp.inp)).2.1
      have haProx : V.lay.aProx = 39 := by unfold Lay.aRows at haRows; omega
      have hhProx : V.lay.hProx = 74 := by unfold Lay.hRows at hhRows; omega
      have hM := fun c' => incU1MaskProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH Dc hs hsq c'
      have hA' := fun c' => incU1OpenAProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH hrA Dc hs hsq c'
      have hH' := fun c' => incU1OpenHProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH hrA hrH Dc hs hsq c'
      have hAudA' := hAudA sps recs acc t4 hsl
      have hAudH' := hAudH sps recs acc t4 hsl
      cases hcA : V.checkOpening (liftH G) .a acc.claims.a (D.mOpen (acc.fs ++ acc.hostFs) t4).2 with
      | error e =>
        change checkOpeningExec (liftH G) ⟨V.lay.aRows, V.lay.aSiteRows, none, V.lay.aProx, incAGroups⟩ 12 acc.claims.a _ = .error e at hcA
        rw [← ht5, haRows, haProx] at hcA
        rw [haRows, haProx] at hAudA'
        rcases checkOpeningFull_startCover Lq hLq key domain hdom ⟨41, V.lay.aSiteRows, none, 39, incAGroups⟩ 12 3 3
            (incU1MaskProg tag Rp embDigest bInRow pre TB TA M TH Dc) (fun c' => (hM c').1)
            (fun c' dg => noWrap_start_of_sqLE (sqLE_drawProg 43 (mPre + 192) _ (hM c').2) (by omega) dg)
            (fun j hj c' dg => noWrap_start_of_sqLE (sqLE_drawProg j (mPre + 192) _ (hM c').2) (by dsimp only at hj; omega) dg)
            collA (by dsimp only; omega) G c acc.claims.a hAudA' e hcA with h0 | ⟨j, hj⟩
        · exact ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, h0⟩
        · refine ⟨⟨⟨1, by decide⟩, ⟨j.val, by change j.val < 20; omega⟩⟩, ?_⟩
          change ProtocolClassify.Site.fires shdP_U
            (finApp3 (m₁ := (3 + 1) + 3) (m₂ := (4 + 1) + 6) (m₃ := 1 + 1) _ _ _ ⟨j.val, by omega⟩) G c
          rw [finApp3_1]; exact hj
      | ok _ =>
        have hOpenA : ((incU1OpenAProg tag Rp embDigest bInRow pre TB TA M TH Dc c).final (liftH G) t0).1
              = (bOpen (liftH G) tag ⟨12, 4, 256, 256⟩ 14 (TA c) acc.claims.a
                  (D.mOpen (acc.fs ++ acc.hostFs) t4).2).2
            ∧ ((incU1OpenAProg tag Rp embDigest bInRow pre TB TA M TH Dc c).final (liftH G) t0).2.1.1 = ((c, ch), recs, acc) := by
          have h := final_bOpenProg (liftH G) tag ⟨12, 4, 256, 256⟩ 14 3 (by norm_num [PcsPrm.nn]) (by norm_num)
            (fun y => TA y.1.1.1) (fun y => y.1.2.2.claims.a)
            (incU1MaskProg tag Rp embDigest bInRow pre TB TA M TH Dc c) t0 (by rw [hMask.2]; exact hAudA'.1.le)
          rw [hMask.2, ht5] at h
          exact ⟨h.1, (congrArg Prod.fst h.2).trans hMask.2⟩
        have ht6 : ((incU1OpenAProg tag Rp embDigest bInRow pre TB TA M TH Dc c).final (liftH G) t0).1
            = (D.aOpen acc.claims.a (D.mOpen (acc.fs ++ acc.hostFs) t4).2).2 := by
          rw [hAO]; exact hOpenA.1
        cases hcH : V.checkOpening (liftH G) .h (acc.claims.h ++ [V.lay.logupSumClaim])
            (D.aOpen acc.claims.a (D.mOpen (acc.fs ++ acc.hostFs) t4).2).2 with
        | error e =>
          change checkOpeningExec (liftH G) ⟨V.lay.hRows, V.lay.hSiteRows, some V.lay.hURows, V.lay.hProx, incHGroups⟩ 12 _ _ = .error e at hcH
          rw [← ht6, hhRows, hhProx] at hcH
          rw [hhRows, hhProx] at hAudH'
          rcases checkOpeningFull_startCover Lq hLq key domain hdom ⟨76, V.lay.hSiteRows, some V.lay.hURows, 74, incHGroups⟩ 12 4 6
              (incU1OpenAProg tag Rp embDigest bInRow pre TB TA M TH Dc) (fun c' => (hA' c').1)
              (fun c' dg => noWrap_start_of_sqLE (sqLE_drawProg 79 (mPre + 300) _ (hA' c').2) (by omega) dg)
              (fun j hj c' dg => noWrap_start_of_sqLE (sqLE_drawProg j (mPre + 300) _ (hA' c').2) (by dsimp only at hj; omega) dg)
              collH (by dsimp only; omega) G c _ hAudH' e hcH with h0 | ⟨j, hj⟩
          · exact ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, h0⟩
          · refine ⟨⟨⟨1, by decide⟩, ⟨7 + j.val, by change 7 + j.val < 20; omega⟩⟩, ?_⟩
            change ProtocolClassify.Site.fires shdP_U
              (finApp3 (m₁ := (3 + 1) + 3) (m₂ := (4 + 1) + 6) (m₃ := 1 + 1) _ _ _ ⟨((3 + 1) + 3) + j.val, by omega⟩) G c
            rw [finApp3_2]; exact hj
        | ok _ =>
          have hOpenH : ((incU1OpenHProg tag Rp embDigest bInRow pre TB TA M TH Dc c).final (liftH G) t0).1
              = (bOpen (liftH G) tag ⟨12, 4, 256, 256⟩ 14 (TH c ch) (acc.claims.h ++ [V.lay.logupSumClaim])
                  (D.aOpen acc.claims.a (D.mOpen (acc.fs ++ acc.hostFs) t4).2).2).2 := by
            have h := final_bOpenProg (liftH G) tag ⟨12, 4, 256, 256⟩ 14 4 (by norm_num [PcsPrm.nn]) (by norm_num)
              (fun y => TH y.1.1.1.1 y.1.1.1.2) (fun y => y.1.1.2.2.claims.h ++ [V.lay.logupSumClaim])
              (incU1OpenAProg tag Rp embDigest bInRow pre TB TA M TH Dc c) t0 (by rw [hOpenA.2]; exact hAudH'.1.le)
            have h1 := h.1; rw [hOpenA.2, ht6] at h1; exact h1
          have ht7 : ((incU1OpenHProg tag Rp embDigest bInRow pre TB TA M TH Dc c).final (liftH G) t0).1
              = (D.hOpen (acc.claims.h ++ [V.lay.logupSumClaim]) (D.aOpen acc.claims.a (D.mOpen (acc.fs ++ acc.hostFs) t4).2).2).2 := by
            rw [hHO]; exact hOpenH
          cases hcE : checkTokenEp (liftH G) acc.claims.inp V.geo.epDataRows V.pub.epN
              (D.hOpen (acc.claims.h ++ [V.lay.logupSumClaim]) (D.aOpen acc.claims.a (D.mOpen (acc.fs ++ acc.hostFs) t4).2).2).2 with
          | ok _ => dsimp only [V] at hcA hcH hcE; simp only [hcA, hcH, hcE] at href; cases href
          | error e =>
            rw [hPost.2, ← ht7] at hcE
            rcases openingChallenges_startCover_bd Lq hLq key domain hdom [1] 1 6 3 rfl (by omega)
                (incU1OpenHProg tag Rp embDigest bInRow pre TB TA M TH Dc) (fun c' => (hH' c').1)
                (fun c' dg => noWrap_start_of_sqLE (sqLE_drawProg 5 (mPre + 444) _ (hH' c').2) (by omega) dg)
                (fun j hj c' dg => noWrap_start_of_sqLE (sqLE_drawProg j (mPre + 444) _ (hH' c').2) (by omega) dg)
                G c e hcE with h0 | ⟨j, hj⟩
            · exact ⟨⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩, h0⟩
            · refine ⟨⟨⟨1, by decide⟩, ⟨18 + j.val, by change 18 + j.val < 20; omega⟩⟩, ?_⟩
              change ProtocolClassify.Site.fires shdP_U
                (finApp3 (m₁ := (3 + 1) + 3) (m₂ := (4 + 1) + 6) (m₃ := 1 + 1) _ _ _ ⟨((3 + 1) + 3) + ((4 + 1) + 6) + j.val, by omega⟩) G c
              rw [finApp3_3]; exact hj

end StageInU1SegRefusal

/-! ## 3. W16R2 Block `k` (`k < 26`) Per-Segment `startSite` Family & `blkU1Seg_refuse_cover` -/

section BlockU1SegRefusal

/-- Bad `α` set for one W16R2 (`export_u1`) block: union over all 16 `SC_TAB` columns of the
explicit distinct-value ranges `Finset.range (blkU1TabActiveLen 4 k)`, giving cardinality
`≤ 127,736 ≤ 2^17` while covering EVERY `j : TbIxU1` unconditionally! -/
noncomputable def blkU1AlphaBadSet (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) (ch : List Fp2) :
    Finset shdP_K :=
  Finset.univ.biUnion fun k : Fin 16 =>
    (Finset.range (blkU1TabActiveLen 4 k)).image fun i =>
      fold ((ch.getD 0 Fp2.zero).toK shdP_U) ((ch.getD 1 Fp2.zero).toK shdP_U)
        (tupK (tabTupU1 Pb (shieldShape Ly).nG k.val i))

/-- `blkU1AlphaBadSet` has cardinality at most `127,736` (`≤ 2^17 = 131,072`). -/
theorem blkU1AlphaBadSet_card (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) (ch : List Fp2) :
    (blkU1AlphaBadSet Ly Pb ch).card ≤ 127736 := by
  unfold blkU1AlphaBadSet
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun k _ => (Finset.card_image_le.trans (by rw [Finset.card_range]))).trans ?_
  exact sum_blkU1TabActiveLen_le 4 le_rfl

/-- Every `j : TbIxU1` folds into `blkU1AlphaBadSet` (unconditionally in `Ly` and `nG`). -/
theorem blkU1AlphaBadSet_mem_TU1 (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (ch : List Fp2) (j : TbIxU1) :
    fold ((ch.getD 0 Fp2.zero).toK shdP_U) ((ch.getD 1 Fp2.zero).toK shdP_U)
      (TU1 (K := shdP_K) Pb (shieldShape Ly).nG j) ∈ blkU1AlphaBadSet Ly Pb ch := by
  rcases j with ⟨k, b⟩
  let idx := Exec.msbIndex 14 b
  have hidxLt : idx < 2 ^ 14 := Exec.msbIndex_lt 14 b
  unfold blkU1AlphaBadSet TU1
  rw [Finset.mem_biUnion]
  refine ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ?_⟩
  by_cases h0 : k.val = 0
  · refine ⟨idx % 256, Finset.mem_range.mpr ?_, ?_⟩
    · unfold blkU1TabActiveLen; rw [ite_eq_left (by omega)]
      exact Nat.mod_lt idx (by norm_num)
    · refine congrArg (fun t => fold ((ch.getD 0 Fp2.zero).toK shdP_U) ((ch.getD 1 Fp2.zero).toK shdP_U) (tupK t)) ?_
      unfold tabTupU1 tabTupEU1
      rw [ite_eq_left h0, ite_eq_left h0, Nat.mod_mod]
  · by_cases h1 : k.val = 1
    · refine ⟨idx % 256, Finset.mem_range.mpr ?_, ?_⟩
      · unfold blkU1TabActiveLen; rw [ite_eq_left (by omega)]
        exact Nat.mod_lt idx (by norm_num)
      · refine congrArg (fun t => fold ((ch.getD 0 Fp2.zero).toK shdP_U) ((ch.getD 1 Fp2.zero).toK shdP_U) (tupK t)) ?_
        unfold tabTupU1 tabTupEU1
        rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left h1, ite_eq_left h1, Nat.mod_mod]
    · by_cases h2 : k.val = 2
      · refine ⟨idx, Finset.mem_range.mpr ?_, rfl⟩
        unfold blkU1TabActiveLen
        rw [ite_eq_right (by omega), ite_eq_left h2]
        omega
      · have hk3 : k.val - 3 < 13 := by have := k.isLt; omega
        have hpos : 0 < supW ((Exec.Block.DefW16.subW c0).getD (k.val - 3) 0) :=
          (tabRangeU1_ok (k.val - 3) hk3).2.2
        refine ⟨idx % supW ((Exec.Block.DefW16.subW c0).getD (k.val - 3) 0), Finset.mem_range.mpr ?_, ?_⟩
        · unfold blkU1TabActiveLen
          rw [ite_eq_right (by omega), ite_eq_right h2]
          exact Nat.mod_lt idx hpos
        · refine congrArg (fun t => fold ((ch.getD 0 Fp2.zero).toK shdP_U) ((ch.getD 1 Fp2.zero).toK shdP_U) (tupK t)) ?_
          unfold tabTupU1 tabTupEU1
          rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h1, ite_eq_right h1,
            ite_eq_right h2, ite_eq_right h2, Nat.mod_mod]

/-- W16R2 Block `k` LogUp zero-denominator event (`α` hits a folded table entry `TU1 j`). -/
def blkU1AlphaBadP (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) (b g a : Fp2) : Prop :=
  ∃ j : TbIxU1, a.toK shdP_U = fold (b.toK shdP_U) (g.toK shdP_U) (TU1 (K := shdP_K) Pb (shieldShape Ly).nG j)

/-- Concrete W16R2 Block `k` LogUp `α` `startSite` (`k = 127,736 ≤ 2^17`, `δ = 0`, Kind 5). -/
noncomputable def shdU1_blkAlphaStartSite {α Coins : Type} [Fintype Coins] [Nonempty Coins]
    (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hdom : domain.length ≠ 35)
    (P : BlockParams) (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    {rA rM : Coins → (HIn → Dig) → Dig} (preFrame : Coins → TProg α)
    (RA : ∀ c, RootProg (rA c)) (RM : ∀ c, RootProg (rM c))
    (hs : ∀ c, TProg.Sep key (preFrame c))
    (hn : ∀ c dg, TProg.NoWrap (blkAlphaProg P (preFrame c) (RA c) (RM c)) ⟨dg, 0, key⟩) :
    ProtocolClassify.Site (QB Lq) Coins shdP_K :=
  startSite Lq hLq key domain hdom (fun c => blkAlphaProg P (preFrame c) (RA c) (RM c))
    (blkU1AlphaBadSet Ly Pb) 127736 (blkU1AlphaBadSet_card Ly Pb)
    (fun c => sep_blkAlphaProg key P (preFrame c) (RA c) (RM c) (hs c)) hn

private theorem challengeFp2Vec_2_eq_u1 (H : HIn → Dig) (t : Tr) :
    (t.challengeFp2Vec H 2).1.getD 0 Fp2.zero = (t.challengeFp2 H).1
    ∧ (t.challengeFp2Vec H 2).1.getD 1 Fp2.zero = ((t.challengeFp2 H).2.challengeFp2 H).1
    ∧ challengeFp2Of (H ⟨(t.challengeFp2Vec H 2).2.key,
        squeezeMsg (t.challengeFp2Vec H 2).2.state (t.challengeFp2Vec H 2).2.counter⟩)
      = (((t.challengeFp2 H).2.challengeFp2 H).2.challengeFp2 H).1 :=
  ⟨rfl, rfl, rfl⟩

/-- Whenever `blkU1AlphaBadP` holds on `(coreB, coreG, coreA)`, `shdU1_blkAlphaStartSite` fires. -/
theorem shdU1_blkAlphaBad_cover {α Coins : Type} [Fintype Coins] [Nonempty Coins]
    (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hdom : domain.length ≠ 35)
    (P : BlockParams) (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    {rA rM : Coins → (HIn → Dig) → Dig} (preFrame : Coins → TProg α)
    (RA : ∀ c, RootProg (rA c)) (RM : ∀ c, RootProg (rM c))
    (hs : ∀ c, TProg.Sep key (preFrame c))
    (hn : ∀ c dg, TProg.NoWrap (blkAlphaProg P (preFrame c) (RA c) (RM c)) ⟨dg, 0, key⟩)
    (G : QB Lq → Dig) (c : Coins) (D : CoreData P)
    (hA : D.aRoot = rA c (liftH G)) (hM : D.maskRoot = rM c (liftH G))
    (hbad : blkU1AlphaBadP Ly Pb
      (coreB (liftH G) P D ((preFrame c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).1
      (coreG (liftH G) P D ((preFrame c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).1
      (coreA (liftH G) P D ((preFrame c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).1) :
    (shdU1_blkAlphaStartSite Lq hLq key domain hdom P Ly Pb preFrame RA RM hs hn).fires shdP_U G c := by
  obtain ⟨j, hj⟩ := hbad
  unfold shdU1_blkAlphaStartSite
  rw [startSite_fires]
  dsimp only
  rw [final_blkAlphaProg]
  dsimp only
  have hT2 : (absorbRoot (liftH G) ((preFrame c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1
      labA (rA c (liftH G)) P.aRows P.logCols).absorb (liftH G) labM (rM c (liftH G)).toList
      = coreT2 (liftH G) P D ((preFrame c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1 := by
    unfold coreT2; rw [hA, hM]
  rw [hT2]
  have hc := challengeFp2Vec_2_eq_u1 (liftH G)
    (coreT2 (liftH G) P D ((preFrame c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1)
  rw [hc.2.2]
  dsimp only [coreA, coreG, coreB] at hj
  rw [hj, ← hc.1, ← hc.2.1]
  exact blkU1AlphaBadSet_mem_TU1 Ly Pb _ j

/-- Per-slot nonzero draw indices of a W16R2 Shieldstral (`export_u1`) block
(`16` draws total across 8 slots). -/
def blkU1NzOf : ℕ → List ℕ
  | 2 => [13, 14] | 3 => [15] | 14 => [17, 18, 19] | 15 => [4, 5]
  | 16 => [4, 5] | 17 => [28, 29] | 18 => [7, 8, 9] | 19 => [31] | _ => []

/-- The 16 `(slot, drawIdx)` nonzero-checked draws of a W16R2 Shieldstral (`export_u1`) block. -/
def blkU1NzList : List (ℕ × ℕ) :=
  [(2, 13), (2, 14), (3, 15), (14, 17), (14, 18), (14, 19), (15, 4), (15, 5),
   (16, 4), (16, 5), (17, 28), (17, 29), (18, 7), (18, 8), (18, 9), (19, 31)]

private def blkU1MaxPub (s : ℕ) : ℕ :=
  [1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 3, 2, 2, 1, 2, 25, 1, 0, 0].getD s 0

private def privCountSU1 : List TabS → ℕ
  | [] => 0
  | .priv _ :: ts => 1 + privCountSU1 ts
  | _ :: ts => privCountSU1 ts

private def pubCountSU1 : List TabS → ℕ
  | [] => 0
  | .pub _ :: ts => 1 + pubCountSU1 ts
  | _ :: ts => pubCountSU1 ts

private def tabShapeOKbU1 (main ext : ℕ) : TabS → Bool
  | .priv p => decide (p.extRound < ext) && decide (p.coords.length = p.log)
  | .eq pt st => decide (st + pt.length ≤ main)
  | .pub _ => true

private def tabsShapeOKbU1 (main ext terms maxPub : ℕ) (ts : List TabS) : Bool :=
  decide (privCountSU1 ts = terms) && decide (pubCountSU1 ts ≤ maxPub) && ts.all (tabShapeOKbU1 main ext)

private theorem rawSlot_shieldU1_nonzero (cnA cnM s : ℕ) :
    (Exec.Block.DefW16.rawSlot (cfgU1 cnA cnM) s).nonzero = (Exec.Block.DefW16.rawSlot c0 s).nonzero := by
  by_cases h14 : s = 14
  · subst h14; rw [Exec.Block.DefW16.rawSlot_shieldU1_14_eq]
  · rw [Exec.Block.DefW16.rawSlot_shieldU1_ne14 cnA cnM s h14]

private theorem rawSlot_c0_tabs_shape :
    ∀ s : Fin 23,
      tabsShapeOKbU1 (Exec.Block.W16R2.shieldSlots.getD s.val (0, 0, 0)).1
        (Exec.Block.W16R2.shieldSlots.getD s.val (0, 0, 0)).2.1
        (Exec.Block.W16R2.shieldTerms.getD s.val 0) (blkU1MaxPub s.val)
        (Exec.Block.DefW16.rawSlot c0 s.val).tabs = true := by
  decide +kernel

private theorem rawSlot_c0_tabs_shape_at (s : ℕ) (hs : s < 23) :
    tabsShapeOKbU1 (Exec.Block.W16R2.shieldSlots.getD s (0, 0, 0)).1
      (Exec.Block.W16R2.shieldSlots.getD s (0, 0, 0)).2.1
      (Exec.Block.W16R2.shieldTerms.getD s 0) (blkU1MaxPub s)
      (Exec.Block.DefW16.rawSlot c0 s).tabs = true := by
  have h : ∀ (k : Fin 23) (n : ℕ), k.val = n →
      tabsShapeOKbU1 (Exec.Block.W16R2.shieldSlots.getD n (0, 0, 0)).1
        (Exec.Block.W16R2.shieldSlots.getD n (0, 0, 0)).2.1
        (Exec.Block.W16R2.shieldTerms.getD n 0) (blkU1MaxPub n)
        (Exec.Block.DefW16.rawSlot c0 n).tabs = true := by
    intro k n hkn; subst hkn; exact rawSlot_c0_tabs_shape k
  exact h ⟨s, hs⟩ s rfl

private theorem numTabs_privCountU1 (aB hB ioIn ioOut : ℕ) :
    ∀ (ts : List TabS) (ak hk pk : ℕ),
      privCountSU1 (Exec.Block.DefW16.numTabs aB hB ioIn ioOut ak hk pk ts) = privCountSU1 ts
  | [], _, _, _ => rfl
  | .priv _ :: ts, ak, hk, pk => by simp [Exec.Block.DefW16.numTabs, privCountSU1, numTabs_privCountU1]
  | .pub _ :: ts, ak, hk, pk => by simp [Exec.Block.DefW16.numTabs, privCountSU1, numTabs_privCountU1]
  | .eq _ _ :: ts, ak, hk, pk => by simp [Exec.Block.DefW16.numTabs, privCountSU1, numTabs_privCountU1]

private theorem numTabs_shape_okU1 (aB hB ioIn ioOut main ext : ℕ) :
    ∀ (ts : List TabS) (ak hk pk : ℕ), ts.all (tabShapeOKbU1 main ext) = true →
      (Exec.Block.DefW16.numTabs aB hB ioIn ioOut ak hk pk ts).all (tabShapeOKbU1 main ext) = true
  | [], _, _, _, _ => rfl
  | .priv _ :: ts, ak, hk, pk, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Exec.Block.DefW16.numTabs, List.all_cons, Bool.and_eq_true]
    exact ⟨h.1, numTabs_shape_okU1 aB hB ioIn ioOut main ext ts _ _ pk h.2⟩
  | .pub _ :: ts, ak, hk, pk, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Exec.Block.DefW16.numTabs, List.all_cons, Bool.and_eq_true]
    exact ⟨rfl, numTabs_shape_okU1 aB hB ioIn ioOut main ext ts ak hk (pk + 1) h.2⟩
  | .eq _ _ :: ts, ak, hk, pk, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Exec.Block.DefW16.numTabs, List.all_cons, Bool.and_eq_true]
    exact ⟨h.1, numTabs_shape_okU1 aB hB ioIn ioOut main ext ts ak hk pk h.2⟩

private theorem numTabs_pub_ltU1 (aB hB ioIn ioOut : ℕ) :
    ∀ (ts : List TabS) (ak hk pk i : ℕ),
      TabS.pub i ∈ Exec.Block.DefW16.numTabs aB hB ioIn ioOut ak hk pk ts → i < pk + pubCountSU1 ts
  | [], _, _, _, _, h => by cases h
  | .priv _ :: ts, ak, hk, pk, i, h => by
    rcases List.mem_cons.mp h with h1 | h2
    · cases h1
    · exact numTabs_pub_ltU1 aB hB ioIn ioOut ts _ _ pk i h2
  | .pub _ :: ts, ak, hk, pk, i, h => by
    rcases List.mem_cons.mp h with h1 | h2
    · cases h1; simp only [pubCountSU1]; omega
    · have ih := numTabs_pub_ltU1 aB hB ioIn ioOut ts ak hk (pk + 1) i h2; simp only [pubCountSU1]; omega
  | .eq _ _ :: ts, ak, hk, pk, i, h => by
    rcases List.mem_cons.mp h with h1 | h2
    · cases h1
    · exact numTabs_pub_ltU1 aB hB ioIn ioOut ts ak hk pk i h2

private theorem tabs_eval_filter_privU1 (ev : Exec.Block.Sym → Fp2) (pub : ℕ → List Fp2) :
    ∀ ts : List TabS, ((ts.map (TabS.eval ev pub)).filter Tab.isPriv).length = privCountSU1 ts
  | [] => rfl
  | .priv _ :: ts => by
    simp only [List.map_cons, TabS.eval, List.filter_cons, Tab.isPriv, ↓reduceIte,
      List.length_cons, privCountSU1, tabs_eval_filter_privU1]; omega
  | .pub _ :: ts => by
    simp only [List.map_cons, TabS.eval, List.filter_cons, Tab.isPriv, Bool.false_eq_true, ↓reduceIte,
      privCountSU1, tabs_eval_filter_privU1]
  | .eq _ _ :: ts => by
    simp only [List.map_cons, TabS.eval, List.filter_cons, Tab.isPriv, Bool.false_eq_true, ↓reduceIte,
      privCountSU1, tabs_eval_filter_privU1]

private theorem cubeTab_lengthU1 (n : ℕ) (g : (Fin n → Bool) → GF) : (cubeTab n g).length = 2 ^ n := by
  simp [cubeTab]

private theorem foldTab_lengthU1 (m n : ℕ) (W : (Fin m → Bool) → (Fin n → Bool) → GF) (r : List Fp2) :
    (foldTab m n W r).length = 2 ^ m := by
  simp [foldTab]

private theorem pubsU1_length_abs {S : Block.BlockShape} (Pb : BlockPublic S)
    (Lay : Layout.W16Layout S Exec.Block.Join.W16U1.CtU1 Exec.Block.Join.W16U1.CwU1
      Exec.Block.Join.W16U1.CgU1 Exec.Block.Join.W16U1.CjU1 Exec.Block.Join.W16U1.CdU1 Exec.Block.Join.W16U1.CfU1)
    (B : Layout.W16Pub S Pb Lay) (nG : ℕ)
    (s : ℕ) (hs : s < 23) (hist : Hist) (dr : List Fp2) (i : ℕ) (hi : i < blkU1MaxPub s) :
    (pubsU1 Pb Lay B nG s hist dr i).length
      = 2 ^ (Exec.Block.W16R2.shieldSlots.getD s (0, 0, 0)).1 := by
  interval_cases s <;> simp only [blkU1MaxPub, List.getD_cons_zero, List.getD_cons_succ] at hi
  · obtain rfl : i = 0 := by omega
    rw [show pubsU1 Pb Lay B nG 0 hist dr 0 = cubeTab (Exec.Block.Join.R13H.nD c0) (fun b => B.gD (Exec.Block.Join.R13H.splitD c0 b)) from rfl,
      cubeTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · obtain rfl : i = 0 := by omega
    rw [show pubsU1 Pb Lay B nG 1 hist dr 0 = cubeTab (Exec.Block.Join.R13H.nD c0) (fun b => B.gD (Exec.Block.Join.R13H.splitD c0 b)) from rfl,
      cubeTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · omega
  · obtain rfl : i = 0 := by omega
    rw [show pubsU1 Pb Lay B nG 3 hist dr 0 = cubeTab 14 Exec.Block.Join.W16U1.Tab.gateLU1 from rfl,
      cubeTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · obtain rfl : i = 0 := by omega
    rw [show pubsU1 Pb Lay B nG 4 hist dr 0 = cubeTab (Exec.Block.Join.R13H.nS c0) (fun b => B.mask (Exec.Block.Join.R13H.splitS c0 b)) from rfl,
      cubeTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · obtain rfl : i = 0 := by omega
    rw [show pubsU1 Pb Lay B nG 5 hist dr 0 = foldTab c0.sh.ld (Exec.Block.Join.R13H.nH c0 + c0.sh.ldh)
        (fun w y => B.Wq w (Exec.Block.Join.R13H.splitHQ c0 y))
        (Exec.Block.Join.W16.drSeg dr c0.sh.lt (Exec.Block.Join.R13H.nH c0 + c0.sh.ldh)) from rfl,
      foldTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · obtain rfl : i = 0 := by omega
    rw [show pubsU1 Pb Lay B nG 6 hist dr 0 = foldTab c0.sh.ld (c0.sh.lkv + c0.sh.ldh)
        (fun w y => B.Wk w (Exec.Block.Join.R13H.splitGD c0 y))
        (Exec.Block.Join.W16.drSeg dr 0 (c0.sh.lkv + c0.sh.ldh)) from rfl,
      foldTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · obtain rfl : i = 0 := by omega
    rw [show pubsU1 Pb Lay B nG 7 hist dr 0 = foldTab c0.sh.ld (c0.sh.lkv + c0.sh.ldh)
        (fun w y => B.Wv w (Exec.Block.Join.R13H.splitGD c0 y))
        (Exec.Block.Join.W16.drSeg dr 0 (c0.sh.lkv + c0.sh.ldh)) from rfl,
      foldTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · omega
  · omega
  · obtain rfl : i = 0 := by omega
    rw [show pubsU1 Pb Lay B nG 10 hist dr 0 = foldTab (Exec.Block.Join.R13H.nH c0 + c0.sh.ldh) c0.sh.ld
        (fun q y => B.Wo (Exec.Block.Join.R13H.splitHQ c0 q) y)
        (Exec.Block.Join.W16.drSeg dr c0.sh.lt c0.sh.ld) from rfl,
      foldTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · obtain rfl : i = 0 := by omega
    rw [show pubsU1 Pb Lay B nG 11 hist dr 0 = foldTab c0.sh.ld c0.sh.lf (fun w y => B.Wg w y)
        (Exec.Block.Join.W16.drSeg dr c0.sh.lt c0.sh.lf) from rfl,
      foldTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · obtain rfl : i = 0 := by omega
    rw [show pubsU1 Pb Lay B nG 12 hist dr 0 = foldTab c0.sh.ld c0.sh.lf (fun w y => B.Wu w y)
        (Exec.Block.Join.W16.drSeg dr 0 c0.sh.lf) from rfl,
      foldTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · obtain rfl : i = 0 := by omega
    rw [show pubsU1 Pb Lay B nG 13 hist dr 0 = foldTab c0.sh.lf c0.sh.ld (fun f y => B.Wd f y)
        (Exec.Block.Join.W16.drSeg dr c0.sh.lt c0.sh.ld) from rfl,
      foldTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · interval_cases i
    · rw [show pubsU1 Pb Lay B nG 14 hist dr 0 = cubeTab (Exec.Block.Join.R13H.nD c0) (fun b => B.gamA (Exec.Block.Join.R13H.splitD c0 b)) from rfl,
        cubeTab_lengthU1]; exact congrArg (2 ^ ·) rfl
    · rw [show pubsU1 Pb Lay B nG 14 hist dr 1 = cubeTab (Exec.Block.Join.R13H.nD c0) (fun b => B.gamM (Exec.Block.Join.R13H.splitD c0 b)) from rfl,
        cubeTab_lengthU1]; exact congrArg (2 ^ ·) rfl
    · rw [show pubsU1 Pb Lay B nG 14 hist dr 2 = cubeTab (Exec.Block.Join.R13H.nD c0) (fun b => B.gD (Exec.Block.Join.R13H.splitD c0 b)) from rfl,
        cubeTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · interval_cases i
    · rw [show pubsU1 Pb Lay B nG 15 hist dr 0 = cubeTab (Exec.Block.Join.R13H.nQ c0) (fun b => B.cosT (Exec.Block.Join.R13H.splitQ c0 b)) from rfl,
        cubeTab_lengthU1]; exact congrArg (2 ^ ·) rfl
    · rw [show pubsU1 Pb Lay B nG 15 hist dr 1 = cubeTab (Exec.Block.Join.R13H.nQ c0) (fun b => B.sinT (Exec.Block.Join.R13H.splitQ c0 b)) from rfl,
        cubeTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · interval_cases i
    · rw [show pubsU1 Pb Lay B nG 16 hist dr 0 = cubeTab (Exec.Block.Join.R13H.nK c0) (fun b => B.cosK (Exec.Block.Join.R13H.splitK c0 b)) from rfl,
        cubeTab_lengthU1]; exact congrArg (2 ^ ·) rfl
    · rw [show pubsU1 Pb Lay B nG 16 hist dr 1 = cubeTab (Exec.Block.Join.R13H.nK c0) (fun b => B.sinK (Exec.Block.Join.R13H.splitK c0 b)) from rfl,
        cubeTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · obtain rfl : i = 0 := by omega
    rw [show pubsU1 Pb Lay B nG 17 hist dr 0 = cubeTab (Exec.Block.Join.R13H.nS c0) (fun b => B.mask (Exec.Block.Join.R13H.splitS c0 b)) from rfl,
      cubeTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · interval_cases i
    · rw [show pubsU1 Pb Lay B nG 18 hist dr 0 = cubeTab (Exec.Block.Join.R13H.nF c0) (fun b => B.grpCol (Exec.Block.Join.R13H.splitF c0 b)) from rfl,
        cubeTab_lengthU1]; exact congrArg (2 ^ ·) rfl
    · rw [show pubsU1 Pb Lay B nG 18 hist dr 1 = cubeTab (Exec.Block.Join.R13H.nF c0) (fun b => B.gF (Exec.Block.Join.R13H.splitF c0 b)) from rfl,
        cubeTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · rw [pubsU1_rest Pb Lay B nG 19 (Or.inr (Or.inl rfl))]
    change (if i < 16 then (List.range (2 ^ 14)).map _ else if i < 25 then cubeTab 14 _ else []).length = 2 ^ 14
    by_cases hi16 : i < 16
    · rw [ite_eq_left hi16, List.length_map, List.length_range]
    · rw [ite_eq_right hi16, ite_eq_left hi, cubeTab_lengthU1]
  · obtain rfl : i = 0 := by omega
    rw [show pubsU1 Pb Lay B nG 20 hist dr 0 = cubeTab 14 (fun _ => 1) from rfl,
      cubeTab_lengthU1]; exact congrArg (2 ^ ·) rfl
  · omega
  · omega

private theorem pubsU1_length (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (s : ℕ) (hs : s < 23) (hist : Hist) (dr : List Fp2) (i : ℕ) (hi : i < blkU1MaxPub s) :
    (pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (shieldShape Ly).nG s hist dr i).length
      = 2 ^ (Exec.Block.W16R2.shieldSlots.getD s (0, 0, 0)).1 :=
  pubsU1_length_abs Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (shieldShape Ly).nG s hs hist dr i hi

private theorem blkU1RawSlot_nonzero_eq (s : ℕ) (hs : s < 23) :
    (Exec.Block.DefW16.rawSlot c0 s).nonzero = (blkU1NzOf s).map (fun j => Exec.Block.Sym.dr s j) := by
  interval_cases s <;> rfl

private def blkU1HostedFst : ℕ → List ℕ
  | 2 => [0, 1] | 14 => [10, 13] | 15 => [5, 9] | 16 => [6, 7] | 17 => [4, 8] | 18 => [11, 12] | _ => []

private theorem blkU1RawSlot_hosted_fst (s : ℕ) (hs : s < 23) :
    (Exec.Block.DefW16.rawSlot c0 s).hosted.map Prod.fst = blkU1HostedFst s := by
  interval_cases s <;> rfl

private theorem blkU1HostedFst_hostNe :
    ∀ k : Fin 23, decide (shdP_slotKind k.val = SlotKind.host) ≠ (blkU1HostedFst k.val).isEmpty := by
  decide

private theorem blkU1HostedFst_hostNe_at (s : ℕ) (hs : s < 23) :
    decide (shdP_slotKind s = SlotKind.host) ≠ (blkU1HostedFst s).isEmpty := by
  have h : ∀ (k : Fin 23) (n : ℕ), k.val = n →
      decide (shdP_slotKind n = SlotKind.host) ≠ (blkU1HostedFst n).isEmpty := by
    intro k n hkn; subst hkn; exact blkU1HostedFst_hostNe k
  exact h ⟨s, hs⟩ s rfl

private theorem blkU1HostedFst_lt :
    ∀ k : Fin 23, ∀ x ∈ blkU1HostedFst k.val, x < k.val := by
  decide

private theorem blkU1HostedFst_lt_at (s : ℕ) (hs : s < 23) (x : ℕ) (hx : x ∈ blkU1HostedFst s) : x < s := by
  have h : ∀ (k : Fin 23) (n : ℕ), k.val = n → ∀ y ∈ blkU1HostedFst n, y < n := by
    intro k n hkn; subst hkn; exact blkU1HostedFst_lt k
  exact h ⟨s, hs⟩ s rfl x hx

private theorem numSlot_tabsU1 (aB hB ioIn ioOut ak hk : ℕ) (s : SlotS) :
    (Exec.Block.DefW16.numSlot aB hB ioIn ioOut ak hk s).tabs
      = Exec.Block.DefW16.numTabs aB hB ioIn ioOut ak hk 0 s.tabs := rfl

private theorem list_map_fst_pairU1 {α β : Type} (f : α → β) :
    ∀ l : List (ℕ × α), (l.map fun h => (h.1, f h.2)).map Prod.fst = l.map Prod.fst
  | [] => rfl
  | hd :: tl => congrArg (hd.1 :: ·) (list_map_fst_pairU1 f tl)

private theorem shdU1_blk_famSqBound_le {Coins : Type} (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26)
    (x : Coins × List Fp2) (i : ℕ) (hi : i ≤ 23) :
    famSqBound (corePf (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) x) i 0 ≤ 819 := by
  let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k
  have hd : P.draws = Exec.Block.W16R2.shieldDraws := shdU1_Pk0_draws tag ioIn ioOut checkOpening Rp hR k hk
  have hsl : P.geom.slots = Exec.Block.W16R2.shieldSlots := shdU1_Pk0_slots tag ioIn ioOut checkOpening Rp hR k hk
  have h23 : famSqBound (corePf P x) 23 0 = 819 := by
    simp only [famSqBound, corePf, slotN, slotShape, hd, hsl]; decide
  exact (famSqBound_mono _ hi).trans h23.le

/-- **W16R2 Block `k` `defineS` refusal**: on canonical history/draws, `defineS` refuses ONLY at one of `blkU1NzList`. -/
theorem shdU1_blkDefine_refuses (cnA cnM ioIn ioOut : ℕ) (pubs : Exec.Block.PubTabs)
    (s : ℕ) (hs : s < 23) (hist : Hist) (dr : List Fp2) (hcan : Exec.Block.HistCanon hist dr) (e : String)
    (herr : defineS (Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs s hist dr = .error e) :
    ∃ p ∈ blkU1NzList, p.1 = s ∧ (dr.getD p.2 Fp2.zero).isZero = true := by
  unfold defineS at herr; rw [ite_eq_left hcan] at herr
  cases hnz : ((Exec.Block.DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut).getD s SlotS.empty).nonzero.any
      (fun sym => (sym.eval hist s dr).isZero) with
  | false => rw [hnz, ite_eq_right Bool.false_ne_true] at herr; cases herr
  | true =>
    obtain ⟨sym, hsymMem, hsym0⟩ := List.any_eq_true.mp hnz
    obtain ⟨_, _, hslot⟩ := progW16_slot (cfgU1 cnA cnM) ioIn ioOut s hs
    rw [hslot, (Exec.Block.Join.R13H.numSlot_fields _ _ _ _ _ _ _).2.2,
      rawSlot_shieldU1_nonzero cnA cnM s, blkU1RawSlot_nonzero_eq s hs] at hsymMem
    obtain ⟨j, hjMem, rfl⟩ := List.mem_map.mp hsymMem
    have hev : (Exec.Block.Sym.dr s j).eval hist s dr = dr.getD j Fp2.zero := by
      unfold Exec.Block.Sym.eval Exec.Block.drawAt; rw [ite_eq_left rfl]
    rw [hev] at hsym0
    have hmem : (s, j) ∈ blkU1NzList := by
      have hall : ∀ s' : Fin 23, ∀ j' ∈ blkU1NzOf s'.val, (s'.val, j') ∈ blkU1NzList := by decide
      exact hall ⟨s, hs⟩ j hjMem
    exact ⟨(s, j), hmem, rfl, hsym0⟩

private theorem blkU1_slotChecks_core (P : BlockParams) (s : ℕ) (hs : s < 23)
    (aB hB ioIn ioOut ak hk' : ℕ) (rawTabs : List TabS) (pubs : Exec.Block.PubTabs)
    (hist : Hist) (acc : Acc) (hcs : acc.cs.length = s) (hsc : acc.scalars.length = s)
    (dr : List Fp2) (df : SlotDef)
    (hshape : slotShape P s = Exec.Block.W16R2.shieldSlots.getD s (0, 0, 0))
    (hterms : slotTerms P s = Exec.Block.W16R2.shieldTerms.getD s 0)
    (hkind : P.kind s = shdP_slotKind s)
    (htabs : df.tabs = (Exec.Block.DefW16.numTabs aB hB ioIn ioOut ak hk' 0 rawTabs).map
      (TabS.eval (Exec.Block.Sym.eval hist s dr) (pubs s hist dr)))
    (hhost : df.hosted.map Prod.fst = blkU1HostedFst s)
    (hshOK : tabsShapeOKbU1 (Exec.Block.W16R2.shieldSlots.getD s (0, 0, 0)).1
      (Exec.Block.W16R2.shieldSlots.getD s (0, 0, 0)).2.1
      (Exec.Block.W16R2.shieldTerms.getD s 0) (blkU1MaxPub s) rawTabs = true)
    (hpubLen : ∀ i < blkU1MaxPub s, (pubs s hist dr i).length = 2 ^ (Exec.Block.W16R2.shieldSlots.getD s (0, 0, 0)).1)
    (sel sc : Fp2) (rho terms : List Fp2) (hrho : rho.length = (slotShape P s).1) :
    slotDefChecks P s acc df = .ok () ∧ (∃ v, hostedSum acc.scalars sc df.hosted = .ok v)
      ∧ (∃ vs, tabVals sel rho terms df.tabs 0 = .ok vs) := by
  simp only [tabsShapeOKbU1, Bool.and_eq_true, decide_eq_true_eq] at hshOK
  obtain ⟨⟨hprivS, hpubS⟩, hallS⟩ := hshOK
  have hnumAll := numTabs_shape_okU1 aB hB ioIn ioOut
    (Exec.Block.W16R2.shieldSlots.getD s (0, 0, 0)).1 (Exec.Block.W16R2.shieldSlots.getD s (0, 0, 0)).2.1
    rawTabs ak hk' 0 hallS
  have hpriv : (df.tabs.filter Tab.isPriv).length = slotTerms P s := by
    rw [htabs, tabs_eval_filter_privU1, numTabs_privCountU1, hprivS, hterms]
  have hhostNe : decide (P.kind s = SlotKind.host) ≠ df.hosted.isEmpty := by
    have hE : df.hosted.isEmpty = (df.hosted.map Prod.fst).isEmpty := by cases df.hosted <;> rfl
    rw [hE, hhost, hkind]
    exact blkU1HostedFst_hostNe_at s hs
  have hpt : ∀ p, Tab.priv p ∈ df.tabs → p.extRound < (slotShape P s).2.1 ∧ p.coords.length = p.log := by
    intro p hp; rw [htabs] at hp
    obtain ⟨tb, htbMem, htbEq⟩ := List.mem_map.mp hp
    have hok := List.all_eq_true.mp hnumAll tb htbMem
    cases tb with
    | eq _ _ => cases htbEq
    | pub _ => cases htbEq
    | priv ps =>
      rw [← Tab.priv.inj htbEq, hshape]; simp only [tabShapeOKbU1, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact ⟨hok.1, by simp [PrivS.eval, hok.2]⟩
  have hpub : ∀ v, Tab.pub v ∈ df.tabs → v.length = 2 ^ (slotShape P s).1 := by
    intro v hv; rw [htabs] at hv
    obtain ⟨tb, htbMem, htbEq⟩ := List.mem_map.mp hv
    cases tb with
    | eq _ _ => cases htbEq
    | priv _ => cases htbEq
    | pub i =>
      rw [← Tab.pub.inj htbEq, hshape]
      have hilt : i < blkU1MaxPub s := lt_of_lt_of_le (by
        have hlt := numTabs_pub_ltU1 aB hB ioIn ioOut rawTabs ak hk' 0 i htbMem
        rwa [Nat.zero_add] at hlt) hpubS
      exact hpubLen i hilt
  refine ⟨slotDefChecks_ok_of P s acc df hcs hpriv hhostNe hpt hpub,
    hostedSum_ok_of acc.scalars df.hosted sc (fun p hp => by
      have hp1 : p.1 ∈ df.hosted.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [hhost] at hp1; rw [hsc]
      exact blkU1HostedFst_lt_at s hs p.1 hp1),
    tabVals_ok_of_fit sel rho terms df.tabs 0 (fun t ht => by
      cases t with
      | priv _ => trivial
      | pub v => rw [hrho]; exact hpub v ht
      | eq pt st =>
        rw [htabs] at ht
        obtain ⟨tb, htbMem, htbEq⟩ := List.mem_map.mp ht
        have hok := List.all_eq_true.mp hnumAll tb htbMem
        cases tb with
        | priv _ => cases htbEq
        | pub _ => cases htbEq
        | eq pts st' =>
          obtain ⟨hptEq, hstEq⟩ := Tab.eq.inj htbEq; simp only [tabShapeOKbU1, decide_eq_true_eq] at hok
          dsimp only; rw [← hptEq, ← hstEq, hrho, hshape, List.length_map]; exact hok)⟩

/-- **W16R2 Block `k` deterministic slot checks**: for every `s < 23`, `slotDefChecks`, `hostedSum`, and `tabVals` succeed. -/
theorem shdU1_blk_slotChecks_ok (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (s : ℕ) (hs : s < 23) (hist : Hist) (acc : Acc) (hcs : acc.cs.length = s) (hsc : acc.scalars.length = s)
    (dr : List Fp2) (df : SlotDef)
    (hdef : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s hist dr = .ok df)
    (sel sc : Fp2) (rho terms : List Fp2)
    (hrho : rho.length = (slotShape (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb) s).1) :
    let P := shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb
    slotDefChecks P s acc df = .ok () ∧ (∃ v, hostedSum acc.scalars sc df.hosted = .ok v)
      ∧ (∃ vs, tabVals sel rho terms df.tabs 0 = .ok vs) := by
  intro P
  obtain ⟨-, hdf⟩ := defineS_ok hdef
  obtain ⟨ak, hk', hslot⟩ := progW16_slot (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut s hs
  have htabs : df.tabs = (Exec.Block.DefW16.numTabs
      (Exec.Block.DefW16.aDataRows (cfgU1 Ly.cnA Ly.cnM))
      (Exec.Block.DefW16.hDataRows (cfgU1 Ly.cnA Ly.cnM)) ioIn ioOut ak hk' 0
      (Exec.Block.DefW16.rawSlot (cfgU1 Ly.cnA Ly.cnM) s).tabs).map
      (TabS.eval (Exec.Block.Sym.eval hist s dr)
        (pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (shieldShape Ly).nG s hist dr)) :=
    calc df.tabs
        = ((Exec.Block.DefW16.progW16 (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut).getD s SlotS.empty).tabs.map
            (TabS.eval (Exec.Block.Sym.eval hist s dr)
              (pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (shieldShape Ly).nG s hist dr)) :=
            congrArg SlotDef.tabs hdf
      _ = (Exec.Block.DefW16.numSlot
            (Exec.Block.DefW16.aDataRows (cfgU1 Ly.cnA Ly.cnM))
            (Exec.Block.DefW16.hDataRows (cfgU1 Ly.cnA Ly.cnM)) ioIn ioOut ak hk'
            (Exec.Block.DefW16.rawSlot (cfgU1 Ly.cnA Ly.cnM) s)).tabs.map
            (TabS.eval (Exec.Block.Sym.eval hist s dr)
              (pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (shieldShape Ly).nG s hist dr)) :=
            congrArg (fun sl : SlotS => sl.tabs.map
              (TabS.eval (Exec.Block.Sym.eval hist s dr)
                (pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (shieldShape Ly).nG s hist dr))) hslot
      _ = _ := congrArg (List.map _) (numSlot_tabsU1 _ _ _ _ _ _ _)
  have hhost : df.hosted.map Prod.fst = blkU1HostedFst s := by
    calc df.hosted.map Prod.fst
        = (((Exec.Block.DefW16.progW16 (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut).getD s SlotS.empty).hosted.map
            fun h => (h.1, h.2.eval hist s dr)).map Prod.fst := congrArg (fun d => d.hosted.map Prod.fst) hdf
      _ = (((Exec.Block.DefW16.numSlot
            (Exec.Block.DefW16.aDataRows (cfgU1 Ly.cnA Ly.cnM))
            (Exec.Block.DefW16.hDataRows (cfgU1 Ly.cnA Ly.cnM)) ioIn ioOut ak hk'
            (Exec.Block.DefW16.rawSlot (cfgU1 Ly.cnA Ly.cnM) s)).hosted.map
            fun h => (h.1, h.2.eval hist s dr)).map Prod.fst) :=
          congrArg (fun sl : SlotS => (sl.hosted.map fun h => (h.1, h.2.eval hist s dr)).map Prod.fst) hslot
      _ = (((Exec.Block.DefW16.rawSlot (cfgU1 Ly.cnA Ly.cnM) s).hosted.map
            fun h => (h.1, h.2.eval hist s dr)).map Prod.fst) :=
          congrArg (fun l => (l.map fun h => (h.1, h.2.eval hist s dr)).map Prod.fst)
            (Exec.Block.Join.R13H.numSlot_fields _ _ _ _ _ _ _).2.1
      _ = (Exec.Block.DefW16.rawSlot (cfgU1 Ly.cnA Ly.cnM) s).hosted.map Prod.fst :=
          list_map_fst_pairU1 (fun sym : Exec.Block.Sym => sym.eval hist s dr) _
      _ = (Exec.Block.DefW16.rawSlot c0 s).hosted.map Prod.fst :=
          congrArg (List.map Prod.fst) (rawSlot_shieldU1_hosted Ly.cnA Ly.cnM s)
      _ = blkU1HostedFst s := blkU1RawSlot_hosted_fst s hs
  have hshOK : tabsShapeOKbU1 (Exec.Block.W16R2.shieldSlots.getD s (0, 0, 0)).1
      (Exec.Block.W16R2.shieldSlots.getD s (0, 0, 0)).2.1
      (Exec.Block.W16R2.shieldTerms.getD s 0) (blkU1MaxPub s)
      (Exec.Block.DefW16.rawSlot (cfgU1 Ly.cnA Ly.cnM) s).tabs = true := by
    rw [rawSlot_shieldU1_tabs Ly.cnA Ly.cnM s]
    exact rawSlot_c0_tabs_shape_at s hs
  exact blkU1_slotChecks_core P s hs
    (Exec.Block.DefW16.aDataRows (cfgU1 Ly.cnA Ly.cnM))
    (Exec.Block.DefW16.hDataRows (cfgU1 Ly.cnA Ly.cnM))
    ioIn ioOut ak hk'
    (Exec.Block.DefW16.rawSlot (cfgU1 Ly.cnA Ly.cnM) s).tabs
    (pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (shieldShape Ly).nG)
    hist acc hcs hsc dr df rfl rfl rfl htabs hhost hshOK
    (fun i hi => pubsU1_length Ly Pb s hs hist dr i hi)
    sel sc rho terms hrho

theorem shdU1_blk_nFunctionals (H : HIn → Dig) (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26)
    (D : SlotData (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k)) (b g a : Fp2) (t3 : Tr)
    (sps : List SlotProof) (recs : List SlotRec) (acc : Acc) (t4 : Tr)
    (h : slotsProve H (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) D b g a 23 [] 0 {} t3 = .ok (sps, recs, acc, t4)) :
    (acc.fs ++ acc.hostFs).length = (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).nFunctionals := by
  let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k
  rw [slotsProve_eq_fam] at h
  obtain ⟨-, -, hfs, -⟩ := famProve_inv H (fun _ => P) (fun _ => D) b g a 23 [] 0 {} t3 sps recs acc t4
    (fun _ hr => by cases hr) h
  have hkind : P.kind = shdP_slotKind := shdU1_Pk0_kind tag ioIn ioOut checkOpening Rp k
  have hinc34 : famFuncInc (fun _ => P) 23 0 = 34 := by simp only [famFuncInc, hkind]; decide
  rw [hfs, hinc34, shdU1_Pk0_nFunctionals tag ioIn ioOut checkOpening Rp hR k hk]; rfl

/-- W16R2 Block `k` `TProg` chain (`w16r2Prm`, depth `15` for `TB_next`, `TA`, `TH`, depth `12` for `M`):
`blkU1HeadProg` → `blkU1SlotEndProg` → `blkU1MaskProg` → `blkU1OpenAProg` → `blkU1OpenHProg`. -/
noncomputable def blkU1HeadProg {α Coins : Type} (tag : MTag) (P : BlockParams) (k : ℕ) (dig : Dig)
    (pre : Coins → TProg α) (TB_next TA : Coins → Table) (M : Coins → MTable)
    (TH : Coins → Fp2 → Fp2 → Fp2 → Table) (c : Coins) : TProg (Coins × List Fp2) :=
  coreHeadProg P c (blkFrameProg k dig (pre c) (rootOfP tag 15 (TB_next c)))
    (rootOfP tag 15 (TA c)) (rootOfP tag 12 (mTab 23 (cosetPt (rootFp 12)) (M c)))
    (fun ch => rootOfP tag 15 (TH c (ch.getD 0 Fp2.zero) (ch.getD 1 Fp2.zero) (ch.getD 2 Fp2.zero)))

noncomputable def blkU1SlotEndProg {α Coins : Type} (tag : MTag) (P : BlockParams) (k : ℕ) (dig : Dig)
    (pre : Coins → TProg α) (TB_next TA : Coins → Table) (M : Coins → MTable)
    (TH : Coins → Fp2 → Fp2 → Fp2 → Table) (Dc : Coins → SlotData P) (i : ℕ) (c : Coins) :
    TProg ((Coins × List Fp2) × List SlotRec × Acc) :=
  famPre (corePf P) (coreDf P Dc) coreBga (blkU1HeadProg tag P k dig pre TB_next TA M TH c) i

noncomputable def blkU1MaskProg {α Coins : Type} (tag : MTag) (P : BlockParams) (k : ℕ) (dig : Dig)
    (pre : Coins → TProg α) (TB_next TA : Coins → Table) (M : Coins → MTable)
    (TH : Coins → Fp2 → Fp2 → Fp2 → Table) (Dc : Coins → SlotData P) (c : Coins) :=
  bMaskProg 23 (fun y => M y.1.1) (fun y => y.2.2.fs ++ y.2.2.hostFs)
    (blkU1SlotEndProg tag P k dig pre TB_next TA M TH Dc 23 c)

noncomputable def blkU1OpenAProg {α Coins : Type} (tag : MTag) (P : BlockParams) (k : ℕ) (dig : Dig)
    (pre : Coins → TProg α) (TB_next TA : Coins → Table) (M : Coins → MTable)
    (TH : Coins → Fp2 → Fp2 → Fp2 → Table) (Dc : Coins → SlotData P) (c : Coins) :=
  bOpenProg w16r2Prm 111 (fun y => TA y.1.1.1) (fun y => y.1.2.2.claims.a)
    (blkU1MaskProg tag P k dig pre TB_next TA M TH Dc c)

noncomputable def blkU1OpenHProg {α Coins : Type} (tag : MTag) (P : BlockParams) (k : ℕ) (dig : Dig)
    (pre : Coins → TProg α) (TB_next TA : Coins → Table) (M : Coins → MTable)
    (TH : Coins → Fp2 → Fp2 → Fp2 → Table) (Dc : Coins → SlotData P) (c : Coins) :=
  bOpenProg w16r2Prm 45
    (fun y => TH y.1.1.1.1 (coreBga y.1.1.1).1 (coreBga y.1.1.1).2.1 (coreBga y.1.1.1).2.2)
    (fun y => y.1.1.2.2.claims.h ++ [P.logupSumClaim])
    (blkU1OpenAProg tag P k dig pre TB_next TA M TH Dc c)

theorem blkU1SlotEndProg_sep_sq {α Coins : Type} (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26) (dig : Dig)
    (mPre : ℕ) (key : Option Dig) (pre : Coins → TProg α)
    (TB_next TA : Coins → Table) (M : Coins → MTable) (TH : Coins → Fp2 → Fp2 → Fp2 → Table)
    (Dc : Coins → SlotData (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k))
    (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c)) (i : ℕ) (hi : i ≤ 23) (c : Coins) :
    TProg.Sep key (blkU1SlotEndProg tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) k dig pre TB_next TA M TH Dc i c)
      ∧ SqLE (mPre + 822) (blkU1SlotEndProg tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) k dig pre TB_next TA M TH Dc i c) := by
  let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k
  have hfrSep := sep_blkFrameProg key k dig (pre c) (rootOfP tag 15 (TB_next c)) (hs c)
  have hfrSq := sqLE_blkFrameProg k dig mPre (pre c) (rootOfP tag 15 (TB_next c)) (hsq c)
  exact ⟨sep_famPre _ _ _ key _ (sep_coreHeadProg P key c _ _ _ _ hfrSep) i,
    sqLE_mono _ ((mPre + 3) + 819) (mPre + 822)
      (sqLE_famPre (corePf P) (coreDf P Dc) coreBga _ i (mPre + 3) 819
        (sqLE_coreHeadProg P c _ _ _ _ mPre hfrSq)
        (fun x => shdU1_blk_famSqBound_le tag ioIn ioOut checkOpening Rp hR k hk x i hi)) (by omega)⟩

theorem blkU1MaskProg_sep_sq {α Coins : Type} (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26) (dig : Dig)
    (mPre : ℕ) (key : Option Dig) (pre : Coins → TProg α)
    (TB_next TA : Coins → Table) (M : Coins → MTable) (TH : Coins → Fp2 → Fp2 → Fp2 → Table)
    (Dc : Coins → SlotData (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k))
    (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c)) (c : Coins) :
    TProg.Sep key (blkU1MaskProg tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) k dig pre TB_next TA M TH Dc c)
      ∧ SqLE (mPre + 935) (blkU1MaskProg tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) k dig pre TB_next TA M TH Dc c) :=
  let hS := blkU1SlotEndProg_sep_sq tag ioIn ioOut checkOpening Rp hR k hk dig mPre key pre TB_next TA M TH Dc hs hsq 23 le_rfl c
  ⟨sep_bMaskProg key 23 _ _ _ hS.1,
   sqLE_mono _ _ (mPre + 935) (sqLE_bMaskProg 23 (mPre + 822) _ _ _ hS.2) (by norm_num [mQ])⟩

theorem blkU1OpenAProg_sep_sq {α Coins : Type} (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26) (dig : Dig)
    (mPre : ℕ) (key : Option Dig) (pre : Coins → TProg α)
    (TB_next TA : Coins → Table) (M : Coins → MTable) (TH : Coins → Fp2 → Fp2 → Fp2 → Table)
    (hrA : ∀ c, (TA c).rows.length ≤ 2504)
    (Dc : Coins → SlotData (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k))
    (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c)) (c : Coins) :
    TProg.Sep key (blkU1OpenAProg tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) k dig pre TB_next TA M TH Dc c)
      ∧ SqLE (mPre + 3620) (blkU1OpenAProg tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) k dig pre TB_next TA M TH Dc c) :=
  let hM := blkU1MaskProg_sep_sq tag ioIn ioOut checkOpening Rp hR k hk dig mPre key pre TB_next TA M TH Dc hs hsq c
  ⟨sep_bOpenProg key _ 111 _ _ _ hM.1,
   sqLE_mono _ _ (mPre + 3620)
     (sqLE_bOpenProg w16r2Prm 111 2504 (mPre + 935) _ _ _ hM.2 (fun y => hrA y.1.1.1))
     (by norm_num [w16r2Prm])⟩

theorem blkU1OpenHProg_sep_sq {α Coins : Type} (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26) (dig : Dig)
    (mPre : ℕ) (key : Option Dig) (pre : Coins → TProg α)
    (TB_next TA : Coins → Table) (M : Coins → MTable) (TH : Coins → Fp2 → Fp2 → Fp2 → Table)
    (hrA : ∀ c, (TA c).rows.length ≤ 2504) (hrH : ∀ c b g a, (TH c b g a).rows.length ≤ 2606)
    (Dc : Coins → SlotData (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k))
    (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c)) (c : Coins) :
    TProg.Sep key (blkU1OpenHProg tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) k dig pre TB_next TA M TH Dc c)
      ∧ SqLE (mPre + 6341) (blkU1OpenHProg tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) k dig pre TB_next TA M TH Dc c) :=
  let hA := blkU1OpenAProg_sep_sq tag ioIn ioOut checkOpening Rp hR k hk dig mPre key pre TB_next TA M TH hrA Dc hs hsq c
  ⟨sep_bOpenProg key _ 45 _ _ _ hA.1,
   sqLE_mono _ _ (mPre + 6341)
     (sqLE_bOpenProg w16r2Prm 45 2606 (mPre + 3620) _ _ _ hA.2 (fun y => hrH y.1.1.1.1 _ _ _))
     (by norm_num [w16r2Prm])⟩

/-- **Concrete W16R2 Block `k` (`k < 26`) per-segment `startSite` family** (`SiteIdx blkU1SegCount`,
`3/828/23/25/16/1/0`). -/
noncomputable def blkU1SegSite {α Coins : Type} [Fintype Coins] [Nonempty Coins]
    (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hdom : domain.length ≠ 35)
    (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26) (dig : Dig)
    (pre : Coins → TProg α) (mPre : ℕ) (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c))
    (hmPre : mPre + 12000 < 2 ^ 64)
    (TB_next TA : Coins → Table) (M : Coins → MTable) (TH : Coins → Fp2 → Fp2 → Fp2 → Table)
    (hrA : ∀ c, (TA c).rows.length ≤ 2504) (hrH : ∀ c b g a, (TH c b g a).rows.length ≤ 2606)
    (Dc : Coins → SlotData (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k))
    (collA : OpenCollFamily Lq Coins 630) (collH : OpenCollFamily Lq Coins 36) (collB : OpenCollFamily Lq Coins 1) :
    SiteIdx blkU1SegCount → ProtocolClassify.Site (QB Lq) Coins shdP_K :=
  let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k
  let preFr := fun c => blkFrameProg k dig (pre c) (rootOfP tag 15 (TB_next c))
  let preS := blkU1SlotEndProg tag P k dig pre TB_next TA M TH Dc
  let preM := blkU1MaskProg tag P k dig pre TB_next TA M TH Dc
  let preA := blkU1OpenAProg tag P k dig pre TB_next TA M TH Dc
  let preH := blkU1OpenHProg tag P k dig pre TB_next TA M TH Dc
  let hS := fun i (hi : i ≤ 23) c => blkU1SlotEndProg_sep_sq tag ioIn ioOut checkOpening Rp hR k hk dig mPre key pre TB_next TA M TH Dc hs hsq i hi c
  let hM := fun c => blkU1MaskProg_sep_sq tag ioIn ioOut checkOpening Rp hR k hk dig mPre key pre TB_next TA M TH Dc hs hsq c
  let hA := fun c => blkU1OpenAProg_sep_sq tag ioIn ioOut checkOpening Rp hR k hk dig mPre key pre TB_next TA M TH hrA Dc hs hsq c
  let hH := fun c => blkU1OpenHProg_sep_sq tag ioIn ioOut checkOpening Rp hR k hk dig mPre key pre TB_next TA M TH hrA hrH Dc hs hsq c
  fun ⟨kind, idx⟩ =>
    match kind, idx with
    | ⟨0, _⟩, ⟨0, _⟩ => openDepStartSite Lq hLq key domain hdom 111 2502 preM (fun c => (hM c).1)
        (fun c dg => noWrap_start_of_sqLE (sqLE_drawProg 2614 (mPre + 935) (preM c) (hM c).2) (by omega) dg)
    | ⟨0, _⟩, ⟨1, _⟩ => openDepStartSite Lq hLq key domain hdom 45 2604 preA (fun c => (hA c).1)
        (fun c dg => noWrap_start_of_sqLE (sqLE_drawProg 2650 (mPre + 3620) (preA c) (hA c).2) (by omega) dg)
    | ⟨0, _⟩, ⟨2, _⟩ => openDepStartSite Lq hLq key domain hdom 2 36 preH (fun c => (hH c).1)
        (fun c dg => noWrap_start_of_sqLE (sqLE_drawProg 39 (mPre + 6341) (preH c) (hH c).2) (by omega) dg)
    | ⟨0, _⟩, ⟨n + 3, h⟩ => by have hf : False := Nat.not_lt.mpr (Nat.le_add_left 3 n) h; cases hf
    | ⟨1, _⟩, idx =>
      finApp3
        (openK1Site Lq hLq key domain hdom 111 2502 630 preM (fun c => (hM c).1)
          (fun j hj c dg => noWrap_start_of_sqLE (sqLE_drawProg j (mPre + 935) (preM c) (hM c).2) (by omega) dg) collA)
        (openK1Site Lq hLq key domain hdom 45 2604 36 preA (fun c => (hA c).1)
          (fun j hj c dg => noWrap_start_of_sqLE (sqLE_drawProg j (mPre + 3620) (preA c) (hA c).2) (by omega) dg) collH)
        (openK1Site Lq hLq key domain hdom 2 36 1 preH (fun c => (hH c).1)
          (fun j hj c dg => noWrap_start_of_sqLE (sqLE_drawProg j (mPre + 6341) (preH c) (hH c).2) (by omega) dg) collB) idx
    | ⟨2, _⟩, idx =>
      depCStartSite Lq hLq key domain hdom (corePf P) (preS idx.val) idx.val
        (fun c => (hS idx.val (Nat.le_of_lt idx.isLt) c).1)
        (fun c dg => noWrap_start_of_sqLE
          (sqLE_depCProg (corePf P) (preS idx.val c) idx.val (mPre + 822) 39 (hS idx.val (Nat.le_of_lt idx.isLt) c).2
            (fun _ => by
              change P.draws idx.val ≤ 39; rw [shdU1_Pk0_draws tag ioIn ioOut checkOpening Rp hR k hk]
              exact (show ∀ s : Fin 23, Exec.Block.W16R2.shieldDraws s.val ≤ 39 by decide) idx))
          (by omega) dg)
    | ⟨3, _⟩, idx =>
      listPairSite blkExtList (fun s r =>
        if h23 : s < 23 then
          depEStartSite Lq hLq key domain hdom (corePf P) (coreDf P Dc) coreBga (preS s) s (min r 25)
            (fun c => (hS s (Nat.le_of_lt h23) c).1)
            (fun c dg => noWrap_start_of_sqLE
              (sqLE_depEProg (corePf P) (coreDf P Dc) coreBga (preS s c) s (min r 25) (mPre + 822) 39 (hS s (Nat.le_of_lt h23) c).2
                (fun _ => by
                  change P.draws s ≤ 39; rw [shdU1_Pk0_draws tag ioIn ioOut checkOpening Rp hR k hk]
                  exact (show ∀ s' : Fin 23, Exec.Block.W16R2.shieldDraws s'.val ≤ 39 by decide) ⟨s, h23⟩))
              (by omega) dg)
        else shdP_emptySite Lq) idx
    | ⟨4, _⟩, idx =>
      listPairSite blkU1NzList (fun s j =>
        if h23 : s < 23 then
          drawZeroStartSite Lq hLq key domain hdom (min j 39) (preS s)
            (fun c => (hS s (Nat.le_of_lt h23) c).1)
            (fun c dg => noWrap_start_of_sqLE
              (sqLE_drawProg (min j 39) (mPre + 822) (preS s c) (hS s (Nat.le_of_lt h23) c).2) (by omega) dg)
        else shdP_emptySite Lq) idx
    | ⟨5, _⟩, _ =>
      shdU1_blkAlphaStartSite Lq hLq key domain hdom P (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk) preFr
        (fun c => rootOfP tag 15 (TA c)) (fun c => rootOfP tag 12 (mTab 23 (cosetPt (rootFp 12)) (M c)))
        (fun c => sep_blkFrameProg key k dig (pre c) _ (hs c))
        (fun c dg => noWrap_start_of_sqLE
          (sqLE_blkAlphaProg P mPre (preFr c) _ _ (sqLE_blkFrameProg k dig mPre (pre c) _ (hsq c))) (by omega) dg)
    | ⟨6, _⟩, idx => by have hf : False := Nat.not_lt_zero idx.val idx.isLt; cases hf
    | ⟨k' + 7, h⟩, _ => by have hf : False := Nat.not_lt.mpr (Nat.le_add_left 7 k') h; cases hf

theorem blkU1SegSite_k_delta {α Coins : Type} [Fintype Coins] [Nonempty Coins]
    (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hdom : domain.length ≠ 35)
    (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26) (dig : Dig)
    (pre : Coins → TProg α) (mPre : ℕ) (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c))
    (hmPre : mPre + 12000 < 2 ^ 64)
    (TB_next TA : Coins → Table) (M : Coins → MTable) (TH : Coins → Fp2 → Fp2 → Fp2 → Table)
    (hrA : ∀ c, (TA c).rows.length ≤ 2504) (hrH : ∀ c b g a, (TH c b g a).rows.length ≤ 2606)
    (Dc : Coins → SlotData (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k))
    (collA : OpenCollFamily Lq Coins 630) (collH : OpenCollFamily Lq Coins 36) (collB : OpenCollFamily Lq Coins 1)
    (i : SiteIdx blkU1SegCount) :
    (blkU1SegSite Lq hLq key domain hdom tag ioIn ioOut checkOpening Rp hR k hk dig pre mPre hs hsq hmPre
      TB_next TA M TH hrA hrH Dc collA collH collB i).k ≤ kPer gP (2 ^ 17) (2 ^ 20) i.1
    ∧ (blkU1SegSite Lq hLq key domain hdom tag ioIn ioOut checkOpening Rp hR k hk dig pre mPre hs hsq hmPre
      TB_next TA M TH hrA hrH Dc collA collH collB i).δ = 0 := by
  rcases i with ⟨kind, idx⟩
  match kind, idx with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨le_rfl, rfl⟩
  | ⟨0, _⟩, ⟨n + 3, h⟩ => have hf : False := Nat.not_lt.mpr (Nat.le_add_left 3 n) h; cases hf
  | ⟨1, _⟩, idx =>
    exact finApp3_prop _ _ _ (fun (s : ProtocolClassify.Site (QB Lq) Coins shdP_K) => s.k ≤ 1 ∧ s.δ = 0)
      (fun j => openK1Site_k_delta Lq hLq key domain hdom 111 2502 630 _ _ _ collA j)
      (fun j => openK1Site_k_delta Lq hLq key domain hdom 45 2604 36 _ _ _ collH j)
      (fun j => openK1Site_k_delta Lq hLq key domain hdom 2 36 1 _ _ _ collB j) idx
  | ⟨2, _⟩, _ => exact ⟨le_rfl, rfl⟩
  | ⟨3, _⟩, idx =>
    exact listPairSite_prop blkExtList _ (fun (s : ProtocolClassify.Site (QB Lq) Coins shdP_K) => s.k ≤ 2 ∧ s.δ = 0) (fun s _ => by
      by_cases h23 : s < 23
      · rw [dite_eq_left h23]; exact ⟨le_rfl, rfl⟩
      · rw [dite_eq_right h23]; exact ⟨by change 0 ≤ 2; omega, rfl⟩) idx
  | ⟨4, _⟩, idx =>
    exact listPairSite_prop blkU1NzList _ (fun (s : ProtocolClassify.Site (QB Lq) Coins shdP_K) => s.k ≤ 1 ∧ s.δ = 0) (fun s _ => by
      by_cases h23 : s < 23
      · rw [dite_eq_left h23]; exact ⟨le_rfl, rfl⟩
      · rw [dite_eq_right h23]; exact ⟨by change 0 ≤ 1; omega, rfl⟩) idx
  | ⟨5, _⟩, _ => exact ⟨by change 127736 ≤ 2 ^ 17; norm_num, rfl⟩
  | ⟨6, _⟩, idx => have hf : False := Nat.not_lt_zero idx.val idx.isLt; cases hf
  | ⟨k' + 7, h⟩, _ => have hf : False := Nat.not_lt.mpr (Nat.le_add_left 7 k') h; cases hf

/-- **W16R2 Block `k` (`k < 26`) per-segment refusal cover**: covers LogUp `blkU1AlphaBadP`, any
`coreProve` refusal, or any `bndCheck` refusal into the `blkU1SegCount` (`3/828/23/25/16/1/0`)
`startSite`s of `blkU1SegSite`. -/
theorem blkU1Seg_refuse_cover {α Coins : Type} [Fintype Coins] [Nonempty Coins]
    (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hdom : domain.length ≠ 35)
    (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26) (dig : Dig)
    (pre : Coins → TProg α) (mPre : ℕ) (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c))
    (hmPre : mPre + 12000 < 2 ^ 64)
    (TB_next TA : Coins → Table) (M : Coins → MTable) (TH : Coins → Fp2 → Fp2 → Fp2 → Table)
    (hrA : ∀ c, (TA c).rows.length ≤ 2504) (hrH : ∀ c b g a, (TH c b g a).rows.length ≤ 2606)
    (Dc : Coins → SlotData (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k))
    (collA : OpenCollFamily Lq Coins 630) (collH : OpenCollFamily Lq Coins 36) (collB : OpenCollFamily Lq Coins 1)
    (G : QB Lq → Dig) (c : Coins) (D : CoreData (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k))
    (pending : List Exec.Block.ZClaim) (bndCheck : List Exec.Block.ZClaim → Tr → Except String Unit)
    (hchkA : ∀ cl t e, checkOpening (liftH G) .a cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomA 14 cl t = .error e')
    (hchkH : ∀ cl t e, checkOpening (liftH G) .h cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomH 14 cl t = .error e')
    (hbnd : ∀ cl t e, bndCheck cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdP_bndOpenGeom 14 cl t = .error e')
    (hA : D.aRoot = rootOf (liftH G) tag 15 (TA c))
    (hM : D.maskRoot = rootOf (liftH G) tag 12 (mTab 23 (cosetPt (rootFp 12)) (M c)))
    (hH : ∀ b g a, D.hRoot b g a = rootOf (liftH G) tag 15 (TH c b g a))
    (hD : D.slot = Dc c)
    (hMO : D.mOpen = bMask (liftH G) tag shdP_U shdP_hbij (M c) 23)
    (hAO : D.aOpen = bOpen (liftH G) tag w16r2Prm 15 (TA c))
    (hHO : D.hOpen = bOpen (liftH G) tag w16r2Prm 15
      (let tFr := ((blkFrameProg k dig (pre c) (rootOfP tag 15 (TB_next c))).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1
       TH c (coreB (liftH G) (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) D tFr).1
         (coreG (liftH G) (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) D tFr).1
         (coreA (liftH G) (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) D tFr).1))
    (hAudA : ∀ sps recs acc t4,
      let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k
      let tFr := ((blkFrameProg k dig (pre c) (rootOfP tag 15 (TB_next c))).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1
      slotsProve (liftH G) P D.slot (coreB (liftH G) P D tFr).1 (coreG (liftH G) P D tFr).1 (coreA (liftH G) P D tFr).1 23 [] 0 {}
        (coreT3 (liftH G) P D tFr) = .ok (sps, recs, acc, t4) →
      OpenAuditOk shdU1_blkOpenGeomA 14 111 630 collA G c acc.claims.a)
    (hAudH : ∀ sps recs acc t4,
      let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k
      let tFr := ((blkFrameProg k dig (pre c) (rootOfP tag 15 (TB_next c))).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1
      slotsProve (liftH G) P D.slot (coreB (liftH G) P D tFr).1 (coreG (liftH G) P D tFr).1 (coreA (liftH G) P D tFr).1 23 [] 0 {}
        (coreT3 (liftH G) P D tFr) = .ok (sps, recs, acc, t4) →
      OpenAuditOk shdU1_blkOpenGeomH 14 45 36 collH G c (acc.claims.h ++ [P.logupSumClaim]))
    (hAudB : ∀ R,
      let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k
      let tFr := ((blkFrameProg k dig (pre c) (rootOfP tag 15 (TB_next c))).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1
      coreProve (liftH G) P D tFr = .ok R →
      OpenAuditOk shdP_bndOpenGeom 14 2 1 collB G c (pending ++ R.acc.claims.inp))
    (href :
      let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k
      let tFr := ((blkFrameProg k dig (pre c) (rootOfP tag 15 (TB_next c))).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1
      blkU1AlphaBadP (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk)
          (coreB (liftH G) P D tFr).1 (coreG (liftH G) P D tFr).1 (coreA (liftH G) P D tFr).1
        ∨ coreProve (liftH G) P D tFr = .error ()
        ∨ ∃ R e, coreProve (liftH G) P D tFr = .ok R ∧ bndCheck (pending ++ R.acc.claims.inp) R.t7 = .error e) :
    ∃ i : SiteIdx blkU1SegCount,
      (blkU1SegSite Lq hLq key domain hdom tag ioIn ioOut checkOpening Rp hR k hk dig pre mPre hs hsq hmPre
        TB_next TA M TH hrA hrH Dc collA collH collB i).fires shdP_U G c := by
  let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k
  let t0 := Tr.newKeyed (liftH G) domain key
  let preFr := fun c' => blkFrameProg k dig (pre c') (rootOfP tag 15 (TB_next c'))
  let tFr := ((preFr c).final (liftH G) t0).1
  let hd := blkU1HeadProg tag P k dig pre TB_next TA M TH
  have hPeq := shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k hk
  have hDraws := shdU1_Pk0_draws tag ioIn ioOut checkOpening Rp hR k hk
  have hSlots := shdU1_Pk0_slots tag ioIn ioOut checkOpening Rp hR k hk
  have hLen23 := shdU1_Pk0_slots_length tag ioIn ioOut checkOpening Rp hR k hk
  have hS := fun i (hi : i ≤ 23) c' => blkU1SlotEndProg_sep_sq tag ioIn ioOut checkOpening Rp hR k hk dig mPre key pre TB_next TA M TH Dc hs hsq i hi c'
  have hM' := fun c' => blkU1MaskProg_sep_sq tag ioIn ioOut checkOpening Rp hR k hk dig mPre key pre TB_next TA M TH Dc hs hsq c'
  have hA' := fun c' => blkU1OpenAProg_sep_sq tag ioIn ioOut checkOpening Rp hR k hk dig mPre key pre TB_next TA M TH hrA Dc hs hsq c'
  have hH' := fun c' => blkU1OpenHProg_sep_sq tag ioIn ioOut checkOpening Rp hR k hk dig mPre key pre TB_next TA M TH hrA hrH Dc hs hsq c'
  let x0 : Coins × List Fp2 :=
    (c, [(coreB (liftH G) P D tFr).1, (coreG (liftH G) P D tFr).1, (coreA (liftH G) P D tFr).1])
  have hF : (hd c).final (liftH G) t0 = (coreT3 (liftH G) P D tFr, x0) := by
    unfold hd blkU1HeadProg; rw [final_coreHeadProg]
    have hT2 : (absorbRoot (liftH G) tFr labA (rootOf (liftH G) tag 15 (TA c)) P.aRows P.logCols).absorb (liftH G)
        labM (rootOf (liftH G) tag 12 (mTab 23 (cosetPt (rootFp 12)) (M c))).toList = coreT2 (liftH G) P D tFr := by
      unfold coreT2; rw [hA, hM]
    rw [hT2, ← hH]; rfl
  rcases href with hbad | hcore | ⟨R, eB, hRok, hBerr⟩
  · refine ⟨⟨⟨5, by decide⟩, ⟨0, by decide⟩⟩, ?_⟩
    exact shdU1_blkAlphaBad_cover Lq hLq key domain hdom P (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk) preFr
      (fun c' => rootOfP tag 15 (TA c')) (fun c' => rootOfP tag 12 (mTab 23 (cosetPt (rootFp 12)) (M c')))
      (fun c' => sep_blkFrameProg key k dig (pre c') _ (hs c'))
      (fun c' dg => noWrap_start_of_sqLE
        (sqLE_blkAlphaProg P mPre (preFr c') _ _ (sqLE_blkFrameProg k dig mPre (pre c') _ (hsq c'))) (by omega) dg)
      G c D hA hM hbad
  · unfold coreProve at hcore; rw [hLen23] at hcore
    split at hcore
    · rename_i e he; cases e; rw [slotsProve_eq_fam, hD] at he
      have hrB : ∀ i, i < 23 → slotN P i ≤ 25 := fun i hi => by
        unfold slotN slotShape; rw [hSlots]
        exact (show ∀ s : Fin 23, (Exec.Block.W16R2.shieldSlots.getD s.val (0, 0, 0)).1
          + (Exec.Block.W16R2.shieldSlots.getD s.val (0, 0, 0)).2.1 ≤ 25 by decide) ⟨i, hi⟩
      obtain ⟨i, hi, ti, recs, acc, hY, hcs, hsc, hcanRecs, hcase⟩ :=
        fam_startCover_ext Lq hLq key domain hdom (corePf P) (coreDf P Dc) coreBga hd
          (fun c' => sep_coreHeadProg P key c' (preFr c') _ _ _ (sep_blkFrameProg key k dig (pre c') _ (hs c'))) 23 25
          (fun i hi c' dg => noWrap_start_of_sqLE
            (sqLE_depCProg (corePf P) (blkU1SlotEndProg tag P k dig pre TB_next TA M TH Dc i c') i (mPre + 822) 39
              (hS i (Nat.le_of_lt hi) c').2
              (fun _ => by change P.draws i ≤ 39; rw [hDraws]; exact (show ∀ s : Fin 23, Exec.Block.W16R2.shieldDraws s.val ≤ 39 by decide) ⟨i, hi⟩))
            (by omega) dg)
          (fun i hi m hm c' dg => noWrap_start_of_sqLE
            (sqLE_depEProg (corePf P) (coreDf P Dc) coreBga (blkU1SlotEndProg tag P k dig pre TB_next TA M TH Dc i c') i m (mPre + 822) 39
              (hS i (Nat.le_of_lt hi) c').2
              (fun _ => by change P.draws i ≤ 39; rw [hDraws]; exact (show ∀ s : Fin 23, Exec.Block.W16R2.shieldDraws s.val ≤ 39 by decide) ⟨i, hi⟩))
            (by omega) dg) G c x0 _ hrB hF he
      rcases hcase with ⟨e', hdefErr⟩ | hC | ⟨j, hm, hE⟩ | ⟨df, hdf, hdet⟩
      · have hHistCan : Exec.Block.HistCanon (histOf (coreB (liftH G) P D tFr).1 (coreG (liftH G) P D tFr).1
            (coreA (liftH G) P D tFr).1 recs) (ti.challengeFp2Vec (liftH G) (P.draws i)).1 := by
          refine ⟨canon_challengeFp2Of _, canon_challengeFp2Of _, ?_, chalVec_canon (liftH G) _ _⟩
          intro l hl; unfold histOf at hl; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl; exact hcanRecs r hr
        have hDefEq : P.define = (shdU1_blkParams tag ioIn ioOut checkOpening (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk)).define :=
          congrArg BlockParams.define hPeq
        change P.define i _ _ = .error e' at hdefErr
        rw [hDefEq] at hdefErr
        obtain ⟨p, hpMem, hp1, hp0⟩ := shdU1_blkDefine_refuses (shdU1_layer k hk).cnA (shdU1_layer k hk).cnM
          ioIn ioOut _ i hi _ _ hHistCan e' hdefErr
        have hp2Lt : p.2 < P.draws i := by
          rw [hDraws, ← hp1]
          exact (show ∀ q ∈ blkU1NzList, q.2 < Exec.Block.W16R2.shieldDraws q.1 by decide) p hpMem
        have hp2Le : p.2 ≤ 39 := (show ∀ q ∈ blkU1NzList, q.2 ≤ 39 by decide) p hpMem
        have hfire : (drawZeroStartSite Lq hLq key domain hdom (min p.2 39)
            (blkU1SlotEndProg tag P k dig pre TB_next TA M TH Dc i)
            (fun c' => (hS i (Nat.le_of_lt hi) c').1)
            (fun c' dg => noWrap_start_of_sqLE (sqLE_drawProg (min p.2 39) (mPre + 822) _ (hS i (Nat.le_of_lt hi) c').2) (by omega) dg)).fires shdP_U G c := by
          rw [drawZeroStartSite_fires_congr Lq hLq key domain hdom (min p.2 39) p.2 (Nat.min_eq_left hp2Le) _ _
            (fun c' => (hS i (Nat.le_of_lt hi) c').1) _
            (fun c' dg => noWrap_start_of_sqLE (sqLE_drawProg p.2 (mPre + 822) _ (hS i (Nat.le_of_lt hi) c').2) (by omega) dg)]
          rw [drawZeroStartSite_fires_at Lq hLq key domain hdom (P.draws i) p.2 hp2Lt]
          change ((((blkU1SlotEndProg tag P k dig pre TB_next TA M TH Dc i c).final (liftH G) t0).1.challengeFp2Vec (liftH G) _).1.getD p.2 Fp2.zero).isZero = true
          rw [show (blkU1SlotEndProg tag P k dig pre TB_next TA M TH Dc i c).final (liftH G) t0 = (ti, (x0, recs, acc)) from hY]
          exact hp0
        obtain ⟨idx, hidx⟩ := listPairSite_of_mem blkU1NzList
          (fun s j => if h23 : s < 23 then drawZeroStartSite Lq hLq key domain hdom (min j 39)
            (blkU1SlotEndProg tag P k dig pre TB_next TA M TH Dc s) (fun c' => (hS s (Nat.le_of_lt h23) c').1)
            (fun c' dg => noWrap_start_of_sqLE (sqLE_drawProg (min j 39) (mPre + 822) _ (hS s (Nat.le_of_lt h23) c').2) (by omega) dg)
            else shdP_emptySite Lq)
          (fun site => site.fires shdP_U G c) p.1 p.2 hpMem (by rw [hp1, dite_eq_left hi]; exact hfire)
        exact ⟨⟨⟨4, by norm_num⟩, idx⟩, hidx⟩
      · refine ⟨⟨⟨2, by norm_num⟩, ⟨i, hi⟩⟩, ?_⟩
        exact (depCStartSite_fires_irrel Lq hLq key domain hdom (corePf P)
          (blkU1SlotEndProg tag P k dig pre TB_next TA M TH Dc i) i
          _ (fun c' => (hS i (Nat.le_of_lt hi) c').1) _ _ G c).mp hC
      · let r := (slotShape P i).1 + j.val
        have hmem : (i, r) ∈ blkExtList := by
          have hshape : slotShape P i = Exec.Block.W16R2.shieldSlots.getD i (0, 0, 0) := by
            unfold slotShape; dsimp only [P]; rw [hSlots]
          have hjLt : j.val < (Exec.Block.W16R2.shieldSlots.getD i (0, 0, 0)).2.1 :=
            lt_of_lt_of_eq j.isLt (congrArg (fun t => t.2.1) hshape)
          have hrEq : r = (Exec.Block.W16R2.shieldSlots.getD i (0, 0, 0)).1 + j.val :=
            congrArg (· + j.val) (congrArg Prod.fst hshape)
          rw [hrEq]
          exact (show ∀ s : Fin 23, ∀ o : Fin 2, o.val < (Exec.Block.W16R2.shieldSlots.getD s.val (0, 0, 0)).2.1 →
            (s.val, (Exec.Block.W16R2.shieldSlots.getD s.val (0, 0, 0)).1 + o.val) ∈ blkExtList by decide)
            ⟨i, hi⟩ ⟨j.val, by
              have hle2 : (Exec.Block.W16R2.shieldSlots.getD i (0, 0, 0)).2.1 ≤ 2 :=
                (show ∀ s : Fin 23, (Exec.Block.W16R2.shieldSlots.getD s.val (0, 0, 0)).2.1 ≤ 2 by decide) ⟨i, hi⟩
              omega⟩ hjLt
        have hrLe : r ≤ 25 := Nat.le_of_lt hm
        obtain ⟨idx, hidx⟩ := listPairSite_of_mem blkExtList
          (fun s r' => if h23 : s < 23 then depEStartSite Lq hLq key domain hdom (corePf P) (coreDf P Dc) coreBga
            (blkU1SlotEndProg tag P k dig pre TB_next TA M TH Dc s) s (min r' 25)
            (fun c' => (hS s (Nat.le_of_lt h23) c').1)
            (fun c' dg => noWrap_start_of_sqLE (sqLE_depEProg (corePf P) (coreDf P Dc) coreBga _ s (min r' 25) (mPre + 822) 39
              (hS s (Nat.le_of_lt h23) c').2 (fun _ => by change P.draws s ≤ 39; rw [hDraws]; exact (show ∀ s' : Fin 23, Exec.Block.W16R2.shieldDraws s'.val ≤ 39 by decide) ⟨s, h23⟩))
              (by omega) dg) else shdP_emptySite Lq)
          (fun site => site.fires shdP_U G c) i r hmem (by
            rw [dite_eq_left hi]
            exact (depEStartSite_fires_congr Lq hLq key domain hdom (corePf P) (coreDf P Dc) coreBga _ i r (min r 25)
              (Nat.min_eq_left hrLe).symm _ _ _ _ G c).mp hE)
        exact ⟨⟨⟨3, by norm_num⟩, idx⟩, hidx⟩
      · let histI := histOf (coreB (liftH G) P D tFr).1 (coreG (liftH G) P D tFr).1 (coreA (liftH G) P D tFr).1 recs
        let drI := (ti.challengeFp2Vec (liftH G) (P.draws i)).1
        let rhoAll := slotRho (liftH G) P (Dc c) i histI acc ti df
        let selI := Block.oneMinusProd (rhoAll.drop (slotShape P i).1)
        let scI := (slotSP (liftH G) P (Dc c) i histI acc ti df).scalar
        let rhoI := rhoAll.take (slotShape P i).1
        let termsI := (slotSP (liftH G) P (Dc c) i histI acc ti df).terms
        have hrhoLen : rhoI.length = (slotShape P i).1 := by
          dsimp only [rhoI, rhoAll]; rw [List.length_take, slotRho_length]; unfold slotN; exact Nat.min_eq_left (by omega)
        have hDefEq : P.define = (shdU1_blkParams tag ioIn ioOut checkOpening (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk)).define :=
          congrArg BlockParams.define hPeq
        have hShapeEq : slotShape P i = slotShape (shdU1_blkParams tag ioIn ioOut checkOpening (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk)) i :=
          congrArg (fun Q => slotShape Q i) hPeq
        have hChkEq : slotDefChecks P i acc df = slotDefChecks (shdU1_blkParams tag ioIn ioOut checkOpening (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk)) i acc df :=
          congrArg (fun Q => slotDefChecks Q i acc df) hPeq
        have hok := shdU1_blk_slotChecks_ok tag ioIn ioOut checkOpening (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk)
          i hi histI acc hcs hsc drI df (by rw [← hDefEq]; exact hdf) selI scI rhoI termsI (by rw [← hShapeEq]; exact hrhoLen)
        rcases hdet with ⟨_, he1⟩ | ⟨_, he2⟩ | ⟨_, he3⟩
        · change slotDefChecks P i acc df = .error _ at he1
          rw [hChkEq, hok.1] at he1; cases he1
        · obtain ⟨_, hv⟩ := hok.2.1; change hostedSum acc.scalars scI df.hosted = .error _ at he2
          rw [hv] at he2; cases he2
        · obtain ⟨_, hvs⟩ := hok.2.2; change tabVals selI rhoI termsI df.tabs 0 = .error _ at he3
          rw [hvs] at he3; cases he3
    · rename_i sps recs acc t4 hsl
      have hnF := shdU1_blk_nFunctionals (liftH G) tag ioIn ioOut checkOpening Rp hR k hk D.slot _ _ _ _ sps recs acc t4 hsl
      rw [ite_eq_right (not_not.mpr hnF)] at hcore
      have hEnd : (blkU1SlotEndProg tag P k dig pre TB_next TA M TH Dc 23 c).final (liftH G) t0 = (t4, (x0, recs, acc)) := by
        rw [blkU1SlotEndProg, final_famPre (liftH G) (corePf P) (coreDf P Dc) coreBga (hd c) 23 t0 sps recs acc t4
          (by rw [hF, ← slotsProve_eq_fam, ← hD]; exact hsl), hF]
      have hMask : ((blkU1MaskProg tag P k dig pre TB_next TA M TH Dc c).final (liftH G) t0).1
            = (bMask (liftH G) tag shdP_U shdP_hbij (M c) 23 (acc.fs ++ acc.hostFs) t4).2
          ∧ ((blkU1MaskProg tag P k dig pre TB_next TA M TH Dc c).final (liftH G) t0).2.1 = (x0, recs, acc) := by
        have h := final_bMaskProg (liftH G) tag 23 (fun y => M y.1.1) (fun y => y.2.2.fs ++ y.2.2.hostFs)
          (blkU1SlotEndProg tag P k dig pre TB_next TA M TH Dc 23 c) t0
        rw [hEnd] at h; exact h
      have ht5 : ((blkU1MaskProg tag P k dig pre TB_next TA M TH Dc c).final (liftH G) t0).1
          = (D.mOpen (acc.fs ++ acc.hostFs) t4).2 := by rw [hMO]; exact hMask.1
      have hAudA' := hAudA sps recs acc t4 hsl
      have hAudH' := hAudH sps recs acc t4 hsl
      cases hcA : P.checkOpening (liftH G) .a acc.claims.a (D.mOpen (acc.fs ++ acc.hostFs) t4).2 with
      | error e =>
        have hchkEq : P.checkOpening = checkOpening := by dsimp only [P]; rw [hPeq]; rfl
        rw [hchkEq] at hcA
        obtain ⟨e', he'⟩ := hchkA _ _ e hcA; rw [← ht5] at he'
        rcases checkOpeningFull_startCover Lq hLq key domain hdom shdU1_blkOpenGeomA 14 111 630
            (blkU1MaskProg tag P k dig pre TB_next TA M TH Dc) (fun c' => (hM' c').1)
            (fun c' dg => noWrap_start_of_sqLE (sqLE_drawProg 2614 (mPre + 935) _ (hM' c').2) (by omega) dg)
            (fun j hj c' dg => noWrap_start_of_sqLE (sqLE_drawProg j (mPre + 935) _ (hM' c').2)
              (by unfold shdU1_blkOpenGeomA at hj; dsimp only at hj; omega) dg)
            collA (by unfold shdU1_blkOpenGeomA; dsimp only; omega)
            G c acc.claims.a hAudA' e' he' with h0 | ⟨j, hj⟩
        · exact ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, h0⟩
        · refine ⟨⟨⟨1, by decide⟩, ⟨j.val, by change j.val < 828; omega⟩⟩, ?_⟩
          change ProtocolClassify.Site.fires shdP_U
            (finApp3 (m₁ := (111 + 1) + 630) (m₂ := (45 + 1) + 36) (m₃ := (2 + 1) + 1) _ _ _ ⟨j.val, by omega⟩) G c
          rw [finApp3_1]; exact hj
      | ok _ =>
        have hOpenA : ((blkU1OpenAProg tag P k dig pre TB_next TA M TH Dc c).final (liftH G) t0).1
            = (bOpen (liftH G) tag w16r2Prm 15 (TA c) acc.claims.a
                (D.mOpen (acc.fs ++ acc.hostFs) t4).2).2 := by
          have h := final_bOpenProg (liftH G) tag w16r2Prm 15 111 (by norm_num [w16r2Prm, PcsPrm.nn])
            (by norm_num [w16r2Prm]) (fun y => TA y.1.1.1) (fun y => y.1.2.2.claims.a)
            (blkU1MaskProg tag P k dig pre TB_next TA M TH Dc c) t0 (by rw [hMask.2]; exact hAudA'.1.le)
          have h1 := h.1; rw [hMask.2, ht5] at h1; exact h1
        have ht6 : ((blkU1OpenAProg tag P k dig pre TB_next TA M TH Dc c).final (liftH G) t0).1
            = (D.aOpen acc.claims.a (D.mOpen (acc.fs ++ acc.hostFs) t4).2).2 := by
          rw [hAO]; exact hOpenA
        cases hcH : P.checkOpening (liftH G) .h (acc.claims.h ++ [P.logupSumClaim])
            (D.aOpen acc.claims.a (D.mOpen (acc.fs ++ acc.hostFs) t4).2).2 with
        | ok _ => dsimp only [P] at hcA hcH; simp only [hcA, hcH] at hcore; cases hcore
        | error e =>
          have hchkEq : P.checkOpening = checkOpening := by dsimp only [P]; rw [hPeq]; rfl
          rw [hchkEq] at hcH
          obtain ⟨e', he'⟩ := hchkH _ _ e hcH; rw [← ht6] at he'
          rcases checkOpeningFull_startCover Lq hLq key domain hdom shdU1_blkOpenGeomH 14 45 36
              (blkU1OpenAProg tag P k dig pre TB_next TA M TH Dc) (fun c' => (hA' c').1)
              (fun c' dg => noWrap_start_of_sqLE (sqLE_drawProg 2650 (mPre + 3620) _ (hA' c').2) (by omega) dg)
              (fun j hj c' dg => noWrap_start_of_sqLE (sqLE_drawProg j (mPre + 3620) _ (hA' c').2)
                (by unfold shdU1_blkOpenGeomH at hj; dsimp only at hj; omega) dg)
              collH (by unfold shdU1_blkOpenGeomH; dsimp only; omega)
              G c _ hAudH' e' he' with h0 | ⟨j, hj⟩
          · exact ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, h0⟩
          · refine ⟨⟨⟨1, by decide⟩, ⟨742 + j.val, by change 742 + j.val < 828; omega⟩⟩, ?_⟩
            change ProtocolClassify.Site.fires shdP_U
              (finApp3 (m₁ := (111 + 1) + 630) (m₂ := (45 + 1) + 36) (m₃ := (2 + 1) + 1) _ _ _ ⟨((111 + 1) + 630) + j.val, by omega⟩) G c
            rw [finApp3_2]; exact hj
  · -- `coreProve = .ok R ∧ bndCheck ... R.t7 = .error eB`
    obtain ⟨hsl, -, -, -, -, -, -, -, hmo, hao, hho⟩ := coreProve_ok (liftH G) P D tFr R hRok
    rw [hLen23] at hsl
    have hAudA' := hAudA R.core.slots R.recs R.acc R.t4 hsl
    have hAudH' := hAudH R.core.slots R.recs R.acc R.t4 hsl
    have hAudB' := hAudB R hRok
    have hEnd : (blkU1SlotEndProg tag P k dig pre TB_next TA M TH Dc 23 c).final (liftH G) t0 = (R.t4, (x0, R.recs, R.acc)) := by
      rw [blkU1SlotEndProg, final_famPre (liftH G) (corePf P) (coreDf P Dc) coreBga (hd c) 23 t0 R.core.slots R.recs R.acc R.t4
        (by rw [hF, ← slotsProve_eq_fam, ← hD]; exact hsl), hF]
    have hMask : ((blkU1MaskProg tag P k dig pre TB_next TA M TH Dc c).final (liftH G) t0).1
          = (bMask (liftH G) tag shdP_U shdP_hbij (M c) 23 (R.acc.fs ++ R.acc.hostFs) R.t4).2
        ∧ ((blkU1MaskProg tag P k dig pre TB_next TA M TH Dc c).final (liftH G) t0).2.1 = (x0, R.recs, R.acc) := by
      have h := final_bMaskProg (liftH G) tag 23 (fun y => M y.1.1) (fun y => y.2.2.fs ++ y.2.2.hostFs)
        (blkU1SlotEndProg tag P k dig pre TB_next TA M TH Dc 23 c) t0
      rw [hEnd] at h; exact h
    have ht5 : ((blkU1MaskProg tag P k dig pre TB_next TA M TH Dc c).final (liftH G) t0).1 = R.t5 := by
      have hm2 := congrArg Prod.snd hmo; rw [hMO] at hm2; exact hMask.1.trans hm2.symm
    have hOpenA : ((blkU1OpenAProg tag P k dig pre TB_next TA M TH Dc c).final (liftH G) t0).1
          = (bOpen (liftH G) tag w16r2Prm 15 (TA c) R.acc.claims.a R.t5).2
        ∧ ((blkU1OpenAProg tag P k dig pre TB_next TA M TH Dc c).final (liftH G) t0).2.1.1 = (x0, R.recs, R.acc) := by
      have h := final_bOpenProg (liftH G) tag w16r2Prm 15 111 (by norm_num [w16r2Prm, PcsPrm.nn])
        (by norm_num [w16r2Prm]) (fun y => TA y.1.1.1) (fun y => y.1.2.2.claims.a)
        (blkU1MaskProg tag P k dig pre TB_next TA M TH Dc c) t0 (by rw [hMask.2]; exact hAudA'.1.le)
      rw [hMask.2, ht5] at h
      exact ⟨h.1, (congrArg Prod.fst h.2).trans hMask.2⟩
    have ht6 : ((blkU1OpenAProg tag P k dig pre TB_next TA M TH Dc c).final (liftH G) t0).1 = R.t6 := by
      have ha2 := congrArg Prod.snd hao; rw [hAO] at ha2
      exact hOpenA.1.trans ha2.symm
    have hOpenH : ((blkU1OpenHProg tag P k dig pre TB_next TA M TH Dc c).final (liftH G) t0).1
        = (bOpen (liftH G) tag w16r2Prm 15 (TH c (coreB (liftH G) P D tFr).1 (coreG (liftH G) P D tFr).1
            (coreA (liftH G) P D tFr).1) (R.acc.claims.h ++ [P.logupSumClaim]) R.t6).2 := by
      have h := final_bOpenProg (liftH G) tag w16r2Prm 15 45 (by norm_num [w16r2Prm, PcsPrm.nn])
        (by norm_num [w16r2Prm])
        (fun y => TH y.1.1.1.1 (coreBga y.1.1.1).1 (coreBga y.1.1.1).2.1 (coreBga y.1.1.1).2.2)
        (fun y => y.1.1.2.2.claims.h ++ [P.logupSumClaim])
        (blkU1OpenAProg tag P k dig pre TB_next TA M TH Dc c) t0 (by rw [hOpenA.2]; exact hAudH'.1.le)
      have h1 := h.1; rw [hOpenA.2, ht6] at h1; exact h1
    have ht7 : ((blkU1OpenHProg tag P k dig pre TB_next TA M TH Dc c).final (liftH G) t0).1 = R.t7 := by
      have hh2 := congrArg Prod.snd hho; rw [hHO] at hh2
      exact hOpenH.trans hh2.symm
    obtain ⟨e', he'⟩ := hbnd _ _ eB hBerr; rw [← ht7] at he'
    rcases checkOpeningFull_startCover Lq hLq key domain hdom shdP_bndOpenGeom 14 2 1
        (blkU1OpenHProg tag P k dig pre TB_next TA M TH Dc) (fun c' => (hH' c').1)
        (fun c' dg => noWrap_start_of_sqLE (sqLE_drawProg 39 (mPre + 6341) _ (hH' c').2) (by omega) dg)
        (fun j hj c' dg => noWrap_start_of_sqLE (sqLE_drawProg j (mPre + 6341) _ (hH' c').2)
          (by unfold shdP_bndOpenGeom at hj; dsimp only at hj; omega) dg)
        collB (by unfold shdP_bndOpenGeom; dsimp only; omega)
        G c _ hAudB' e' he' with h0 | ⟨j, hj⟩
    · exact ⟨⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩, h0⟩
    · refine ⟨⟨⟨1, by decide⟩, ⟨824 + j.val, by change 824 + j.val < 828; omega⟩⟩, ?_⟩
      change ProtocolClassify.Site.fires shdP_U
        (finApp3 (m₁ := (111 + 1) + 630) (m₂ := (45 + 1) + 36) (m₃ := (2 + 1) + 1) _ _ _ ⟨((111 + 1) + 630) + ((45 + 1) + 36) + j.val, by omega⟩) G c
      rw [finApp3_3]; exact hj

private theorem coreDataAt_hOpen_eq_u1 (H : HIn → Dig) (tag : MTag) (prm : PcsPrm) (depth S : ℕ)
    (P : BlockParams) (C : CoreTables P) (t : Tr) (TH' : Fp2 → Fp2 → Fp2 → Table) (hTH : C.TH = TH') :
    let D := coreDataAt H tag shdP_U shdP_hbij prm depth S P C t
    D.hOpen = bOpen H tag prm depth (TH' (coreB H P D t).1 (coreG H P D t).1 (coreA H P D t).1) := by
  intro D
  have hbga := bgaOf_core H tag shdP_U shdP_hbij prm depth S P C t
  have h1 : (bgaOf H P (rootOf H tag depth C.TA) (rootOf H tag 12 (mTab S (cosetPt (rootFp 12)) C.M)) t).1
      = (coreB H P D t).1 := congrArg Prod.fst hbga
  have h2 : (bgaOf H P (rootOf H tag depth C.TA) (rootOf H tag 12 (mTab S (cosetPt (rootFp 12)) C.M)) t).2.1
      = (coreG H P D t).1 := congrArg (fun x => x.2.1) hbga
  have h3 : (bgaOf H P (rootOf H tag depth C.TA) (rootOf H tag 12 (mTab S (cosetPt (rootFp 12)) C.M)) t).2.2
      = (coreA H P D t).1 := congrArg (fun x => x.2.2) hbga
  show bOpen H tag prm depth
      (C.TH (bgaOf H P (rootOf H tag depth C.TA) (rootOf H tag 12 (mTab S (cosetPt (rootFp 12)) C.M)) t).1
        (bgaOf H P (rootOf H tag depth C.TA) (rootOf H tag 12 (mTab S (cosetPt (rootFp 12)) C.M)) t).2.1
        (bgaOf H P (rootOf H tag depth C.TA) (rootOf H tag 12 (mTab S (cosetPt (rootFp 12)) C.M)) t).2.2)
    = bOpen H tag prm depth (TH' (coreB H P D t).1 (coreG H P D t).1 (coreA H P D t).1)
  refine congrArg (bOpen H tag prm depth) ?_
  rw [h1, h2, h3, hTH]

/-- Corollary on `shdU1_blkSegP`: whenever `shdU1_blkSegP.run` refuses on an owned carry, one of
`blkU1SegSite` fires. -/
theorem shdU1_blkSegP_refuse_cover {α St X Coins : Type} [Fintype Coins] [Nonempty Coins]
    (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hdom : domain.length ≠ 35)
    (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26) (dig : Dig)
    (sgeom : St → ℕ → Exec.Block.SegGeom) (check : St → ℕ → Except String Unit)
    (paths : St → Exec.Block.Segment → Except String Unit) (digest : St → ℕ → Dig)
    (bRows bLogN : ℕ → ℕ)
    (bndCheck : St → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (W : (HIn → Dig) → St → X → Coins → (k' : ℕ) → ShdBlkTables (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) k')
    (pre : Coins → TProg α) (mPre : ℕ) (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c))
    (hmPre : mPre + 12000 < 2 ^ 64)
    (TB_next TA : Coins → Table) (M : Coins → MTable) (TH : Coins → Fp2 → Fp2 → Fp2 → Table)
    (hrA : ∀ c, (TA c).rows.length ≤ 2504) (hrH : ∀ c b g a, (TH c b g a).rows.length ≤ 2606)
    (Dc : Coins → SlotData (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k))
    (collA : OpenCollFamily Lq Coins 630) (collH : OpenCollFamily Lq Coins 36) (collB : OpenCollFamily Lq Coins 1)
    (G : QB Lq → Dig) (st : St) (x : X) (c : Coins) (bnd start : Dig) (cr : Carry)
    (hdig : digest st k = dig) (hbr : bRows (k + 1) = 38) (hbl : bLogN (k + 1) = 14)
    (hW : let w := W (liftH G) st x c k
      w.TB_next = TB_next c ∧ w.coreT.TA = TA c ∧ w.coreT.M = M c ∧ w.coreT.TH = TH c ∧ w.coreT.slot = Dc c)
    (hown : cr.root = rootOf (liftH G) tag 15 (W (liftH G) st x c k).TB_prev
      ∧ ∀ cl ∈ cr.pending, ClaimTrue shdP_U (2 ^ 14) 14 (W (liftH G) st x c k).TB_prev.rows (toZClaim cl))
    (hchkA : ∀ cl t e, checkOpening (liftH G) .a cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomA 14 cl t = .error e')
    (hchkH : ∀ cl t e, checkOpening (liftH G) .h cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomH 14 cl t = .error e')
    (hbnd : ∀ cl t e, bndCheck st k cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdP_bndOpenGeom 14 cl t = .error e')
    (hAudA : ∀ sps recs acc t4,
      let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k
      let tFr := ((blkFrameProg k dig (pre c) (rootOfP tag 15 (TB_next c))).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1
      let D := coreDataAt (liftH G) tag shdP_U shdP_hbij w16r2Prm 15 23 P (W (liftH G) st x c k).coreT tFr
      slotsProve (liftH G) P D.slot (coreB (liftH G) P D tFr).1 (coreG (liftH G) P D tFr).1 (coreA (liftH G) P D tFr).1 23 [] 0 {}
        (coreT3 (liftH G) P D tFr) = .ok (sps, recs, acc, t4) →
      OpenAuditOk shdU1_blkOpenGeomA 14 111 630 collA G c acc.claims.a)
    (hAudH : ∀ sps recs acc t4,
      let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k
      let tFr := ((blkFrameProg k dig (pre c) (rootOfP tag 15 (TB_next c))).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1
      let D := coreDataAt (liftH G) tag shdP_U shdP_hbij w16r2Prm 15 23 P (W (liftH G) st x c k).coreT tFr
      slotsProve (liftH G) P D.slot (coreB (liftH G) P D tFr).1 (coreG (liftH G) P D tFr).1 (coreA (liftH G) P D tFr).1 23 [] 0 {}
        (coreT3 (liftH G) P D tFr) = .ok (sps, recs, acc, t4) →
      OpenAuditOk shdU1_blkOpenGeomH 14 45 36 collH G c (acc.claims.h ++ [P.logupSumClaim]))
    (hAudB : ∀ R,
      let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k
      let tFr := ((blkFrameProg k dig (pre c) (rootOfP tag 15 (TB_next c))).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1
      let D := coreDataAt (liftH G) tag shdP_U shdP_hbij w16r2Prm 15 23 P (W (liftH G) st x c k).coreT tFr
      coreProve (liftH G) P D tFr = .ok R →
      OpenAuditOk shdP_bndOpenGeom 14 2 1 collB G c (cr.pending ++ R.acc.claims.inp))
    (href : (shdU1_blkSegP tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) sgeom check paths digest bRows bLogN
      bndCheck bndOpen W k).run (liftH G) st x c bnd start cr
        ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1 = .error ()) :
    ∃ i : SiteIdx blkU1SegCount,
      (blkU1SegSite Lq hLq key domain hdom tag ioIn ioOut checkOpening Rp hR k hk dig pre mPre hs hsq hmPre
        TB_next TA M TH hrA hrH Dc collA collH collB i).fires shdP_U G c := by
  obtain ⟨hTBn, hTA, hM, hTH, hSl⟩ := hW
  let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k
  let tFr := ((blkFrameProg k dig (pre c) (rootOfP tag 15 (TB_next c))).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1
  have htFrEq : blockFrame (d12aBlockProf (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) sgeom check paths digest bRows bLogN bndCheck bndOpen)
      (liftH G) st k (rootOf (liftH G) tag 15 (W (liftH G) st x c k).TB_next)
      ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1 = tFr := by
    unfold tFr blockFrame d12aBlockProf; dsimp only; rw [hdig, hbr, hbl, hTBn, final_blkFrameProg]
  let D := coreDataAt (liftH G) tag shdP_U shdP_hbij w16r2Prm 15 23 P (W (liftH G) st x c k).coreT tFr
  dsimp only [shdU1_blkSegP] at href
  split_ifs at href with hown'
  · rw [htFrEq] at href
    have hdisj : coreProve (liftH G) P D tFr = .error ()
        ∨ ∃ R e, coreProve (liftH G) P D tFr = .ok R ∧ bndCheck st k (cr.pending ++ R.acc.claims.inp) R.t7 = .error e := by
      cases hcp : coreProve (liftH G) P D tFr with
      | error _ => exact Or.inl rfl
      | ok R =>
        have hcp' : coreProve (liftH G) (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k)
            (coreDataAt (liftH G) tag shdP_U shdP_hbij w16r2Prm 15 23
              (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) (W (liftH G) st x c k).coreT tFr) tFr = .ok R := hcp
        rw [hcp'] at href; dsimp only at href
        cases hbc : bndCheck st k (cr.pending ++ R.acc.claims.inp) R.t7 with
        | error e => exact Or.inr ⟨R, e, rfl, hbc⟩
        | ok _ => rw [hbc] at href; dsimp only at href; cases href
    exact blkU1Seg_refuse_cover Lq hLq key domain hdom tag ioIn ioOut checkOpening Rp hR k hk dig
      pre mPre hs hsq hmPre TB_next TA M TH hrA hrH Dc collA collH collB G c D cr.pending (bndCheck st k)
      hchkA hchkH hbnd (by dsimp only [D, coreDataAt]; rw [hTA]) (by dsimp only [D, coreDataAt]; rw [hM])
      (fun _ _ _ => by dsimp only [D, coreDataAt]; rw [hTH]) (by dsimp only [D, coreDataAt]; exact hSl)
      (by dsimp only [D, coreDataAt]; rw [hM]) (by dsimp only [D, coreDataAt]; rw [hTA])
      (coreDataAt_hOpen_eq_u1 (liftH G) tag w16r2Prm 15 23 P (W (liftH G) st x c k).coreT tFr (TH c) hTH)
      hAudA hAudH hAudB (Or.inr hdisj)
  · classical
    rw [decide_eq_true_eq] at hown'
    have hf : False := hown' hown; cases hf

end BlockU1SegRefusal

/-! ## 4. Stage OUT-C Per-Segment `startSite` Family & `outcU1Seg_refuse_cover` (Direct Reuse) -/

section StageOutU1SegRefusal

private def outcDataCast {pub : OutcPub} {geo : OutcGeo} {blk bd₁ bd₂ : Exec.Block.Dim} {si : ℕ}
    {mV : (HIn → Dig) → Dig → List Exec.Block.MaskFunctional → Exec.Block.MaskOpening → Tr → Except String Tr}
    {pV : (HIn → Dig) → Exec.Block.Cm → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr}
    {bV₁ bV₂ : (HIn → Dig) → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr}
    (D : OutcData ⟨pub, geo, blk, bd₁, si, mV, pV, bV₁⟩) :
    OutcData ⟨pub, geo, blk, bd₂, si, mV, pV, bV₂⟩ :=
  ⟨D.aRoot, D.maskRoot, D.hRoot, D.slot, D.mOpen, D.aOpen, D.hOpen, D.bOpen, D.own⟩

private theorem outcV_indep_lay (pub : OutcPub) (geo : OutcGeo) (blk bd₁ bd₂ : Exec.Block.Dim) (si : ℕ)
    (mV : (HIn → Dig) → Dig → List Exec.Block.MaskFunctional → Exec.Block.MaskOpening → Tr → Except String Tr)
    (pV : (HIn → Dig) → Exec.Block.Cm → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (bV₁ bV₂ : (HIn → Dig) → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr) :
    (OutcV.mk pub geo blk bd₁ si mV pV bV₁).lay = (OutcV.mk pub geo blk bd₂ si mV pV bV₂).lay := rfl

private theorem outcV_indep_outcCh (H : HIn → Dig) (pub : OutcPub) (geo : OutcGeo) (blk bd₁ bd₂ : Exec.Block.Dim) (si : ℕ)
    (mV : (HIn → Dig) → Dig → List Exec.Block.MaskFunctional → Exec.Block.MaskOpening → Tr → Except String Tr)
    (pV : (HIn → Dig) → Exec.Block.Cm → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (bV₁ bV₂ : (HIn → Dig) → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (D : OutcData ⟨pub, geo, blk, bd₁, si, mV, pV, bV₁⟩) (t : Tr) :
    outcCh H ⟨pub, geo, blk, bd₁, si, mV, pV, bV₁⟩ D t
      = outcCh H ⟨pub, geo, blk, bd₂, si, mV, pV, bV₂⟩ (outcDataCast D) t := rfl

private theorem slotsProve_congr_bp {H : HIn → Dig} {P₁ P₂ : BlockParams} (hP : P₁ = P₂)
    (D₁ : SlotData P₁) (D₂ : SlotData P₂) (hD : HEq D₁ D₂)
    (b g a : Fp2) (n₁ n₂ : ℕ) (hn : n₁ = n₂) (t₁ t₂ : Tr) (ht : t₁ = t₂) :
    slotsProve H P₁ D₁ b g a n₁ [] 0 {} t₁ = slotsProve H P₂ D₂ b g a n₂ [] 0 {} t₂ := by
  subst hP; subst hn; subst ht; cases hD; rfl

private theorem outcV_indep_slotsProve (H : HIn → Dig) (pub : OutcPub) (geo : OutcGeo) (blk bd₁ bd₂ : Exec.Block.Dim) (si : ℕ)
    (mV : (HIn → Dig) → Dig → List Exec.Block.MaskFunctional → Exec.Block.MaskOpening → Tr → Except String Tr)
    (pV : (HIn → Dig) → Exec.Block.Cm → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (bV₁ bV₂ : (HIn → Dig) → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (D : OutcData ⟨pub, geo, blk, bd₁, si, mV, pV, bV₁⟩) (t : Tr) :
    let V₁ : OutcV := ⟨pub, geo, blk, bd₁, si, mV, pV, bV₁⟩
    let V₂ : OutcV := ⟨pub, geo, blk, bd₂, si, mV, pV, bV₂⟩
    let D₂ : OutcData V₂ := outcDataCast D
    let ch₁ := (outcCh H V₁ D t).1
    let ch₂ := (outcCh H V₂ D₂ t).1
    slotsProve H V₁.bp D.slot (OutcV.bga ch₁).1 (OutcV.bga ch₁).2.1 (OutcV.bga ch₁).2.2 8 [] 0 {}
      (absorbRoot H (outcCh H V₁ D t).2 labH (D.hRoot ch₁) V₁.bp.hRows V₁.bp.logCols)
    = slotsProve H V₂.bp D₂.slot (OutcV.bga ch₂).1 (OutcV.bga ch₂).2.1 (OutcV.bga ch₂).2.2 8 [] 0 {}
      (absorbRoot H (outcCh H V₂ D₂ t).2 labH (D₂.hRoot ch₂) V₂.bp.hRows V₂.bp.logCols) := by
  intro V₁ V₂ D₂ ch₁ ch₂
  dsimp only [ch₁, ch₂]
  have hch : outcCh H V₁ D t = outcCh H V₂ D₂ t := rfl
  rw [hch]
  exact slotsProve_congr_bp rfl D.slot D₂.slot HEq.rfl _ _ _ 8 8 rfl _ _ rfl

private theorem outcV_indep_outcProve_err (H : HIn → Dig) (pub : OutcPub) (geo : OutcGeo)
    (blk bd₁ bd₂ : Exec.Block.Dim) (si : ℕ)
    (mV : (HIn → Dig) → Dig → List Exec.Block.MaskFunctional → Exec.Block.MaskOpening → Tr → Except String Tr)
    (pV : (HIn → Dig) → Exec.Block.Cm → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (bV₁ bV₂ : (HIn → Dig) → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (D : OutcData ⟨pub, geo, blk, bd₁, si, mV, pV, bV₁⟩) (cr : Carry) (t : Tr)
    (href : outcProve H ⟨pub, geo, blk, bd₁, si, mV, pV, bV₁⟩ D cr t = .error ()) :
    outcProve H ⟨pub, geo, blk, bd₂, si, mV, pV, bV₂⟩ (outcDataCast D) cr t = .error () := by
  let V₁ : OutcV := ⟨pub, geo, blk, bd₁, si, mV, pV, bV₁⟩
  let V₂ : OutcV := ⟨pub, geo, blk, bd₂, si, mV, pV, bV₂⟩
  let D₂ : OutcData V₂ := outcDataCast D
  have hch : outcCh H V₁ D t = outcCh H V₂ D₂ t := rfl
  have hsp : slotsProve H V₁.bp D.slot (OutcV.bga (outcCh H V₁ D t).1).1
        (OutcV.bga (outcCh H V₁ D t).1).2.1 (OutcV.bga (outcCh H V₁ D t).1).2.2
        V₁.lay.ns [] 0 {} (absorbRoot H (outcCh H V₁ D t).2 labH (D.hRoot (outcCh H V₁ D t).1) V₁.bp.hRows V₁.bp.logCols)
      = slotsProve H V₂.bp D₂.slot (OutcV.bga (outcCh H V₂ D₂ t).1).1
        (OutcV.bga (outcCh H V₂ D₂ t).1).2.1 (OutcV.bga (outcCh H V₂ D₂ t).1).2.2
        V₂.lay.ns [] 0 {} (absorbRoot H (outcCh H V₂ D₂ t).2 labH (D₂.hRoot (outcCh H V₂ D₂ t).1) V₂.bp.hRows V₂.bp.logCols) := by
    rw [hch]
    exact slotsProve_congr_bp rfl D.slot D₂.slot HEq.rfl _ _ _ _ _ rfl _ _ rfl
  change outcProve H V₁ D cr t = .error () at href
  show outcProve H V₂ D₂ cr t = .error ()
  unfold outcProve at href ⊢
  by_cases hown : D.own cr = false
  · exact ite_eq_left hown
  · rw [ite_eq_right hown] at href
    rw [show (if D₂.own cr = false then _ else _) = _ from ite_eq_right hown]
    by_cases hbad : outcAlphaBad (outcCh H V₁ D t).1 = true
    · rw [← hch]; exact ite_eq_left hbad
    · rw [ite_eq_right hbad] at href
      rw [← hch, ite_eq_right hbad]
      rw [← hch] at hsp
      split at href
      · next e h1 =>
        split
        · rfl
        · next sps recs acc t4 h2 =>
          have hf : (Except.error e : Except _ _) = .ok (sps, recs, acc, t4) := h1.symm.trans (hsp.trans h2)
          cases hf
      · next sps recs acc t4 h1 =>
        split
        · rfl
        · next sps' recs' acc' t4' h2 =>
          have hEq : (sps, recs, acc, t4) = (sps', recs', acc', t4') :=
            Except.ok.inj (h1.symm.trans (hsp.trans h2))
          rcases Prod.mk.inj hEq with ⟨rfl, hEq1⟩
          rcases Prod.mk.inj hEq1 with ⟨rfl, hEq2⟩
          rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
          by_cases hfs : (acc.fs ++ acc.hostFs).length ≠ V₁.lay.nFunctionals
          · exact ite_eq_left hfs
          · rw [ite_eq_right hfs] at href
            rw [show (if (acc.fs ++ acc.hostFs).length ≠ V₂.lay.nFunctionals then _ else _) = _ from ite_eq_right hfs]
            by_cases hout : acc.claims.out ≠ []
            · exact ite_eq_left hout
            · rw [ite_eq_right hout] at href
              rw [ite_eq_right hout]
              split at href
              · next e hA1 =>
                split
                · rfl
                · next u hA2 =>
                  have hA1' : V₂.checkOpening H .a acc.claims.a (D₂.mOpen (acc.fs ++ acc.hostFs) t4).2 = .error e := hA1
                  cases (hA1'.symm.trans hA2)
              · split
                · rfl
                · split at href
                  · next e hH1 =>
                    split
                    · rfl
                    · next u hH2 =>
                      have hH1' : V₂.checkOpening H .h (acc.claims.h ++ [V₂.lay.logupSumClaim])
                          (D₂.aOpen acc.claims.a (D₂.mOpen (acc.fs ++ acc.hostFs) t4).2).2 = .error e := hH1
                      cases (hH1'.symm.trans hH2)
                  · split
                    · rfl
                    · split at href
                      · next e hB1 =>
                        split
                        · rfl
                        · next u hB2 =>
                          have hB1' : V₂.bCheck H (cr.pending ++ acc.claims.inp)
                              (D₂.hOpen (acc.claims.h ++ [V₂.lay.logupSumClaim])
                                (D₂.aOpen acc.claims.a (D₂.mOpen (acc.fs ++ acc.hostFs) t4).2).2).2 = .error e := hB1
                          cases (hB1'.symm.trans hB2)
                      · cases href

/-- Cast `OutcData (shdU1Vo ...)` to `OutcData (shdVo ...)` (definitional equality on `bp`, `lay`,
`frame`, `checkOpening`, `bCheck`, and `outcProve`). -/
abbrev outcDataToR13 {tag : MTag} {Rp : ClassifyRunPublicP shieldS0} {wDigest : Dig} {bOutRow v : ℕ}
    (D : OutcData (shdU1Vo tag Rp wDigest bOutRow v)) :
    OutcData (shdVo tag Rp wDigest bOutRow v) :=
  outcDataCast D

/-- **Concrete W16R2 Stage OUT-C per-segment `startSite` family** (`SiteIdx outcSegCount`,
`3/175/8/8/23/1/0`): reuses `outcSegSite` verbatim since `(shdU1Vo ...).bp = (shdVo ...).bp` by `rfl`. -/
noncomputable abbrev outcU1SegSite {α Coins : Type} [Fintype Coins] [Nonempty Coins]
    (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hdom : domain.length ≠ 35)
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow v : ℕ)
    (pre : Coins → TProg α) (mPre : ℕ) (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c))
    (hmPre : mPre + 1000 < 2 ^ 64)
    (TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (hrA : ∀ c, (TA c).rows.length ≤ 76) (hrH : ∀ c ch, (TH c ch).rows.length ≤ 38)
    (Dc : Coins → SlotData (shdU1Vo tag Rp wDigest bOutRow v).bp)
    (collA : OpenCollFamily Lq Coins 120) (collH : OpenCollFamily Lq Coins 10) (collB : OpenCollFamily Lq Coins 1) :
    SiteIdx outcSegCount → ProtocolClassify.Site (QB Lq) Coins shdP_K :=
  outcSegSite Lq hLq key domain hdom tag Rp wDigest bOutRow v pre mPre hs hsq hmPre
    TA M TH hrA hrH Dc collA collH collB

theorem outcU1SegSite_k_delta {α Coins : Type} [Fintype Coins] [Nonempty Coins]
    (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hdom : domain.length ≠ 35)
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow v : ℕ)
    (pre : Coins → TProg α) (mPre : ℕ) (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c))
    (hmPre : mPre + 1000 < 2 ^ 64)
    (TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (hrA : ∀ c, (TA c).rows.length ≤ 76) (hrH : ∀ c ch, (TH c ch).rows.length ≤ 38)
    (Dc : Coins → SlotData (shdU1Vo tag Rp wDigest bOutRow v).bp)
    (collA : OpenCollFamily Lq Coins 120) (collH : OpenCollFamily Lq Coins 10) (collB : OpenCollFamily Lq Coins 1)
    (i : SiteIdx outcSegCount) :
    (outcU1SegSite Lq hLq key domain hdom tag Rp wDigest bOutRow v pre mPre hs hsq hmPre TA M TH hrA hrH Dc collA collH collB i).k
      ≤ kPer gP (2 ^ 17) (2 ^ 20) i.1
    ∧ (outcU1SegSite Lq hLq key domain hdom tag Rp wDigest bOutRow v pre mPre hs hsq hmPre TA M TH hrA hrH Dc collA collH collB i).δ = 0 :=
  outcSegSite_k_delta Lq hLq key domain hdom tag Rp wDigest bOutRow v pre mPre hs hsq hmPre
    TA M TH hrA hrH Dc collA collH collB i

/-- **W16R2 Stage OUT-C per-segment refusal cover**: whenever `outcProve` refuses on `shdU1Vo v`
with an owned carry, one of the `outcSegCount` (`3/175/8/8/23/1/0`) `startSite`s in `outcU1SegSite`
fires (zero re-proof via `outcSeg_refuse_cover` and `outcDataToR13`). -/
theorem outcU1Seg_refuse_cover {α Coins : Type} [Fintype Coins] [Nonempty Coins]
    (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hdom : domain.length ≠ 35)
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow v : ℕ)
    (pre : Coins → TProg α) (mPre : ℕ) (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c))
    (hmPre : mPre + 1000 < 2 ^ 64)
    (TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (hrA : ∀ c, (TA c).rows.length ≤ 76) (hrH : ∀ c ch, (TH c ch).rows.length ≤ 38)
    (Dc : Coins → SlotData (shdU1Vo tag Rp wDigest bOutRow v).bp)
    (collA : OpenCollFamily Lq Coins 120) (collH : OpenCollFamily Lq Coins 10) (collB : OpenCollFamily Lq Coins 1)
    (G : QB Lq → Dig) (c : Coins) (D : OutcData (shdU1Vo tag Rp wDigest bOutRow v)) (cr : Carry)
    (hown : D.own cr = true)
    (hA : D.aRoot = rootOf (liftH G) tag 14 (TA c))
    (hM : D.maskRoot = rootOf (liftH G) tag 12 (mTab 8 (cosetPt (rootFp 12)) (M c)))
    (hH : ∀ ch, D.hRoot ch = rootOf (liftH G) tag 14 (TH c ch))
    (hD : D.slot = Dc c)
    (hMO : D.mOpen = bMask (liftH G) tag shdP_U shdP_hbij (M c) 8)
    (hAO : D.aOpen = bOpen (liftH G) tag ⟨12, 4, 256, 256⟩ 14 (TA c))
    (hHO : D.hOpen = bOpen (liftH G) tag ⟨12, 4, 256, 256⟩ 14
      (TH c (outcCh (liftH G) (shdU1Vo tag Rp wDigest bOutRow v) D ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).1))
    (hAudA : ∀ sps recs acc t4,
      let V := shdU1Vo tag Rp wDigest bOutRow v
      let ch := (outcCh (liftH G) V D ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).1
      slotsProve (liftH G) V.bp D.slot (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 [] 0 {}
        (absorbRoot (liftH G) (outcCh (liftH G) V D ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).2 labH (D.hRoot ch) V.bp.hRows V.bp.logCols)
        = .ok (sps, recs, acc, t4) →
      OpenAuditOk ⟨V.lay.aRows, V.lay.aSiteRows, none, V.lay.aProx, outcAGroups⟩ 12 29 120 collA G c acc.claims.a)
    (hAudH : ∀ sps recs acc t4,
      let V := shdU1Vo tag Rp wDigest bOutRow v
      let ch := (outcCh (liftH G) V D ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).1
      slotsProve (liftH G) V.bp D.slot (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 [] 0 {}
        (absorbRoot (liftH G) (outcCh (liftH G) V D ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).2 labH (D.hRoot ch) V.bp.hRows V.bp.logCols)
        = .ok (sps, recs, acc, t4) →
      OpenAuditOk ⟨V.lay.hRows, V.lay.hSiteRows, some V.lay.hURows, V.lay.hProx, outcHGroups⟩ 12 10 10 collH G c (acc.claims.h ++ [V.lay.logupSumClaim]))
    (hAudB : ∀ sps recs acc t4,
      let V := shdU1Vo tag Rp wDigest bOutRow v
      let ch := (outcCh (liftH G) V D ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).1
      slotsProve (liftH G) V.bp D.slot (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 [] 0 {}
        (absorbRoot (liftH G) (outcCh (liftH G) V D ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).2 labH (D.hRoot ch) V.bp.hRows V.bp.logCols)
        = .ok (sps, recs, acc, t4) →
      OpenAuditOk shdP_bndOpenGeom 14 2 1 collB G c (cr.pending ++ acc.claims.inp))
    (href : outcProve (liftH G) (shdU1Vo tag Rp wDigest bOutRow v) D cr
      ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1 = .error ()) :
    ∃ i : SiteIdx outcSegCount,
      (outcU1SegSite Lq hLq key domain hdom tag Rp wDigest bOutRow v pre mPre hs hsq hmPre
        TA M TH hrA hrH Dc collA collH collB i).fires shdP_U G c := by
  have hChEq : outcCh (liftH G) (shdU1Vo tag Rp wDigest bOutRow v) D
        ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1
      = outcCh (liftH G) (shdVo tag Rp wDigest bOutRow v) (outcDataToR13 D)
        ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1 :=
    outcV_indep_outcCh (liftH G) _ _ _ _ _ _ _ _ _ _ D _
  have hSpEq := outcV_indep_slotsProve (liftH G)
    (rcVerdict (shdP_outcPub Rp wDigest) v) (shdP_outcGeo bOutRow)
    shdP_stgDim shdU1_blkDim Exec.Block.R13.blkDim 27
    (shdU1Vo tag Rp wDigest bOutRow v).maskVerify (shdU1Vo tag Rp wDigest bOutRow v).pcsVerify
    (shdU1Vo tag Rp wDigest bOutRow v).bVerify (shdVo tag Rp wDigest bOutRow v).bVerify
    D ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1
  have hLayEq : (shdU1Vo tag Rp wDigest bOutRow v).lay = (shdVo tag Rp wDigest bOutRow v).lay :=
    outcV_indep_lay _ _ _ _ _ _ _ _ _ _
  have href' : outcProve (liftH G) (shdVo tag Rp wDigest bOutRow v) (outcDataToR13 D) cr
        ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1 = .error () :=
    outcV_indep_outcProve_err (liftH G)
      (rcVerdict (shdP_outcPub Rp wDigest) v) (shdP_outcGeo bOutRow)
      shdP_stgDim shdU1_blkDim Exec.Block.R13.blkDim 27
      (shdU1Vo tag Rp wDigest bOutRow v).maskVerify (shdU1Vo tag Rp wDigest bOutRow v).pcsVerify
      (shdU1Vo tag Rp wDigest bOutRow v).bVerify (shdVo tag Rp wDigest bOutRow v).bVerify
      D cr _ href
  exact outcSeg_refuse_cover Lq hLq key domain hdom tag Rp wDigest bOutRow v pre mPre hs hsq hmPre
    TA M TH hrA hrH Dc collA collH collB G c (outcDataToR13 D) cr
    hown hA hM hH hD hMO hAO
    (by rw [← hChEq]; exact hHO)
    (fun sps recs acc t4 hs => by rw [← hLayEq]; exact hAudA sps recs acc t4 (hSpEq.trans hs))
    (fun sps recs acc t4 hs => by rw [← hLayEq]; exact hAudH sps recs acc t4 (hSpEq.trans hs))
    (fun sps recs acc t4 hs => hAudB sps recs acc t4 (hSpEq.trans hs))
    href'

end StageOutU1SegRefusal

end ZK60.HonestShieldU1
