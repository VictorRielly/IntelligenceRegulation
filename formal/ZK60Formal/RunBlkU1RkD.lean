/-
D63 Item 6, Wave 2B (part 2 — `RunBlkU1RkD.lean`): **non-circular concrete W16R2 Shieldstral `export_u1`
kinds data (`shdU1_RkBaseX` → `shdU1_RkD0` → `shdU1_RkBase` → `shdU1_RkD`), opening geometry lemmas,
schedule/list pins, column-log equalities, 16-conjunct `RkPart.OkW` proofs across all 28 parts, and
`shdU1_RkD_valid : (shdU1_RkD ...).ValidW ...` (plus concrete 26-layer instantiation `shdU1_RkD_inst` /
`shdU1_RkD_inst_valid`).**

Imports and builds on `ZK60Formal.RunBlkU1Doom`.

Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/
import ZK60Formal.RunBlkU1Doom

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.ProtocolClassify

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60.Block (BlockShape BlockPublic)
open ZK60.Exec.Block (BlockParams Cm rowLog slotShape blockSlotXB blockSchedXB defPos)
open ZK60.RunShape (ClassifyRunPublicP RunBlock)
open ZK60.RunShape.Shield (ShieldLayer shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)

/-! ## 1. Local `rxDblkW16`, concrete W16R2 `RkPcsAt` helpers, and `shdU1_hoAK..shdU1_hoOK` -/

section W16BlockHelpers

/-- **W16R2 block `k`'s `M`, `A`, `H` data**: roots at `5`, `8`, `12` after part `k + 1`'s start,
with W16R2 opening geometry `rkW16` (`ogW16`: `h = 15, lc = 14, Q = 280, e = 8052, mI = 70`).
Definitionally equal (`rfl`) to `rxDblkG ogW16`. -/
def rxDblkW16 (pf : RtProf) (k S kM rA rH nA nH : ℕ) : RxMAH :=
  ⟨S, kM, pf.off (k + 1) + (5 + 3), rkW16 rA (pf.off (k + 1) + 5), rkW16 rH (pf.off (k + 1) + (5 + 7)), nA, nH⟩

variable {K : Type} [Field K] [Algebra GF K]

/-- **`shdU1_blkPcs` meets `RkPcsAt ogW16`.** -/
theorem shdU1_blkPcs_at (U : K) (tag : MTag) (P : BlockParams) (cm : Cm) (rows : ℕ)
    (hok_p : ∀ (H : HIn → Dig) root cl o t t', P.pcsVerify H cm root cl o t = .ok t' →
      PcsOk H tag w16r2Prm (cosetPt (rootFp 15))
        (colEncLag (rootFp 14) (2 ^ 14) 280) root rows 14 (cl.map toZClaim) (toOZ o) t t') :
    RkPcsAt U tag ogW16 (shdU1_blkPcs tag P cm rows hok_p) where
  hQ := rfl
  hN := rfl
  hlc := rfl
  hlc' := rfl
  hpt := rfl
  hspec := by
    show ColEncSpec U (RWL (K := K) 14) 280 (cosetPt (rootFp 15)) (colEncLag (rootFp 14) (2 ^ 14) 280)
    rw [RWL_of_le 14 (by norm_num)]
    exact colEncLag_spec U (Nat.two_pow_pos 14) (by norm_num) (pow_dvd_pow 2 (by norm_num : 14 ≤ 15)) rfl
      (by norm_num) _ _ (rootFp_isPrimitiveRoot (by norm_num)) (rootFp_isPrimitiveRoot (by norm_num))
  htag := rfl

/-- **`shdU1_bndPcs` meets `RkPcsAt ogW16`.** -/
theorem shdU1_bndPcs_at {St : Type} (U : K) (tag : MTag) (rows k : ℕ) :
    RkPcsAt U tag ogW16 (shdU1_bndPcs (St := St) tag rows k) :=
  rcPcsAt_w16 U tag _ 14 rows (fun _ _ _ _ _ _ => rfl) (by norm_num) (by norm_num) rfl

/-- **`(shdU1_rtBlk ... k).pA` meets `RkPcsAt ogW16`.** -/
theorem shdU1_rtBlk_pA_at (U : K) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    RkPcsAt U tag ogW16 (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp k).pA :=
  shdU1_blkPcs_at U tag _ .a 2504 _

/-- **`(shdU1_rtBlk ... k).pH` meets `RkPcsAt ogW16`.** -/
theorem shdU1_rtBlk_pH_at (U : K) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    RkPcsAt U tag ogW16 (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp k).pH :=
  shdU1_blkPcs_at U tag _ .h 2606 _

/-- **`(shdU1_Oout ...).pA` meets `RkPcsAt ogStage`.** -/
theorem shdU1_Oout_pA_at {Hdr : Type} (U : K) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow : ℕ) :
    RkPcsAt U tag ogStage (shdU1_Oout (Hdr := Hdr) Lq hL20 tag Rp wDigest bOutRow).pA :=
  rcOutcAt_pA_stage U tag Lq hL20 (shdP_outcPub Rp wDigest) (shdP_outcGeo bOutRow) shdP_stgDim shdU1_blkDim
    27 1 280 28 1 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
    (by show 2 ^ 14 + 280 ≤ 2 ^ 15; norm_num) rfl

/-- **`(shdU1_Oout ...).pH` meets `RkPcsAt ogStage`.** -/
theorem shdU1_Oout_pH_at {Hdr : Type} (U : K) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow : ℕ) :
    RkPcsAt U tag ogStage (shdU1_Oout (Hdr := Hdr) Lq hL20 tag Rp wDigest bOutRow).pH :=
  rcOutcAt_pH_stage U tag Lq hL20 (shdP_outcPub Rp wDigest) (shdP_outcGeo bOutRow) shdP_stgDim shdU1_blkDim
    27 1 280 28 1 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
    (by show 2 ^ 14 + 280 ≤ 2 ^ 15; norm_num) rfl

/-- **`(shdU1_Oout ...).pX` meets `RkPcsAt ogW16`.** -/
theorem shdU1_Oout_pX_at {Hdr : Type} (U : K) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow : ℕ) :
    RkPcsAt U tag ogW16 (shdU1_Oout (Hdr := Hdr) Lq hL20 tag Rp wDigest bOutRow).pX :=
  rcOutcAt_pX_bndW U tag Lq hL20 (shdP_outcPub Rp wDigest) (shdP_outcGeo bOutRow) shdP_stgDim shdU1_blkDim
    27 2 256 28 1 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
    (by show 2 ^ 14 + 280 ≤ 2 ^ 15; norm_num) rfl

/-- **`hoAK` for `ShieldU1RunAtD`**: `(D.opA (k + 1)).lc = rowLog (Pk k) .a`. -/
theorem shdU1_hoAK {S0 : BlockShape} {Lq : ℕ} {U : K} {tag : MTag} {h64 : 64 ≤ Lq}
    {key : Option Dig} {domain : List UInt8} {hs : decodeLink (startMsg domain) = none}
    {hL : (startMsg domain).length ≤ Lq} {rdx : List UInt8 → Option Dig}
    {pf : RtProf} {base : ℕ → RkPart K Lq} {Lb : ℕ} {din : RxMAH}
    {dblk : ℕ → RxMAH} {dout : RxMAH}
    {acc : ℕ → List (TItem × Dig) → Exec.Block.Acc} {lsc : ℕ → Exec.Block.ZClaim} {eL : ℕ}
    {D : RtKData K Lq}
    (hDe : D = ebData U tag Lq h64 key domain hs hL rdx pf (rxPs base Lb din dblk dout) acc lsc eL)
    (hdA : ∀ k, k < Lb → (dblk k).gA.lc = 14)
    {dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool)}
    {Pk : ℕ → BlockParams} {blks : List (RunBlock S0)}
    (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb) :
    ∀ k, k < Lb → (D.opA (k + 1)).lc = rowLog (Pk k) .a := by
  intro k hk
  rw [hDe]
  show ((rxPs base Lb din dblk dout) (k + 1)).gA.lc = (Pk k).logCols
  rw [rxPs_succ_lt base Lb din dblk dout hk]
  show (dblk k).gA.lc = (Pk k).logCols
  rw [hdA k hk, hPkD.logCols k hk]

/-- **`hoHK` for `ShieldU1RunAtD`**: `(D.opH (k + 1)).lc = rowLog (Pk k) .h`. -/
theorem shdU1_hoHK {S0 : BlockShape} {Lq : ℕ} {U : K} {tag : MTag} {h64 : 64 ≤ Lq}
    {key : Option Dig} {domain : List UInt8} {hs : decodeLink (startMsg domain) = none}
    {hL : (startMsg domain).length ≤ Lq} {rdx : List UInt8 → Option Dig}
    {pf : RtProf} {base : ℕ → RkPart K Lq} {Lb : ℕ} {din : RxMAH}
    {dblk : ℕ → RxMAH} {dout : RxMAH}
    {acc : ℕ → List (TItem × Dig) → Exec.Block.Acc} {lsc : ℕ → Exec.Block.ZClaim} {eL : ℕ}
    {D : RtKData K Lq}
    (hDe : D = ebData U tag Lq h64 key domain hs hL rdx pf (rxPs base Lb din dblk dout) acc lsc eL)
    (hdH : ∀ k, k < Lb → (dblk k).gH.lc = 14)
    {dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool)}
    {Pk : ℕ → BlockParams} {blks : List (RunBlock S0)}
    (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb) :
    ∀ k, k < Lb → (D.opH (k + 1)).lc = rowLog (Pk k) .h := by
  intro k hk
  rw [hDe]
  show ((rxPs base Lb din dblk dout) (k + 1)).gH.lc = (Pk k).logCols
  rw [rxPs_succ_lt base Lb din dblk dout hk]
  show (dblk k).gH.lc = (Pk k).logCols
  rw [hdH k hk, hPkD.logCols k hk]

/-- **`hoIK` for `ShieldU1RunAtD`**: `(D.opX (k + 1)).lc = rowLog (Pk k) .inp`. -/
theorem shdU1_hoIK {Lq : ℕ} {U : K} {tag : MTag} {h64 : 64 ≤ Lq}
    {key : Option Dig} {domain : List UInt8} {hs : decodeLink (startMsg domain) = none}
    {hL : (startMsg domain).length ≤ Lq} {rdx : List UInt8 → Option Dig}
    {pf : RtProf} {base : ℕ → RkPart K Lq} {Lb : ℕ} {din : RxMAH} {dblk : ℕ → RxMAH} {dout : RxMAH}
    {acc : ℕ → List (TItem × Dig) → Exec.Block.Acc} {lsc : ℕ → Exec.Block.ZClaim} {eL : ℕ}
    {D : RtKData K Lq}
    (hDe : D = ebData U tag Lq h64 key domain hs hL rdx pf (rxPs base Lb din dblk dout) acc lsc eL)
    (hgX1_lc : (base 1).gX.lc = 14)
    (hgXk_lc : ∀ k, k + 1 < Lb → (base (k + 1 + 1)).gX.lc = 14)
    {Pk : ℕ → BlockParams} (hep14 : ∀ k, k < Lb → (Pk k).endpointLogN = 14) :
    ∀ k, k < Lb → (D.opX (k + 1)).lc = rowLog (Pk k) .inp :=
  shield_hoIK hDe hgX1_lc hgXk_lc hep14

/-- **`hoOK` for `ShieldU1RunAtD`**: `(D.opX (k + 1 + 1)).lc = rowLog (Pk k) .out`. -/
theorem shdU1_hoOK {Lq : ℕ} {U : K} {tag : MTag} {h64 : 64 ≤ Lq}
    {key : Option Dig} {domain : List UInt8} {hs : decodeLink (startMsg domain) = none}
    {hL : (startMsg domain).length ≤ Lq} {rdx : List UInt8 → Option Dig}
    {pf : RtProf} {base : ℕ → RkPart K Lq} {Lb : ℕ} {din : RxMAH} {dblk : ℕ → RxMAH} {dout : RxMAH}
    {acc : ℕ → List (TItem × Dig) → Exec.Block.Acc} {lsc : ℕ → Exec.Block.ZClaim} {eL : ℕ}
    {D : RtKData K Lq}
    (hDe : D = ebData U tag Lq h64 key domain hs hL rdx pf (rxPs base Lb din dblk dout) acc lsc eL)
    (hgXk_lc : ∀ k, k + 1 < Lb → (base (k + 1 + 1)).gX.lc = 14)
    (hgXo_lc : ∀ k, k + 1 = Lb → (base (k + 1 + 1)).gX.lc = 14)
    {Pk : ℕ → BlockParams} (hep14 : ∀ k, k < Lb → (Pk k).endpointLogN = 14) :
    ∀ k, k < Lb → (D.opX (k + 1 + 1)).lc = rowLog (Pk k) .out :=
  shield_hoOK hDe hgXk_lc hgXo_lc hep14

end W16BlockHelpers

/-! ## 2. Non-circular `shdU1_RkBaseX` → `shdU1_RkD0` → `shdU1_RkBase` → `shdU1_RkD` -/

section ConcreteU1RkD

variable {Hdr : Type}
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **Step 1 of `base` (W16R2)**: closing geometries `gX` (`ogEp` at part `0`, `rkW16` at parts `1 .. Lb + 1`)
and claim counts `nX` for all parts (empty slot/squeeze lists; `opA`, `opH`, `opX` in `ebData` read only
`gX`, `nX`, and the `RxMAH` fields). -/
def shdU1_RkBaseX (Lq Lb : ℕ) (pf : RtProf) (Iin_rows Iin_nIn Iin_nOut Oout_rows Oout_nIn : ℕ)
    (bp_nIn bp_nOut pXk_rows : ℕ → ℕ) : ℕ → RkPart K Lq
  | 0 =>
    { S := 0, k := 0, mpos := 0
      gA := rkAt ogStage 0 0, gH := rkAt ogStage 0 0
      gX := rkAt ogEp Iin_rows 1
      nA := 0, nH := 0, nX := Iin_nIn
      sls := [], r0 := [], r1 := [], h0 := [], h1 := [], lu := [] }
  | 1 =>
    if 0 < Lb then
      { S := 0, k := 0, mpos := 0
        gA := rkW16 0 0, gH := rkW16 0 0
        gX := rkW16 (pXk_rows 0) (pf.off 0 + 2)
        nA := 0, nH := 0, nX := Iin_nOut + bp_nIn 0
        sls := [], r0 := [], r1 := [], h0 := [], h1 := [], lu := [] }
    else
      { S := 0, k := 0, mpos := 0
        gA := rkAt ogStage 0 0, gH := rkAt ogStage 0 0
        gX := rkW16 Oout_rows (pf.off 0 + 2)
        nA := 0, nH := 0, nX := bp_nOut 0 + Oout_nIn
        sls := [], r0 := [], r1 := [], h0 := [], h1 := [], lu := [] }
  | j + 2 =>
    if j + 1 < Lb then
      { S := 0, k := 0, mpos := 0
        gA := rkW16 0 0, gH := rkW16 0 0
        gX := rkW16 (pXk_rows (j + 1)) (pf.off (j + 1) + 2)
        nA := 0, nH := 0, nX := bp_nOut j + bp_nIn (j + 1)
        sls := [], r0 := [], r1 := [], h0 := [], h1 := [], lu := [] }
    else
      { S := 0, k := 0, mpos := 0
        gA := rkAt ogStage 0 0, gH := rkAt ogStage 0 0
        gX := rkW16 Oout_rows (pf.off (j + 1) + 2)
        nA := 0, nH := 0, nX := bp_nOut j + Oout_nIn
        sls := [], r0 := [], r1 := [], h0 := [], h1 := [], lu := [] }

omit [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] in
theorem shdU1_RkBaseX_0_gX (Lq Lb : ℕ) (pf : RtProf) (Iin_rows Iin_nIn Iin_nOut Oout_rows Oout_nIn : ℕ)
    (bp_nIn bp_nOut pXk_rows : ℕ → ℕ) :
    (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rows Iin_nIn Iin_nOut Oout_rows Oout_nIn bp_nIn bp_nOut pXk_rows 0).gX
      = rkAt ogEp Iin_rows 1
    ∧ (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rows Iin_nIn Iin_nOut Oout_rows Oout_nIn bp_nIn bp_nOut pXk_rows 0).nX
      = Iin_nIn :=
  ⟨rfl, rfl⟩

omit [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] in
theorem shdU1_RkBaseX_1_gX (Lq Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf)
    (Iin_rows Iin_nIn Iin_nOut Oout_rows Oout_nIn : ℕ) (bp_nIn bp_nOut pXk_rows : ℕ → ℕ) :
    (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rows Iin_nIn Iin_nOut Oout_rows Oout_nIn bp_nIn bp_nOut pXk_rows 1).gX
      = rkW16 (pXk_rows 0) (pf.off 0 + 2)
    ∧ (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rows Iin_nIn Iin_nOut Oout_rows Oout_nIn bp_nIn bp_nOut pXk_rows 1).nX
      = Iin_nOut + bp_nIn 0 := by
  simp [shdU1_RkBaseX, hLb1]

omit [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] in
theorem shdU1_RkBaseX_blk_gX (Lq Lb : ℕ) (pf : RtProf)
    (Iin_rows Iin_nIn Iin_nOut Oout_rows Oout_nIn : ℕ) (bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (k : ℕ) (hk : k + 1 < Lb) :
    (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rows Iin_nIn Iin_nOut Oout_rows Oout_nIn bp_nIn bp_nOut pXk_rows
        (k + 1 + 1)).gX
      = rkW16 (pXk_rows (k + 1)) (pf.off (k + 1) + 2)
    ∧ (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rows Iin_nIn Iin_nOut Oout_rows Oout_nIn bp_nIn bp_nOut pXk_rows
        (k + 1 + 1)).nX
      = bp_nOut k + bp_nIn (k + 1) := by
  unfold shdU1_RkBaseX
  simp [hk]

omit [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] in
theorem shdU1_RkBaseX_out_gX (Lq Lb : ℕ) (pf : RtProf)
    (Iin_rows Iin_nIn Iin_nOut Oout_rows Oout_nIn : ℕ) (bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (k : ℕ) (hk : k + 1 = Lb) :
    (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rows Iin_nIn Iin_nOut Oout_rows Oout_nIn bp_nIn bp_nOut pXk_rows
        (k + 1 + 1)).gX
      = rkW16 Oout_rows (pf.off (k + 1) + 2)
    ∧ (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rows Iin_nIn Iin_nOut Oout_rows Oout_nIn bp_nIn bp_nOut pXk_rows
        (k + 1 + 1)).nX
      = bp_nOut k + Oout_nIn := by
  have hnot : ¬ (k + 1 < Lb) := by omega
  unfold shdU1_RkBaseX
  simp [hnot]

/-- **Step 2 (`shdU1_RkD0`): `ebData` on `shdU1_RkBaseX` at `eL = 2^26`** (fixes `opA`, `opH`, `opX` before building
the slot and squeeze lists). -/
noncomputable def shdU1_RkD0
    (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (pf : RtProf) (Pk : ℕ → BlockParams)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
    (pin pout : RtPart) (mIn kIn kOut : ℕ)
    (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
    (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
    (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ) : RtKData K Lq :=
  ebData U tag Lq h64 key domain hs hL abRdIn pf
    (rxPs (shdU1_RkBaseX Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn bp_nOut pXk_rows) Lb
      (rxDinG ogStage pf pin.S kIn Iin_rA Iin_rH Iin_nA Iin_nH mIn)
      (fun k => rxDblkW16 pf k (bp_S k) (Pk k).nFunctionals (bp_rA k) (bp_rH k) (bp_nA k) (bp_nH k))
      (rxDoutG ogStage pf Lb pout.S kOut Oout_rA Oout_rH Oout_nA Oout_nH))
    (rxAcc (vdWin Vi) (vdWout F) Pk pf Lb)
    (rxLsc lscIn lscOut Pk Lb)
    (2 ^ 26)

/-- **Step 3 (`shdU1_RkBase`): concrete W16U1 `base : ℕ → RkPart K Lq`** keeping `shdU1_RkBaseX`'s closing geometries
`gX, nX` and populating stage `0` (`stgPart`), blocks `1 .. Lb` (`blockSchedXB` + `blkR0_u1..blkLU_u1`), and stage
`Lb + 1` (`stgPart`). -/
noncomputable def shdU1_RkBase
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf) (Pk : ℕ → BlockParams)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
    (pin pout : RtPart) (mIn kIn kOut : ℕ)
    (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
    (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
    (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop) : ℕ → RkPart K Lq :=
  let bx := shdU1_RkBaseX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn bp_nOut pXk_rows
  let D0 := shdU1_RkD0 U tag Lq h64 key domain hs hL Lb pf Pk Vi F lscIn lscOut pin pout mIn kIn kOut
    Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows
  let hoAK0 : ∀ k, k < Lb → (D0.opA (k + 1)).lc = rowLog (Pk k) .a :=
    shdU1_hoAK rfl (fun _ _ => rfl) hPkD
  let hoHK0 : ∀ k, k < Lb → (D0.opH (k + 1)).lc = rowLog (Pk k) .h :=
    shdU1_hoHK rfl (fun _ _ => rfl) hPkD
  let hoIK0 : ∀ k, k < Lb → (D0.opX (k + 1)).lc = rowLog (Pk k) .inp :=
    shdU1_hoIK rfl
      (by rw [(shdU1_RkBaseX_1_gX (K := K) Lq Lb hLb1 pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn bp_nOut
        pXk_rows).1]; rfl)
      (fun j hj => by rw [(shdU1_RkBaseX_blk_gX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn
        bp_nOut pXk_rows j hj).1]; rfl)
      hPkD.ep14
  let hoOK0 : ∀ k, k < Lb → (D0.opX (k + 1 + 1)).lc = rowLog (Pk k) .out :=
    shdU1_hoOK rfl
      (fun j hj => by rw [(shdU1_RkBaseX_blk_gX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn
        bp_nOut pXk_rows j hj).1]; rfl)
      (fun j hj => by rw [(shdU1_RkBaseX_out_gX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn
        bp_nOut pXk_rows j hj).1]; rfl)
      hPkD.ep14
  let absOf := Exec.Block.absOfC (chainEncB key domain hs Lq hL)
  fun i =>
    match i with
    | 0 =>
      stgPart (bx 0)
        (stgSchedV P0in mIn (pf.off 0 + 5) stgHostIn absOf
          (stgFstIC U hbij tag h64 P0in (vdWin Vi) (pf.off 0 + pin.pre) (pf.off 0 + 5) mIn
            ogStage.lc ogStage.h ogStage.Q ogStage.e Iin_rA Iin_rH pin.S csIOI))
        (stgDefsV P0in mIn (pf.off 0 + 5) absOf
          (sshΦIC U hbij tag h64 P0in Vi (pf.off 0 + pin.pre) (pf.off 0 + 5) mIn
            ogStage.lc ogStage.h ogStage.Q ogStage.e Iin_rA Iin_rH csIOI) sshDgI)
        (stgLkSqV mIn (pf.off 0 + 5) eI absOf ΛI)
    | k + 1 =>
      if hk : k < Lb then
        { bx (k + 1) with
          sls := blockSchedXB (Pk k) (pf.off (k + 1) + 5) absOf
            (bwFslRun U tag Lq h64 Lb Pk bp_S D0 pf hoAK0 hoHK0 hoIK0 hoOK0
              (shieldU1RunProg hPkD) (shieldU1RunPubs hPkD) k)
          r0 := blkR0_u1 U tag h64 hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
            (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk)
            (shieldU1BD hPkD k hk) (D0.opX (k + 1)) (D0.opX (k + 1 + 1))
            (pf.off k + 2) (pf.off (k + 1) + 2) (pf.off (k + 1) + 5) absOf
          r1 := blkR1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
            (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk)
            (shieldU1BD hPkD k hk) (pf.off (k + 1) + 5) absOf
          h0 := blkH0_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
            (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk)
            (shieldU1BD hPkD k hk) (pf.off (k + 1) + 5) absOf
          h1 := blkH1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
            (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk)
            (shieldU1BD hPkD k hk) (pf.off (k + 1) + 5) absOf
          lu := blkLU_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).2.2.1
            (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk) (pf.off (k + 1) + 5) absOf }
      else
        stgPart (bx (k + 1))
          (stgSchedV P0out 2 (pf.off (Lb + 1) + 2) (stgHostOut P0out) absOf
            (stgFstO U hbij tag h64 P0out (vdWout F) (pf.off (Lb + 1) + pout.pre) (pf.off (Lb + 1) + 2)
              ogStage.lc ogStage.h ogStage.Q ogStage.e Oout_rA Oout_rH pout.S csIOO))
          (stgDefsV P0out 2 (pf.off (Lb + 1) + 2) absOf
            (sshΦO U hbij tag h64 P0out F (pf.off (Lb + 1) + pout.pre) (pf.off (Lb + 1) + 2)
              ogStage.lc ogStage.h ogStage.Q ogStage.e Oout_rA Oout_rH csIOO) sshDgO)
          (stgLkSqV 2 (pf.off (Lb + 1) + 2) eO absOf ΛO)

/-- **Step 4 (`shdU1_RkD`): concrete W16U1 `D : RtKData K Lq` built by `ebData` on `shdU1_RkBase` at `eL = 2^26`.** -/
noncomputable def shdU1_RkD
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf) (Pk : ℕ → BlockParams)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
    (pin pout : RtPart) (mIn kIn kOut : ℕ)
    (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
    (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
    (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop) : RtKData K Lq :=
  ebData U tag Lq h64 key domain hs hL abRdIn pf
    (rxPs (shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
        Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
        bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO) Lb
      (rxDinG ogStage pf pin.S kIn Iin_rA Iin_rH Iin_nA Iin_nH mIn)
      (fun k => rxDblkW16 pf k (bp_S k) (Pk k).nFunctionals (bp_rA k) (bp_rH k) (bp_nA k) (bp_nH k))
      (rxDoutG ogStage pf Lb pout.S kOut Oout_rA Oout_rH Oout_nA Oout_nH))
    (rxAcc (vdWin Vi) (vdWout F) Pk pf Lb)
    (rxLsc lscIn lscOut Pk Lb)
    (2 ^ 26)

/-- `shdU1_RkBase` preserves `shdU1_RkBaseX`'s `gX` and `nX` at every index `i : ℕ`. -/
theorem shdU1_RkBase_gX_nX
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf) (Pk : ℕ → BlockParams)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
    (pin pout : RtPart) (mIn kIn kOut : ℕ)
    (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
    (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
    (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop)
    (i : ℕ) :
    (shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO i).gX
      = (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn bp_nOut pXk_rows i).gX
    ∧ (shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO i).nX
      = (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn bp_nOut pXk_rows i).nX := by
  rcases i with _ | k
  · exact ⟨rfl, rfl⟩
  · dsimp only [shdU1_RkBase]
    split_ifs <;> exact ⟨rfl, rfl⟩

/-- **`shdU1_RkD` and `shdU1_RkD0` have identical `opA`, `opH`, `opX` at every part `i : ℕ`.** -/
theorem shdU1_RkD_ops_eq_D0
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf) (Pk : ℕ → BlockParams)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
    (pin pout : RtPart) (mIn kIn kOut : ℕ)
    (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
    (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
    (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop)
    (i : ℕ) :
    (shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).opA i
      = (shdU1_RkD0 U tag Lq h64 key domain hs hL Lb pf Pk Vi F lscIn lscOut pin pout mIn kIn kOut
          Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
          bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows).opA i
    ∧ (shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).opH i
      = (shdU1_RkD0 U tag Lq h64 key domain hs hL Lb pf Pk Vi F lscIn lscOut pin pout mIn kIn kOut
          Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
          bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows).opH i
    ∧ (shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).opX i
      = (shdU1_RkD0 U tag Lq h64 key domain hs hL Lb pf Pk Vi F lscIn lscOut pin pout mIn kIn kOut
          Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
          bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows).opX i := by
  have hg := shdU1_RkBase_gX_nX U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO i
  rcases i with _ | j
  · refine ⟨rfl, rfl, ?_⟩
    show ebOpen U tag Lq h64 key domain hs hL abRdIn _ _ _ _ = ebOpen U tag Lq h64 key domain hs hL abRdIn _ _ _ _
    simp only [rxPs, rxSet, hg.1, hg.2]
  · refine ⟨?_, ?_, ?_⟩
    · show rkOpen U tag Lq h64 key domain hs hL _ _ _ _ = rkOpen U tag Lq h64 key domain hs hL _ _ _ _
      dsimp only [rxPs]; split_ifs <;> rfl
    · show rkOpen U tag Lq h64 key domain hs hL _ _ _ _ = rkOpen U tag Lq h64 key domain hs hL _ _ _ _
      dsimp only [rxPs]; split_ifs <;> rfl
    · show rkOpen U tag Lq h64 key domain hs hL _ _ _ _ = rkOpen U tag Lq h64 key domain hs hL _ _ _ _
      dsimp only [rxPs]; split_ifs <;> simp only [rxSet, hg.1, hg.2]

/-- **`hb0` proved by construction for `shdU1_RkBase 0`.** -/
theorem shdU1_hb0
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf) (Pk : ℕ → BlockParams)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
    (pin pout : RtPart) (mIn kIn kOut : ℕ)
    (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
    (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
    (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop) :
    StgLists
      (shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
        Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
        bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO 0)
      (stgSchedV P0in mIn (pf.off 0 + 5) stgHostIn (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (stgFstIC U hbij tag h64 P0in (vdWin Vi) (pf.off 0 + pin.pre) (pf.off 0 + 5) mIn
          ogStage.lc ogStage.h ogStage.Q ogStage.e Iin_rA Iin_rH pin.S csIOI))
      (stgDefsV P0in mIn (pf.off 0 + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (sshΦIC U hbij tag h64 P0in Vi (pf.off 0 + pin.pre) (pf.off 0 + 5) mIn
          ogStage.lc ogStage.h ogStage.Q ogStage.e Iin_rA Iin_rH csIOI) sshDgI)
      (stgLkSqV mIn (pf.off 0 + 5) eI (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) ΛI) :=
  stgPart_lists _ _ _ _

/-- **`hbL` proved by construction for `shdU1_RkBase (Lb + 1)`.** -/
theorem shdU1_hbL
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf) (Pk : ℕ → BlockParams)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
    (pin pout : RtPart) (mIn kIn kOut : ℕ)
    (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
    (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
    (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop) :
    StgLists
      (shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
        Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
        bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO (Lb + 1))
      (stgSchedV P0out 2 (pf.off (Lb + 1) + 2) (stgHostOut P0out) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (stgFstO U hbij tag h64 P0out (vdWout F) (pf.off (Lb + 1) + pout.pre) (pf.off (Lb + 1) + 2)
          ogStage.lc ogStage.h ogStage.Q ogStage.e Oout_rA Oout_rH pout.S csIOO))
      (stgDefsV P0out 2 (pf.off (Lb + 1) + 2) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (sshΦO U hbij tag h64 P0out F (pf.off (Lb + 1) + pout.pre) (pf.off (Lb + 1) + 2)
          ogStage.lc ogStage.h ogStage.Q ogStage.e Oout_rA Oout_rH csIOO) sshDgO)
      (stgLkSqV 2 (pf.off (Lb + 1) + 2) eO (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) ΛO) := by
  have heq : shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO (Lb + 1)
      = stgPart _ _ _ _ := dite_eq_right (lt_irrefl Lb)
  rw [heq]
  exact stgPart_lists _ _ _ _

/-- **`hbBlk` proved by construction for `shdU1_RkBase (k + 1)` against `shdU1_RkD.opX`.** -/
theorem shdU1_hbBlk
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf) (Pk : ℕ → BlockParams)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
    (pin pout : RtPart) (mIn kIn kOut : ℕ)
    (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
    (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
    (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop)
    (k : ℕ) (hk : k < Lb) :
    let D := shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO
    let absOf := Exec.Block.absOfC (chainEncB key domain hs Lq hL)
    BlkLists
      (shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
        Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
        bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO (k + 1))
      (blkR0_u1 U tag h64 hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        (D.opX (k + 1)) (D.opX (k + 1 + 1)) (pf.off k + 2) (pf.off (k + 1) + 2) (pf.off (k + 1) + 5) absOf)
      (blkR1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        (pf.off (k + 1) + 5) absOf)
      (blkH0_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        (pf.off (k + 1) + 5) absOf)
      (blkH1_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).1.hdr
        (shieldU1BlkAtD_spec hPkD k hk).2.2.1 (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
        (pf.off (k + 1) + 5) absOf)
      (blkLU_u1 U tag hL20 (shieldU1LyD hPkD k hk) (Pk k) (shieldU1BlkAtD_spec hPkD k hk).2.2.1
        (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk) (pf.off (k + 1) + 5) absOf) := by
  intro D absOf
  have hx1 := (shdU1_RkD_ops_eq_D0 U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO (k + 1)).2.2
  have hx2 := (shdU1_RkD_ops_eq_D0 U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO (k + 1 + 1)).2.2
  have hb : shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO (k + 1)
      = _ := dite_eq_left hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hb]; dsimp only; rw [← hx1, ← hx2]
  · rw [hb]
  · rw [hb]
  · rw [hb]
  · rw [hb]

/-- **`hslB` proved by construction for `shdU1_RkD.sls (k + 1)`.** -/
theorem shdU1_hslB
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf) (Pk : ℕ → BlockParams)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
    (pin pout : RtPart) (mIn kIn kOut : ℕ)
    (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
    (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
    (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop)
    (hoAK : ∀ k, k < Lb →
      ((shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
        Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
        bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).opA (k + 1)).lc
      = rowLog (Pk k) .a)
    (hoHK : ∀ k, k < Lb →
      ((shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
        Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
        bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).opH (k + 1)).lc
      = rowLog (Pk k) .h)
    (hoIK : ∀ k, k < Lb →
      ((shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
        Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
        bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).opX (k + 1)).lc
      = rowLog (Pk k) .inp)
    (hoOK : ∀ k, k < Lb →
      ((shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
        Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
        bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).opX (k + 1 + 1)).lc
      = rowLog (Pk k) .out)
    (k : ℕ) (hk : k < Lb) :
    (shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).sls (k + 1)
    = blockSchedXB (Pk k) (pf.off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (bwFslRun U tag Lq h64 Lb Pk bp_S
          (shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
            pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
            Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
            bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO)
          pf hoAK hoHK hoIK hoOK (shieldU1RunProg hPkD) (shieldU1RunPubs hPkD) k) := by
  have hsls : (shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).sls (k + 1)
    = (shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
        Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
        bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO (k + 1)).sls := by
    show (rxPs _ Lb _ _ _ (k + 1)).sls = _
    rw [rxPs_blk _ Lb _ _ _ k hk]; rfl
  rw [hsls]
  have hb : shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO (k + 1)
      = _ := dite_eq_left hk
  rw [hb]; dsimp only
  congr 1
  funext c3 rt hx j sn pt
  unfold bwFslRun
  rw [dite_eq_left hk, dite_eq_left hk]
  have heq1 := shdU1_RkD_ops_eq_D0 U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO (k + 1)
  have heq2 := shdU1_RkD_ops_eq_D0 U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO (k + 1 + 1)
  have hbw : ∀ (oA1 oA2 oH1 oH2 oI1 oI2 oO1 oO2 : RtOpen K Lq)
      (ea : oA1 = oA2) (eh : oH1 = oH2) (ei : oI1 = oI2) (eo : oO1 = oO2)
      (la1 : oA1.lc = rowLog (Pk k) .a) (la2 : oA2.lc = rowLog (Pk k) .a)
      (lh1 : oH1.lc = rowLog (Pk k) .h) (lh2 : oH2.lc = rowLog (Pk k) .h)
      (li1 : oI1.lc = rowLog (Pk k) .inp) (li2 : oI2.lc = rowLog (Pk k) .inp)
      (lo1 : oO1.lc = rowLog (Pk k) .out) (lo2 : oO2.lc = rowLog (Pk k) .out),
      bwFsl U tag Lq h64 (bp_S k) (Pk k) oA1 oH1 oI1 oO1 la1 lh1 li1 lo1
        (pf.off k + 2) (pf.off (k + 1) + 2) (shieldU1RunProg hPkD k) (shieldU1RunPubs hPkD k) c3 rt hx j sn pt
      = bwFsl U tag Lq h64 (bp_S k) (Pk k) oA2 oH2 oI2 oO2 la2 lh2 li2 lo2
        (pf.off k + 2) (pf.off (k + 1) + 2) (shieldU1RunProg hPkD k) (shieldU1RunPubs hPkD k) c3 rt hx j sn pt := by
    intro oA1 oA2 oH1 oH2 oI1 oI2 oO1 oO2 ea eh ei eo la1 la2 lh1 lh2 li1 li2 lo1 lo2
    subst ea eh ei eo
    rfl
  exact (hbw _ _ _ _ _ _ _ _ heq1.1 heq1.2.1 heq1.2.2 heq2.2.2 (hoAK k hk) _ (hoHK k hk) _ (hoIK k hk) _ (hoOK k hk) _).symm

/-- **`hDe` equation lemma before sealing `shdU1_RkBase` and `shdU1_RkD` irreducible.** -/
theorem shdU1_RkD_eq_ebData
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf) (Pk : ℕ → BlockParams)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
    (pin pout : RtPart) (mIn kIn kOut : ℕ)
    (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
    (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
    (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop) :
    shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO
    = ebData U tag Lq h64 key domain hs hL abRdIn pf
        (rxPs (shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
            pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
            Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
            bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO) Lb
          (rxDinG ogStage pf pin.S kIn Iin_rA Iin_rH Iin_nA Iin_nH mIn)
          (fun k => rxDblkW16 pf k (bp_S k) (Pk k).nFunctionals (bp_rA k) (bp_rH k) (bp_nA k) (bp_nH k))
          (rxDoutG ogStage pf Lb pout.S kOut Oout_rA Oout_rH Oout_nA Oout_nH))
        (rxAcc (vdWin Vi) (vdWout F) Pk pf Lb)
        (rxLsc lscIn lscOut Pk Lb)
        (2 ^ 26) := rfl

theorem shdU1_blk_sls
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf) (Pk : ℕ → BlockParams)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
    (pin pout : RtPart) (mIn kIn kOut : ℕ)
    (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
    (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
    (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop)
    (k : ℕ) (hk : k < Lb) :
    ∃ Fsl,
      (shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
        Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
        bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO (k + 1)).sls
      = blockSchedXB (Pk k) (pf.off (k + 1) + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) Fsl := by
  have hb : (shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO (k + 1)).sls
      = _ := congrArg RkPart.sls (dite_eq_left hk)
  exact ⟨_, hb⟩

attribute [irreducible] shdU1_RkBase shdU1_RkD

/-! ## 3. Closing opening geometry (`shdU1_RkD_opX_succ_geo`, `shdU1_RkD_opX_out_geo`) and `hoAK..hoOK` on `shdU1_RkD` -/

section GeoU1

variable
  (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
  (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
  (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf) (Pk : ℕ → BlockParams)
  {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
  (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
  (pin pout : RtPart) (mIn kIn kOut : ℕ)
  (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
  (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
  (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
  (P0in P0out : BlockParams)
  (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
  (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop)

set_option quotPrecheck false in
local notation "RkDW" =>
  shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO

set_option quotPrecheck false in
local notation "RkDW0" =>
  shdU1_RkD0 U tag Lq h64 key domain hs hL Lb pf Pk Vi F lscIn lscOut pin pout mIn kIn kOut
    Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows

omit [Fintype K] [DecidableEq K] in
theorem shdU1_RkD0_opX_succ_g (i : ℕ) :
    ((RkDW0).opX (i + 1)).h = ((rxPs (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn
        bp_nOut pXk_rows) Lb (rxDinG ogStage pf pin.S kIn Iin_rA Iin_rH Iin_nA Iin_nH mIn)
        (fun k => rxDblkW16 pf k (bp_S k) (Pk k).nFunctionals (bp_rA k) (bp_rH k) (bp_nA k) (bp_nH k))
        (rxDoutG ogStage pf Lb pout.S kOut Oout_rA Oout_rH Oout_nA Oout_nH)) (i + 1)).gX.h
    ∧ ((RkDW0).opX (i + 1)).lc = ((rxPs (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn
        bp_nOut pXk_rows) Lb (rxDinG ogStage pf pin.S kIn Iin_rA Iin_rH Iin_nA Iin_nH mIn)
        (fun k => rxDblkW16 pf k (bp_S k) (Pk k).nFunctionals (bp_rA k) (bp_rH k) (bp_nA k) (bp_nH k))
        (rxDoutG ogStage pf Lb pout.S kOut Oout_rA Oout_rH Oout_nA Oout_nH)) (i + 1)).gX.lc
    ∧ ((RkDW0).opX (i + 1)).Q = ((rxPs (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn
        bp_nOut pXk_rows) Lb (rxDinG ogStage pf pin.S kIn Iin_rA Iin_rH Iin_nA Iin_nH mIn)
        (fun k => rxDblkW16 pf k (bp_S k) (Pk k).nFunctionals (bp_rA k) (bp_rH k) (bp_nA k) (bp_nH k))
        (rxDoutG ogStage pf Lb pout.S kOut Oout_rA Oout_rH Oout_nA Oout_nH)) (i + 1)).gX.Q
    ∧ ((RkDW0).opX (i + 1)).e = ((rxPs (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn
        bp_nOut pXk_rows) Lb (rxDinG ogStage pf pin.S kIn Iin_rA Iin_rH Iin_nA Iin_nH mIn)
        (fun k => rxDblkW16 pf k (bp_S k) (Pk k).nFunctionals (bp_rA k) (bp_rH k) (bp_nA k) (bp_nH k))
        (rxDoutG ogStage pf Lb pout.S kOut Oout_rA Oout_rH Oout_nA Oout_nH)) (i + 1)).gX.e
    ∧ ((RkDW0).opX (i + 1)).rows = ((rxPs (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn
        bp_nOut pXk_rows) Lb (rxDinG ogStage pf pin.S kIn Iin_rA Iin_rH Iin_nA Iin_nH mIn)
        (fun k => rxDblkW16 pf k (bp_S k) (Pk k).nFunctionals (bp_rA k) (bp_rH k) (bp_nA k) (bp_nH k))
        (rxDoutG ogStage pf Lb pout.S kOut Oout_rA Oout_rH Oout_nA Oout_nH)) (i + 1)).gX.rows
    ∧ ((RkDW0).opX (i + 1)).mI = ((rxPs (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn
        bp_nOut pXk_rows) Lb (rxDinG ogStage pf pin.S kIn Iin_rA Iin_rH Iin_nA Iin_nH mIn)
        (fun k => rxDblkW16 pf k (bp_S k) (Pk k).nFunctionals (bp_rA k) (bp_rH k) (bp_nA k) (bp_nH k))
        (rxDoutG ogStage pf Lb pout.S kOut Oout_rA Oout_rH Oout_nA Oout_nH)) (i + 1)).gX.mI :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The closing opening of part `j + 1 ≤ Lb` (block `j`'s incoming boundary) has W16R2's code geometry
`(h = 15, lc = 14, Q = 280, e = 8052, rows = pXk_rows j, mI = 70)`.** -/
theorem shdU1_RkD_opX_succ_geo (j : ℕ) (hj : j < Lb) :
    ((RkDW).opX (j + 1)).h = 15 ∧ ((RkDW).opX (j + 1)).lc = 14 ∧ ((RkDW).opX (j + 1)).Q = 280
      ∧ ((RkDW).opX (j + 1)).e = 8052 ∧ ((RkDW).opX (j + 1)).rows = pXk_rows j
      ∧ ((RkDW).opX (j + 1)).mI = 70 := by
  rw [(shdU1_RkD_ops_eq_D0 U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO (j + 1)).2.2]
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := shdU1_RkD0_opX_succ_g U tag Lq h64 key domain hs hL Lb pf Pk Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows j
  rw [g1, g2, g3, g4, g5, g6, rxPs_blk _ _ _ _ _ j hj]
  have hgX : (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn bp_nOut pXk_rows
      (j + 1)).gX = rkW16 (pXk_rows j) (pf.off j + 2) := by
    rcases j with _ | k
    · exact (shdU1_RkBaseX_1_gX (K := K) Lq Lb hLb1 pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn bp_nOut
        pXk_rows).1
    · exact (shdU1_RkBaseX_blk_gX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn bp_nOut pXk_rows k
        hj).1
  dsimp only [rxSet]
  rw [hgX]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 5-conjunct form of `shdU1_RkD_opX_succ_geo` matching `bndPlanesW_view` / `epxIOEW_hpl`. -/
theorem shdU1_RkD_opX_succ_geo5 (j : ℕ) (hj : j < Lb) :
    ((RkDW).opX (j + 1)).h = 15 ∧ ((RkDW).opX (j + 1)).lc = 14 ∧ ((RkDW).opX (j + 1)).Q = 280
      ∧ ((RkDW).opX (j + 1)).e = 8052 ∧ ((RkDW).opX (j + 1)).rows = pXk_rows j := by
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := shdU1_RkD_opX_succ_geo U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk
    hPkD Vi F lscIn lscOut pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut Oout_rA Oout_rH
    Oout_rX Oout_nA Oout_nH Oout_nIn bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO
    eI eO ΛI ΛO j hj
  exact ⟨g1, g2, g3, g4, g5⟩

/-- **The closing opening of part `Lb + 1` (`B_out`) has W16R2's code geometry
`(h = 15, lc = 14, Q = 280, e = 8052, rows = Oout_rX, mI = 70)`.** -/
theorem shdU1_RkD_opX_out_geo :
    ((RkDW).opX (Lb + 1)).h = 15 ∧ ((RkDW).opX (Lb + 1)).lc = 14 ∧ ((RkDW).opX (Lb + 1)).Q = 280
      ∧ ((RkDW).opX (Lb + 1)).e = 8052 ∧ ((RkDW).opX (Lb + 1)).rows = Oout_rX
      ∧ ((RkDW).opX (Lb + 1)).mI = 70 := by
  rw [(shdU1_RkD_ops_eq_D0 U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO (Lb + 1)).2.2]
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := shdU1_RkD0_opX_succ_g U tag Lq h64 key domain hs hL Lb pf Pk Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows Lb
  rw [g1, g2, g3, g4, g5, g6, rxPs_out]
  have hgX : (shdU1_RkBaseX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn bp_nOut pXk_rows
      (Lb + 1)).gX = rkW16 Oout_rX (pf.off Lb + 2) := by
    obtain ⟨k, rfl⟩ : ∃ k, Lb = k + 1 := ⟨Lb - 1, by omega⟩
    exact (shdU1_RkBaseX_out_gX (K := K) Lq (k + 1) pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn bp_nOut
      pXk_rows k rfl).1
  dsimp only [rxSet]
  rw [hgX]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 5-conjunct form of `shdU1_RkD_opX_out_geo` matching `epxIOEW_xC_tau`. -/
theorem shdU1_RkD_opX_out_geo5 :
    ((RkDW).opX (Lb + 1)).h = 15 ∧ ((RkDW).opX (Lb + 1)).lc = 14 ∧ ((RkDW).opX (Lb + 1)).Q = 280
      ∧ ((RkDW).opX (Lb + 1)).e = 8052 ∧ ((RkDW).opX (Lb + 1)).rows = Oout_rX := by
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := shdU1_RkD_opX_out_geo U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk
    hPkD Vi F lscIn lscOut pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut Oout_rA Oout_rH
    Oout_rX Oout_nA Oout_nH Oout_nIn bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO
    eI eO ΛI ΛO
  exact ⟨g1, g2, g3, g4, g5⟩

theorem shdU1_RkD_hoAK : ∀ k, k < Lb → ((RkDW).opA (k + 1)).lc = rowLog (Pk k) .a :=
  shdU1_hoAK (shdU1_RkD_eq_ebData U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH
    Oout_nIn bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO)
    (fun _ _ => rfl) hPkD

theorem shdU1_RkD_hoHK : ∀ k, k < Lb → ((RkDW).opH (k + 1)).lc = rowLog (Pk k) .h :=
  shdU1_hoHK (shdU1_RkD_eq_ebData U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH
    Oout_nIn bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO)
    (fun _ _ => rfl) hPkD

theorem shdU1_RkD_hoIK : ∀ k, k < Lb → ((RkDW).opX (k + 1)).lc = rowLog (Pk k) .inp :=
  shdU1_hoIK (shdU1_RkD_eq_ebData U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH
    Oout_nIn bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO)
    (by
      rw [(shdU1_RkBase_gX_nX U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut Oout_rA Oout_rH Oout_rX Oout_nA
        Oout_nH Oout_nIn bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO 1).1,
        (shdU1_RkBaseX_1_gX (K := K) Lq Lb hLb1 pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn bp_nOut pXk_rows).1]
      rfl)
    (fun j hj => by
      rw [(shdU1_RkBase_gX_nX U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut Oout_rA Oout_rH Oout_rX Oout_nA
        Oout_nH Oout_nIn bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO
        (j + 1 + 1)).1,
        (shdU1_RkBaseX_blk_gX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn bp_nOut pXk_rows j hj).1]
      rfl)
    hPkD.ep14

theorem shdU1_RkD_hoOK : ∀ k, k < Lb → ((RkDW).opX (k + 1 + 1)).lc = rowLog (Pk k) .out :=
  shdU1_hoOK (shdU1_RkD_eq_ebData U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH
    Oout_nIn bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO)
    (fun j hj => by
      rw [(shdU1_RkBase_gX_nX U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut Oout_rA Oout_rH Oout_rX Oout_nA
        Oout_nH Oout_nIn bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO
        (j + 1 + 1)).1,
        (shdU1_RkBaseX_blk_gX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn bp_nOut pXk_rows j hj).1]
      rfl)
    (fun j hj => by
      rw [(shdU1_RkBase_gX_nX U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut Oout_rA Oout_rH Oout_rX Oout_nA
        Oout_nH Oout_nIn bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO
        (j + 1 + 1)).1,
        (shdU1_RkBaseX_out_gX (K := K) Lq Lb pf Iin_rX Iin_nIn Iin_nOut Oout_rX Oout_nIn bp_nIn bp_nOut pXk_rows j hj).1]
      rfl)
    hPkD.ep14

end GeoU1

/-! ## 4. `RkPart.OkW` assembly (`shdU1_blk_rkPartOkW`, `shdU1_stg0_rkPartOkW`, `shdU1_stgOut_rkPartOkW`) and `shdU1_RkD_valid` -/

/-- **ALL 16 CONJUNCTS OF `RkPart.OkW` PROVED FOR EVERY W16U1 SHIELDSTRAL BLOCK PART `k + 1` (`k < Lb`).** -/
theorem shdU1_blk_rkPartOkW
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb)
    (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
    (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
    (Pk : ℕ → BlockParams) (sgeom : ClsStmt Hdr → ℕ → Exec.Block.SegGeom)
    (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr →
      Except String Tr)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Rn : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (cx0 : IncCtx) (pin pout : RtPart)
    (Iin : RtInc Lq inc incG pin) (Oout : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : RtRun.σs Rn = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hBA : ∀ k, RkPcsAt U tag ogW16 (bp k).pA)
    (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH)
    (pXk : ∀ k, RtPcs (fun (s : ClsStmt Hdr) H root cl o t => bndOpen H s k root cl o t))
    (hXk : ∀ k, RkPcsAt U tag ogW16 (pXk k))
    (hwXk : ∀ k, k + 1 < Lb → wXk (k + 1) = (bp k).nOut + (bp (k + 1)).nIn + (pXk (k + 1)).rows)
    (hmXk : ∀ k, k + 1 < Lb → mXk (k + 1) = (pXk (k + 1)).m)
    (hwX0 : wXk 0 = Iin.nOut + (bp 0).nIn + (pXk 0).rows)
    (hmX0 : mXk 0 = (pXk 0).m)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim) (mIn kIn kOut : ℕ)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop)
    (k : ℕ) (hk : k < Lb) :
    (rxPs
      (shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
        Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
        (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
        (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
        (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO) Lb
      (rxDinG ogStage (RtRun.pf Rn) pin.S kIn Iin.pA.rows Iin.pH.rows Iin.nA Iin.nH mIn)
      (fun j => rxDblkW16 (RtRun.pf Rn) j (bp j).S (Pk j).nFunctionals (bp j).pA.rows (bp j).pH.rows (bp j).nA (bp j).nH)
      (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut Oout.pA.rows Oout.pH.rows Oout.nA Oout.nH)
      (k + 1)).OkW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RtRun.pf Rn) (2 ^ 26) (k + 1) := by
  set base := shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
    Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
    (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
    (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO
  set absOf := Exec.Block.absOfC (chainEncB key domain hs Lq hL)
  rw [rxPs_blk base Lb _ _ _ k hk]
  obtain ⟨hP, -, hlc, -⟩ := shieldU1BlkAtD_spec hPkD k hk
  have hS23 : (bp k).S = 23 := maskField_inj_S ((bp k).hPm.symm.trans hP.hPm)
  have hσb := ra_blk_seg Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN bndCheck
    bndOpen Rn cx0 pin pout bp wXk gXk mXk hσ k hk
  have hpart := rx_part_of Rn (k + 1) _ hσb
  have hhi := blk_hhi_of_rtRun Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN bndCheck
    bndOpen Rn cx0 pin pout bp wXk gXk mXk hσ k hk
  obtain ⟨Fsl, hb_eq⟩ := shdU1_blk_sls U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F
    lscIn lscOut pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
    Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
    (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
    (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO k hk
  change (base (k + 1)).sls = blockSchedXB (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) absOf Fsl at hb_eq
  have hlists := shdU1_hbBlk U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F lscIn
    lscOut pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
    Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
    (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
    (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO k hk
  set D := shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
    Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
    (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
    (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO
  have hsq := blkLists_u1_rkSqOk U tag h64 hL20 (shieldU1LyD hPkD k hk) (Pk k) hP.hdr hP.hsl hlc
    (shieldU1PbD hPkD k hk) (shieldU1LayD hPkD k hk) (shieldU1BD hPkD k hk)
    (D.opX (k + 1)) (D.opX (k + 1 + 1)) ((RtRun.pf Rn).off k + 2) ((RtRun.pf Rn).off (k + 1) + 2)
    ((RtRun.pf Rn).off (k + 1)) ((RtRun.pf Rn).off (k + 1 + 1)) ((RtRun.pf Rn).off (k + 1) + 5) rfl hhi absOf
  have hg_base := shdU1_RkBase_gX_nX U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F
    lscIn lscOut pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
    Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
    (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
    (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO (k + 1)
  have hsl23 : (Pk k).geom.slots.length = 23 := by rw [hP.hsl]; rfl
  refine
    { slCut := fun sl hsl => by
        change sl ∈ (base (k + 1)).sls at hsl
        rw [hb_eq] at hsl
        exact Exec.Block.blockSchedXB_cut (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) absOf Fsl sl hsl
      slDeg := fun sl hsl => by
        change sl ∈ (base (k + 1)).sls at hsl
        rw [hb_eq] at hsl
        obtain ⟨j, hj_r, rfl⟩ := List.mem_map.mp hsl
        have hj23 : j < 23 := by simpa [hsl23] using List.mem_range.mp hj_r
        have hsc := ra_shield_slot_conds j hj23
        have hsh_eq : slotShape (Pk k) j = Exec.Block.R13.shieldSlots.getD j (0, 0, 0) := by
          unfold slotShape; rw [hP.hsl]; rfl
        dsimp only [blockSlotXB]
        rw [hsh_eq]
        refine ⟨?_, hsc.2.1, hsc.2.2⟩
        show (Exec.Block.R13.shieldSlots.getD j (0, 0, 0)).2.2 < 18446744069414584321
        have := hsc.2.1; omega
      slWin := fun j sl hget => by
        change (base (k + 1)).sls[j]? = some sl at hget
        change _ ≤ slotsLenX ((base (k + 1)).sls.take j) + sl.s ∧ slotsLenX ((base (k + 1)).sls.take j) + sl.s ≤ _
        rw [hb_eq] at hget ⊢
        have hj_lt : j < (Pk k).geom.slots.length := by
          have h := List.getElem?_eq_some_iff.mp hget
          simpa [blockSchedXB] using h.1
        have hsl_eq : sl = blockSlotXB (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) absOf Fsl j := by
          rw [blockSchedXB_getElem? (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) absOf Fsl j hj_lt] at hget
          exact Option.some.inj hget.symm
        subst hsl_eq
        rw [blockSchedXB_win (Pk k) ((RtRun.pf Rn).off (k + 1) + 5) absOf Fsl j (Nat.le_of_lt hj_lt)]
        have hoff_le := defOff_le_shapeLen (Pk k) (j + 1) (by omega)
        rw [defOff_succ_right (Pk k) 0 j, Nat.zero_add] at hoff_le
        unfold defPos
        exact ⟨by omega, by omega⟩
      mK := by
        dsimp only [rxSet, rxDblkW16]
        rw [hP.hnf, hS23]
        norm_num
      mS := by
        dsimp only [rxSet, rxDblkW16]
        rw [hpart]; rfl
      gA := rkW16_okW _ _
      gH := rkW16_okW _ _
      gX := by
        dsimp only [rxSet]
        rw [hg_base.1]
        rcases k with _ | j
        · rw [(shdU1_RkBaseX_1_gX (K := K) Lq Lb hLb1 (RtRun.pf Rn) _ _ _ _ _ _ _ _).1]
          exact rkW16_okW _ _
        · rw [(shdU1_RkBaseX_blk_gX (K := K) Lq Lb (RtRun.pf Rn) _ _ _ _ _ _ _ _ j hk).1]
          exact rkW16_okW _ _
      wA := by
        dsimp only [rxSet, rxDblkW16, rkW16, rkAt]
        rw [hpart, ← RkPcsAt.hm U tag (hBA k) ogW16_okW.hm]
        exact ⟨rfl, rfl⟩
      wH := by
        dsimp only [rxSet, rxDblkW16, rkW16, rkAt]
        rw [hpart, ← RkPcsAt.hm U tag (hBH k) ogW16_okW.hm]
        exact ⟨rfl, rfl⟩
      wX := by
        dsimp only [rxSet]
        rw [hg_base.1, hg_base.2, hpart]
        rcases k with _ | j
        · obtain ⟨eg, en⟩ := shdU1_RkBaseX_1_gX (K := K) Lq Lb hLb1 (RtRun.pf Rn)
            Iin.pX.rows Iin.nIn Iin.nOut Oout.pX.rows Oout.nIn
            (fun i => (bp i).nIn) (fun i => (bp i).nOut) (fun i => (pXk i).rows)
          rw [eg, en]
          dsimp only [rkW16, rkAt, rtBlockPart]
          exact ⟨hwX0.symm, (RkPcsAt.hm U tag (hXk 0) ogW16_okW.hm).symm.trans hmX0.symm⟩
        · obtain ⟨eg, en⟩ := shdU1_RkBaseX_blk_gX (K := K) Lq Lb (RtRun.pf Rn)
            Iin.pX.rows Iin.nIn Iin.nOut Oout.pX.rows Oout.nIn
            (fun i => (bp i).nIn) (fun i => (bp i).nOut) (fun i => (pXk i).rows) j hk
          rw [eg, en]
          dsimp only [rkW16, rkAt, rtBlockPart]
          exact ⟨(hwXk j hk).symm, (RkPcsAt.hm U tag (hXk (j + 1)) ogW16_okW.hm).symm.trans (hmXk j hk).symm⟩
      r0 := by dsimp only [rxSet]; rw [hlists.hr0]; exact hsq.1
      r1 := by dsimp only [rxSet]; rw [hlists.hr1]; exact hsq.2.1
      h0 := by dsimp only [rxSet]; rw [hlists.hh0]; exact hsq.2.2.1
      h1 := by dsimp only [rxSet]; rw [hlists.hh1]; exact hsq.2.2.2.1
      lu := by dsimp only [rxSet]; rw [hlists.hlu]; exact hsq.2.2.2.2 }

/-- **Stage IN-C (`i = 0`) `RkPart.OkW`**, deriving the 64-bit log bounds from `hN64I` and wiring
`stgDefsV_valid_inC` for `r0`. -/
theorem shdU1_stg0_rkPartOkW
    (hd0 : Hdr) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb)
    (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
    (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
    (Pk : ℕ → BlockParams) (sgeom : ClsStmt Hdr → ℕ → Exec.Block.SegGeom)
    (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr →
      Except String Tr)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Rn : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (cx0 : IncCtx) (pin pout : RtPart)
    (Iin : RtInc Lq inc incG pin) (Oout : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : RtRun.σs Rn = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hIA : RkPcsAt U tag ogStage Iin.pA) (hIH : RkPcsAt U tag ogStage Iin.pH) (hXep : RkPcsAt U tag ogEp Iin.pX)
    (pXk : ∀ k, RtPcs (fun (s : ClsStmt Hdr) H root cl o t => bndOpen H s k root cl o t))
    (Vi : IncV) (F : ℕ → OutcV) (hinc : ∀ hd, inc hd = Vi)
    (lscIn lscOut : Exec.Block.ZClaim) (mIn kIn kOut : ℕ)
    (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (hkIn : ∀ hd, (inc hd).lay.nFunctionals = kIn)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (hNin : ∀ k, k < P0in.geom.slots.length → 0 < stgN P0in k ∧ stgN P0in k * (slotShape P0in k).2.2 + 2 ≤ 512)
    (hN64I : ∀ k, k < P0in.geom.slots.length → stgN P0in k < 64)
    (hPin : ∀ hd cx, StgSame P0in ((inc hd).bp cx))
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop)
    (hSmI : 2 * pin.S + 2 ≤ 2 ^ 20)
    (hlcI : Vi.pub.lt ≤ ogStage.lc)
    (hIO0 : StgCsIODeg U hbij Vi.pub.epLogN (IncPrivIO0 Vi.pub) csIOI)
    (hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub) csIOI)
    (hLuI : (stgLkSqV mIn ((RtRun.pf Rn).off 0 + 5) eI
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) ΛI).Rbr
      ∧ eI ≤ 2 ^ 26 ∧ mIn * eI ≤ 3 * 2 ^ 26) :
    (rxPs
      (shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
        Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
        (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
        (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
        (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO) Lb
      (rxDinG ogStage (RtRun.pf Rn) pin.S kIn Iin.pA.rows Iin.pH.rows Iin.nA Iin.nH mIn)
      (fun j => rxDblkW16 (RtRun.pf Rn) j (bp j).S (Pk j).nFunctionals (bp j).pA.rows (bp j).pH.rows (bp j).nA (bp j).nH)
      (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut Oout.pA.rows Oout.pH.rows Oout.nA Oout.nH)
      0).OkW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RtRun.pf Rn) (2 ^ 26) 0 := by
  set base := shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
    Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
    (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
    (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO
  set absOf := Exec.Block.absOfC (chainEncB key domain hs Lq hL)
  have hrx0 : rxPs base Lb
      (rxDinG ogStage (RtRun.pf Rn) pin.S kIn Iin.pA.rows Iin.pH.rows Iin.nA Iin.nH mIn)
      (fun j => rxDblkW16 (RtRun.pf Rn) j (bp j).S (Pk j).nFunctionals (bp j).pA.rows (bp j).pH.rows (bp j).nA (bp j).nH)
      (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut Oout.pA.rows Oout.pH.rows Oout.nA Oout.nH) 0
    = rxSet (base 0) (rxDinG ogStage (RtRun.pf Rn) pin.S kIn Iin.pA.rows Iin.pH.rows Iin.nA Iin.nH mIn) := rfl
  rw [hrx0]
  have hb0_lists := shdU1_hb0 U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F lscIn
    lscOut pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
    Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
    (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
    (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO
  have hg_base := shdU1_RkBase_gX_nX U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F
    lscIn lscOut pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
    Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
    (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
    (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO 0
  have hgX0 : (base 0).gX = rkAt ogEp Iin.pX.rows 1 ∧ (base 0).nX = Iin.nIn := hg_base
  have hPinV : ∀ cx, StgSame P0in (Vi.bp cx) := fun cx => by have h := hPin hd0 cx; rwa [hinc hd0] at h
  have hσ0 : (RtRun.σs Rn)[0]? = some (rtIncSeg inc incG cx0 pin) := by
    rw [hσ]; exact rx_get0 _ _ _ _
  have hpart0 : (RtRun.pf Rn).part 0 = pin := rx_part_of Rn 0 _ hσ0
  have hparts : (RtRun.pf Rn).parts.length = Lb + 2 := RtRun.parts_length Rn
  have hoff1 : (RtRun.pf Rn).off (0 + 1) = (RtRun.pf Rn).off 0 + pin.len := by
    rw [RtProf.off_succ (RtRun.pf Rn) 0 (by omega), hpart0]
  have hpre_le : pin.pre ≤ pin.len := rtPart_pre_le_len pin
  have hsh_eq : shapeLen P0in 0 P0in.geom.slots = shapeLen ((inc hd0).bp rcCx0) 0 (inc hd0).geom.slots := by
    have hps := hPin hd0 rcCx0
    have hg_eq : (inc hd0).geom.slots = ((inc hd0).bp rcCx0).geom.slots := rfl
    rw [hg_eq, ← hps.2]
    exact rc_shapeLen_congr P0in ((inc hd0).bp rcCx0) hps.1 0 P0in.geom.slots
  have hpre_val : 12 + mIn + shapeLen P0in 0 P0in.geom.slots = pin.pre := by
    rw [hsh_eq, ← hmIn hd0]
    exact Iin.hpre hd0 rcCx0
  have hkIn8 : kIn = 8 := by
    have hk := hkIn hd0
    rw [hinc hd0] at hk
    exact hk.symm.trans rfl
  obtain ⟨hc0, hc1, hc2⟩ := stg_inc_log_le64 P0in Vi (hPinV rcCx0) hN64I
  have hr0_ent := stgDefsV_valid_inC U hbij tag h64 hU P0in Vi ((RtRun.pf Rn).off 0 + pin.pre)
    ((RtRun.pf Rn).off 0 + 5) mIn ogStage.lc ogStage.h ogStage.Q ogStage.e Iin.pA.rows Iin.pH.rows csIOI absOf
    hPinV hlcI hIO0 hIO1 hc0 hc1 hc2
  refine
    { slCut := fun sl hsl => by
        change sl ∈ (base 0).sls at hsl
        rw [hb0_lists.hsls] at hsl
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hsl
        exact stgSlotV_cut P0in mIn _ _ absOf _ j
      slDeg := fun sl hsl => by
        change sl ∈ (base 0).sls at hsl
        rw [hb0_lists.hsls] at hsl
        obtain ⟨j, hj_r, rfl⟩ := List.mem_map.mp hsl
        have hj_lt : j < P0in.geom.slots.length := List.mem_range.mp hj_r
        have hj_v : j < Vi.geom.slots.length := by
          have hg_eq : Vi.geom.slots = (Vi.bp rcCx0).geom.slots := rfl
          rw [hg_eq, ← (hPinV rcCx0).2]; exact hj_lt
        have hbnd := rc_incBounds Vi rcCx0 j hj_v
        rw [← stg_slotShape (hPinV rcCx0) j] at hbnd
        have hnj := (hNin j hj_lt).2
        dsimp only [stgSlotV]
        refine ⟨?_, by omega, by omega⟩
        show (slotShape P0in j).2.2 < 18446744069414584321
        omega
      slWin := fun j sl hget => by
        change (base 0).sls[j]? = some sl at hget
        change _ ≤ slotsLenX ((base 0).sls.take j) + sl.s ∧ slotsLenX ((base 0).sls.take j) + sl.s ≤ _
        rw [hb0_lists.hsls] at hget ⊢
        obtain ⟨hj_lt, rfl⟩ := (stgSchedV_get P0in mIn _ _ absOf _ j sl).mp hget
        rw [stgV_win P0in mIn _ _ absOf _ j (Nat.le_of_lt hj_lt)]
        have hoff_d := defOff_le_shapeLen P0in (j + 1) (by omega)
        rw [defOff_succ_right P0in 0 j, Nat.zero_add] at hoff_d
        unfold stgDefPos
        exact ⟨by omega, by omega⟩
      mK := by
        dsimp only [rxSet, rxDinG]
        rw [hkIn8]
        exact ⟨by norm_num, by norm_num, hSmI⟩
      mS := by
        dsimp only [rxSet, rxDinG]
        rw [hpart0]
      gA := rkAt_okW ogStage ogStage_okW _ _
      gH := rkAt_okW ogStage ogStage_okW _ _
      gX := by dsimp only [rxSet]; rw [hgX0.1]; exact rkAt_okW ogEp ogEp_okW _ _
      wA := by
        dsimp only [rxSet, rxDinG, rkAt]
        rw [hpart0]
        exact ⟨Iin.hwA, (RkPcsAt.hm U tag hIA ogStage_okW.hm).symm.trans Iin.hmA⟩
      wH := by
        dsimp only [rxSet, rxDinG, rkAt]
        rw [hpart0]
        exact ⟨Iin.hwH, (RkPcsAt.hm U tag hIH ogStage_okW.hm).symm.trans Iin.hmH⟩
      wX := by
        dsimp only [rxSet]
        rw [hgX0.1, hgX0.2, hpart0]
        dsimp only [rkAt]
        exact ⟨Iin.hwX, (RkPcsAt.hm U tag hXep ogEp_okW.hm).symm.trans Iin.hmX⟩
      r0 := by
        dsimp only [rxSet]; rw [hb0_lists.hr0]
        refine ⟨fun sx hsx => ?_, stgDefsV_pairwise P0in mIn _ absOf _ sshDgI⟩
        obtain ⟨h1, h2, h3, h4⟩ := hr0_ent sx hsx
        obtain ⟨j, hj_mem, rfl⟩ := List.mem_map.mp hsx
        have hj_lt : j < P0in.geom.slots.length := List.mem_range.mp (List.mem_filter.mp hj_mem).1
        have hoff_d := defOff_le_shapeLen P0in j (Nat.le_of_lt hj_lt)
        dsimp only [stgDefSqV, stgDefPos]
        exact ⟨h1, h2, h3, h4, by omega, by omega⟩
      r1 := by dsimp only [rxSet]; rw [hb0_lists.hr1]; exact ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
      h0 := by dsimp only [rxSet]; rw [hb0_lists.hh0]; exact ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
      h1 := by dsimp only [rxSet]; rw [hb0_lists.hh1]; exact ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
      lu := by
        dsimp only [rxSet]; rw [hb0_lists.hlu]
        refine ⟨fun sx hsx => ?_, List.pairwise_singleton _ _⟩
        simp only [List.mem_singleton] at hsx
        subst hsx
        refine ⟨stgLkSqV_cut mIn _ eI absOf ΛI, hLuI.1, hLuI.2.1, hLuI.2.2, ?_, ?_⟩
        · dsimp only [stgLkSqV]; omega
        · dsimp only [stgLkSqV]; omega }

/-- **Stage OUT-C (`i = Lb + 1`) `RkPart.OkW`**, deriving the 64-bit log bounds from `hN64O` and wiring
`stgDefsV_valid_out` for `r0` with `ogW16` closing opening (`hOX : RkPcsAt U tag ogW16 Oout.pX`). -/
theorem shdU1_stgOut_rkPartOkW
    (hd0 : Hdr) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb)
    (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
    (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
    (Pk : ℕ → BlockParams) (sgeom : ClsStmt Hdr → ℕ → Exec.Block.SegGeom)
    (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr →
      Except String Tr)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Rn : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (cx0 : IncCtx) (pin pout : RtPart)
    (Iin : RtInc Lq inc incG pin) (Oout : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : RtRun.σs Rn = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hOA : RkPcsAt U tag ogStage Oout.pA) (hOH : RkPcsAt U tag ogStage Oout.pH) (hOX : RkPcsAt U tag ogW16 Oout.pX)
    (hwXo : ∀ k, k + 1 = Lb → pout.wX = (bp k).nOut + Oout.nIn + Oout.pX.rows)
    (pXk : ∀ k, RtPcs (fun (s : ClsStmt Hdr) H root cl o t => bndOpen H s k root cl o t))
    (Vi : IncV) (F : ℕ → OutcV) (houtc : ∀ hd v, outc hd v = F v)
    (lscIn lscOut : Exec.Block.ZClaim) (mIn kIn kOut : ℕ)
    (hkOut : ∀ hd v, (outc hd v).lay.nFunctionals = kOut)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (hNout : ∀ k, k < P0out.geom.slots.length → 0 < stgN P0out k ∧ stgN P0out k * (slotShape P0out k).2.2 + 2 ≤ 512)
    (hN64O : ∀ k, k < P0out.geom.slots.length → stgN P0out k < 64)
    (hPout : ∀ hd v, StgSame P0out (outc hd v).bp)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop)
    (hSmO : 2 * pout.S + 2 ≤ 2 ^ 20)
    (hlcO : ∀ b, (F b).pub.lt ≤ ogStage.lc)
    (hIOO_deg : ∀ b, StgCsIODeg U hbij (F b).geo.bLogN (OutcPrivIO (F b).pub) csIOO)
    (hLuO : (stgLkSqV 2 ((RtRun.pf Rn).off (Lb + 1) + 2) eO
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) ΛO).Rbr ∧ eO ≤ 2 ^ 26) :
    (rxPs
      (shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F lscIn lscOut
        pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
        Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
        (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
        (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
        (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO) Lb
      (rxDinG ogStage (RtRun.pf Rn) pin.S kIn Iin.pA.rows Iin.pH.rows Iin.nA Iin.nH mIn)
      (fun j => rxDblkW16 (RtRun.pf Rn) j (bp j).S (Pk j).nFunctionals (bp j).pA.rows (bp j).pH.rows (bp j).nA (bp j).nH)
      (rxDoutG ogStage (RtRun.pf Rn) Lb pout.S kOut Oout.pA.rows Oout.pH.rows Oout.nA Oout.nH)
      (Lb + 1)).OkW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RtRun.pf Rn) (2 ^ 26) (Lb + 1) := by
  set base := shdU1_RkBase U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
    Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
    (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
    (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO
  set absOf := Exec.Block.absOfC (chainEncB key domain hs Lq hL)
  rw [rxPs_out base Lb _ _ _]
  have hbL_lists := shdU1_hbL U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F lscIn
    lscOut pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
    Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
    (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
    (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO
  have hg_base := shdU1_RkBase_gX_nX U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F
    lscIn lscOut pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
    Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
    (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
    (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO (Lb + 1)
  have hPoutF : ∀ b, StgSame P0out (F b).bp := fun b => by have h := hPout hd0 b; rwa [houtc hd0 b] at h
  have hσL : (RtRun.σs Rn)[Lb + 1]? = some (rtOutcSeg outc outcG pout) := by
    rw [hσ]; exact rx_getOut _ _ _ _
  have hpartL : (RtRun.pf Rn).part (Lb + 1) = pout := rx_part_of Rn (Lb + 1) _ hσL
  have hparts : (RtRun.pf Rn).parts.length = Lb + 2 := RtRun.parts_length Rn
  have hoffL : (RtRun.pf Rn).off (Lb + 1 + 1) = (RtRun.pf Rn).off (Lb + 1) + pout.len := by
    rw [RtProf.off_succ (RtRun.pf Rn) (Lb + 1) (by omega), hpartL]
  have hpre_le : pout.pre ≤ pout.len := rtPart_pre_le_len pout
  have hsh_eq : shapeLen P0out 0 P0out.geom.slots = shapeLen (outc hd0 0).bp 0 (outc hd0 0).geom.slots := by
    have hps := hPout hd0 0
    have hg_eq : (outc hd0 0).geom.slots = (outc hd0 0).bp.geom.slots := rfl
    rw [hg_eq, ← hps.2]
    exact rc_shapeLen_congr P0out (outc hd0 0).bp hps.1 0 P0out.geom.slots
  have hpre_val : 11 + shapeLen P0out 0 P0out.geom.slots = pout.pre := by
    rw [hsh_eq]; exact Oout.hpre hd0 0
  have hkOut14 : kOut = 14 := by
    have hk := hkOut hd0 0
    rw [houtc hd0 0] at hk
    exact hk.symm.trans rfl
  obtain ⟨hc0, hc1, hc2, hc3⟩ := stg_outc_log_le64 P0out (F 0) (hPoutF 0) hN64O
  have hr0_ent := stgDefsV_valid_out U hbij tag h64 hU P0out F ((RtRun.pf Rn).off (Lb + 1) + pout.pre)
    ((RtRun.pf Rn).off (Lb + 1) + 2) ogStage.lc ogStage.h ogStage.Q ogStage.e Oout.pA.rows Oout.pH.rows csIOO absOf
    hPoutF hlcO hIOO_deg hc0 hc1 hc2 hc3
  obtain ⟨mPred, hmPred⟩ : ∃ mPred, mPred + 1 = Lb := ⟨Lb - 1, by omega⟩
  have hgX_out : (base (Lb + 1)).gX = rkW16 Oout.pX.rows ((RtRun.pf Rn).off Lb + 2)
      ∧ (base (Lb + 1)).nX = (bp mPred).nOut + Oout.nIn := by
    rw [hg_base.1, hg_base.2]
    have hout := shdU1_RkBaseX_out_gX (K := K) Lq Lb (RtRun.pf Rn)
      Iin.pX.rows Iin.nIn Iin.nOut Oout.pX.rows Oout.nIn
      (fun j => (bp j).nIn) (fun j => (bp j).nOut) (fun j => (pXk j).rows) mPred hmPred
    rwa [hmPred] at hout
  refine
    { slCut := fun sl hsl => by
        change sl ∈ (base (Lb + 1)).sls at hsl
        rw [hbL_lists.hsls] at hsl
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hsl
        exact stgSlotV_cut P0out 2 _ _ absOf _ j
      slDeg := fun sl hsl => by
        change sl ∈ (base (Lb + 1)).sls at hsl
        rw [hbL_lists.hsls] at hsl
        obtain ⟨j, hj_r, rfl⟩ := List.mem_map.mp hsl
        have hj_lt : j < P0out.geom.slots.length := List.mem_range.mp hj_r
        have hj_v : j < (F 0).geom.slots.length := by
          have hg_eq : (F 0).geom.slots = (F 0).bp.geom.slots := rfl
          rw [hg_eq, ← (hPoutF 0).2]; exact hj_lt
        have hbnd := rc_outcBounds (F 0) j hj_v
        rw [← stg_slotShape (hPoutF 0) j] at hbnd
        have hnj := (hNout j hj_lt).2
        dsimp only [stgSlotV]
        refine ⟨?_, by omega, by omega⟩
        show (slotShape P0out j).2.2 < 18446744069414584321
        omega
      slWin := fun j sl hget => by
        change (base (Lb + 1)).sls[j]? = some sl at hget
        change _ ≤ slotsLenX ((base (Lb + 1)).sls.take j) + sl.s ∧ slotsLenX ((base (Lb + 1)).sls.take j) + sl.s ≤ _
        rw [hbL_lists.hsls] at hget ⊢
        obtain ⟨hj_lt, rfl⟩ := (stgSchedV_get P0out 2 _ _ absOf _ j sl).mp hget
        rw [stgV_win P0out 2 _ _ absOf _ j (Nat.le_of_lt hj_lt)]
        have hoff_d := defOff_le_shapeLen P0out (j + 1) (by omega)
        rw [defOff_succ_right P0out 0 j, Nat.zero_add] at hoff_d
        unfold stgDefPos
        exact ⟨by omega, by omega⟩
      mK := by
        dsimp only [rxSet, rxDoutG]
        rw [hkOut14]
        exact ⟨by norm_num, by norm_num, hSmO⟩
      mS := by
        dsimp only [rxSet, rxDoutG]
        rw [hpartL]
      gA := rkAt_okW ogStage ogStage_okW _ _
      gH := rkAt_okW ogStage ogStage_okW _ _
      gX := by
        dsimp only [rxSet]; rw [hgX_out.1]; exact rkW16_okW _ _
      wA := by
        dsimp only [rxSet, rxDoutG, rkAt]
        rw [hpartL]
        exact ⟨Oout.hwA, (RkPcsAt.hm U tag hOA ogStage_okW.hm).symm.trans Oout.hmA⟩
      wH := by
        dsimp only [rxSet, rxDoutG, rkAt]
        rw [hpartL]
        exact ⟨Oout.hwH, (RkPcsAt.hm U tag hOH ogStage_okW.hm).symm.trans Oout.hmH⟩
      wX := by
        dsimp only [rxSet]
        rw [hgX_out.1, hgX_out.2, hpartL]
        dsimp only [rkW16, rkAt]
        exact ⟨(hwXo mPred hmPred).symm, (RkPcsAt.hm U tag hOX ogW16_okW.hm).symm.trans Oout.hmX⟩
      r0 := by
        dsimp only [rxSet]; rw [hbL_lists.hr0]
        refine ⟨fun sx hsx => ?_, stgDefsV_pairwise P0out 2 _ absOf _ sshDgO⟩
        obtain ⟨h1, h2, h3, h4⟩ := hr0_ent sx hsx
        obtain ⟨j, hj_mem, rfl⟩ := List.mem_map.mp hsx
        have hj_lt : j < P0out.geom.slots.length := List.mem_range.mp (List.mem_filter.mp hj_mem).1
        have hoff_d := defOff_le_shapeLen P0out j (Nat.le_of_lt hj_lt)
        dsimp only [stgDefSqV, stgDefPos]
        exact ⟨h1, h2, h3, h4, by omega, by omega⟩
      r1 := by dsimp only [rxSet]; rw [hbL_lists.hr1]; exact ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
      h0 := by dsimp only [rxSet]; rw [hbL_lists.hh0]; exact ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
      h1 := by dsimp only [rxSet]; rw [hbL_lists.hh1]; exact ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
      lu := by
        dsimp only [rxSet]; rw [hbL_lists.hlu]
        refine ⟨fun sx hsx => ?_, List.pairwise_singleton _ _⟩
        simp only [List.mem_singleton] at hsx
        subst hsx
        refine ⟨stgLkSqV_cut 2 _ eO absOf ΛO, hLuO.1, hLuO.2, ?_, ?_, ?_⟩
        · dsimp only [stgLkSqV]; have := hLuO.2; omega
        · dsimp only [stgLkSqV]; omega
        · dsimp only [stgLkSqV]; omega }

/-- **`shdU1_RkD.ValidW` assembled across all `Lb + 2` parts via `ebData_validW`.** -/
theorem shdU1_RkD_valid
    (hd0 : Hdr) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb)
    (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
    (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
    (Pk : ℕ → BlockParams) (sgeom : ClsStmt Hdr → ℕ → Exec.Block.SegGeom)
    (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr →
      Except String Tr)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Rn : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : (RtRun.pf Rn).Valid)
    (cx0 : IncCtx) (pin pout : RtPart)
    (Iin : RtInc Lq inc incG pin) (Oout : RtOutc Lq outc outcG pout)
    (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : RtRun.σs Rn = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hIA : RkPcsAt U tag ogStage Iin.pA) (hIH : RkPcsAt U tag ogStage Iin.pH)
    (hOA : RkPcsAt U tag ogStage Oout.pA) (hOH : RkPcsAt U tag ogStage Oout.pH)
    (hBA : ∀ k, RkPcsAt U tag ogW16 (bp k).pA) (hBH : ∀ k, RkPcsAt U tag ogW16 (bp k).pH)
    (pXk : ∀ k, RtPcs (fun (s : ClsStmt Hdr) H root cl o t => bndOpen H s k root cl o t))
    (hXk : ∀ k, RkPcsAt U tag ogW16 (pXk k))
    (hwXk : ∀ k, k + 1 < Lb → wXk (k + 1) = (bp k).nOut + (bp (k + 1)).nIn + (pXk (k + 1)).rows)
    (hmXk : ∀ k, k + 1 < Lb → mXk (k + 1) = (pXk (k + 1)).m)
    (hwX0 : wXk 0 = Iin.nOut + (bp 0).nIn + (pXk 0).rows) (hmX0 : mXk 0 = (pXk 0).m)
    (hOX : RkPcsAt U tag ogW16 Oout.pX)
    (hwXo : ∀ k, k + 1 = Lb → pout.wX = (bp k).nOut + Oout.nIn + Oout.pX.rows)
    (hXep : RkPcsAt U tag ogEp Iin.pX)
    (Vi : IncV) (F : ℕ → OutcV) (hinc : ∀ hd, inc hd = Vi) (houtc : ∀ hd v, outc hd v = F v)
    (lscIn lscOut : Exec.Block.ZClaim) (mIn kIn kOut : ℕ)
    (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (hkIn : ∀ hd, (inc hd).lay.nFunctionals = kIn)
    (hkOut : ∀ hd v, (outc hd v).lay.nFunctionals = kOut)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (hNin : ∀ k, k < P0in.geom.slots.length → 0 < stgN P0in k ∧ stgN P0in k * (slotShape P0in k).2.2 + 2 ≤ 512)
    (hNout : ∀ k, k < P0out.geom.slots.length → 0 < stgN P0out k ∧ stgN P0out k * (slotShape P0out k).2.2 + 2 ≤ 512)
    (hN64I : ∀ k, k < P0in.geom.slots.length → stgN P0in k < 64)
    (hN64O : ∀ k, k < P0out.geom.slots.length → stgN P0out k < 64)
    (hPin : ∀ hd cx, StgSame P0in ((inc hd).bp cx))
    (hPout : ∀ hd v, StgSame P0out (outc hd v).bp)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop)
    (hSm : 2 * pin.S + 2 ≤ 2 ^ 20 ∧ 2 * pout.S + 2 ≤ 2 ^ 20)
    (hlcStg : Vi.pub.lt ≤ ogStage.lc ∧ ∀ b, (F b).pub.lt ≤ ogStage.lc)
    (hCsIO : StgCsIODeg U hbij Vi.pub.epLogN (IncPrivIO0 Vi.pub) csIOI
      ∧ StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub) csIOI
      ∧ ∀ b, StgCsIODeg U hbij (F b).geo.bLogN (OutcPrivIO (F b).pub) csIOO)
    (hLuStg : (stgLkSqV mIn ((RtRun.pf Rn).off 0 + 5) eI
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) ΛI).Rbr
      ∧ eI ≤ 2 ^ 26 ∧ mIn * eI ≤ 3 * 2 ^ 26
      ∧ (stgLkSqV 2 ((RtRun.pf Rn).off (Lb + 1) + 2) eO
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) ΛO).Rbr
      ∧ eO ≤ 2 ^ 26) :
    (shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
      Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
      (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
      (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
      (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (RtRun.pf Rn) := by
  have hK : Fintype.card K = gP ^ 2 := card_of_pairs gP (Equiv.ofBijective _ hbij)
  have hparts : (RtRun.pf Rn).parts.length = Lb + 2 := RtRun.parts_length Rn
  rw [shdU1_RkD_eq_ebData U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 (RtRun.pf Rn) Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
    Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
    (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
    (fun j => (pXk j).rows) P0in P0out csIOI csIOO eI eO ΛI ΛO]
  refine ebData_validW U tag Lq h64 key domain hs hL abRdIn (RtRun.pf Rn) hv _ _ _ (2 ^ 26) hK (fun i hi => ?_) le_rfl
  rcases i with _ | k
  · exact shdU1_stg0_rkPartOkW hd0 U hU hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1
      preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN bndCheck bndOpen hPkD Rn
      cx0 pin pout Iin Oout bp wXk gXk mXk hσ hIA hIH hXep pXk Vi F hinc lscIn lscOut mIn kIn kOut
      hmIn hkIn P0in P0out csIOI csIOO hNin hN64I hPin eI eO ΛI ΛO hSm.1 hlcStg.1 hCsIO.1 hCsIO.2.1
      ⟨hLuStg.1, hLuStg.2.1, hLuStg.2.2.1⟩
  · by_cases hk : k < Lb
    · exact shdU1_blk_rkPartOkW U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1
        preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN bndCheck bndOpen hPkD Rn
        cx0 pin pout Iin Oout bp wXk gXk mXk hσ hBA hBH pXk hXk hwXk hmXk hwX0 hmX0
        Vi F lscIn lscOut mIn kIn kOut P0in P0out csIOI csIOO eI eO ΛI ΛO k hk
    · have hk_eq : k = Lb := by omega
      subst k
      exact shdU1_stgOut_rkPartOkW hd0 U hU hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1
        preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN bndCheck bndOpen hPkD Rn
        cx0 pin pout Iin Oout bp wXk gXk mXk hσ hOA hOH hOX hwXo pXk Vi F houtc lscIn lscOut mIn kIn kOut
        hkOut P0in P0out csIOI csIOO hNout hN64O hPout eI eO ΛI ΛO hSm.2 hlcStg.2 hCsIO.2.2
        ⟨hLuStg.2.2.2.1, hLuStg.2.2.2.2⟩

/-- **Part `0`'s first relation schedule of `shdU1_RkD` is stage IN-C's define draws.** -/
theorem shdU1_RkD_r0_zero
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf) (Pk : ℕ → BlockParams)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
    (pin pout : RtPart) (mIn kIn kOut : ℕ)
    (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
    (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
    (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop) :
    (shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).r0 0
      = stgDefsV P0in mIn (pf.off 0 + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (sshΦIC U hbij tag h64 P0in Vi (pf.off 0 + pin.pre) (pf.off 0 + 5) mIn
          ogStage.lc ogStage.h ogStage.Q ogStage.e Iin_rA Iin_rH csIOI) sshDgI := by
  rw [shdU1_RkD_eq_ebData U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO]
  exact (shdU1_hb0 U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).hr0

/-- **Part `0`'s slots of `shdU1_RkD` are stage IN-C's slot schedule.** -/
theorem shdU1_RkD_sls_zero
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf) (Pk : ℕ → BlockParams)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
    (pin pout : RtPart) (mIn kIn kOut : ℕ)
    (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
    (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
    (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop) :
    (shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).sls 0
      = stgSchedV P0in mIn (pf.off 0 + 5) stgHostIn (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (stgFstIC U hbij tag h64 P0in (vdWin Vi) (pf.off 0 + pin.pre) (pf.off 0 + 5) mIn
          ogStage.lc ogStage.h ogStage.Q ogStage.e Iin_rA Iin_rH pin.S csIOI) := by
  rw [shdU1_RkD_eq_ebData U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO]
  exact (shdU1_hb0 U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).hsls

/-- **Part `Lb + 1`'s first relation schedule of `shdU1_RkD` is stage OUT-C's define draws.** -/
theorem shdU1_RkD_r0_out
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf) (Pk : ℕ → BlockParams)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
    (pin pout : RtPart) (mIn kIn kOut : ℕ)
    (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
    (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
    (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop) :
    (shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).r0 (Lb + 1)
      = stgDefsV P0out 2 (pf.off (Lb + 1) + 2) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (sshΦO U hbij tag h64 P0out F (pf.off (Lb + 1) + pout.pre) (pf.off (Lb + 1) + 2)
          ogStage.lc ogStage.h ogStage.Q ogStage.e Oout_rA Oout_rH csIOO) sshDgO := by
  rw [shdU1_RkD_eq_ebData U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO]
  show (rxPs _ Lb _ _ _ (Lb + 1)).r0 = _
  rw [rxPs_out]
  exact (shdU1_hbL U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).hr0

/-- **Part `Lb + 1`'s slots of `shdU1_RkD` are stage OUT-C's slot schedule.** -/
theorem shdU1_RkD_sls_out
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (dPos0 : shieldS0.Pos → (Fin 7 → Bool) × (Fin 12 → Bool))
    (Lq : ℕ) (h64 : 64 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (Lb : ℕ) (hLb1 : 0 < Lb) (pf : RtProf) (Pk : ℕ → BlockParams)
    {blks : List (RunBlock shieldS0)} (hPkD : ShieldU1RunAtD tag dPos0 Pk blks Lb)
    (Vi : IncV) (F : ℕ → OutcV) (lscIn lscOut : Exec.Block.ZClaim)
    (pin pout : RtPart) (mIn kIn kOut : ℕ)
    (Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut : ℕ)
    (Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn : ℕ)
    (bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows : ℕ → ℕ)
    (P0in P0out : BlockParams)
    (csIOI csIOO : StgVw Lq → Cm → Exec.Block.ZClaim → K)
    (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop) :
    (shdU1_RkD U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
      pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
      Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
      bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).sls (Lb + 1)
      = stgSchedV P0out 2 (pf.off (Lb + 1) + 2) (stgHostOut P0out) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (stgFstO U hbij tag h64 P0out (vdWout F) (pf.off (Lb + 1) + pout.pre) (pf.off (Lb + 1) + 2)
          ogStage.lc ogStage.h ogStage.Q ogStage.e Oout_rA Oout_rH pout.S csIOO) := by
  rw [shdU1_RkD_eq_ebData U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO]
  show (rxPs _ Lb _ _ _ (Lb + 1)).sls = _
  rw [rxPs_out]
  exact (shdU1_hbL U hbij tag dPos0 Lq h64 hL20 key domain hs hL Lb hLb1 pf Pk hPkD Vi F lscIn lscOut
    pin pout mIn kIn kOut Iin_rA Iin_rH Iin_rX Iin_nA Iin_nH Iin_nIn Iin_nOut
    Oout_rA Oout_rH Oout_rX Oout_nA Oout_nH Oout_nIn
    bp_S bp_rA bp_rH bp_nA bp_nH bp_nIn bp_nOut pXk_rows P0in P0out csIOI csIOO eI eO ΛI ΛO).hsls

end ConcreteU1RkD

/-! ## 5. Concrete 26-layer W16R2 Shieldstral `export_u1` instantiation (`shdU1_RkD_inst`, `shdU1_RkD_inst_valid`) -/

section ConcreteInstU1

private theorem shdU1_zero_lt_26 : 0 < 26 := by decide
private theorem shdU1_le64_of_le20 {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) : 64 ≤ Lq := by omega

/-- **Concrete 26-layer W16R2 Shieldstral `export_u1` kinds data**: `shdU1_RkD` instantiated on
`shdP_incV` + `ogStage` + `ogEp` + `shd_ΛIW16` + `csIOI_w16`, blocks `0..25` at `shdU1_Pk0` + `ogW16` + `blkLists_u1`,
and `shdU1_outcV` + `ogStage` + `ogW16` + `shd_ΛO` + `csIOO_w16`. -/
noncomputable def shdU1_RkD_inst {Hdr K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :
    RtKData K Lq :=
  let Rn := shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
  let Vi := shdP_incV tag Rp embDigest embFold bInRow
  let F := shdU1_outcV tag Rp wDigest bOutRow
  let Iin := shdP_Iin (Hdr := Hdr) Lq hL20 tag Rp embDigest embFold bInRow
  let Oout := shdU1_Oout (Hdr := Hdr) Lq hL20 tag Rp wDigest bOutRow
  let bp := shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp
  let pXk := shdU1_bndPcs (St := ClsStmt Hdr) tag 38
  shdU1_RkD U hbij tag shieldDPos0 Lq (shdU1_le64_of_le20 hL20) hL20 key domain hs hL 26 shdU1_zero_lt_26
    Rn.pf (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    Vi F Vi.lay.logupSumClaim (F 0).lay.logupSumClaim
    (rcIncPart Vi 256 256) (rcOutcPart (F 0) 256 280 1)
    15 8 14 Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
    Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
    (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
    (fun j => (pXk j).rows)
    (shdP_P0in tag Rp embDigest embFold bInRow) (shdU1_P0out tag Rp wDigest bOutRow)
    (csIOI_w16 U tag (shdU1_le64_of_le20 hL20) key domain hs hL 6 (pXk 0).rows (Rn.pf.off 0 + 2))
    (csIOO_w16 U tag (shdU1_le64_of_le20 hL20) Oout.pX.rows (Rn.pf.off 26 + 2))
    shdP_eI shdP_eO
    (shd_ΛIW16 U tag (shdU1_le64_of_le20 hL20) Rp.inp (shdP_incPub Rp embDigest embFold) (shdEpad Rp.inp)
      (Rn.pf.off 0 + 2) (Rn.pf.off 0 + 5))
    (shd_ΛO U tag (shdU1_le64_of_le20 hL20) (shdP_outcPub Rp wDigest) (Rn.pf.off 27 + 2))

/-- **END-TO-END CONCRETE `ValidW` CERTIFICATE** for the 26-layer W16R2 Shieldstral `export_u1` kinds data
`shdU1_RkD_inst`, given the run-level setting hypotheses: inhabited header `hd0 : Hdr`, extension-field
embedding `(hU, hbij)`, query-length bound `hL20 : 2^20 ≤ Lq`, domain separation `hs` and start-message
fit `hL`, header-word fit `hhdrFit`, registered 26-layer calibration `hR : ShieldU1Run Rp`, and vocabulary
bound `hV : Rp.inp.V ≤ 2^17`. -/
theorem shdU1_RkD_inst_valid {Hdr K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (hd0 : Hdr) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run Rp) (hV : Rp.inp.V ≤ 2 ^ 17)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :
    (shdU1_RkD_inst U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold bInRow
      wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
        ioIn ioOut checkOpening check0 paths digest bndCheck).pf := by
  have hin_lay := shdP_incLay_nums Rp embDigest embFold
  have hout_lay := shdP_outcLay_nums Rp wDigest
  have hin_logs := shdP_incPub_logs Rp embDigest embFold
  have hin_S := shdP_incPart_S tag Rp embDigest embFold bInRow
  have hout_S := shdU1_outcPart_S tag Rp wDigest bOutRow
  exact shdU1_RkD_valid hd0 U hU hbij tag shieldDPos0 Lq (shdU1_le64_of_le20 hL20) hL20 key domain hs hL
    26 shdU1_zero_lt_26 preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
    (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
    (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38)
    (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    (shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (shdU1_rtProf_valid Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    rcCx0
    (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)
    (rcOutcPart (shdU1_outcV tag Rp wDigest bOutRow 0) 256 280 1)
    (shdP_Iin (Hdr := Hdr) Lq hL20 tag Rp embDigest embFold bInRow)
    (shdU1_Oout (Hdr := Hdr) Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp)
    (fun _ => 1 + 1 + 38) (fun _ => 2) (fun _ => 70)
    (shdU1_rtRun_σs Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
      ioIn ioOut checkOpening check0 paths digest bndCheck)
    (rcIncAt_pA_stage U tag Lq hL20 (shdP_incPub Rp embDigest embFold) (shdP_incGeo bInRow)
      shdP_stgDim shdP_epDim 3 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
      (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num) rfl)
    (rcIncAt_pH_stage U tag Lq hL20 (shdP_incPub Rp embDigest embFold) (shdP_incGeo bInRow)
      shdP_stgDim shdP_epDim 3 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
      (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num) rfl)
    (shdU1_Oout_pA_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_Oout_pH_at U Lq hL20 tag Rp wDigest bOutRow)
    (shdU1_rtBlk_pA_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    (shdU1_rtBlk_pH_at U Lq hL20 tag ioIn ioOut checkOpening Rp)
    (shdU1_bndPcs tag 38)
    (shdU1_bndPcs_at U tag 38)
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl
    (shdU1_Oout_pX_at U Lq hL20 tag Rp wDigest bOutRow)
    (fun _ _ => rfl)
    (rcIncAt_pX_ep U tag Lq hL20 (shdP_incPub Rp embDigest embFold) (shdP_incGeo bInRow)
      shdP_stgDim shdP_epDim 2 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
      (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num) rfl)
    (shdP_incV tag Rp embDigest embFold bInRow)
    (shdU1_outcV tag Rp wDigest bOutRow)
    (fun _ => rfl) (fun _ _ => rfl)
    (shdP_incV tag Rp embDigest embFold bInRow).lay.logupSumClaim
    (shdU1_outcV tag Rp wDigest bOutRow 0).lay.logupSumClaim
    15 8 14
    (fun _ => hin_logs.2.2.2.2)
    (fun _ => hin_lay.2.2.1)
    (fun _ v => by
      show (outcLay (rcVerdict (shdP_outcPub Rp wDigest) v) 14).nFunctionals = 14
      rw [rc_outcLay_verdict]
      exact hout_lay.2.2.1)
    (shdP_P0in tag Rp embDigest embFold bInRow)
    (shdU1_P0out tag Rp wDigest bOutRow)
    _ _
    (shdP_hNin tag Rp embDigest embFold bInRow)
    (shdU1_hNout tag Rp wDigest bOutRow)
    (shdP_hN64I tag Rp embDigest embFold bInRow)
    (shdU1_hN64O tag Rp wDigest bOutRow)
    (shdP_hPin tag Rp embDigest embFold bInRow)
    (shdU1_hPout tag Rp wDigest bOutRow)
    shdP_eI shdP_eO _ _
    ⟨by rw [hin_S]; norm_num, by rw [hout_S]; norm_num⟩
    ⟨by show 12 ≤ 12; omega, fun _ => by show 12 ≤ 12; omega⟩
    (hCsIO_w16 U hU hbij tag (shdU1_le64_of_le20 hL20) key domain hs hL
      (shdP_incV tag Rp embDigest embFold bInRow) (shdU1_outcV tag Rp wDigest bOutRow)
      6 _ _ _ _ (le_refl 8) (shdP_hwO tag Rp embDigest embFold bInRow) (shdU1_hwB tag Rp wDigest bOutRow))
    (shd_hLuStg_w16 U tag (shdU1_le64_of_le20 hL20) _ Rp.inp hV (shdP_incPub Rp embDigest embFold)
      (shdEpad Rp.inp) (shdP_outcPub Rp wDigest) _ _ _)

/-- Stage `0` (IN-C) of `shdU1_RkD_inst` has empty `r1`, `h0`, and `h1` squeeze lists. -/
theorem shdU1_RkD_inst_nil0 {Hdr K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :
    let D := shdU1_RkD_inst U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold bInRow
      wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
    D.r1 0 = [] ∧ D.h0 0 = [] ∧ D.h1 0 = [] := by
  dsimp only
  unfold shdU1_RkD_inst
  rw [shdU1_RkD_eq_ebData]
  let Rn := shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
  let Vi := shdP_incV tag Rp embDigest embFold bInRow
  let F := shdU1_outcV tag Rp wDigest bOutRow
  let Iin := shdP_Iin (Hdr := Hdr) Lq hL20 tag Rp embDigest embFold bInRow
  let Oout := shdU1_Oout (Hdr := Hdr) Lq hL20 tag Rp wDigest bOutRow
  let bp := shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp
  let pXk := shdU1_bndPcs (St := ClsStmt Hdr) tag 38
  have h0 := shdU1_hb0 U hbij tag shieldDPos0 Lq (shdU1_le64_of_le20 hL20) hL20 key domain hs hL 26 shdU1_zero_lt_26
    Rn.pf (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    Vi F Vi.lay.logupSumClaim (F 0).lay.logupSumClaim
    (rcIncPart Vi 256 256) (rcOutcPart (F 0) 256 280 1)
    15 8 14 Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
    Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
    (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
    (fun j => (pXk j).rows)
    (shdP_P0in tag Rp embDigest embFold bInRow) (shdU1_P0out tag Rp wDigest bOutRow)
    (csIOI_w16 U tag (shdU1_le64_of_le20 hL20) key domain hs hL 6 (pXk 0).rows (Rn.pf.off 0 + 2))
    (csIOO_w16 U tag (shdU1_le64_of_le20 hL20) Oout.pX.rows (Rn.pf.off 26 + 2))
    shdP_eI shdP_eO
    (shd_ΛIW16 U tag (shdU1_le64_of_le20 hL20) Rp.inp (shdP_incPub Rp embDigest embFold) (shdEpad Rp.inp)
      (Rn.pf.off 0 + 2) (Rn.pf.off 0 + 5))
    (shd_ΛO U tag (shdU1_le64_of_le20 hL20) (shdP_outcPub Rp wDigest) (Rn.pf.off 27 + 2))
  exact ⟨h0.hr1, h0.hh0, h0.hh1⟩

/-- Stage `27` (OUT-C) of `shdU1_RkD_inst` has empty `r1`, `h0`, and `h1` squeeze lists. -/
theorem shdU1_RkD_inst_nil27 {Hdr K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :
    let D := shdU1_RkD_inst U hbij Lq hL20 tag key domain hs hL hw hhdrFit preA preB Rp hR embDigest embFold bInRow
      wDigest bOutRow ioIn ioOut checkOpening check0 paths digest bndCheck
    D.r1 27 = [] ∧ D.h0 27 = [] ∧ D.h1 27 = [] := by
  dsimp only
  unfold shdU1_RkD_inst
  rw [shdU1_RkD_eq_ebData]
  dsimp only [ebData, rkData]
  rw [show (27 : ℕ) = 26 + 1 from rfl, rxPs_out]
  let Rn := shdU1_rtRun Lq hL20 tag key domain hw hhdrFit preA preB Rp embDigest embFold bInRow wDigest bOutRow
    ioIn ioOut checkOpening check0 paths digest bndCheck
  let Vi := shdP_incV tag Rp embDigest embFold bInRow
  let F := shdU1_outcV tag Rp wDigest bOutRow
  let Iin := shdP_Iin (Hdr := Hdr) Lq hL20 tag Rp embDigest embFold bInRow
  let Oout := shdU1_Oout (Hdr := Hdr) Lq hL20 tag Rp wDigest bOutRow
  let bp := shdU1_rtBlk Lq hL20 tag ioIn ioOut checkOpening Rp
  let pXk := shdU1_bndPcs (St := ClsStmt Hdr) tag 38
  have hL' := shdU1_hbL U hbij tag shieldDPos0 Lq (shdU1_le64_of_le20 hL20) hL20 key domain hs hL 26 shdU1_zero_lt_26
    Rn.pf (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) (shdU1_shieldRunAtD tag ioIn ioOut checkOpening Rp hR)
    Vi F Vi.lay.logupSumClaim (F 0).lay.logupSumClaim
    (rcIncPart Vi 256 256) (rcOutcPart (F 0) 256 280 1)
    15 8 14 Iin.pA.rows Iin.pH.rows Iin.pX.rows Iin.nA Iin.nH Iin.nIn Iin.nOut
    Oout.pA.rows Oout.pH.rows Oout.pX.rows Oout.nA Oout.nH Oout.nIn
    (fun j => (bp j).S) (fun j => (bp j).pA.rows) (fun j => (bp j).pH.rows)
    (fun j => (bp j).nA) (fun j => (bp j).nH) (fun j => (bp j).nIn) (fun j => (bp j).nOut)
    (fun j => (pXk j).rows)
    (shdP_P0in tag Rp embDigest embFold bInRow) (shdU1_P0out tag Rp wDigest bOutRow)
    (csIOI_w16 U tag (shdU1_le64_of_le20 hL20) key domain hs hL 6 (pXk 0).rows (Rn.pf.off 0 + 2))
    (csIOO_w16 U tag (shdU1_le64_of_le20 hL20) Oout.pX.rows (Rn.pf.off 26 + 2))
    shdP_eI shdP_eO
    (shd_ΛIW16 U tag (shdU1_le64_of_le20 hL20) Rp.inp (shdP_incPub Rp embDigest embFold) (shdEpad Rp.inp)
      (Rn.pf.off 0 + 2) (Rn.pf.off 0 + 5))
    (shd_ΛO U tag (shdU1_le64_of_le20 hL20) (shdP_outcPub Rp wDigest) (Rn.pf.off 27 + 2))
  exact ⟨hL'.hr1, hL'.hh0, hL'.hh1⟩

end ConcreteInstU1

end ZK60.ProtocolClassify
