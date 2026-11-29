/-
D63 Item (7), Wave 4C-part2 (`HonestShieldU1ZKProgView.lean`):
concrete two-level ZK view factorization for W16R2 Shieldstral-1.0-3B T128 (`export_u1`,
`shdU1_runFixedProg`, `ShdU1Coins`, `shdU1_L1Spec`, `shdP_L2Spec`, `w16r2Prm = ⟨14, 2, 280, 280⟩`):

1. **Pure `vf`-only opening counts (`shdU1_ks`, `shdU1_qs`), host coefficients (`shdU1_hc`),
   & 84-PCS Level-1 data (`shdU1_D1`)**:
   - Instantiates `TE` (`Q = 256` via `tePcsData_of_audit`), all 27 W16R2 boundaries `B_0..26`
     (`Q = 280` via `bndPcsData_of_audit_u1`), Stage `IN-C` `(A_0, H_0)` (`Q = 256` via
     `pcsAHData_of_audit` + `incU1_hdH_of_audit`), all 26 interior W16R2 blocks `(A_{k+1}, H_{k+1})`
     (`Q = 280` via `blkAHPcsData_of_audit_u1` + `blkU1_hdH_of_audit_at`), and Stage `OUT-C`
     `(A_27, H_27)` (`Q = 256` via `pcsAHData_of_audit` + `outcU1_hdH_of_audit`).
   - Proves unified claim-vector bridges (`shdU1_D1_hvec_te`, `shdU1_D1_hvec_bnd`,
     `shdU1_D1_hvec_incA/H`, `shdU1_D1_hvec_blkA/H`, `shdU1_D1_hvec_outcA/H`).
2. **Concrete 28-segment Level-2 data (`shdU1_D2`)**:
   - Instantiates `ShdSegL2Data GF shdP_K ... (shdP_L2Spec s) (shdU1_qs vf s)` for Stage `IN-C`
     (`s = 0`), all 26 interior W16R2 blocks (`1 ≤ s ≤ 26`), and Stage `OUT-C` (`s = 27`),
     discharging all slot degree, standalone/host sum, terminal-view (`hterm`), and `M`-table
     `hW` / `hlay` obligations via `incU1Slot_arith`, `blkU1Slot_arith`, `blkU1_acc_fs_eq_codeFuns`,
     `blkU1Slot_host_cubeSum_eq_shdSegHosts`, `outcU1Slot_arith`, and `segMOpenPub*`.
3. **Pure-view receipt reconstruction (`shdU1_Rc`) & exact byte-level equality (`shdU1_hout`)**:
   - Proves `shdU1_hout` (`PProg.outOf (shdU1_runFixedProg ... y.1 c) v = shdU1_Rc ... (D1.view, D2.view)`),
     plus `shdU1_hout_of_active`, `shdU1_hout_of_not_refused`, and the complete `ShdU1ZKProgWitness`
     lift `shdU1_zkProgWitness_of_count`.

Only standard Lean/Mathlib foundations (`propext`, `Classical.choice`, `Quot.sound`); all proofs complete.
-/
import ZK60Formal.HonestShieldZKProgInst
import ZK60Formal.HonestShieldU1ZKProgSegExt

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.Hiding
open ZK60.ZKW16 ZK60.ZKLinks ZK60.ZKHonest ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestRun ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP ZK60.TokenRun
open ZK60.HonestShield
open ZK60.Circuit (gP GF)
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifyArithP classifySpecP)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Block (BlockPublic)
open ZK60.Exec.Block (BlockParams Cm Hist Acc SlotDef SlotProof SlotRec SlotKind Segment SegGeom Tab)
open ZK60.Exec.Slot.W16R2 (Kind kindOf hostsOf nSlots)


/-! ## 1. Pure `vf`-Only Bases, Opening Counts (`shdU1_ks`, `shdU1_qs`), Host Coeffs (`shdU1_hc`), & Cast Helpers -/

section BasesAndCastsU1

/-- Direct rewrite from `idxOf w16r2Prm.nn w16r2Prm.nQ ((List.range 70).map ...)` to `idxsOfU1`. -/
theorem idxsOfU1_w16r2Prm_70 (vf : ℕ → Dig) (base : ℕ) :
    idxOf w16r2Prm.nn w16r2Prm.nQ ((List.range 70).map (fun j => vf (base + j))) = idxsOfU1 vf base :=
  idxsOfU1_w16r2Prm vf base

attribute [local irreducible] shdU1BlkBase shdU1OutcBase blkSegFixedU1Len outcSegFixedU1Len incSegFixedU1Len
  levelsOfV posTagOfV idxsOfU1

/-- Named pure-`vf` base indices for all opening audits and `M`-openings across all 28 W16R2 segments. -/
def incU1SlBase : ℕ := 4104 + 65535 + 5 + 32767 + 3 + 8191 + 1 + 15 + 32767 + 3
def incU1MoBase : ℕ := incU1SlBase + 167
def incU1AoBase : ℕ := incU1MoBase + 77
def incU1HoBase : ℕ := incU1AoBase + 112
def incU1EoBase : ℕ := incU1HoBase + 149

def blkU1SlBase (k : Fin 26) : ℕ := shdU1BlkBase k + 65535 + 5 + 65535 + 3 + 8191 + 1 + 3 + 65535 + 3
def blkU1MoBase (k : Fin 26) : ℕ := blkU1SlBase k + 1258
def blkU1AoBase (k : Fin 26) : ℕ := blkU1MoBase k + 115
def blkU1HoBase (k : Fin 26) : ℕ := blkU1AoBase k + 2722
def blkU1BoBase (k : Fin 26) : ℕ := blkU1HoBase k + 2731

def outcU1SlBase : ℕ := shdU1OutcBase + 2 + 32767 + 3 + 8191 + 1 + 2 + 32767 + 3
def outcU1MoBase : ℕ := outcU1SlBase + 290
def outcU1AoBase : ℕ := outcU1MoBase + 85
def outcU1HoBase : ℕ := outcU1AoBase + 186
def outcU1BoBase : ℕ := outcU1HoBase + 118

/-- Pure `vf`-only deduplicated column opening counts across all 84 W16R2 PCS tables. -/
noncomputable def shdU1_ks (vf : ℕ → Dig) : ShdL1OpenK where
  te := (nodupCols (idxsOf 11 vf (incU1EoBase + 9))).length
  bnd k :=
    if h : k.val < 26 then (nodupCols (idxsOfU1 vf (blkU1BoBase ⟨k.val, h⟩ + 43))).length
    else (nodupCols (idxsOfU1 vf (outcU1BoBase + 43))).length
  kA s :=
    if h0 : s.val = 0 then (nodupCols (idxsOf 14 vf (incU1AoBase + 48))).length
    else if h27 : s.val = 27 then (nodupCols (idxsOf 14 vf (outcU1AoBase + 122))).length
    else (nodupCols (idxsOfU1 vf (blkU1AoBase ⟨s.val - 1, by omega⟩ + 2652))).length
  kH s :=
    if h0 : s.val = 0 then (nodupCols (idxsOf 14 vf (incU1HoBase + 85))).length
    else if h27 : s.val = 27 then (nodupCols (idxsOf 14 vf (outcU1HoBase + 54))).length
    else (nodupCols (idxsOfU1 vf (blkU1HoBase ⟨s.val - 1, by omega⟩ + 2661))).length

/-- Pure `vf`-only deduplicated column opening counts across all 28 W16R2 `M` tables. -/
noncomputable def shdU1_qs (vf : ℕ → Dig) (s : Fin 28) : ℕ :=
  if h0 : s.val = 0 then (nodupCols (idxsOf 12 vf (incU1MoBase + 13))).length
  else if h27 : s.val = 27 then (nodupCols (idxsOf 12 vf (outcU1MoBase + 21))).length
  else (nodupCols (idxsOf 12 vf (blkU1MoBase ⟨s.val - 1, by omega⟩ + 51))).length

private theorem shdU1_ks_te (vf : ℕ → Dig) :
    (shdU1_ks vf).te = (nodupCols (idxsOf 11 vf (incU1EoBase + 9))).length := rfl

private theorem shdU1_ks_bnd_blk (vf : ℕ → Dig) (k : Fin 26) :
    (shdU1_ks vf).bnd ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = (nodupCols (idxsOfU1 vf (blkU1BoBase k + 43))).length := by
  unfold shdU1_ks; dsimp only; exact dite_eq_left k.isLt

private theorem shdU1_ks_bnd_outc (vf : ℕ → Dig) :
    (shdU1_ks vf).bnd ⟨26, by decide⟩ = (nodupCols (idxsOfU1 vf (outcU1BoBase + 43))).length := by
  unfold shdU1_ks; dsimp only; exact dite_eq_right (by decide : ¬ (26 < 26))

private theorem shdU1_ks_kA_zero (vf : ℕ → Dig) :
    (shdU1_ks vf).kA ⟨0, by decide⟩ = (nodupCols (idxsOf 14 vf (incU1AoBase + 48))).length := by
  unfold shdU1_ks; dsimp only; exact dite_eq_left rfl

private theorem shdU1_ks_kH_zero (vf : ℕ → Dig) :
    (shdU1_ks vf).kH ⟨0, by decide⟩ = (nodupCols (idxsOf 14 vf (incU1HoBase + 85))).length := by
  unfold shdU1_ks; dsimp only; exact dite_eq_left rfl

private theorem shdU1_ks_kA_outc (vf : ℕ → Dig) :
    (shdU1_ks vf).kA ⟨27, by decide⟩ = (nodupCols (idxsOf 14 vf (outcU1AoBase + 122))).length := by
  unfold shdU1_ks; dsimp only; rw [dite_eq_right (by decide), dite_eq_left rfl]

private theorem shdU1_ks_kH_outc (vf : ℕ → Dig) :
    (shdU1_ks vf).kH ⟨27, by decide⟩ = (nodupCols (idxsOf 14 vf (outcU1HoBase + 54))).length := by
  unfold shdU1_ks; dsimp only; rw [dite_eq_right (by decide), dite_eq_left rfl]

private theorem shdU1_ks_kA_blk (vf : ℕ → Dig) (k : Fin 26) :
    (shdU1_ks vf).kA ⟨k.val + 1, by omega⟩ = (nodupCols (idxsOfU1 vf (blkU1AoBase k + 2652))).length := by
  unfold shdU1_ks; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  exact congrArg (fun j : Fin 26 => (nodupCols (idxsOfU1 vf (blkU1AoBase j + 2652))).length)
    (Fin.ext (Nat.add_sub_cancel k.val 1))

private theorem shdU1_ks_kH_blk (vf : ℕ → Dig) (k : Fin 26) :
    (shdU1_ks vf).kH ⟨k.val + 1, by omega⟩ = (nodupCols (idxsOfU1 vf (blkU1HoBase k + 2661))).length := by
  unfold shdU1_ks; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  exact congrArg (fun j : Fin 26 => (nodupCols (idxsOfU1 vf (blkU1HoBase j + 2661))).length)
    (Fin.ext (Nat.add_sub_cancel k.val 1))

private theorem shdU1_qs_zero (vf : ℕ → Dig) :
    shdU1_qs vf ⟨0, by decide⟩ = (nodupCols (idxsOf 12 vf (incU1MoBase + 13))).length := by
  unfold shdU1_qs; dsimp only; exact dite_eq_left rfl

private theorem shdU1_qs_outc (vf : ℕ → Dig) :
    shdU1_qs vf ⟨27, by decide⟩ = (nodupCols (idxsOf 12 vf (outcU1MoBase + 21))).length := by
  unfold shdU1_qs; dsimp only; rw [dite_eq_right (by decide), dite_eq_left rfl]

private theorem shdU1_qs_blk (vf : ℕ → Dig) (k : Fin 26) :
    shdU1_qs vf ⟨k.val + 1, by omega⟩ = (nodupCols (idxsOf 12 vf (blkU1MoBase k + 51))).length := by
  unfold shdU1_qs; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  exact congrArg (fun j : Fin 26 => (nodupCols (idxsOf 12 vf (blkU1MoBase j + 51))).length)
    (Fin.ext (Nat.add_sub_cancel k.val 1))

private theorem shdSegKind_inc_u1 (t : Fin (shdSegNS ⟨0, by decide⟩)) :
    shdSegKind ⟨0, by decide⟩ t = incKind t := by
  unfold shdSegKind; rw [dite_eq_left rfl]; rfl

private theorem shdSegKind_outc_u1 (t : Fin (shdSegNS ⟨27, by decide⟩)) :
    shdSegKind ⟨27, by decide⟩ t = outcKind t := by
  unfold shdSegKind; rw [dite_eq_right (by decide), dite_eq_left rfl]; rfl

private theorem shdSegHosts_outc_u1 (hc : ShdHostCoeffs shdP_K) (t : Fin (shdSegNS ⟨27, by decide⟩)) :
    shdSegHosts hc ⟨27, by decide⟩ t = outcHosts hc.νOut₂ hc.νOut₄ t := by
  unfold shdSegHosts; rw [dite_eq_right (by decide), dite_eq_left rfl]
  exact List.map_id _

private def shdSegL2DataCastU1 {Dt C V : Type} {view : Dt → C → V} {ns : ℕ}
    {kind : Fin ns → Kind} {hosts : Fin ns → List (Fin ns × shdP_K)}
    {S : SegL2Spec ns} {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (D : ShdSegL2Data GF shdP_K Dt C V view kind hosts shdP_U (7 : GF) S q₁) :
    ShdSegL2Data GF shdP_K Dt C V view kind hosts shdP_U (7 : GF) S q₂ := by
  subst hq; exact D

private theorem shdSegL2DataCastU1_view_fst {Dt C V : Type} {view : Dt → C → V} {ns : ℕ}
    {kind : Fin ns → Kind} {hosts : Fin ns → List (Fin ns × shdP_K)}
    {S : SegL2Spec ns} {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (D : ShdSegL2Data GF shdP_K Dt C V view kind hosts shdP_U (7 : GF) S q₁)
    (y : Dt) (c1 : C) (c2 : SegL2Coins GF shdP_K S) :
    ((shdSegL2DataCastU1 hq D).view y c1 c2).1.1 = (D.view y c1 c2).1.1 := by
  subst hq; rfl

private theorem shdSegL2DataCastU1_view_mOpen {Dt C V : Type} {view : Dt → C → V} {ns : ℕ}
    {kind : Fin ns → Kind} {hosts : Fin ns → List (Fin ns × shdP_K)}
    {S : SegL2Spec ns} {q₁ q₂ : ℕ} (hq : q₁ = q₂) (hq' : q₂ = q₁)
    (D : ShdSegL2Data GF shdP_K Dt C V view kind hosts shdP_U (7 : GF) S q₁)
    (y : Dt) (c1 : C) (c2 : SegL2Coins GF shdP_K S) :
    (hq' ▸ ((shdSegL2DataCastU1 hq D).view y c1 c2).1.2) = (D.view y c1 c2).1.2 := by
  subst hq; cases hq'; rfl

private theorem shdSegL2DataCastU1_view_snd {Dt C V : Type} {view : Dt → C → V} {ns : ℕ}
    {kind : Fin ns → Kind} {hosts : Fin ns → List (Fin ns × shdP_K)}
    {S : SegL2Spec ns} {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (D : ShdSegL2Data GF shdP_K Dt C V view kind hosts shdP_U (7 : GF) S q₁)
    (y : Dt) (c1 : C) (c2 : SegL2Coins GF shdP_K S) :
    ((shdSegL2DataCastU1 hq D).view y c1 c2).2 = (D.view y c1 c2).2 := by
  subst hq; rfl

private theorem rowAt_mkStdSpec_inl {d lr m₀ g : ℕ}
    (v : Hiding.Row shdP_K (mkStdSpec d lr m₀ g).n (mkStdSpec d lr m₀ g).Q) (col : Fin (2 ^ d)) :
    rowAt v col.val = v (.inl col) := by
  unfold rowAt; exact dite_eq_left col.isLt

private theorem rowAt_mkStdSpecQ_inl {d lr Q m₀ g : ℕ}
    (v : Hiding.Row shdP_K (mkStdSpecQ d lr Q m₀ g).n (mkStdSpecQ d lr Q m₀ g).Q) (col : Fin (2 ^ d)) :
    rowAt v col.val = v (.inl col) := by
  unfold rowAt; exact dite_eq_left col.isLt

private theorem rowAt_teSpec_inl
    (v : Hiding.Row shdP_K shdP_teSpec.n shdP_teSpec.Q) (col : Fin (2 ^ 8)) :
    rowAt v col.val = v (.inl col) := by
  unfold rowAt; exact dite_eq_left col.isLt

private theorem pcsAHViewCast_claimA {S : PcsAHSpec} {kA₁ kA₂ kH₁ kH₂ : ℕ}
    (hA : kA₁ = kA₂) (hH : kH₁ = kH₂) (v : PcsAHView GF shdP_K S kA₁ kH₁) :
    (pcsAHViewCast rfl hA hH v).1.1.1 = v.1.1.1 := by
  subst hA; subst hH; rfl

private theorem hClaimVecOfView_pcsAHCast (logN lr dA gA dH gH : ℕ) {kA₁ kA₂ kH₁ kH₂ : ℕ}
    (hA : kA₁ = kA₂) (hH : kH₁ = kH₂)
    (clH : List Block.ZClaim) (hLenH : clH.length = gH + 1) (permH : Fin gH ≃ Fin gH)
    (v : PcsAHView GF shdP_K ⟨mkStdSpec logN lr dA gA, mkStdSpec logN lr dH gH⟩ kA₁ kH₁)
    (i : Fin clH.length) :
    hClaimVecOfView clH hLenH permH (pcsAHViewCast rfl hA hH v).1.2 i
      = hClaimVecOfView clH hLenH permH v.1.2 i := by
  subst hA; subst hH; rfl

private theorem hClaimVecOfViewQ_pcsAHCast (logN lr Q dA gA dH gH : ℕ) {kA₁ kA₂ kH₁ kH₂ : ℕ}
    (hA : kA₁ = kA₂) (hH : kH₁ = kH₂)
    (clH : List Block.ZClaim) (hLenH : clH.length = gH + 1) (permH : Fin gH ≃ Fin gH)
    (v : PcsAHView GF shdP_K ⟨mkStdSpecQ logN lr Q dA gA, mkStdSpecQ logN lr Q dH gH⟩ kA₁ kH₁)
    (i : Fin clH.length) :
    hClaimVecOfViewQ clH hLenH permH (pcsAHViewCast rfl hA hH v).1.2 i
      = hClaimVecOfViewQ clH hLenH permH v.1.2 i := by
  subst hA; subst hH; rfl

private theorem shdU1_bndTableAt_cOfL1U1 (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x)
    (c : ShdU1Coins) (idx : Fin 27) :
    shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf (cOfL1U1 c.1)) (shdU1BlkRndOf (cOfL1U1 c.1)) x hx idx
      = shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x hx idx := by
  rcases idx with ⟨j, hj⟩
  cases j <;> rfl

private theorem pcsAHData_of_audit_view_A_u1 {Dt : Type} {logN lr dA gA dH gH : ℕ} {hkl : logN + lr ≤ 31}
    {idxsA : List ℕ} {hIdxsALen : idxsA.length = 256} {hIdxsALt : ∀ j ∈ idxsA, j < 2 ^ (logN + lr)}
    {clA : List Block.ZClaim}
    {haudA : auditClaims clA (2 ^ logN) (dA + 2 * gA + 2) (List.range' dA (2 * gA)) none (dA + 2 * gA) = .ok ()}
    {proxRA : List Fp2}
    {hDetA : (Exec.Block.det (proxRA.getD (dA + 2 * gA) Fp2.zero) (proxRA.getD (dA + 2 * gA + 1) Fp2.zero)).v ≠ 0}
    {datA : Dt → Fin dA → Fin (2 ^ logN) → GF}
    {idxsH : List ℕ} {hIdxsHLen : idxsH.length = 256} {hIdxsHLt : ∀ j ∈ idxsH, j < 2 ^ (logN + lr)}
    {clH : List Block.ZClaim} {hLenH : clH.length = gH + 1}
    {haudH : auditClaims clH (2 ^ logN) (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH))
      (some (dH, dH + 1)) (dH + 2 + 2 * gH) = .ok ()}
    {proxRH : List Fp2}
    {hDetH : (Exec.Block.det (proxRH.getD (dH + 2 + 2 * gH) Fp2.zero) (proxRH.getD (dH + 2 + 2 * gH + 1) Fp2.zero)).v ≠ 0}
    {datH : Dt → Fin dH → Fin (2 ^ logN) → GF}
    {hdH : ∀ y, ∑ col : Fin (2 ^ logN), ∑ i : Fin dH,
      (claimWeight logN clH[gH] i.val).toK shdP_U * algebraMap GF shdP_K (datH y i col) = 0}
    {y : Dt} {cAH : PcsAHCoins GF ⟨mkStdSpec logN lr dA gA, mkStdSpec logN lr dH gH⟩} :
    let D := pcsAHData_of_audit logN lr dA gA dH gH hkl idxsA hIdxsALen hIdxsALt clA haudA proxRA hDetA datA
      idxsH hIdxsHLen hIdxsHLt clH hLenH haudH proxRH hDetH datH hdH
    let DA := stdPcsData_of_audit logN lr dA gA hkl idxsA hIdxsALen hIdxsALt clA haudA proxRA hDetA datA
    ((D.view y cAH).1.1, (D.view y cAH).2.1) = DA.view y (cAH.1.1, cAH.2.1) := rfl

private theorem pcsAHData_of_audit_view_H_u1 {Dt : Type} {logN lr dA gA dH gH : ℕ} {hkl : logN + lr ≤ 31}
    {idxsA : List ℕ} {hIdxsALen : idxsA.length = 256} {hIdxsALt : ∀ j ∈ idxsA, j < 2 ^ (logN + lr)}
    {clA : List Block.ZClaim}
    {haudA : auditClaims clA (2 ^ logN) (dA + 2 * gA + 2) (List.range' dA (2 * gA)) none (dA + 2 * gA) = .ok ()}
    {proxRA : List Fp2}
    {hDetA : (Exec.Block.det (proxRA.getD (dA + 2 * gA) Fp2.zero) (proxRA.getD (dA + 2 * gA + 1) Fp2.zero)).v ≠ 0}
    {datA : Dt → Fin dA → Fin (2 ^ logN) → GF}
    {idxsH : List ℕ} {hIdxsHLen : idxsH.length = 256} {hIdxsHLt : ∀ j ∈ idxsH, j < 2 ^ (logN + lr)}
    {clH : List Block.ZClaim} {hLenH : clH.length = gH + 1}
    {haudH : auditClaims clH (2 ^ logN) (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH))
      (some (dH, dH + 1)) (dH + 2 + 2 * gH) = .ok ()}
    {proxRH : List Fp2}
    {hDetH : (Exec.Block.det (proxRH.getD (dH + 2 + 2 * gH) Fp2.zero) (proxRH.getD (dH + 2 + 2 * gH + 1) Fp2.zero)).v ≠ 0}
    {datH : Dt → Fin dH → Fin (2 ^ logN) → GF}
    {hdH : ∀ y, ∑ col : Fin (2 ^ logN), ∑ i : Fin dH,
      (claimWeight logN clH[gH] i.val).toK shdP_U * algebraMap GF shdP_K (datH y i col) = 0}
    {y : Dt} {cAH : PcsAHCoins GF ⟨mkStdSpec logN lr dA gA, mkStdSpec logN lr dH gH⟩} :
    let D := pcsAHData_of_audit logN lr dA gA dH gH hkl idxsA hIdxsALen hIdxsALt clA haudA proxRA hDetA datA
      idxsH hIdxsHLen hIdxsHLt clH hLenH haudH proxRH hDetH datH hdH
    let permH := hAuditPerm logN dH gH clH hLenH haudH
    let ωH : Hiding.WeightsH shdP_K (Fin dH) (Fin gH) :=
      { sD := fun j => (claimWeight logN clH[gH] j.val).toK shdP_U
        sa := (claimWeight logN clH[gH] dH).toK shdP_U
        sb := (claimWeight logN clH[gH] (dH + 1)).toK shdP_U
        wD := fun p j => (claimWeight logN clH[(permH p).val] j.val).toK shdP_U
        wU := fun p b => (claimWeight logN clH[(permH p).val] (if b then dH else dH + 1)).toK shdP_U
        a := fun p => (claimWeight logN clH[(permH p).val] (dH + 2 + 2 * p.val)).toK shdP_U
        b := fun p => (claimWeight logN clH[(permH p).val] (dH + 2 + 2 * p.val + 1)).toK shdP_U
        pD := fun j => (proxRH.getD j.val Fp2.zero).toK shdP_U
        pU := fun b => (proxRH.getD (if b then dH else dH + 1) Fp2.zero).toK shdP_U
        pG := fun gs => (proxRH.getD (dH + 2 + 2 * gs.1.val + if gs.2 then 0 else 1) Fp2.zero).toK shdP_U
        pa := (proxRH.getD (dH + 2 + 2 * gH) Fp2.zero).toK shdP_U
        pb := (proxRH.getD (dH + 2 + 2 * gH + 1) Fp2.zero).toK shdP_U }
    (D.view y cAH).1.2 = Hiding.openingViewH (pcsEvalMat logN lr hkl (dedupIdx idxsH hIdxsHLt)) shdP_zsGen ωH (datH y) cAH.1.2 := rfl

/-- Pure `(verdict, vf)`-only W16R2 host-slot coefficients extracted from `FRef`. -/
noncomputable def shdU1_hc {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) : ShdHostCoeffs shdP_K where
  νBlk k t u := ((((FRef.blkT k).dfs t).hosted.find? (fun p => p.1 == u)).map (fun p => p.2.toK shdP_U)).getD 0
  νOut₂ := ((FRef.outcT.recs[2]'(by rw [FRef.outcT.recs_len]; omega)).draws.getD 5 Fp2.zero).toK shdP_U
  νOut₄ := ((FRef.outcT.recs[4]'(by rw [FRef.outcT.recs_len]; omega)).draws.getD 14 Fp2.zero).toK shdP_U

/-- Extract the unique `TE` claim `c0` and its `hab` linear independence from an active `IncSegTraceU1`. -/
theorem incTeClaimU1_of_trace {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (x : shieldS0.Tok → ℕ) (c : ShdU1Coins) (vf : ℕ → Dig)
    (T : IncSegTraceU1 (Hdr := Hdr) tag Rp embDigest bInRow x c vf) :
    ∃ c0 : Block.ZClaim, T.acc.claims.inp = [c0]
      ∧ tokenEpHdrOk [c0] 1 256 = true
      ∧ LinearIndependent GF ![(claimWeight 8 c0 1).toK shdP_U, (claimWeight 8 c0 2).toK shdP_U] := by
  have hhdr := T.hhdrE
  cases hcl : T.acc.claims.inp with
  | nil => rw [hcl] at hhdr; cases hhdr
  | cons c0 rest =>
    cases rest with
    | cons _ _ => rw [hcl] at hhdr; cases hhdr
    | nil =>
      rw [hcl] at hhdr
      refine ⟨c0, rfl, hhdr, ?_⟩
      have hs0 := T.slot_spec ⟨0, by decide⟩
      dsimp only at hs0
      set V := shdVi tag Rp embDigest bInRow
      set P := V.bp (incCtx V.pub T.ch)
      set dr0 := (List.range (P.draws 0)).map (fun k => challengeFp2Of (vf (incU1SlBase + slotsFixedLen P 0 0 + k)))
      have hdef0 : incDefIO (shdP_incPub Rp embDigest (embFoldL Rp.inp)) (shdP_incGeo bInRow) dr0 = .ok (T.dfs ⟨0, by decide⟩) :=
        hs0.2.1
      have hok := incDefIO_ok (shdP_incPub Rp embDigest (embFoldL Rp.inp)) (shdP_incGeo bInRow) dr0
      dsimp only at hok
      have hdfEq : T.dfs ⟨0, by decide⟩ = _ := Except.ok.inj (hdef0.symm.trans hok)
      have hmemP : Tab.priv ⟨.inp, [(0, Fp2.one)], clog2 (shdP_incPub Rp embDigest (embFoldL Rp.inp)).inEpWords,
          rhoC 0 (clog2 (shdP_incPub Rp embDigest (embFoldL Rp.inp)).inEpWords), 1, 0⟩
          ∈ (T.dfs ⟨0, by decide⟩).tabs := by
        rw [hdfEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hclMem := hs0.2.2.2.2.2.2 _ hmemP
      dsimp only at hclMem
      rw [hcl] at hclMem
      obtain ⟨z, hz, hzParts⟩ := hclMem
      have hzc : z = c0 := List.mem_singleton.mp hz
      rw [hzc] at hzParts
      exact inc_te_hab tag Rp embDigest bInRow T.ch dr0 _ _ (T.dfs ⟨0, by decide⟩) c0 hdef0 hzParts hhdr

/-- Uniform `Fin 27` reference boundary claim list (`B_0..25` from `blkT k`, `B_26` from `outcT`). -/
noncomputable def shdU1_clB {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) (idx : Fin 27) : List Block.ZClaim :=
  if h : idx.val < 26 then
    (FRef.crAt idx).pending ++ (FRef.blkT ⟨idx.val, h⟩).acc.claims.inp
  else
    (FRef.crAt ⟨26, by decide⟩).pending ++ FRef.outcT.acc.claims.inp

/-- Uniform `Fin 27` boundary `auditClaims = .ok ()` proof across `B_0..26`. -/
theorem shdU1_haudB {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) (idx : Fin 27) :
    auditClaims (shdU1_clB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef idx)
      (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok () := by
  unfold shdU1_clB
  split_ifs with h
  · exact (FRef.blkT ⟨idx.val, h⟩).haudB
  · exact FRef.outcT.haudB

end BasesAndCastsU1


/-! ## 2. Concrete 84-PCS Level-1 Data (`shdU1_D1`), View Projections, & Claim-Vector Bridges -/

section Level1DataU1

attribute [local irreducible] shdU1BlkBase shdU1OutcBase blkSegFixedU1Len outcSegFixedU1Len incSegFixedU1Len
  levelsOfV posTagOfV idxsOfU1

/-- Concrete W16R2 Level-1 `PcsStdData` for `TE` (`Q = 256`, depth `11`). -/
noncomputable def shdU1_D1_te {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) :
    PcsStdData GF shdP_K (AdmAt Rp verdict) shdP_teSpec (shdU1_ks vf).te :=
  let hc0 := incTeClaimU1_of_trace tag Rp embDigest bInRow _ default vf FRef.incT
  pcsStdDataCast (shdU1_ks_te vf).symm
    (tePcsData_of_audit (idxsOf 11 vf (incU1EoBase + 9)) (idxsOf_length 11 vf _) (idxsOf_lt 11 vf _)
      hc0.choose hc0.choose_spec.2.2
      ((List.range 6).map fun j => challengeFp2Of (vf (incU1EoBase + 1 + j)))
      FRef.incT.hDetE (fun y => teDatOf y.1.1))

/-- Concrete W16R2 Level-1 `PcsStdData` for boundary `k : Fin 27` (`Q = 280`, depth `15`). -/
noncomputable def shdU1_D1_bnd {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) (k : Fin 27) :
    PcsStdData GF shdP_K (AdmAt Rp verdict) shdU1_bndSpec ((shdU1_ks vf).bnd k) :=
  if h : k.val < 26 then
    have hks : (shdU1_ks vf).bnd k = (nodupCols (idxsOfU1 vf (blkU1BoBase ⟨k.val, h⟩ + 43))).length := by
      unfold shdU1_ks; dsimp only; exact dite_eq_left h
    pcsStdDataCast hks.symm
      (bndPcsData_of_audit_u1
        (idxsOfU1 vf (blkU1BoBase ⟨k.val, h⟩ + 43)) (idxsOfU1_length vf _) (idxsOfU1_lt vf _)
        ((FRef.crAt ⟨k.val, Nat.lt_succ_of_lt h⟩).pending ++ (FRef.blkT ⟨k.val, h⟩).acc.claims.inp)
        (FRef.blkT ⟨k.val, h⟩).haudB
        ((List.range 38).map fun j => challengeFp2Of (vf (blkU1BoBase ⟨k.val, h⟩ + 2 + j)))
        (FRef.blkT ⟨k.val, h⟩).hDetB
        (fun y => bndU1DatAt Rp hR hweights hinPub k y.1))
  else
    have hks : (shdU1_ks vf).bnd k = (nodupCols (idxsOfU1 vf (outcU1BoBase + 43))).length := by
      unfold shdU1_ks; dsimp only; exact dite_eq_right h
    pcsStdDataCast hks.symm
      (bndPcsData_of_audit_u1
        (idxsOfU1 vf (outcU1BoBase + 43)) (idxsOfU1_length vf _) (idxsOfU1_lt vf _)
        ((FRef.crAt ⟨26, by omega⟩).pending ++ FRef.outcT.acc.claims.inp)
        FRef.outcT.haudB
        ((List.range 38).map fun j => challengeFp2Of (vf (outcU1BoBase + 2 + j)))
        FRef.outcT.hDetB
        (fun y => bndU1DatAt Rp hR hweights hinPub k y.1))

/-- Concrete W16R2 Level-1 `PcsAHData` for Stage `IN-C` (`s = 0`, `Q = 256`, depth `14`). -/
noncomputable def shdU1_D1_ah_inc {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) :
    PcsAHData GF shdP_K (AdmAt Rp verdict) ⟨shdP_incASpec, shdP_incHSpec⟩
      (nodupCols (idxsOf 14 vf (incU1AoBase + 48))).length (nodupCols (idxsOf 14 vf (incU1HoBase + 85))).length :=
  let clH := FRef.incT.acc.claims.h ++ [(shdVi tag Rp embDigest bInRow).lay.logupSumClaim]
  pcsAHData_of_audit 12 2 33 3 66 3 (by norm_num)
    (idxsOf 14 vf (incU1AoBase + 48)) (idxsOf_length 14 vf _) (idxsOf_lt 14 vf _)
    FRef.incT.acc.claims.a FRef.incT.haudA
    ((List.range 41).map fun j => challengeFp2Of (vf (incU1AoBase + 3 + j)))
    FRef.incT.hDetA (fun y => incADat y.1.1)
    (idxsOf 14 vf (incU1HoBase + 85)) (idxsOf_length 14 vf _) (idxsOf_lt 14 vf _)
    clH FRef.incT.hLenH FRef.incT.haudH
    ((List.range 76).map fun j => challengeFp2Of (vf (incU1HoBase + 4 + j)))
    FRef.incT.hDetH (fun y => incHDat Rp embDigest FRef.incT.ch y.1.1)
    (fun y => incU1_hdH_of_audit tag Rp embDigest bInRow FRef.incT.ch y.1.1 (adm_tok_lt y.1.2) hV131072
      FRef.incT.acc.claims.h FRef.incT.hLenH FRef.incT.haudH)

/-- Concrete W16R2 Level-1 `PcsAHData` for interior block `k : Fin 26` (`s = k + 1`, `Q = 280`, depth `15`). -/
noncomputable def shdU1_D1_ah_blk {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) (k : Fin 26) :
    PcsAHData GF shdP_K (AdmAt Rp verdict) ⟨shdU1_blkASpec, shdU1_blkHSpec⟩
      (nodupCols (idxsOfU1 vf (blkU1AoBase k + 2652))).length (nodupCols (idxsOfU1 vf (blkU1HoBase k + 2661))).length :=
  let P := shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val
  let clH := (FRef.blkT k).acc.claims.h ++ [P.logupSumClaim]
  blkAHPcsData_of_audit_u1
    (idxsOfU1 vf (blkU1AoBase k + 2652)) (idxsOfU1_length vf _) (idxsOfU1_lt vf _)
    (FRef.blkT k).acc.claims.a (FRef.blkT k).haudA
    ((List.range 2504).map fun j => challengeFp2Of (vf (blkU1AoBase k + 111 + j)))
    (FRef.blkT k).hDetA (fun y => blkU1ADat Rp hR hweights hinPub k y.1)
    (idxsOfU1 vf (blkU1HoBase k + 2661)) (idxsOfU1_length vf _) (idxsOfU1_lt vf _)
    clH (FRef.blkT k).hLenH (FRef.blkT k).haudH
    ((List.range 2606).map fun j => challengeFp2Of (vf (blkU1HoBase k + 45 + j)))
    (FRef.blkT k).hDetH (fun y => blkU1HDat Rp hR hweights hinPub k (FRef.blkT k).bga y.1)
    (fun y => blkU1_hdH_of_audit_at tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR hweights hinPub
      k (FRef.blkT k).bga y.1 (FRef.blkT k).acc.claims.h (FRef.blkT k).hLenH (FRef.blkT k).haudH)

/-- Concrete W16R2 Level-1 `PcsAHData` for Stage `OUT-C` (`s = 27`, `Q = 256`, depth `14`). -/
noncomputable def shdU1_D1_ah_outc {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) :
    PcsAHData GF shdP_K (AdmAt Rp verdict) ⟨shdP_outcASpec, shdP_outcHSpec⟩
      (nodupCols (idxsOf 14 vf (outcU1AoBase + 122))).length (nodupCols (idxsOf 14 vf (outcU1HoBase + 54))).length :=
  let vRef := (classifySpecP Rp (refInput Rp hne verdict).1).getD 0
  let clH := FRef.outcT.acc.claims.h ++ [(shdU1Vo tag Rp wDigest bOutRow vRef).lay.logupSumClaim]
  pcsAHData_of_audit 12 2 16 29 16 9 (by norm_num)
    (idxsOf 14 vf (outcU1AoBase + 122)) (idxsOf_length 14 vf _) (idxsOf_lt 14 vf _)
    FRef.outcT.acc.claims.a FRef.outcT.haudA
    ((List.range 76).map fun j => challengeFp2Of (vf (outcU1AoBase + 29 + j)))
    FRef.outcT.hDetA (fun y => outcADat Rp houtPub y.1)
    (idxsOf 14 vf (outcU1HoBase + 54)) (idxsOf_length 14 vf _) (idxsOf_lt 14 vf _)
    clH FRef.outcT.hLenH FRef.outcT.haudH
    ((List.range 38).map fun j => challengeFp2Of (vf (outcU1HoBase + 10 + j)))
    FRef.outcT.hDetH (fun y => outcHDat Rp houtPub (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero) y.1)
    (fun y => outcU1_hdH_of_audit tag Rp houtPub wDigest bOutRow vRef
      (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero) y.1
      FRef.outcT.acc.claims.h FRef.outcT.hLenH FRef.outcT.haudH)

/-- **Complete W16R2 Level-1 `ShdL1Data` across all 84 PCS tables** (`TE`, `B_0..26`, `A_0..27`, `H_0..27`). -/
noncomputable def shdU1_D1 {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) :
    ShdL1Data GF shdP_K (AdmAt Rp verdict) shdU1_L1Spec (shdU1_ks vf) where
  te := shdU1_D1_te tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
  bnd := shdU1_D1_bnd tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
  ah s :=
    if h0 : s.val = 0 then
      pcsAHDataCast
        (by dsimp only [shdU1_L1Spec]; rw [ite_eq_left h0])
        (by unfold shdU1_ks; dsimp only; rw [dite_eq_left h0])
        (by unfold shdU1_ks; dsimp only; rw [dite_eq_left h0])
        (shdU1_D1_ah_inc tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef)
    else if h27 : s.val = 27 then
      pcsAHDataCast
        (by dsimp only [shdU1_L1Spec]; rw [ite_eq_right h0, ite_eq_left h27])
        (by unfold shdU1_ks; dsimp only; rw [dite_eq_right h0, dite_eq_left h27])
        (by unfold shdU1_ks; dsimp only; rw [dite_eq_right h0, dite_eq_left h27])
        (shdU1_D1_ah_outc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef)
    else
      let k : Fin 26 := ⟨s.val - 1, by omega⟩
      pcsAHDataCast
        (by dsimp only [shdU1_L1Spec]; rw [ite_eq_right h0, ite_eq_right h27])
        (by unfold shdU1_ks; dsimp only; rw [dite_eq_right h0, dite_eq_right h27])
        (by unfold shdU1_ks; dsimp only; rw [dite_eq_right h0, dite_eq_right h27])
        (shdU1_D1_ah_blk tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef k)

/-- Cast helpers projecting concrete `(A, H)` PCS views out of `ShdL1View GF shdP_K shdU1_L1Spec (shdU1_ks vf)`. -/
noncomputable def incU1AHViewOf (vf : ℕ → Dig) (v1 : ShdL1View GF shdP_K shdU1_L1Spec (shdU1_ks vf)) :
    PcsAHView GF shdP_K ⟨shdP_incASpec, shdP_incHSpec⟩
      (nodupCols (idxsOf 14 vf (incU1AoBase + 48))).length (nodupCols (idxsOf 14 vf (incU1HoBase + 85))).length :=
  pcsAHViewCast rfl (shdU1_ks_kA_zero vf) (shdU1_ks_kH_zero vf) (v1.2.2 ⟨0, by decide⟩)

noncomputable def blkU1AHViewOfK (vf : ℕ → Dig) (v1 : ShdL1View GF shdP_K shdU1_L1Spec (shdU1_ks vf)) (k : Fin 26) :
    PcsAHView GF shdP_K ⟨shdU1_blkASpec, shdU1_blkHSpec⟩
      (nodupCols (idxsOfU1 vf (blkU1AoBase k + 2652))).length (nodupCols (idxsOfU1 vf (blkU1HoBase k + 2661))).length :=
  pcsAHViewCast rfl (shdU1_ks_kA_blk vf k) (shdU1_ks_kH_blk vf k) (blkU1AHViewOf v1 k)

noncomputable def outcU1AHViewOf (vf : ℕ → Dig) (v1 : ShdL1View GF shdP_K shdU1_L1Spec (shdU1_ks vf)) :
    PcsAHView GF shdP_K ⟨shdP_outcASpec, shdP_outcHSpec⟩
      (nodupCols (idxsOf 14 vf (outcU1AoBase + 122))).length (nodupCols (idxsOf 14 vf (outcU1HoBase + 54))).length :=
  pcsAHViewCast rfl (shdU1_ks_kA_outc vf) (shdU1_ks_kH_outc vf) (v1.2.2 ⟨27, by decide⟩)

theorem shdU1_D1_view_te {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) :
    let hc0 := incTeClaimU1_of_trace tag Rp embDigest bInRow _ default vf FRef.incT
    (shdU1_ks_te vf ▸ ((shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1).1)
      = (tePcsData_of_audit (idxsOf 11 vf (incU1EoBase + 9)) (idxsOf_length 11 vf _) (idxsOf_lt 11 vf _)
          hc0.choose hc0.choose_spec.2.2
          ((List.range 6).map fun j => challengeFp2Of (vf (incU1EoBase + 1 + j)))
          FRef.incT.hDetE (fun y' : AdmAt Rp verdict => teDatOf y'.1.1)).view y c.1.1 := by
  delta ShdL1Data.view shdU1_D1 shdU1_D1_te; dsimp only
  exact pcsStdDataCast_view (shdU1_ks_te vf).symm (shdU1_ks_te vf) _ y c.1.1

theorem shdU1_D1_view_te_fst {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) :
    let hc0 := incTeClaimU1_of_trace tag Rp embDigest bInRow _ default vf FRef.incT
    (((shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1).1).1.1
      = ((tePcsData_of_audit (idxsOf 11 vf (incU1EoBase + 9)) (idxsOf_length 11 vf _) (idxsOf_lt 11 vf _)
          hc0.choose hc0.choose_spec.2.2
          ((List.range 6).map fun j => challengeFp2Of (vf (incU1EoBase + 1 + j)))
          FRef.incT.hDetE (fun y' : AdmAt Rp verdict => teDatOf y'.1.1)).view y c.1.1).1.1 := by
  delta ShdL1Data.view shdU1_D1 shdU1_D1_te; dsimp only
  exact pcsStdDataCast_view_fst (shdU1_ks_te vf).symm _ y c.1.1

theorem shdU1_D1_view_bnd_blk {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (k : Fin 26)
    (hks : (shdU1_ks vf).bnd ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = (nodupCols (idxsOfU1 vf (blkU1BoBase k + 43))).length) :
    (hks ▸ ((shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1).2.1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      = (bndPcsData_of_audit_u1
          (idxsOfU1 vf (blkU1BoBase k + 43)) (idxsOfU1_length vf _) (idxsOfU1_lt vf _)
          ((FRef.crAt ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).pending ++ (FRef.blkT k).acc.claims.inp)
          (FRef.blkT k).haudB
          ((List.range 38).map fun j => challengeFp2Of (vf (blkU1BoBase k + 2 + j)))
          (FRef.blkT k).hDetB
          (fun y' : AdmAt Rp verdict => bndU1DatAt Rp hR hweights hinPub ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ y'.1)).view
          y (c.1.2.1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) := by
  delta ShdL1Data.view shdU1_D1 shdU1_D1_bnd; dsimp only
  rw [dite_eq_left k.isLt]
  exact pcsStdDataCast_view _ hks _ y _

theorem shdU1_D1_view_bnd_blk_fst {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (k : Fin 26) :
    (((shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1).2.1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1.1
      = ((bndPcsData_of_audit_u1
          (idxsOfU1 vf (blkU1BoBase k + 43)) (idxsOfU1_length vf _) (idxsOfU1_lt vf _)
          ((FRef.crAt ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).pending ++ (FRef.blkT k).acc.claims.inp)
          (FRef.blkT k).haudB
          ((List.range 38).map fun j => challengeFp2Of (vf (blkU1BoBase k + 2 + j)))
          (FRef.blkT k).hDetB
          (fun y' : AdmAt Rp verdict => bndU1DatAt Rp hR hweights hinPub ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ y'.1)).view
          y (c.1.2.1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)).1.1 := by
  delta ShdL1Data.view shdU1_D1 shdU1_D1_bnd; dsimp only
  rw [dite_eq_left k.isLt]
  exact pcsStdDataCast_view_fst _ _ y _

theorem shdU1_D1_view_bnd_outc {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins)
    (hks : (shdU1_ks vf).bnd ⟨26, by decide⟩ = (nodupCols (idxsOfU1 vf (outcU1BoBase + 43))).length) :
    (hks ▸ ((shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1).2.1 ⟨26, by decide⟩)
      = (bndPcsData_of_audit_u1
          (idxsOfU1 vf (outcU1BoBase + 43)) (idxsOfU1_length vf _) (idxsOfU1_lt vf _)
          ((FRef.crAt ⟨26, by decide⟩).pending ++ FRef.outcT.acc.claims.inp)
          FRef.outcT.haudB
          ((List.range 38).map fun j => challengeFp2Of (vf (outcU1BoBase + 2 + j)))
          FRef.outcT.hDetB
          (fun y' : AdmAt Rp verdict => bndU1DatAt Rp hR hweights hinPub ⟨26, by decide⟩ y'.1)).view
          y (c.1.2.1 ⟨26, by decide⟩) := by
  have hBnd : (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).bnd ⟨26, by decide⟩
      = pcsStdDataCast (by unfold shdU1_ks; dsimp only; rw [dite_eq_right (by decide : ¬ (26 < 26))])
          (bndPcsData_of_audit_u1
            (idxsOfU1 vf (outcU1BoBase + 43)) (idxsOfU1_length vf _) (idxsOfU1_lt vf _)
            ((FRef.crAt ⟨26, by decide⟩).pending ++ FRef.outcT.acc.claims.inp)
            FRef.outcT.haudB
            ((List.range 38).map fun j => challengeFp2Of (vf (outcU1BoBase + 2 + j)))
            FRef.outcT.hDetB
            (fun y' : AdmAt Rp verdict => bndU1DatAt Rp hR hweights hinPub ⟨26, by decide⟩ y'.1)) := by
    delta shdU1_D1 shdU1_D1_bnd; dsimp only
    exact dite_eq_right (by decide : ¬ (26 < 26))
  delta ShdL1Data.view; dsimp only
  exact (congrArg (fun d : PcsStdData GF shdP_K (AdmAt Rp verdict) shdU1_bndSpec ((shdU1_ks vf).bnd ⟨26, by decide⟩) =>
      (hks ▸ d.view y (c.1.2.1 ⟨26, by decide⟩))) hBnd).trans
    (pcsStdDataCast_view _ hks _ y _)

theorem shdU1_D1_view_bnd_outc_fst {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) :
    (((shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1).2.1 ⟨26, by decide⟩).1.1
      = ((bndPcsData_of_audit_u1
          (idxsOfU1 vf (outcU1BoBase + 43)) (idxsOfU1_length vf _) (idxsOfU1_lt vf _)
          ((FRef.crAt ⟨26, by decide⟩).pending ++ FRef.outcT.acc.claims.inp)
          FRef.outcT.haudB
          ((List.range 38).map fun j => challengeFp2Of (vf (outcU1BoBase + 2 + j)))
          FRef.outcT.hDetB
          (fun y' : AdmAt Rp verdict => bndU1DatAt Rp hR hweights hinPub ⟨26, by decide⟩ y'.1)).view
          y (c.1.2.1 ⟨26, by decide⟩)).1.1 := by
  delta ShdL1Data.view shdU1_D1 shdU1_D1_bnd; dsimp only
  rw [dite_eq_right (by decide : ¬ (26 < 26))]
  exact pcsStdDataCast_view_fst _ _ y _

theorem shdU1_D1_view_incAH {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) :
    incU1AHViewOf vf ((shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1)
      = (shdU1_D1_ah_inc tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef).view y (c.1.2.2 ⟨0, by decide⟩) := by
  unfold incU1AHViewOf ShdL1Data.view shdU1_D1
  dsimp only
  rw [dite_eq_left rfl]
  exact pcsAHDataCast_view _ rfl _ (shdU1_ks_kA_zero vf) _ (shdU1_ks_kH_zero vf) _ y (c.1.2.2 ⟨0, by decide⟩)

theorem shdU1_D1_view_blkAH {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (k : Fin 26) :
    blkU1AHViewOfK vf ((shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1) k
      = (shdU1_D1_ah_blk tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef k).view y (blkU1AHCoins c k) := by
  have hcast : blkU1AHViewOfK vf ((shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
        hne verdict vf FRef).view y c.1) k
      = pcsAHViewCast (shdU1_L1Spec_ah_blk k) (shdU1_ks_kA_blk vf k) (shdU1_ks_kH_blk vf k)
          (((shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
            hne verdict vf FRef).view y c.1).2.2 ⟨k.val + 1, by omega⟩) := by
    unfold blkU1AHViewOfK blkU1AHViewOf
    have hgen : ∀ {S₁ S₂ : PcsAHSpec} {kA₁ kA₂ kH₁ kH₂ : ℕ}
        (hS : S₁ = S₂) (hA : kA₁ = kA₂) (hH : kH₁ = kH₂) (v : PcsAHView GF shdP_K S₁ kA₁ kH₁),
        pcsAHViewCast rfl hA hH (hS ▸ v) = pcsAHViewCast hS hA hH v := by
      rintro S₁ S₂ kA₁ kA₂ kH₁ kH₂ rfl rfl rfl _; rfl
    exact hgen (shdU1_L1Spec_ah_blk k) (shdU1_ks_kA_blk vf k) (shdU1_ks_kH_blk vf k) _
  rw [hcast]
  unfold ShdL1Data.view shdU1_D1
  dsimp only
  rw [dite_eq_right (by omega : ¬ (k.val + 1 = 0)), dite_eq_right (by omega : ¬ (k.val + 1 = 27))]
  have hgen : ∀ (k' : Fin 26) (hk' : k' = k)
      (hS : (⟨shdU1_blkASpec, shdU1_blkHSpec⟩ : PcsAHSpec) = shdU1_L1Spec.ah ⟨k.val + 1, by omega⟩)
      (hA : (nodupCols (idxsOfU1 vf (blkU1AoBase k' + 2652))).length = (shdU1_ks vf).kA ⟨k.val + 1, by omega⟩)
      (hH : (nodupCols (idxsOfU1 vf (blkU1HoBase k' + 2661))).length = (shdU1_ks vf).kH ⟨k.val + 1, by omega⟩),
      pcsAHViewCast (shdU1_L1Spec_ah_blk k) (shdU1_ks_kA_blk vf k) (shdU1_ks_kH_blk vf k)
        ((pcsAHDataCast hS hA hH (shdU1_D1_ah_blk tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef k')).view y (c.1.2.2 ⟨k.val + 1, by omega⟩))
      = (shdU1_D1_ah_blk tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef k).view y (blkU1AHCoins c k) := by
    rintro k' hk' hS hA hH; subst k'
    exact pcsAHDataCast_view hS (shdU1_L1Spec_ah_blk k) hA (shdU1_ks_kA_blk vf k) hH (shdU1_ks_kH_blk vf k) _ y _
  exact hgen ⟨(k.val + 1) - 1, by omega⟩ (Fin.ext (Nat.add_sub_cancel k.val 1)) _ _ _

theorem shdU1_D1_view_outcAH {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) :
    outcU1AHViewOf vf ((shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1)
      = (shdU1_D1_ah_outc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef).view y (c.1.2.2 ⟨27, by decide⟩) := by
  unfold outcU1AHViewOf ShdL1Data.view shdU1_D1
  dsimp only
  rw [dite_eq_right (by decide : ¬ (27 = 0)), dite_eq_left rfl]
  exact pcsAHDataCast_view _ rfl _ (shdU1_ks_kA_outc vf) _ (shdU1_ks_kH_outc vf) _ y (c.1.2.2 ⟨27, by decide⟩)

/-! ### Reusable `hvec` Claim-Vector Bridges (fed directly to both `shdU1_D2` and `shdU1_hout`) -/

private theorem shdU1_D1_hvec_te {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (t : Fin (2 ^ 8)) :
    let c0 := (incTeClaimU1_of_trace tag Rp embDigest bInRow _ default vf FRef.incT).choose
    let v1 := (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1
    (combAt (claimWeights (toZClaim c0) 6 8).1 (shdP_epTable (Hdr := Hdr) tag y.1.1 (shdU1EpBase c)).rows t.val).toK shdP_U
      = v1.1.1.1 ⟨0, by decide⟩ (Sum.inl t) := by
  intro c0 v1
  have hc0 := incTeClaimU1_of_trace tag Rp embDigest bInRow _ default vf FRef.incT
  have h := teClaim_combAt_eq_of_hdr (idxsOf 11 vf (incU1EoBase + 9)) (idxsOf_length 11 vf _) (idxsOf_lt 11 vf _)
    hc0.choose hc0.choose_spec.2.1 hc0.choose_spec.2.2
    ((List.range 6).map fun j => challengeFp2Of (vf (incU1EoBase + 1 + j)))
    FRef.incT.hDetE (fun y' : AdmAt Rp verdict => teDatOf y'.1.1) y c.1.1
    (shdP_epTable (Hdr := Hdr) tag y.1.1 (shdU1EpBase c)).rows (shdP_epTable_rows_length _ _ _)
    (shdU1_epTable_rows_eq tag y.1.1 c) t.val (by omega)
  rw [rowAt_teSpec_inl] at h
  rw [show v1.1.1.1 = _ from shdU1_D1_view_te_fst tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c]
  exact h

private theorem shdU1_D1_hvec_bnd {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (idx : Fin 27) :
    let clB := shdU1_clB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef idx
    let haudB := shdU1_haudB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef idx
    let v1 := (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1
    ∀ (i : Fin clB.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clB[i.val]) 38 14).1
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 idx).rows t.val).toK shdP_U
        = (v1.2.1 idx).1.1 ((stdAuditPerm 14 32 2 clB haudB).symm i) (Sum.inl t) := by
  rcases idx with ⟨j, hj⟩
  intro clB haudB v1 i t
  by_cases hlt : j < 26
  · let k : Fin 26 := ⟨j, hlt⟩
    have hclEq : clB = (FRef.crAt ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).pending ++ (FRef.blkT k).acc.claims.inp := by
      unfold clB shdU1_clB; rw [dite_eq_left hlt]
    have hgen : ∀ (cl' : List Block.ZClaim) (hcl' : cl' = (FRef.crAt ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).pending ++ (FRef.blkT k).acc.claims.inp)
        (haud' : auditClaims cl' (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ()) (i' : Fin cl'.length),
        (combAt (claimWeights (toZClaim cl'[i'.val]) 38 14).1
            (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).rows t.val).toK shdP_U
          = (v1.2.1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1.1 ((stdAuditPerm 14 32 2 cl' haud').symm i') (Sum.inl t) := by
      rintro cl' rfl haud' i'
      have h := stdClaim_combAt_eq_of_audit_Q 14 1 280 32 2 (by norm_num)
        (idxsOfU1 vf (blkU1BoBase k + 43)) (idxsOfU1_length vf _).le (idxsOfU1_lt vf _)
        ((FRef.crAt ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).pending ++ (FRef.blkT k).acc.claims.inp) haud'
        ((List.range 38).map fun j => challengeFp2Of (vf (blkU1BoBase k + 2 + j)))
        (FRef.blkT k).hDetB
        (fun y' : AdmAt Rp verdict => bndU1DatAt Rp hR hweights hinPub ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ y'.1)
        y (c.1.2.1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).rows
        (shdU1_bndTableAt_spec _ _ _ _ _ _ _ _ _).rows_len
        (shdU1_bndTableAt_rows_eq Rp hR hweights hinPub y.1 c ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        i' t.val (by omega)
      dsimp only at h; rw [rowAt_mkStdSpecQ_inl] at h
      rw [show (v1.2.1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1.1 = _ from
        shdU1_D1_view_bnd_blk_fst tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c k]
      exact h
    exact hgen clB hclEq haudB i
  · have hj26 : j = 26 := by omega
    subst hj26
    have hclEq : clB = (FRef.crAt ⟨26, by decide⟩).pending ++ FRef.outcT.acc.claims.inp := by
      unfold clB shdU1_clB; rw [dite_eq_right hlt]
    have hgen : ∀ (cl' : List Block.ZClaim) (hcl' : cl' = (FRef.crAt ⟨26, by decide⟩).pending ++ FRef.outcT.acc.claims.inp)
        (haud' : auditClaims cl' (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ()) (i' : Fin cl'.length),
        (combAt (claimWeights (toZClaim cl'[i'.val]) 38 14).1
            (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨26, by decide⟩).rows t.val).toK shdP_U
          = (v1.2.1 ⟨26, by decide⟩).1.1 ((stdAuditPerm 14 32 2 cl' haud').symm i') (Sum.inl t) := by
      rintro cl' rfl haud' i'
      have h := stdClaim_combAt_eq_of_audit_Q 14 1 280 32 2 (by norm_num)
        (idxsOfU1 vf (outcU1BoBase + 43)) (idxsOfU1_length vf _).le (idxsOfU1_lt vf _)
        ((FRef.crAt ⟨26, by decide⟩).pending ++ FRef.outcT.acc.claims.inp) haud'
        ((List.range 38).map fun j => challengeFp2Of (vf (outcU1BoBase + 2 + j)))
        FRef.outcT.hDetB
        (fun y' : AdmAt Rp verdict => bndU1DatAt Rp hR hweights hinPub ⟨26, by decide⟩ y'.1)
        y (c.1.2.1 ⟨26, by decide⟩)
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨26, by decide⟩).rows
        (shdU1_bndTableAt_spec _ _ _ _ _ _ _ _ _).rows_len
        (shdU1_bndTableAt_rows_eq Rp hR hweights hinPub y.1 c ⟨26, by decide⟩)
        i' t.val (by omega)
      dsimp only at h; rw [rowAt_mkStdSpecQ_inl] at h
      rw [show (v1.2.1 ⟨26, by decide⟩).1.1 = _ from
        shdU1_D1_view_bnd_outc_fst tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c]
      exact h
    exact hgen clB hclEq haudB i

private theorem shdU1_D1_hvec_incA {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins)
    (i : Fin FRef.incT.acc.claims.a.length) (t : Fin (2 ^ 12)) :
    let v1 := (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1
    (combAt (claimWeights (toZClaim FRef.incT.acc.claims.a[i.val]) 41 12).1
        (shdP_incTA y.1.1 (shdU1IncRndOf c).toR13).rows t.val).toK shdP_U
      = (v1.2.2 ⟨0, by decide⟩).1.1.1 ((stdAuditPerm 12 33 3 FRef.incT.acc.claims.a FRef.incT.haudA).symm i) (Sum.inl t) := by
  intro v1
  have hVinc := shdU1_D1_view_incAH tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c
  have h := stdClaim_combAt_eq_of_audit 12 2 33 3 (by norm_num)
    (idxsOf 14 vf (incU1AoBase + 48)) (idxsOf_length 14 vf _) (idxsOf_lt 14 vf _)
    FRef.incT.acc.claims.a FRef.incT.haudA
    ((List.range 41).map fun j => challengeFp2Of (vf (incU1AoBase + 3 + j)))
    FRef.incT.hDetA (fun y' : AdmAt Rp verdict => incADat y'.1.1) y
    ((c.1.2.2 ⟨0, by decide⟩).1.1, (c.1.2.2 ⟨0, by decide⟩).2.1)
    (shdP_incTA y.1.1 (shdU1IncRndOf c).toR13).rows (shdP_incTA_rows_len _ _)
    (fun r k hk => shdU1_incTA_rows_eq y.1.1 c r k (by omega)) i t.val (by omega)
  dsimp only at h; rw [rowAt_mkStdSpec_inl] at h
  rw [← pcsAHViewCast_claimA (shdU1_ks_kA_zero vf) (shdU1_ks_kH_zero vf) (v1.2.2 ⟨0, by decide⟩)]
  change _ = (incU1AHViewOf vf v1).1.1.1 _ _
  rw [hVinc]
  exact h

private theorem hClaim_combAt_eq_of_pcsAHData {Dt : Type} (logN lr dA gA dH gH : ℕ) (hkl : logN + lr ≤ 31)
    (idxsA : List ℕ) (hIdxsALen : idxsA.length = 256) (hIdxsALt : ∀ j ∈ idxsA, j < 2 ^ (logN + lr))
    (clA : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ logN) (dA + 2 * gA + 2) (List.range' dA (2 * gA)) none (dA + 2 * gA) = .ok ())
    (proxRA : List Fp2)
    (hDetA : (Exec.Block.det (proxRA.getD (dA + 2 * gA) Fp2.zero) (proxRA.getD (dA + 2 * gA + 1) Fp2.zero)).v ≠ 0)
    (datA : Dt → Fin dA → Fin (2 ^ logN) → GF)
    (idxsH : List ℕ) (hIdxsHLen : idxsH.length = 256) (hIdxsHLt : ∀ j ∈ idxsH, j < 2 ^ (logN + lr))
    (clH : List Block.ZClaim) (hLenH : clH.length = gH + 1)
    (haudH : auditClaims clH (2 ^ logN) (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH))
      (some (dH, dH + 1)) (dH + 2 + 2 * gH) = .ok ())
    (proxRH : List Fp2)
    (hDetH : (Exec.Block.det (proxRH.getD (dH + 2 + 2 * gH) Fp2.zero) (proxRH.getD (dH + 2 + 2 * gH + 1) Fp2.zero)).v ≠ 0)
    (datH : Dt → Fin dH → Fin (2 ^ logN) → GF)
    (hdH : ∀ y, ∑ col : Fin (2 ^ logN), ∑ i : Fin dH,
      (claimWeight logN clH[gH] i.val).toK shdP_U * algebraMap GF shdP_K (datH y i col) = 0)
    (y : Dt) (cAH : PcsAHCoins GF ⟨mkStdSpec logN lr dA gA, mkStdSpec logN lr dH gH⟩)
    (rows : List (List Fp)) (hrows : rows.length = dH + 2 + 2 * gH + 2)
    (hmatch : ∀ (r : Fin (dH + 2 + 2 * gH + 2)) (k : ℕ), k < 2 ^ logN + 256 →
      ((rows.getD r.val []).getD k Fp.zero).toGF = rowAt (hRowOf (datH y) cAH.1.2 r) k)
    (i : Fin clH.length) (t : Fin (2 ^ logN)) :
    (combAt (claimWeights (toZClaim clH[i.val]) (dH + 2 + 2 * gH + 2) logN).1 rows t.val).toK shdP_U
      = hClaimVecOfView clH hLenH (hAuditPerm logN dH gH clH hLenH haudH)
          ((pcsAHData_of_audit logN lr dA gA dH gH hkl idxsA hIdxsALen hIdxsALt clA haudA proxRA hDetA datA
              idxsH hIdxsHLen hIdxsHLt clH hLenH haudH proxRH hDetH datH hdH).view y cAH).1.2 i (Sum.inl t) := by
  have h := hClaim_combAt_eq_of_audit (lr := lr)
    (E := pcsEvalMat logN lr hkl (dedupIdx idxsH hIdxsHLt))
    clH hLenH haudH proxRH (datH y) cAH.1.2 rows hrows hmatch i t.val (by omega)
  dsimp only at h; rw [rowAt_inl_eq] at h
  exact h

private theorem hClaim_combAt_eq_of_pcsAHData_Q {Dt : Type} (logN lr Q dA gA dH gH : ℕ) (hkl : logN + lr ≤ 31)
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
      (claimWeight logN clH[gH] i.val).toK shdP_U * algebraMap GF shdP_K (datH y i col) = 0)
    (y : Dt) (cAH : PcsAHCoins GF ⟨mkStdSpecQ logN lr Q dA gA, mkStdSpecQ logN lr Q dH gH⟩)
    (rows : List (List Fp)) (hrows : rows.length = dH + 2 + 2 * gH + 2)
    (hmatch : ∀ (r : Fin (dH + 2 + 2 * gH + 2)) (k : ℕ), k < 2 ^ logN + Q →
      ((rows.getD r.val []).getD k Fp.zero).toGF = rowAt (hRowOfQ (datH y) cAH.1.2 r) k)
    (i : Fin clH.length) (t : Fin (2 ^ logN)) :
    (combAt (claimWeights (toZClaim clH[i.val]) (dH + 2 + 2 * gH + 2) logN).1 rows t.val).toK shdP_U
      = hClaimVecOfViewQ clH hLenH (hAuditPerm logN dH gH clH hLenH haudH)
          ((pcsAHData_of_audit_Q logN lr Q dA gA dH gH hkl idxsA hIdxsALen hIdxsALt clA haudA proxRA hDetA datA
              idxsH hIdxsHLen hIdxsHLt clH hLenH haudH proxRH hDetH datH hdH).view y cAH).1.2 i (Sum.inl t) := by
  have h := hClaim_combAt_eq_of_audit_Q (Q := Q)
    (E := pcsEvalMatQ logN lr Q hkl (dedupIdx idxsH hIdxsHLt))
    clH hLenH haudH proxRH (datH y) cAH.1.2 rows hrows hmatch i t.val (by omega)
  dsimp only at h; rw [rowAt_inl_eq] at h
  exact h

private theorem shdU1_D1_hvec_incH {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) :
    let clH := FRef.incT.acc.claims.h ++ [(shdVi tag Rp embDigest bInRow).lay.logupSumClaim]
    let v1 := (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1
    ∀ (i : Fin clH.length) (t : Fin (2 ^ 12)),
      (combAt (claimWeights (toZClaim clH[i.val]) 76 12).1
          (shdP_incTH Rp embDigest y.1.1 (shdU1IncRndOf c).toR13 FRef.incT.ch).rows t.val).toK shdP_U
        = hClaimVecOfView clH FRef.incT.hLenH (hAuditPerm 12 66 3 clH FRef.incT.hLenH FRef.incT.haudH)
            (v1.2.2 ⟨0, by decide⟩).1.2 i (Sum.inl t) := by
  intro clH v1 i t
  have hVinc := shdU1_D1_view_incAH tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c
  unfold shdU1_D1_ah_inc at hVinc
  dsimp only at hVinc
  have h := hClaim_combAt_eq_of_pcsAHData 12 2 33 3 66 3 (by norm_num)
    (idxsOf 14 vf (incU1AoBase + 48)) (idxsOf_length 14 vf _) (idxsOf_lt 14 vf _)
    FRef.incT.acc.claims.a FRef.incT.haudA
    ((List.range 41).map fun j => challengeFp2Of (vf (incU1AoBase + 3 + j)))
    FRef.incT.hDetA (fun y' : AdmAt Rp verdict => incADat y'.1.1)
    (idxsOf 14 vf (incU1HoBase + 85)) (idxsOf_length 14 vf _) (idxsOf_lt 14 vf _)
    clH FRef.incT.hLenH FRef.incT.haudH
    ((List.range 76).map fun j => challengeFp2Of (vf (incU1HoBase + 4 + j)))
    FRef.incT.hDetH (fun y' : AdmAt Rp verdict => incHDat Rp embDigest FRef.incT.ch y'.1.1)
    (fun y' => incU1_hdH_of_audit tag Rp embDigest bInRow FRef.incT.ch y'.1.1 (adm_tok_lt y'.1.2) hV131072
      FRef.incT.acc.claims.h FRef.incT.hLenH FRef.incT.haudH)
    y (c.1.2.2 ⟨0, by decide⟩)
    (shdP_incTH Rp embDigest y.1.1 (shdU1IncRndOf c).toR13 FRef.incT.ch).rows (shdP_incTH_rows_len _ _ _ _ _)
    (fun r k hk => shdU1_incTH_rows_eq Rp embDigest FRef.incT.ch y.1.1 c r k (by omega)) i t
  have h1 := congrArg (fun v => hClaimVecOfView clH FRef.incT.hLenH (hAuditPerm 12 66 3 clH FRef.incT.hLenH FRef.incT.haudH) v.1.2 i (Sum.inl t)) hVinc.symm
  exact (h.trans h1).trans (congrFun (hClaimVecOfView_pcsAHCast 12 2 33 3 66 3 (shdU1_ks_kA_zero vf) (shdU1_ks_kH_zero vf) clH FRef.incT.hLenH _ (v1.2.2 ⟨0, by decide⟩) i) (Sum.inl t))

private theorem shdU1_D1_hvec_blkA {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (k : Fin 26) (y : AdmAt Rp verdict) (c : ShdU1Coins)
    (i : Fin (FRef.blkT k).acc.claims.a.length) (t : Fin (2 ^ 14)) :
    let v1 := (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1
    let w := shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) y.1.1 y.1.2 k.val k.isLt
    (combAt (claimWeights (toZClaim (FRef.blkT k).acc.claims.a[i.val]) 2504 14).1
        (blkU1TA w (shdU1BlkRndOf c k)).rows t.val).toK shdP_U
      = (blkU1AHViewOf v1 k).1.1.1 ((stdAuditPerm 14 2280 111 (FRef.blkT k).acc.claims.a (FRef.blkT k).haudA).symm i) (Sum.inl t) := by
  intro v1 w
  have hVblk := shdU1_D1_view_blkAH tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c k
  have h := stdClaim_combAt_eq_of_audit_Q 14 1 280 2280 111 (by norm_num)
    (idxsOfU1 vf (blkU1AoBase k + 2652)) (idxsOfU1_length vf _).le (idxsOfU1_lt vf _)
    (FRef.blkT k).acc.claims.a (FRef.blkT k).haudA
    ((List.range 2504).map fun j => challengeFp2Of (vf (blkU1AoBase k + 111 + j)))
    (FRef.blkT k).hDetA (fun y' : AdmAt Rp verdict => blkU1ADat Rp hR hweights hinPub k y'.1) y
    ((blkU1AHCoins c k).1.1, (blkU1AHCoins c k).2.1)
    (blkU1TA w (shdU1BlkRndOf c k)).rows (blkU1TA_rows_len _ _)
    (blkU1TA_rows_eq_at Rp hR hweights hinPub y.1 c k) i t.val (by omega)
  dsimp only at h; rw [rowAt_mkStdSpecQ_inl] at h
  rw [← pcsAHViewCast_claimA (shdU1_ks_kA_blk vf k) (shdU1_ks_kH_blk vf k) (blkU1AHViewOf v1 k)]
  change _ = (blkU1AHViewOfK vf v1 k).1.1.1 _ _
  rw [hVblk]
  exact h

private theorem shdU1_D1_hvec_blkH {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (k : Fin 26) (y : AdmAt Rp verdict) (c : ShdU1Coins) :
    let P := shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val
    let clH := (FRef.blkT k).acc.claims.h ++ [P.logupSumClaim]
    let v1 := (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1
    let w := shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) y.1.1 y.1.2 k.val k.isLt
    ∀ (i : Fin clH.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clH[i.val]) 2606 14).1
          (blkU1TH w (shdU1BlkRndOf c k) (FRef.blkT k).bga).rows t.val).toK shdP_U
        = hClaimVecOfViewQ clH (FRef.blkT k).hLenH (hAuditPerm 14 2514 44 clH (FRef.blkT k).hLenH (FRef.blkT k).haudH)
            (blkU1AHViewOf v1 k).1.2 i (Sum.inl t) := by
  intro P clH v1 w i t
  have hVblk := shdU1_D1_view_blkAH tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c k
  unfold shdU1_D1_ah_blk blkAHPcsData_of_audit_u1 pcsAHData_of_audit_u1 at hVblk
  dsimp only at hVblk
  have h := hClaim_combAt_eq_of_pcsAHData_Q 14 1 280 2280 111 2514 44 (by norm_num)
    (idxsOfU1 vf (blkU1AoBase k + 2652)) (idxsOfU1_length vf _).le (idxsOfU1_lt vf _)
    (FRef.blkT k).acc.claims.a (FRef.blkT k).haudA
    ((List.range 2504).map fun j => challengeFp2Of (vf (blkU1AoBase k + 111 + j)))
    (FRef.blkT k).hDetA (fun y' : AdmAt Rp verdict => blkU1ADat Rp hR hweights hinPub k y'.1)
    (idxsOfU1 vf (blkU1HoBase k + 2661)) (idxsOfU1_length vf _).le (idxsOfU1_lt vf _)
    clH (FRef.blkT k).hLenH (FRef.blkT k).haudH
    ((List.range 2606).map fun j => challengeFp2Of (vf (blkU1HoBase k + 45 + j)))
    (FRef.blkT k).hDetH (fun y' : AdmAt Rp verdict => blkU1HDat Rp hR hweights hinPub k (FRef.blkT k).bga y'.1)
    (fun y' => blkU1_hdH_of_audit_at tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR hweights hinPub
      k (FRef.blkT k).bga y'.1 (FRef.blkT k).acc.claims.h (FRef.blkT k).hLenH (FRef.blkT k).haudH)
    y (blkU1AHCoins c k)
    (blkU1TH w (shdU1BlkRndOf c k) (FRef.blkT k).bga).rows (blkU1TH_rows_len _ _ _)
    (blkU1TH_rows_eq_at Rp hR hweights hinPub y.1 c k (FRef.blkT k).bga) i t
  have h1 := congrArg (fun v => hClaimVecOfViewQ clH (FRef.blkT k).hLenH (hAuditPerm 14 2514 44 clH (FRef.blkT k).hLenH (FRef.blkT k).haudH) v.1.2 i (Sum.inl t)) hVblk.symm
  exact (h.trans h1).trans (congrFun (hClaimVecOfViewQ_pcsAHCast 14 1 280 2280 111 2514 44 (shdU1_ks_kA_blk vf k) (shdU1_ks_kH_blk vf k) clH (FRef.blkT k).hLenH _ (blkU1AHViewOf v1 k) i) (Sum.inl t))

private theorem shdU1_D1_hvec_outcA {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins)
    (i : Fin FRef.outcT.acc.claims.a.length) (t : Fin (2 ^ 12)) :
    let v1 := (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1
    let w := outcWitness_of_adm Rp houtPub y.1.1 y.1.2
    (combAt (claimWeights (toZClaim FRef.outcT.acc.claims.a[i.val]) 76 12).1
        (shdP_outcTA Rp w (shdU1OutcRndOf c)).rows t.val).toK shdP_U
      = (v1.2.2 ⟨27, by decide⟩).1.1.1 ((stdAuditPerm 12 16 29 FRef.outcT.acc.claims.a FRef.outcT.haudA).symm i) (Sum.inl t) := by
  intro v1 w
  have hVout := shdU1_D1_view_outcAH tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c
  have h := stdClaim_combAt_eq_of_audit 12 2 16 29 (by norm_num)
    (idxsOf 14 vf (outcU1AoBase + 122)) (idxsOf_length 14 vf _) (idxsOf_lt 14 vf _)
    FRef.outcT.acc.claims.a FRef.outcT.haudA
    ((List.range 76).map fun j => challengeFp2Of (vf (outcU1AoBase + 29 + j)))
    FRef.outcT.hDetA (fun y' : AdmAt Rp verdict => outcADat Rp houtPub y'.1) y
    ((c.1.2.2 ⟨27, by decide⟩).1.1, (c.1.2.2 ⟨27, by decide⟩).2.1)
    (shdP_outcTA Rp w (shdU1OutcRndOf c)).rows (shdP_outcTA_rows_len _ _ _)
    (fun r k hk => shdU1_outcTA_rows_eq Rp houtPub y.1 c r k (by omega)) i t.val (by omega)
  dsimp only at h; rw [rowAt_mkStdSpec_inl] at h
  rw [← pcsAHViewCast_claimA (shdU1_ks_kA_outc vf) (shdU1_ks_kH_outc vf) (v1.2.2 ⟨27, by decide⟩)]
  change _ = (outcU1AHViewOf vf v1).1.1.1 _ _
  rw [hVout]
  exact h

private theorem shdU1_D1_hvec_outcH {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) :
    let vRef := (classifySpecP Rp (refInput Rp hne verdict).1).getD 0
    let clH := FRef.outcT.acc.claims.h ++ [(shdU1Vo tag Rp wDigest bOutRow vRef).lay.logupSumClaim]
    let v1 := (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef).view y c.1
    let w := outcWitness_of_adm Rp houtPub y.1.1 y.1.2
    ∀ (i : Fin clH.length) (t : Fin (2 ^ 12)),
      (combAt (claimWeights (toZClaim clH[i.val]) 38 12).1
          (shdP_outcTH Rp w (shdU1OutcRndOf c) (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero)).rows t.val).toK shdP_U
        = hClaimVecOfView clH FRef.outcT.hLenH (hAuditPerm 12 16 9 clH FRef.outcT.hLenH FRef.outcT.haudH)
            (v1.2.2 ⟨27, by decide⟩).1.2 i (Sum.inl t) := by
  intro vRef clH v1 w i t
  have hVout := shdU1_D1_view_outcAH tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c
  have h := hClaim_combAt_eq_of_audit (lr := 2)
    (E := pcsEvalMat 12 2 (by norm_num) (dedupIdx (idxsOf 14 vf (outcU1HoBase + 54)) (idxsOf_lt 14 vf _)))
    clH FRef.outcT.hLenH FRef.outcT.haudH
    ((List.range 38).map fun j => challengeFp2Of (vf (outcU1HoBase + 10 + j)))
    (outcHDat Rp houtPub (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero) y.1)
    (c.1.2.2 ⟨27, by decide⟩).1.2
    (shdP_outcTH Rp w (shdU1OutcRndOf c) (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero)).rows
    (shdP_outcTH_rows_len _ _ _ _ _)
    (fun r k hk => shdU1_outcTH_rows_eq Rp houtPub (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero) y.1 c r k (by omega))
    i t.val (by omega)
  dsimp only at h; rw [rowAt_inl_eq] at h
  refine h.trans ((congrArg (fun v => hClaimVecOfView clH FRef.outcT.hLenH (hAuditPerm 12 16 9 clH FRef.outcT.hLenH FRef.outcT.haudH) v.1.2 i (Sum.inl t)) hVout.symm).trans ?_)
  exact congrFun (hClaimVecOfView_pcsAHCast 12 2 16 29 16 9 (shdU1_ks_kA_outc vf) (shdU1_ks_kH_outc vf) clH FRef.outcT.hLenH _ (v1.2.2 ⟨27, by decide⟩) i) (Sum.inl t)

end Level1DataU1


/-! ## 3. Concrete 28-Segment Level-2 Data (`shdU1_D2`) -/

section Level2DataU1

attribute [local irreducible] shdU1BlkBase shdU1OutcBase blkSegFixedU1Len outcSegFixedU1Len incSegFixedU1Len
  levelsOfV posTagOfV idxsOfU1

/-- Raw concrete W16R2 Level-2 `ShdSegL2Data` for Stage `IN-C` (`s = 0`). -/
noncomputable def shdU1_D2_inc_raw {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) :
    ShdSegL2Data GF shdP_K (AdmAt Rp verdict) (ShdL1Coins GF shdU1_L1Spec)
      (ShdL1View GF shdP_K shdU1_L1Spec (shdU1_ks vf))
      (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).view
      (shdSegKind ⟨0, by decide⟩)
      (shdSegHosts (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef) ⟨0, by decide⟩)
      shdP_U (7 : GF) (shdP_L2Spec ⟨0, by decide⟩) (nodupCols (idxsOf 12 vf (incU1MoBase + 13))).length :=
  let V := shdVi tag Rp embDigest bInRow
  let P0 := V.bp (incCtx V.pub FRef.incT.ch)
  let elog := incElog V.pub 14
  let bjOf : Fin 4 → ℕ := fun t => incU1SlBase + slotsFixedLen P0 0 t.val
  let ch0Of : Fin 4 → Fp2 := fun t => challengeFp2Of (vf (bjOf t + P0.draws t.val + 1))
  let rhoFullOf : Fin 4 → List Fp2 := fun t =>
    (List.range (slotN P0 t.val)).map (fun r => challengeFp2Of (vf (bjOf t + P0.draws t.val + 3 + 2 * r + 1)))
  let hc0 := shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
  let fs0 := FRef.incT.acc.fs ++ FRef.incT.acc.hostFs
  let θ0 := challengeFp2Of (vf incU1MoBase)
  let rs0 := (List.range (2 * 4 + 2)).map (fun j => challengeFp2Of (vf (incU1MoBase + 2 + j)))
  let idxs0 := idxsOf 12 vf (incU1MoBase + 13)
  let clH0 := FRef.incT.acc.claims.h ++ [V.lay.logupSumClaim]
  let c0 := (incTeClaimU1_of_trace tag Rp embDigest bInRow _ default vf FRef.incT).choose
  let clB0 := shdU1_clB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨0, by decide⟩
  let haudB0 := shdU1_haudB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨0, by decide⟩
  have hFsCode := slotAcc_codeFuns_hW_hlay ⟨0, by decide⟩ P0 hc0
    (fun t => (inc_slotShape_eq_L2 tag Rp embDigest bInRow FRef.incT.ch t).2.2)
    (fun t => ⟨(inc_slotShape_eq_L2 tag Rp embDigest bInRow FRef.incT.ch t).1,
               (inc_slotShape_eq_L2 tag Rp embDigest bInRow FRef.incT.ch t).2.1⟩)
    (shdU1_L2_slotN_lt_64 ⟨0, by decide⟩)
    ch0Of rhoFullOf
    (fun t => by simp only [rhoFullOf, List.length_map, List.length_range]; exact (inc_slotND_eq tag Rp embDigest bInRow FRef.incT.ch t).1)
    FRef.incT.dfs
    (fun t ht => by rw [shdSegKind_inc_u1] at ht; fin_cases t <;> cases ht)
    fs0
    (by
      rw [FRef.incT.fs_terms]
      refine congrArg₂ List.append (List.flatMap_congr fun _ _ => rfl) (List.filterMap_congr fun t _ => ?_)
      rw [(inc_slotShape_eq_L2 tag Rp embDigest bInRow FRef.incT.ch t).2.2])
  have hPub := segMOpenPub_facts ⟨0, by decide⟩ fs0 θ0 rs0 idxs0 (idxsOf_length 12 vf _) (idxsOf_lt 12 vf _)
  have hArith : ∀ (y : AdmAt Rp verdict) (ω₁ : ShdL1Coins GF shdU1_L1Spec) (t : Fin 4),
      let c := cOfL1U1 ω₁
      let cs := incCs (shdP_incTA y.1.1 (shdU1IncRndOf c).toR13)
        (shdP_incTH Rp embDigest y.1.1 (shdU1IncRndOf c).toR13 FRef.incT.ch)
        (shdP_epTable (Hdr := Hdr) tag y.1.1 (shdU1EpBase c)) (shdU1_incTB Rp y.1.1 (shdU1IncRndOf c))
      IndDegLE ((shdP_L2Spec ⟨0, by decide⟩).d t) (slotPolyK P0 elog cs t.val (FRef.incT.dfs t))
        ∧ cubeSum (slotPolyK P0 elog cs t.val (FRef.incT.dfs t)) = 0 := fun y ω₁ t => by
    have hs := FRef.incT.slot_spec t
    dsimp only at hs
    refine incU1Slot_arith (Hdr := Hdr) tag Rp hinPub hV131072 embDigest bInRow y.1.1 y.1.2
      (shdU1EpBase (cOfL1U1 ω₁)) (shdU1IncRndOf (cOfL1U1 ω₁)) FRef.incT.ch
      (by rw [FRef.incT.ch_eq]; simp)
      (fun a ha => by rw [FRef.incT.ch_eq] at ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact challengeFp2Of_canon _)
      FRef.incT.hbad t
      (Exec.Block.histOf Fp2.zero Fp2.zero Fp2.zero (FRef.incT.recs.take t.val))
      ((List.range (P0.draws t.val)).map (fun k => challengeFp2Of (vf (bjOf t + k))))
      (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact challengeFp2Of_canon _)
      (by simp only [List.length_map, List.length_range]; rfl) (FRef.incT.dfs t) hs.2.1
  { hd := fun t => (shdP_L2_slot_bounds ⟨0, by decide⟩ t).1
    hdc := fun t => (shdP_L2_slot_bounds ⟨0, by decide⟩ t).2.2.1
    c := fun t => (ch0Of t).toK shdP_U
    hc := fun t => fp2_toK_ne_zero_of_isZero_false (challengeFp2Of_canon _) (FRef.incT.slot_spec t).1
    ρ := fun t => vecK shdP_U ((shdP_L2Spec ⟨0, by decide⟩).n t + 1) (rhoFullOf t)
    f := fun y ω₁ t x =>
      let c := cOfL1U1 ω₁
      let cs := incCs (shdP_incTA y.1.1 (shdU1IncRndOf c).toR13)
        (shdP_incTH Rp embDigest y.1.1 (shdU1IncRndOf c).toR13 FRef.incT.ch)
        (shdP_epTable (Hdr := Hdr) tag y.1.1 (shdU1EpBase c)) (shdU1_incTB Rp y.1.1 (shdU1IncRndOf c))
      slotPolyK P0 elog cs t.val (FRef.incT.dfs t)
        (fun i => x (i.cast (inc_slotND_eq tag Rp embDigest bInRow FRef.incT.ch t).1))
    hf := fun y ω₁ t => by
      have hnd := (inc_slotND_eq tag Rp embDigest bInRow FRef.incT.ch t).1
      exact indDegLE_cast hnd.symm _ (hArith y ω₁ t).1
    hstd := fun y ω₁ t _ => by
      have hnd := (inc_slotND_eq tag Rp embDigest bInRow FRef.incT.ch t).1
      exact (cubeSum_cast hnd.symm _).trans (hArith y ω₁ t).2
    T := fun t v1 =>
      slotPolyFromView P0 elog
        (incU1CsFromView FRef.incT.acc.claims.a clH0 c0 clB0 FRef.incT.haudA FRef.incT.hLenH FRef.incT.haudH haudB0 v1)
        t.val (FRef.incT.dfs t) (rhoFullOf t)
    hterm := fun y ω₁ t => by
      have hnd := (inc_slotND_eq tag Rp embDigest bInRow FRef.incT.ch t).1
      have hvec : (fun i : Fin (slotN P0 t.val) =>
          vecK shdP_U ((shdP_L2Spec ⟨0, by decide⟩).n t + 1) (rhoFullOf t) (i.cast hnd))
          = vecK shdP_U (slotN P0 t.val) (rhoFullOf t) := funext fun _ => rfl
      dsimp only
      rw [hvec]
      let c := cOfL1U1 ω₁
      refine incU1SlotPolyK_at_vecK_eq_fromView P0 elog
        (shdP_incTA y.1.1 (shdU1IncRndOf c).toR13)
        (shdP_incTH Rp embDigest y.1.1 (shdU1IncRndOf c).toR13 FRef.incT.ch)
        (shdP_epTable (Hdr := Hdr) tag y.1.1 (shdU1EpBase c))
        (shdU1_incTB Rp y.1.1 (shdU1IncRndOf c))
        (shdP_incTA_rows_len _ _) (shdP_incTH_rows_len _ _ _ _ _)
        (shdP_epTable_rows_length _ _ _)
        (shdU1_bndTableAt_spec Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨0, by decide⟩).rows_len
        FRef.incT.acc.claims.a clH0 c0 clB0 FRef.incT.haudA FRef.incT.hLenH FRef.incT.haudH haudB0
        ((shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).view y ω₁)
        (shdU1_D1_hvec_incA tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c)
        (shdU1_D1_hvec_incH tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c)
        (shdU1_D1_hvec_te tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c)
        (shdU1_D1_hvec_bnd tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c ⟨0, by decide⟩)
        t.val (FRef.incT.dfs t) (rhoFullOf t) (by simp [rhoFullOf])
        (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact challengeFp2Of_canon _)
        (fun p hp => by
          have hclMem := (FRef.incT.slot_spec t).2.2.2.2.2.2 p hp
          dsimp only at hclMem ⊢
          cases hcm : p.cm with
          | a => rw [hcm] at hclMem; exact hclMem
          | h => rw [hcm] at hclMem; obtain ⟨z, hz, hzp⟩ := hclMem; exact ⟨z, List.mem_append_left _ hz, hzp⟩
          | inp =>
            rw [hcm] at hclMem
            have hc0Spec := (incTeClaimU1_of_trace tag Rp embDigest bInRow _ default vf FRef.incT).choose_spec.1
            rw [hc0Spec] at hclMem; exact hclMem
          | out =>
            rw [hcm] at hclMem; obtain ⟨z, hz, hzp⟩ := hclMem
            refine ⟨z, ?_, hzp⟩
            unfold clB0 shdU1_clB; rw [dite_eq_left (by decide : 0 < 26)]
            exact List.mem_append_left _ (by change z ∈ (FRef.crAt 0).pending; rw [FRef.crAt_zero]; exact hz))
    hsumH := fun _ _ t ht => by rw [shdSegKind_inc_u1] at ht; fin_cases t <;> cases ht
    θ := θ0.toK shdP_U
    P := segMOpenPub ⟨0, by decide⟩ fs0 θ0 rs0 idxs0 (idxsOf_lt 12 vf _)
    hm := hPub.1
    hmF := hPub.2.1
    hy := hPub.2.2.1
    hsum := hPub.2.2.2.1
    hW := segMOpenPub_hW ⟨0, by decide⟩ fs0 (fun f hf tm htm _ => (hFsCode.1 f hf tm htm).elim fun _ h => h) θ0 rs0 idxs0 (idxsOf_lt 12 vf _)
    hpad := hPub.2.2.2.2
    w := segMaskW ⟨0, by decide⟩
    hlay := segMOpenPub_hlay ⟨0, by decide⟩ hc0 (fun t => (ch0Of t).toK shdP_U)
      (fun t => vecK shdP_U ((shdP_L2Spec ⟨0, by decide⟩).n t + 1) (rhoFullOf t))
      fs0 hFsCode.2.1 (fun f hf tm htm => (hFsCode.1 f hf tm htm).elim fun h _ => h) hFsCode.2.2 θ0 rs0 idxs0 (idxsOf_lt 12 vf _) }

/-- Concrete W16R2 Level-2 `ShdSegL2Data` for Stage `IN-C` (`s = 0`). -/
noncomputable def shdU1_D2_inc {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) :
    ShdSegL2Data GF shdP_K (AdmAt Rp verdict) (ShdL1Coins GF shdU1_L1Spec)
      (ShdL1View GF shdP_K shdU1_L1Spec (shdU1_ks vf))
      (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).view
      (shdSegKind ⟨0, by decide⟩)
      (shdSegHosts (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef) ⟨0, by decide⟩)
      shdP_U (7 : GF) (shdP_L2Spec ⟨0, by decide⟩) (shdU1_qs vf ⟨0, by decide⟩) :=
  shdSegL2DataCastU1 (shdU1_qs_zero vf).symm
    (shdU1_D2_inc_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef)

/-- Raw concrete W16R2 Level-2 `ShdSegL2Data` for interior block `k : Fin 26` (`s = k + 1`). -/
noncomputable def shdU1_D2_blk_raw {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) (k : Fin 26) :
    ShdSegL2Data GF shdP_K (AdmAt Rp verdict) (ShdL1Coins GF shdU1_L1Spec)
      (ShdL1View GF shdP_K shdU1_L1Spec (shdU1_ks vf))
      (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).view
      (shdSegKind ⟨k.val + 1, by omega⟩)
      (shdSegHosts (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef) ⟨k.val + 1, by omega⟩)
      shdP_U (7 : GF) (shdP_L2Spec ⟨k.val + 1, by omega⟩) (nodupCols (idxsOf 12 vf (blkU1MoBase k + 51))).length :=
  let s : Fin 28 := ⟨k.val + 1, by omega⟩
  let P0 := shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val
  have hP0eq : P0 = shdU1_blkParams tag ioIn ioOut (checkField shdU1_blkOpenGeom)
      (shdU1_layer k.val k.isLt) (shdU1_blkPub Rp hR k.val k.isLt) :=
    shdU1_Pk0_eq_blkParams tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR k.val k.isLt
  let bjOf23 : Fin 23 → ℕ := fun t => blkU1SlBase k + slotsFixedLen P0 0 t.val
  let ch0Of23 : Fin 23 → Fp2 := fun t => challengeFp2Of (vf (bjOf23 t + P0.draws t.val + 1))
  let rhoFullOf23 : Fin 23 → List Fp2 := fun t =>
    (List.range (slotN P0 t.val)).map (fun r => challengeFp2Of (vf (bjOf23 t + P0.draws t.val + 3 + 2 * r + 1)))
  let hc0 := shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
  let fs0 := (FRef.blkT k).acc.fs ++ (FRef.blkT k).acc.hostFs
  let θ0 := challengeFp2Of (vf (blkU1MoBase k))
  let rs0 := (List.range (2 * 23 + 2)).map (fun j => challengeFp2Of (vf (blkU1MoBase k + 2 + j)))
  let idxs0 := idxsOf 12 vf (blkU1MoBase k + 51)
  let clHk := (FRef.blkT k).acc.claims.h ++ [P0.logupSumClaim]
  let clBPrev := shdU1_clB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  let clBNext := shdU1_clB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  let haudBPrev := shdU1_haudB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  let haudBNext := shdU1_haudB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  have hdefAll : ∀ j : Fin 23,
      P0.define j.val
        (Exec.Block.histOf (FRef.blkT k).bga.1 (FRef.blkT k).bga.2.1 (FRef.blkT k).bga.2.2 ((FRef.blkT k).recs.take j.val))
        ((FRef.blkT k).recs[j.val]'(by rw [(FRef.blkT k).recs_len]; exact j.isLt)).draws = .ok ((FRef.blkT k).dfs j) := fun j => by
    rw [((FRef.blkT k).slot_spec j).2.2.2.1]; exact ((FRef.blkT k).slot_spec j).2.1
  have hFsCode := blkU1_acc_fs_eq_codeFuns tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k hc0
    ch0Of23 rhoFullOf23 (FRef.blkT k).dfs (FRef.blkT k).accs
    (fun t => by simp [rhoFullOf23, P0])
    (fun t => ⟨_, _, hdefAll t⟩)
    (fun _ _ => rfl)
    (fun t u hu => by
      rw [((FRef.blkT k).slot_spec t).2.2.1, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hu,
        List.getElem?_eq_getElem (by rw [(FRef.blkT k).cs_len]; omega), Option.getD_some]
      exact ((FRef.blkT k).slot_spec ⟨u, lt_trans hu t.isLt⟩).2.2.2.2.1)
    fs0 (FRef.blkT k).fs_terms
  have hPub := segMOpenPub_facts s fs0 θ0 rs0 idxs0 (idxsOf_length 12 vf _) (idxsOf_lt 12 vf _)
  have hβCan : (FRef.blkT k).bga.1.Canon := by rw [(FRef.blkT k).bga_eq]; exact challengeFp2Of_canon _
  have hαCan : (FRef.blkT k).bga.2.2.Canon := by rw [(FRef.blkT k).bga_eq]; exact challengeFp2Of_canon _
  { hd := fun t => (shdP_L2_slot_bounds s t).1
    hdc := fun t => (shdP_L2_slot_bounds s t).2.2.1
    c := fun t => (ch0Of23 (blkU1Fin k t)).toK shdP_U
    hc := fun t => fp2_toK_ne_zero_of_isZero_false (challengeFp2Of_canon _) ((FRef.blkT k).slot_spec (blkU1Fin k t)).1
    ρ := fun t => vecK shdP_U ((shdP_L2Spec s).n t + 1) (rhoFullOf23 (blkU1Fin k t))
    f := fun y ω₁ t x =>
      let c := cOfL1U1 ω₁
      let w := shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) y.1.1 y.1.2 k.val k.isLt
      let cs := blkU1Cs (blkU1TA w (shdU1BlkRndOf c k)) (blkU1TH w (shdU1BlkRndOf c k) (FRef.blkT k).bga)
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
      blkU1SlotPolyK P0 cs t.val ((FRef.blkT k).dfs (blkU1Fin k t))
        (fun i => x (i.cast (blkU1_slotND_eq tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k t).1))
    hf := fun y ω₁ t => by
      have hnd := blkU1_slotND_eq tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k t
      have hdefAll' : ∀ j : Fin 23,
          (shdU1_blkParams tag ioIn ioOut (checkField shdU1_blkOpenGeom) (shdU1_layer k.val k.isLt) (shdU1_blkPub Rp hR k.val k.isLt)).define
            j.val (Exec.Block.histOf (FRef.blkT k).bga.1 (FRef.blkT k).bga.2.1 (FRef.blkT k).bga.2.2 ((FRef.blkT k).recs.take j.val))
            ((FRef.blkT k).recs[j.val]'(by rw [(FRef.blkT k).recs_len]; exact j.isLt)).draws = .ok ((FRef.blkT k).dfs j) := fun j => by
        rw [← hP0eq]; exact hdefAll j
      have hind := (blkU1Slot_arith tag ioIn ioOut (checkField shdU1_blkOpenGeom)
        (shdU1_blkState_i16 Rp hR hweights hinPub y.1.1 y.1.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        (shdU1_blkState_i16 Rp hR hweights hinPub y.1.1 y.1.2 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
        (shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) y.1.1 y.1.2 k.val k.isLt)
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf (cOfL1U1 ω₁)) (shdU1BlkRndOf (cOfL1U1 ω₁)) y.1.1 y.1.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf (cOfL1U1 ω₁)) (shdU1BlkRndOf (cOfL1U1 ω₁)) y.1.1 y.1.2 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
        (shdU1_bndTableAt_spec Rp hR hweights hinPub _ _ y.1.1 y.1.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        (shdU1_bndTableAt_spec Rp hR hweights hinPub _ _ y.1.1 y.1.2 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
        (shdU1BlkRndOf (cOfL1U1 ω₁) k) (FRef.blkT k).bga hβCan hαCan (FRef.blkT k).hbad
        (FRef.blkT k).recs (FRef.blkT k).recs_len (FRef.blkT k).dfs hdefAll' (blkU1Fin k t)).1
      rw [← hP0eq, show slotD P0 (blkU1Fin k t).val = (shdP_L2Spec s).d t from hnd.2] at hind
      exact indDegLE_cast hnd.1.symm _ hind
    hstd := fun y ω₁ t hkind => by
      have hnd := (blkU1_slotND_eq tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k t).1
      have hdefAll' : ∀ j : Fin 23,
          (shdU1_blkParams tag ioIn ioOut (checkField shdU1_blkOpenGeom) (shdU1_layer k.val k.isLt) (shdU1_blkPub Rp hR k.val k.isLt)).define
            j.val (Exec.Block.histOf (FRef.blkT k).bga.1 (FRef.blkT k).bga.2.1 (FRef.blkT k).bga.2.2 ((FRef.blkT k).recs.take j.val))
            ((FRef.blkT k).recs[j.val]'(by rw [(FRef.blkT k).recs_len]; exact j.isLt)).draws = .ok ((FRef.blkT k).dfs j) := fun j => by
        rw [← hP0eq]; exact hdefAll j
      have hkSa : (shdU1_blkParams tag ioIn ioOut (checkField shdU1_blkOpenGeom) (shdU1_layer k.val k.isLt) (shdU1_blkPub Rp hR k.val k.isLt)).kind t.val
          = SlotKind.standalone := by
        rw [← hP0eq]
        have hsk : shdSegKind s t = kindOf (blkU1Fin k t).val := by
          unfold shdSegKind; rw [dite_eq_right (by dsimp [s]; omega), dite_eq_right (by dsimp [s]; omega)]; rfl
        have hEq := (blkU1_slotShape_eq_L2 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k (blkU1Fin k t)).2.2
        rw [← hsk, hkind] at hEq; exact hEq
      have h0 := (blkU1Slot_arith tag ioIn ioOut (checkField shdU1_blkOpenGeom)
        (shdU1_blkState_i16 Rp hR hweights hinPub y.1.1 y.1.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        (shdU1_blkState_i16 Rp hR hweights hinPub y.1.1 y.1.2 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
        (shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) y.1.1 y.1.2 k.val k.isLt)
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf (cOfL1U1 ω₁)) (shdU1BlkRndOf (cOfL1U1 ω₁)) y.1.1 y.1.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf (cOfL1U1 ω₁)) (shdU1BlkRndOf (cOfL1U1 ω₁)) y.1.1 y.1.2 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
        (shdU1_bndTableAt_spec Rp hR hweights hinPub _ _ y.1.1 y.1.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        (shdU1_bndTableAt_spec Rp hR hweights hinPub _ _ y.1.1 y.1.2 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
        (shdU1BlkRndOf (cOfL1U1 ω₁) k) (FRef.blkT k).bga hβCan hαCan (FRef.blkT k).hbad
        (FRef.blkT k).recs (FRef.blkT k).recs_len (FRef.blkT k).dfs hdefAll' (blkU1Fin k t)).2.1 hkSa
      rw [← hP0eq] at h0
      exact (cubeSum_cast hnd.symm _).trans h0
    T := fun t v1 =>
      blkSlotPolyFromView P0
        (blkU1CsFromView k (FRef.blkT k).acc.claims.a clHk clBPrev clBNext
          (FRef.blkT k).haudA (FRef.blkT k).hLenH (FRef.blkT k).haudH haudBPrev haudBNext v1)
        t.val ((FRef.blkT k).dfs (blkU1Fin k t)) (rhoFullOf23 (blkU1Fin k t))
    hterm := fun y ω₁ t => by
      have hnd := (blkU1_slotND_eq tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k t).1
      have hvec : (fun i : Fin (slotN P0 t.val) =>
          vecK shdP_U ((shdP_L2Spec s).n t + 1) (rhoFullOf23 (blkU1Fin k t)) (i.cast hnd))
          = vecK shdP_U (slotN P0 t.val) (rhoFullOf23 (blkU1Fin k t)) := funext fun _ => rfl
      dsimp only
      rw [hvec]
      let c := cOfL1U1 ω₁
      let w := shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) y.1.1 y.1.2 k.val k.isLt
      refine blkU1SlotPolyK_at_vecK_eq_fromView P0 k
        (blkU1TA w (shdU1BlkRndOf c k)) (blkU1TH w (shdU1BlkRndOf c k) (FRef.blkT k).bga)
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
        (blkU1TA_rows_len _ _) (blkU1TH_rows_len _ _ _)
        (shdU1_bndTableAt_spec _ _ _ _ _ _ _ _ _).rows_len (shdU1_bndTableAt_spec _ _ _ _ _ _ _ _ _).rows_len
        (FRef.blkT k).acc.claims.a clHk clBPrev clBNext
        (FRef.blkT k).haudA (FRef.blkT k).hLenH (FRef.blkT k).haudH haudBPrev haudBNext
        ((shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).view y ω₁)
        (shdU1_D1_hvec_blkA tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef k y c)
        (shdU1_D1_hvec_blkH tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef k y c)
        (shdU1_D1_hvec_bnd tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        (shdU1_D1_hvec_bnd tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
        t.val ((FRef.blkT k).dfs (blkU1Fin k t)) (rhoFullOf23 (blkU1Fin k t)) (by simp [rhoFullOf23]; rfl)
        (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact challengeFp2Of_canon _)
        (fun p hp => by
          have hclMem := ((FRef.blkT k).slot_spec (blkU1Fin k t)).2.2.2.2.2.2.2.2 p hp
          dsimp only at hclMem ⊢
          cases hcm : p.cm with
          | a => rw [hcm] at hclMem; exact hclMem
          | h => rw [hcm] at hclMem; obtain ⟨z, hz, hzp⟩ := hclMem; exact ⟨z, List.mem_append_left _ hz, hzp⟩
          | inp =>
            rw [hcm] at hclMem; obtain ⟨z, hz, hzp⟩ := hclMem
            refine ⟨z, ?_, hzp⟩
            unfold clBPrev shdU1_clB; rw [dite_eq_left k.isLt]; exact List.mem_append_right _ hz
          | out =>
            rw [hcm] at hclMem; obtain ⟨z, hz, hzp⟩ := hclMem
            refine ⟨z, ?_, hzp⟩
            unfold clBNext shdU1_clB
            by_cases hlt : k.val + 1 < 26
            · rw [dite_eq_left hlt]; exact List.mem_append_left _ (by rw [FRef.crAt_succ k]; exact hz)
            · rw [dite_eq_right hlt]
              have hfin : (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin 27) = ⟨26, by decide⟩ := Fin.ext (by change k.val + 1 = 26; have := k.isLt; omega)
              exact List.mem_append_left _ (by rw [← hfin, FRef.crAt_succ k]; exact hz))
    hsumH := fun y ω₁ t hkind =>
      blkU1Slot_host_cubeSum_eq_shdSegHosts tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp hR hweights hinPub
        k hc0 y.1 (cOfL1U1 ω₁) (FRef.blkT k).bga hβCan hαCan (FRef.blkT k).hbad
        (FRef.blkT k).recs (FRef.blkT k).recs_len (FRef.blkT k).dfs hdefAll (fun _ _ => rfl) t hkind
    θ := θ0.toK shdP_U
    P := segMOpenPub s fs0 θ0 rs0 idxs0 (idxsOf_lt 12 vf _)
    hm := hPub.1
    hmF := hPub.2.1
    hy := hPub.2.2.1
    hsum := hPub.2.2.2.1
    hW := segMOpenPub_hW s fs0 (fun f hf tm htm _ => (hFsCode.1 f hf tm htm).elim fun _ h => h) θ0 rs0 idxs0 (idxsOf_lt 12 vf _)
    hpad := hPub.2.2.2.2
    w := segMaskW s
    hlay := segMOpenPub_hlay s hc0 (fun t => (ch0Of23 (blkU1Fin k t)).toK shdP_U)
      (fun t => vecK shdP_U ((shdP_L2Spec s).n t + 1) (rhoFullOf23 (blkU1Fin k t)))
      fs0 hFsCode.2.1 (fun f hf tm htm => (hFsCode.1 f hf tm htm).elim fun h _ => h)
      (fun a i => hFsCode.2.2 a i (by omega)) θ0 rs0 idxs0 (idxsOf_lt 12 vf _) }

/-- Concrete W16R2 Level-2 `ShdSegL2Data` for interior block `k : Fin 26` (`s = k + 1`). -/
noncomputable def shdU1_D2_blk {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) (k : Fin 26) :
    ShdSegL2Data GF shdP_K (AdmAt Rp verdict) (ShdL1Coins GF shdU1_L1Spec)
      (ShdL1View GF shdP_K shdU1_L1Spec (shdU1_ks vf))
      (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).view
      (shdSegKind ⟨k.val + 1, by omega⟩)
      (shdSegHosts (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef) ⟨k.val + 1, by omega⟩)
      shdP_U (7 : GF) (shdP_L2Spec ⟨k.val + 1, by omega⟩) (shdU1_qs vf ⟨k.val + 1, by omega⟩) :=
  shdSegL2DataCastU1 (shdU1_qs_blk vf k).symm
    (shdU1_D2_blk_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef k)

/-- Raw concrete W16R2 Level-2 `ShdSegL2Data` for Stage `OUT-C` (`s = 27`). -/
noncomputable def shdU1_D2_outc_raw {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) :
    ShdSegL2Data GF shdP_K (AdmAt Rp verdict) (ShdL1Coins GF shdU1_L1Spec)
      (ShdL1View GF shdP_K shdU1_L1Spec (shdU1_ks vf))
      (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).view
      (shdSegKind ⟨27, by decide⟩)
      (shdSegHosts (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef) ⟨27, by decide⟩)
      shdP_U (7 : GF) (shdP_L2Spec ⟨27, by decide⟩) (nodupCols (idxsOf 12 vf (outcU1MoBase + 21))).length :=
  let s : Fin 28 := ⟨27, by decide⟩
  let vRef := (classifySpecP Rp (refInput Rp hne verdict).1).getD 0
  let P0 := (shdU1Vo tag Rp wDigest bOutRow vRef).bp
  let bjOf : Fin 8 → ℕ := fun t => outcU1SlBase + slotsFixedLen P0 0 t.val
  let ch0Of : Fin 8 → Fp2 := fun t => challengeFp2Of (vf (bjOf t + P0.draws t.val + 1))
  let rhoFullOf : Fin 8 → List Fp2 := fun t =>
    (List.range (slotN P0 t.val)).map (fun r => challengeFp2Of (vf (bjOf t + P0.draws t.val + 3 + 2 * r + 1)))
  let hc0 := shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
  let fs0 := FRef.outcT.acc.fs ++ FRef.outcT.acc.hostFs
  let θ0 := challengeFp2Of (vf outcU1MoBase)
  let rs0 := (List.range (2 * 8 + 2)).map (fun j => challengeFp2Of (vf (outcU1MoBase + 2 + j)))
  let idxs0 := idxsOf 12 vf (outcU1MoBase + 21)
  let clH27 := FRef.outcT.acc.claims.h ++ [(shdU1Vo tag Rp wDigest bOutRow vRef).lay.logupSumClaim]
  let clB26 := shdU1_clB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨26, by decide⟩
  let haudB26 := shdU1_haudB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨26, by decide⟩
  have hArith : ∀ (y : AdmAt Rp verdict) (ω₁ : ShdL1Coins GF shdU1_L1Spec) (t : Fin 8),
      let c := cOfL1U1 ω₁
      let w := outcWitness_of_adm Rp houtPub y.1.1 y.1.2
      let TB26 := shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨26, by decide⟩
      let cs := outcCs (shdP_outcTA Rp w (shdU1OutcRndOf c))
        (shdP_outcTH Rp w (shdU1OutcRndOf c) (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero)) TB26
      IndDegLE ((shdP_L2Spec s).d t) (slotPolyK P0 (fun _ => 14) cs t.val (FRef.outcT.dfs t))
        ∧ (outcKind t = .standalone → cubeSum (slotPolyK P0 (fun _ => 14) cs t.val (FRef.outcT.dfs t)) = 0)
        ∧ (outcKind t = .priv → cubeSum (slotPolyK P0 (fun _ => 14) cs t.val (FRef.outcT.dfs t)) = outcPrivSum Rp w t.val)
        ∧ (t.val = 2 → cubeSum (slotPolyK P0 (fun _ => 14) cs t.val (FRef.outcT.dfs t))
              = ((FRef.outcT.recs[2]'(by rw [FRef.outcT.recs_len]; omega)).draws.getD 5 Fp2.zero).toK shdP_U * outcPrivSum Rp w 1
            ∧ (FRef.outcT.dfs t).hosted = [(1, (FRef.outcT.recs[2]'(by rw [FRef.outcT.recs_len]; omega)).draws.getD 5 Fp2.zero)])
        ∧ (t.val = 4 → cubeSum (slotPolyK P0 (fun _ => 14) cs t.val (FRef.outcT.dfs t))
              = ((FRef.outcT.recs[4]'(by rw [FRef.outcT.recs_len]; omega)).draws.getD 14 Fp2.zero).toK shdP_U * outcPrivSum Rp w 3
            ∧ (FRef.outcT.dfs t).hosted = [(3, (FRef.outcT.recs[4]'(by rw [FRef.outcT.recs_len]; omega)).draws.getD 14 Fp2.zero)]) := fun y ω₁ t => by
    have hvEq : (outcWitness_of_adm Rp houtPub y.1.1 y.1.2).v = vRef :=
      (outcWitness_of_adm_v Rp houtPub y.1.1 y.1.2).trans (refInput_verdict_eq Rp hne verdict y).symm
    have hsp := FRef.outcT.slot_spec t
    dsimp only at hsp
    let dr := (List.range (P0.draws t.val)).map (fun j => challengeFp2Of (vf (bjOf t + j)))
    have hdefW : (shdU1Vo tag Rp wDigest bOutRow (outcWitness_of_adm Rp houtPub y.1.1 y.1.2).v).bp.define t.val
        (Exec.Block.histOf (OutcV.bga FRef.outcT.ch).1 (OutcV.bga FRef.outcT.ch).2.1 (OutcV.bga FRef.outcT.ch).2.2 (FRef.outcT.recs.take t.val))
        dr = .ok (FRef.outcT.dfs t) := by
      rw [hvEq]; exact hsp.2.1
    have hOA := outcU1Slot_arith tag Rp houtPub wDigest bOutRow (outcWitness_of_adm Rp houtPub y.1.1 y.1.2)
      (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf (cOfL1U1 ω₁)) (shdU1BlkRndOf (cOfL1U1 ω₁)) y.1.1 y.1.2 ⟨26, by decide⟩)
      (shdU1_bndTableAt_last_outcSpec Rp hR hweights hinPub houtPub _ _ y.1.1 y.1.2)
      (shdU1OutcRndOf (cOfL1U1 ω₁)) FRef.outcT.ch
      (fun a ha => by rw [FRef.outcT.ch_eq] at ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact challengeFp2Of_canon _)
      FRef.outcT.hbad t (FRef.outcT.recs.take t.val) dr
      (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact challengeFp2Of_canon _)
      (by simp only [dr, P0, List.length_map, List.length_range]; rw [hvEq]) (FRef.outcT.dfs t) hdefW
    rw [hvEq] at hOA
    refine ⟨hOA.1, hOA.2.1, hOA.2.2.1, ?_, ?_⟩
    · intro ht2
      have hdr2 : (FRef.outcT.recs[2]'(by rw [FRef.outcT.recs_len]; omega)).draws = dr := by
        have htEq : t = ⟨2, by decide⟩ := Fin.ext ht2
        subst htEq; exact hsp.2.2.2.1
      rw [hdr2]; exact hOA.2.2.2.1 ht2
    · intro ht4
      have hdr4 : (FRef.outcT.recs[4]'(by rw [FRef.outcT.recs_len]; omega)).draws = dr := by
        have htEq : t = ⟨4, by decide⟩ := Fin.ext ht4
        subst htEq; exact hsp.2.2.2.1
      rw [hdr4]; exact hOA.2.2.2.2 ht4
  have hHostOutc : ∀ t : Fin (shdSegNS s), shdSegKind s t = .host →
      (FRef.outcT.dfs t).hosted.map (fun hk => (hk.1, hk.2.toK shdP_U))
        = (shdSegHosts hc0 s t).map (fun p => (p.1.val, p.2))
      ∧ ∀ hk ∈ (FRef.outcT.dfs t).hosted, hk.1 < t.val := fun t ht => by
    let dr := (List.range (P0.draws t.val)).map (fun j => challengeFp2Of (vf (bjOf t + j)))
    have hvRefEq : (outcWitness_of_adm Rp houtPub (refInput Rp hne verdict).1 (refInput Rp hne verdict).2).v = vRef :=
      outcWitness_of_adm_v Rp houtPub (refInput Rp hne verdict).1 (refInput Rp hne verdict).2
    have hOA := outcU1Slot_arith tag Rp houtPub wDigest bOutRow
      (outcWitness_of_adm Rp houtPub (refInput Rp hne verdict).1 (refInput Rp hne verdict).2)
      (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf default) (shdU1BlkRndOf default) (refInput Rp hne verdict).1 (refInput Rp hne verdict).2 ⟨26, by decide⟩)
      (shdU1_bndTableAt_last_outcSpec Rp hR hweights hinPub houtPub _ _ (refInput Rp hne verdict).1 (refInput Rp hne verdict).2)
      (shdU1OutcRndOf default) FRef.outcT.ch
      (fun a ha => by rw [FRef.outcT.ch_eq] at ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact challengeFp2Of_canon _)
      FRef.outcT.hbad t (FRef.outcT.recs.take t.val) dr
      (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact challengeFp2Of_canon _)
      (by simp only [dr, P0, List.length_map, List.length_range]; rw [hvRefEq]) (FRef.outcT.dfs t)
      (by rw [hvRefEq]; exact (FRef.outcT.slot_spec t).2.1)
    dsimp only [s] at ht ⊢
    rw [shdSegKind_outc_u1] at ht
    rw [shdSegHosts_outc_u1]
    fin_cases t <;> simp [outcKind] at ht
    · have h2 := (hOA.2.2.2.1 rfl).2
      have hdr2 : (FRef.outcT.recs[2]'(by rw [FRef.outcT.recs_len]; omega)).draws
          = (List.range (P0.draws 2)).map (fun j => challengeFp2Of (vf (bjOf ⟨2, by decide⟩ + j))) :=
        (FRef.outcT.slot_spec ⟨2, by decide⟩).2.2.2.1
      rw [h2]; dsimp only [dr]; rw [← hdr2]
      exact ⟨by dsimp only [outcHosts, hc0, shdU1_hc]; rfl,
        fun hk hmem => by rw [List.mem_singleton.mp hmem]; dsimp only; decide⟩
    · have h4 := (hOA.2.2.2.2 rfl).2
      have hdr4 : (FRef.outcT.recs[4]'(by rw [FRef.outcT.recs_len]; omega)).draws
          = (List.range (P0.draws 4)).map (fun j => challengeFp2Of (vf (bjOf ⟨4, by decide⟩ + j))) :=
        (FRef.outcT.slot_spec ⟨4, by decide⟩).2.2.2.1
      rw [h4]; dsimp only [dr]; rw [← hdr4]
      exact ⟨by dsimp only [outcHosts, hc0, shdU1_hc]; rfl,
        fun hk hmem => by rw [List.mem_singleton.mp hmem]; dsimp only; decide⟩
  have hFsCode := slotAcc_codeFuns_hW_hlay s P0 hc0
    (fun t => (outcU1_slotShape_eq_L2 tag Rp wDigest bOutRow vRef t).2.2)
    (fun t => outcU1_slotND_eq tag Rp wDigest bOutRow vRef t)
    (shdU1_L2_slotN_lt_64 s)
    ch0Of rhoFullOf
    (fun t => by simp only [rhoFullOf, List.length_map, List.length_range]; exact (outcU1_slotND_eq tag Rp wDigest bOutRow vRef t).1)
    FRef.outcT.dfs hHostOutc fs0
    (by
      rw [FRef.outcT.fs_terms]
      refine congrArg₂ List.append (List.flatMap_congr fun t _ => ?_) (List.filterMap_congr fun t _ => ?_)
      · dsimp only [P0, vRef, ch0Of, rhoFullOf, bjOf, outcU1SlBase]; rfl
      · dsimp only [P0, vRef, ch0Of, bjOf, outcU1SlBase]
        cases hkP : (shdU1Vo tag Rp wDigest bOutRow ((classifySpecP Rp (refInput Rp hne verdict).1).getD 0)).bp.kind t.val with
        | standalone => rfl
        | priv => rfl
        | host =>
          have hkindH : shdSegKind s t = .host := by
            have hk := (outcU1_slotShape_eq_L2 tag Rp wDigest bOutRow vRef t).2.2
            dsimp only [s, vRef] at hk ⊢
            exact (shdSegKind_outc_u1 ⟨t.val, t.isLt⟩).trans
              (by rw [hkP] at hk; fin_cases t <;> (simp [outcKind] at hk ⊢; try rfl))
          refine congrArg Option.some (congrArg ((t.val, _) :: ·) (List.map_congr_left fun hk hmem => ?_))
          have hlt := (hHostOutc t hkindH).2 hk hmem
          have hltS : hk.1 < shdSegNS s := lt_trans hlt t.isLt
          have hlt8 : hk.1 < 8 := lt_trans hlt t.isLt
          rw [dite_eq_left hltS]
          have hcsAcc : (FRef.outcT.accs t).cs = FRef.outcT.acc.cs.take t.val := (FRef.outcT.slot_spec t).2.2.1
          have hcsGet : (FRef.outcT.accs t).cs.getD hk.1 Fp2.zero = ch0Of ⟨hk.1, hlt8⟩ := by
            rw [hcsAcc, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt,
              List.getElem?_eq_getElem (by rw [FRef.outcT.cs_len]; exact hlt8), Option.getD_some]
            exact (FRef.outcT.slot_spec ⟨hk.1, hlt8⟩).2.2.2.2.1
          dsimp only [ch0Of, bjOf, outcU1SlBase, P0, vRef] at hcsGet
          rw [hcsGet])
  have hPub := segMOpenPub_facts s fs0 θ0 rs0 idxs0 (idxsOf_length 12 vf _) (idxsOf_lt 12 vf _)
  { hd := fun t => (shdP_L2_slot_bounds s t).1
    hdc := fun t => (shdP_L2_slot_bounds s t).2.2.1
    c := fun t => (ch0Of t).toK shdP_U
    hc := fun t => fp2_toK_ne_zero_of_isZero_false (challengeFp2Of_canon _) (FRef.outcT.slot_spec t).1
    ρ := fun t => vecK shdP_U ((shdP_L2Spec s).n t + 1) (rhoFullOf t)
    f := fun y ω₁ t x =>
      let c := cOfL1U1 ω₁
      let w := outcWitness_of_adm Rp houtPub y.1.1 y.1.2
      let TB26 := shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨26, by decide⟩
      let cs := outcCs (shdP_outcTA Rp w (shdU1OutcRndOf c))
        (shdP_outcTH Rp w (shdU1OutcRndOf c) (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero)) TB26
      slotPolyK P0 (fun _ => 14) cs t.val (FRef.outcT.dfs t)
        (fun i => x (i.cast (outcU1_slotND_eq tag Rp wDigest bOutRow vRef t).1))
    hf := fun y ω₁ t => by
      have hnd := (outcU1_slotND_eq tag Rp wDigest bOutRow vRef t).1
      exact indDegLE_cast hnd.symm _ (hArith y ω₁ t).1
    hstd := fun y ω₁ t hkind => by
      have hnd := (outcU1_slotND_eq tag Rp wDigest bOutRow vRef t).1
      have hk' : outcKind t = .standalone := by rwa [shdSegKind_outc_u1] at hkind
      exact (cubeSum_cast hnd.symm _).trans ((hArith y ω₁ t).2.1 hk')
    T := fun t v1 =>
      slotPolyFromView P0 (fun _ => 14)
        (outcU1CsFromView FRef.outcT.acc.claims.a clH27 clB26 FRef.outcT.haudA FRef.outcT.hLenH FRef.outcT.haudH haudB26 v1)
        t.val (FRef.outcT.dfs t) (rhoFullOf t)
    hterm := fun y ω₁ t => by
      have hnd := (outcU1_slotND_eq tag Rp wDigest bOutRow vRef t).1
      have hvec : (fun i : Fin (slotN P0 t.val) =>
          vecK shdP_U ((shdP_L2Spec s).n t + 1) (rhoFullOf t) (i.cast hnd))
          = vecK shdP_U (slotN P0 t.val) (rhoFullOf t) := funext fun _ => rfl
      dsimp only
      rw [hvec]
      let c := cOfL1U1 ω₁
      let w := outcWitness_of_adm Rp houtPub y.1.1 y.1.2
      refine outcU1SlotPolyK_at_vecK_eq_fromView P0
        (shdP_outcTA Rp w (shdU1OutcRndOf c))
        (shdP_outcTH Rp w (shdU1OutcRndOf c) (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero))
        (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨26, by decide⟩)
        (shdP_outcTA_rows_len _ _ _) (shdP_outcTH_rows_len _ _ _ _ _)
        (shdU1_bndTableAt_spec _ _ _ _ _ _ _ _ _).rows_len
        FRef.outcT.acc.claims.a clH27 clB26 FRef.outcT.haudA FRef.outcT.hLenH FRef.outcT.haudH haudB26
        ((shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).view y ω₁)
        (shdU1_D1_hvec_outcA tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c)
        (shdU1_D1_hvec_outcH tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c)
        (shdU1_D1_hvec_bnd tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c ⟨26, by decide⟩)
        t.val (FRef.outcT.dfs t) (rhoFullOf t) (by simp [rhoFullOf])
        (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact challengeFp2Of_canon _)
        (fun p hp => by
          have hclMem := (FRef.outcT.slot_spec t).2.2.2.2.2.2.2.2 p hp
          dsimp only at hclMem ⊢
          cases hcm : p.cm with
          | a => rw [hcm] at hclMem; exact hclMem
          | h => rw [hcm] at hclMem; obtain ⟨z, hz, hzp⟩ := hclMem; exact ⟨z, List.mem_append_left _ hz, hzp⟩
          | inp =>
            rw [hcm] at hclMem; obtain ⟨z, hz, hzp⟩ := hclMem
            refine ⟨z, ?_, hzp⟩
            unfold clB26 shdU1_clB; rw [dite_eq_right (by decide : ¬ (26 < 26))]; exact List.mem_append_right _ hz
          | out => trivial)
    hsumH := fun y ω₁ t hkind => by
      let c := cOfL1U1 ω₁
      let w := outcWitness_of_adm Rp houtPub y.1.1 y.1.2
      let TB26 := shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨26, by decide⟩
      let cs := outcCs (shdP_outcTA Rp w (shdU1OutcRndOf c))
        (shdP_outcTH Rp w (shdU1OutcRndOf c) (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero)) TB26
      dsimp only [s] at hkind ⊢
      have ht24 : t = ⟨2, by decide⟩ ∨ t = ⟨4, by decide⟩ := by
        rw [shdSegKind_outc_u1] at hkind
        have hlt8 : t.val < 8 := t.isLt
        match ht : t.val with
        | 2 => exact Or.inl (Fin.ext ht)
        | 4 => exact Or.inr (Fin.ext ht)
        | 0 => exfalso; have : t = ⟨0, by decide⟩ := Fin.ext ht; subst this; cases hkind
        | 1 => exfalso; have : t = ⟨1, by decide⟩ := Fin.ext ht; subst this; cases hkind
        | 3 => exfalso; have : t = ⟨3, by decide⟩ := Fin.ext ht; subst this; cases hkind
        | 5 => exfalso; have : t = ⟨5, by decide⟩ := Fin.ext ht; subst this; cases hkind
        | 6 => exfalso; have : t = ⟨6, by decide⟩ := Fin.ext ht; subst this; cases hkind
        | 7 => exfalso; have : t = ⟨7, by decide⟩ := Fin.ext ht; subst this; cases hkind
        | n + 8 => omega
      rcases ht24 with rfl | rfl
      · have h2 := ((hArith y ω₁ ⟨2, by decide⟩).2.2.2.1 rfl).1
        have h1 := (hArith y ω₁ ⟨1, by decide⟩).2.2.1 rfl
        have hnd2 := (outcU1_slotND_eq tag Rp wDigest bOutRow vRef ⟨2, by decide⟩).1
        have hnd1 := (outcU1_slotND_eq tag Rp wDigest bOutRow vRef ⟨1, by decide⟩).1
        rw [shdSegHosts_outc_u1]
        change _ = hc0.νOut₂ * cubeSum (fun x => slotPolyK P0 (fun _ => 14) cs 1 (FRef.outcT.dfs ⟨1, by decide⟩) (fun i => x (i.cast hnd1))) + 0
        rw [add_zero]
        have hL : cubeSum (fun x => slotPolyK P0 (fun _ => 14) cs 2 (FRef.outcT.dfs ⟨2, by decide⟩) (fun i => x (i.cast hnd2)))
            = cubeSum (slotPolyK P0 (fun _ => 14) cs 2 (FRef.outcT.dfs ⟨2, by decide⟩)) :=
          cubeSum_cast hnd2.symm _
        have hR_sum : cubeSum (fun x => slotPolyK P0 (fun _ => 14) cs 1 (FRef.outcT.dfs ⟨1, by decide⟩) (fun i => x (i.cast hnd1)))
            = cubeSum (slotPolyK P0 (fun _ => 14) cs 1 (FRef.outcT.dfs ⟨1, by decide⟩)) :=
          cubeSum_cast hnd1.symm _
        dsimp only [cs, w, c, TB26] at hL hR_sum h2 h1 ⊢
        exact (hL.trans h2).trans ((congrArg (· * _) (show _ = hc0.νOut₂ from rfl)).trans (congrArg (hc0.νOut₂ * ·) (h1.symm.trans hR_sum.symm)))
      · have h4 := ((hArith y ω₁ ⟨4, by decide⟩).2.2.2.2 rfl).1
        have h3 := (hArith y ω₁ ⟨3, by decide⟩).2.2.1 rfl
        have hnd4 := (outcU1_slotND_eq tag Rp wDigest bOutRow vRef ⟨4, by decide⟩).1
        have hnd3 := (outcU1_slotND_eq tag Rp wDigest bOutRow vRef ⟨3, by decide⟩).1
        rw [shdSegHosts_outc_u1]
        change _ = hc0.νOut₄ * cubeSum (fun x => slotPolyK P0 (fun _ => 14) cs 3 (FRef.outcT.dfs ⟨3, by decide⟩) (fun i => x (i.cast hnd3))) + 0
        rw [add_zero]
        have hL : cubeSum (fun x => slotPolyK P0 (fun _ => 14) cs 4 (FRef.outcT.dfs ⟨4, by decide⟩) (fun i => x (i.cast hnd4)))
            = cubeSum (slotPolyK P0 (fun _ => 14) cs 4 (FRef.outcT.dfs ⟨4, by decide⟩)) :=
          cubeSum_cast hnd4.symm _
        have hR_sum : cubeSum (fun x => slotPolyK P0 (fun _ => 14) cs 3 (FRef.outcT.dfs ⟨3, by decide⟩) (fun i => x (i.cast hnd3)))
            = cubeSum (slotPolyK P0 (fun _ => 14) cs 3 (FRef.outcT.dfs ⟨3, by decide⟩)) :=
          cubeSum_cast hnd3.symm _
        dsimp only [cs, w, c, TB26] at hL hR_sum h4 h3 ⊢
        exact (hL.trans h4).trans ((congrArg (· * _) (show _ = hc0.νOut₄ from rfl)).trans (congrArg (hc0.νOut₄ * ·) (h3.symm.trans hR_sum.symm)))
    θ := θ0.toK shdP_U
    P := segMOpenPub s fs0 θ0 rs0 idxs0 (idxsOf_lt 12 vf _)
    hm := hPub.1
    hmF := hPub.2.1
    hy := hPub.2.2.1
    hsum := hPub.2.2.2.1
    hW := segMOpenPub_hW s fs0 (fun f hf tm htm _ => (hFsCode.1 f hf tm htm).elim fun _ h => h) θ0 rs0 idxs0 (idxsOf_lt 12 vf _)
    hpad := hPub.2.2.2.2
    w := segMaskW s
    hlay := segMOpenPub_hlay s hc0 (fun t => (ch0Of t).toK shdP_U)
      (fun t => vecK shdP_U ((shdP_L2Spec s).n t + 1) (rhoFullOf t))
      fs0 hFsCode.2.1 (fun f hf tm htm => (hFsCode.1 f hf tm htm).elim fun h _ => h) hFsCode.2.2 θ0 rs0 idxs0 (idxsOf_lt 12 vf _) }

/-- Concrete W16R2 Level-2 `ShdSegL2Data` for Stage `OUT-C` (`s = 27`). -/
noncomputable def shdU1_D2_outc {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) :
    ShdSegL2Data GF shdP_K (AdmAt Rp verdict) (ShdL1Coins GF shdU1_L1Spec)
      (ShdL1View GF shdP_K shdU1_L1Spec (shdU1_ks vf))
      (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).view
      (shdSegKind ⟨27, by decide⟩)
      (shdSegHosts (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef) ⟨27, by decide⟩)
      shdP_U (7 : GF) (shdP_L2Spec ⟨27, by decide⟩) (shdU1_qs vf ⟨27, by decide⟩) :=
  shdSegL2DataCastU1 (shdU1_qs_outc vf).symm
    (shdU1_D2_outc_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef)

/-- **Complete W16R2 Level-2 `ShdSegL2Data` across all 28 segments (`IN-C`, 26× `Blk`, `OUT-C`)**. -/
noncomputable def shdU1_D2 {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf) (s : Fin 28) :
    ShdSegL2Data GF shdP_K (AdmAt Rp verdict) (ShdL1Coins GF shdU1_L1Spec)
      (ShdL1View GF shdP_K shdU1_L1Spec (shdU1_ks vf))
      (shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).view
      (shdSegKind s)
      (shdSegHosts (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef) s)
      shdP_U (7 : GF) (shdP_L2Spec s) (shdU1_qs vf s) :=
  if h0 : s.val = 0 then
    (Fin.ext h0.symm : (⟨0, by decide⟩ : Fin 28) = s) ▸
      shdU1_D2_inc tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
  else if h27 : s.val = 27 then
    (Fin.ext h27.symm : (⟨27, by decide⟩ : Fin 28) = s) ▸
      shdU1_D2_outc tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
  else
    (Fin.ext (by dsimp; omega) : (⟨(s.val - 1) + 1, by omega⟩ : Fin 28) = s) ▸
      shdU1_D2_blk tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨s.val - 1, by omega⟩

/-! ### `shdU1_D2` View Projection Lemmas -/

theorem shdU1_D2_view_inc_fst {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) :
    ((shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef ⟨0, by decide⟩).view y c.1 (c.2 ⟨0, by decide⟩)).1.1
      = ((shdU1_D2_inc_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef).view y c.1 (c.2 ⟨0, by decide⟩)).1.1 := by
  delta shdU1_D2 shdU1_D2_inc; dsimp only
  rw [dite_eq_left rfl]
  exact shdSegL2DataCastU1_view_fst (shdU1_qs_zero vf).symm _ y c.1 _

theorem shdU1_D2_view_inc_mOpen {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) :
    (shdU1_qs_zero vf ▸ ((shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef ⟨0, by decide⟩).view y c.1 (c.2 ⟨0, by decide⟩)).1.2)
      = ((shdU1_D2_inc_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef).view y c.1 (c.2 ⟨0, by decide⟩)).1.2 := by
  have hD : shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef ⟨0, by decide⟩
      = shdU1_D2_inc tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef := by
    unfold shdU1_D2; exact dite_eq_left rfl
  rw [hD]; delta shdU1_D2_inc
  exact shdSegL2DataCastU1_view_mOpen (shdU1_qs_zero vf).symm (shdU1_qs_zero vf) _ y c.1 _

theorem shdU1_D2_view_inc_snd {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) :
    ((shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef ⟨0, by decide⟩).view y c.1 (c.2 ⟨0, by decide⟩)).2
      = ((shdU1_D2_inc_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef).view y c.1 (c.2 ⟨0, by decide⟩)).2 := by
  delta shdU1_D2 shdU1_D2_inc; dsimp only
  rw [dite_eq_left rfl]
  exact shdSegL2DataCastU1_view_snd (shdU1_qs_zero vf).symm _ y c.1 _

theorem shdU1_D2_view_blk {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (k : Fin 26) :
    (shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef ⟨k.val + 1, by omega⟩).view y c.1 (c.2 ⟨k.val + 1, by omega⟩)
      = (shdU1_D2_blk tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef k).view y c.1 (c.2 ⟨k.val + 1, by omega⟩) := by
  unfold shdU1_D2
  rw [dite_eq_right (by omega : ¬ (k.val + 1 = 0)), dite_eq_right (by omega : ¬ (k.val + 1 = 27))]
  have hkEq : (⟨(k.val + 1) - 1, by omega⟩ : Fin 26) = k := Fin.ext (Nat.add_sub_cancel k.val 1)
  have hfinEq : (⟨((k.val + 1) - 1) + 1, by omega⟩ : Fin 28) = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hgen : ∀ (k' : Fin 26) (hk' : k' = k) (hs : (⟨k'.val + 1, by omega⟩ : Fin 28) = ⟨k.val + 1, by omega⟩),
      (hs ▸ shdU1_D2_blk tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
        hne verdict vf FRef k').view y c.1 (c.2 ⟨k.val + 1, by omega⟩)
        = (shdU1_D2_blk tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef k).view y c.1 (c.2 ⟨k.val + 1, by omega⟩) := by
    rintro k' hk' hs; subst hk'; cases hs; rfl
  exact hgen _ hkEq hfinEq

theorem shdU1_D2_view_blk_fst {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (k : Fin 26) :
    ((shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef ⟨k.val + 1, by omega⟩).view y c.1 (c.2 ⟨k.val + 1, by omega⟩)).1.1
      = ((shdU1_D2_blk_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef k).view y c.1 (c.2 ⟨k.val + 1, by omega⟩)).1.1 := by
  rw [shdU1_D2_view_blk]
  delta shdU1_D2_blk
  exact shdSegL2DataCastU1_view_fst (shdU1_qs_blk vf k).symm _ y c.1 _

theorem shdU1_D2_view_blk_mOpen {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (k : Fin 26) :
    (shdU1_qs_blk vf k ▸ ((shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef ⟨k.val + 1, by omega⟩).view y c.1 (c.2 ⟨k.val + 1, by omega⟩)).1.2)
      = ((shdU1_D2_blk_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef k).view y c.1 (c.2 ⟨k.val + 1, by omega⟩)).1.2 := by
  rw [shdU1_D2_view_blk]
  delta shdU1_D2_blk
  exact shdSegL2DataCastU1_view_mOpen (shdU1_qs_blk vf k).symm (shdU1_qs_blk vf k) _ y c.1 _

theorem shdU1_D2_view_blk_snd {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (k : Fin 26) :
    ((shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef ⟨k.val + 1, by omega⟩).view y c.1 (c.2 ⟨k.val + 1, by omega⟩)).2
      = ((shdU1_D2_blk_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef k).view y c.1 (c.2 ⟨k.val + 1, by omega⟩)).2 := by
  rw [shdU1_D2_view_blk]
  delta shdU1_D2_blk
  exact shdSegL2DataCastU1_view_snd (shdU1_qs_blk vf k).symm _ y c.1 _

theorem shdU1_D2_view_outc_fst {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) :
    ((shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef ⟨27, by decide⟩).view y c.1 (c.2 ⟨27, by decide⟩)).1.1
      = ((shdU1_D2_outc_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef).view y c.1 (c.2 ⟨27, by decide⟩)).1.1 := by
  delta shdU1_D2 shdU1_D2_outc; dsimp only
  rw [dite_eq_right (by decide : ¬ (27 = 0)), dite_eq_left rfl]
  exact shdSegL2DataCastU1_view_fst (shdU1_qs_outc vf).symm _ y c.1 _

theorem shdU1_D2_view_outc_mOpen {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) :
    (shdU1_qs_outc vf ▸ ((shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef ⟨27, by decide⟩).view y c.1 (c.2 ⟨27, by decide⟩)).1.2)
      = ((shdU1_D2_outc_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef).view y c.1 (c.2 ⟨27, by decide⟩)).1.2 := by
  have hD : shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef ⟨27, by decide⟩
      = shdU1_D2_outc tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef := by
    unfold shdU1_D2; rw [dite_eq_right (by decide : ¬ (27 = 0)), dite_eq_left rfl]
  rw [hD]; delta shdU1_D2_outc
  exact shdSegL2DataCastU1_view_mOpen (shdU1_qs_outc vf).symm (shdU1_qs_outc vf) _ y c.1 _

theorem shdU1_D2_view_outc_snd {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) :
    ((shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      hne verdict vf FRef ⟨27, by decide⟩).view y c.1 (c.2 ⟨27, by decide⟩)).2
      = ((shdU1_D2_outc_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict vf FRef).view y c.1 (c.2 ⟨27, by decide⟩)).2 := by
  delta shdU1_D2 shdU1_D2_outc; dsimp only
  rw [dite_eq_right (by decide : ¬ (27 = 0)), dite_eq_left rfl]
  exact shdSegL2DataCastU1_view_snd (shdU1_qs_outc vf).symm _ y c.1 _

end Level2DataU1


/-! ## 4. Pure-View Receipt Reconstruction (`shdU1_Rc`) & Exact Byte-Level Equality (`shdU1_hout`) -/

section ReceiptReconAndHoutU1

attribute [local irreducible] shdU1BlkBase shdU1OutcBase blkSegFixedU1Len outcSegFixedU1Len incSegFixedU1Len
  levelsOfV posTagOfV idxsOfU1

private noncomputable def shdU1_Rc_inc {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (vw : ShdView GF shdP_K shdU1_L1Spec shdP_L2Spec (shdU1_ks vf) (shdU1_qs vf)) : List UInt8 :=
  let v1 := vw.1
  let v2 := vw.2
  let hc0 := shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
  let V0 := shdVi tag Rp embDigest bInRow
  let P0 := V0.bp (incCtx V0.pub FRef.incT.ch)
  let elog0 := incElog V0.pub 14
  let clH0 := FRef.incT.acc.claims.h ++ [V0.lay.logupSumClaim]
  let c0 := (incTeClaimU1_of_trace tag Rp embDigest bInRow _ default vf FRef.incT).choose
  let clB0 := shdU1_clB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨0, by decide⟩
  let haudB0 := shdU1_haudB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨0, by decide⟩
  let incCsV := incU1CsFromView FRef.incT.acc.claims.a clH0 c0 clB0 FRef.incT.haudA FRef.incT.hLenH FRef.incT.haudH haudB0 v1
  let sps0 : List SlotProof := List.ofFn fun t : Fin 4 =>
    let bj := incU1SlBase + slotsFixedLen P0 0 t.val
    let rhoFull := (List.range (slotN P0 t.val)).map (fun r => challengeFp2Of (vf (bj + P0.draws t.val + 3 + 2 * r + 1)))
    let n := (Exec.Block.slotShape P0 t.val).1
    let tms := stgPrivValsFromView (atLog P0 (elog0 t.val)) incCsV (rhoFull.take n) (rhoFull.drop n) (FRef.incT.dfs t).tabs
    slotProofRecon (shdSegKind ⟨0, by decide⟩) (shdSegHosts hc0 ⟨0, by decide⟩)
      (fun u => (challengeFp2Of (vf (incU1SlBase + slotsFixedLen P0 0 u.val + P0.draws u.val + 1))).toK shdP_U)
      (v2 ⟨0, by decide⟩).1.1 t tms
  let hqs0 : shdU1_qs vf ⟨0, by decide⟩ = (nodupCols (idxsOf 12 vf (incU1MoBase + 13))).length := shdU1_qs_zero vf
  let mO0 := segMOpenRecon ⟨0, by decide⟩ (idxsOf 12 vf (incU1MoBase + 13)) (idxsOf_lt 12 vf _)
    (levelsOfV vf 12 (4104 + 65535 + 5 + 32767 + 3)) (hqs0 ▸ (v2 ⟨0, by decide⟩).1.2) (v2 ⟨0, by decide⟩).2
  let aO0 := stdOpenRecon 12 2 33 3 (idxsOf 14 vf (incU1AoBase + 48)) (idxsOf_lt 14 vf _)
    FRef.incT.acc.claims.a FRef.incT.haudA
    ((List.range 3).map fun j => challengeFp2Of (vf (incU1AoBase + j)))
    (levelsOfV vf 14 (4104 + 65535 + 5)) ((incU1AHViewOf vf v1).1.1, (incU1AHViewOf vf v1).2.1)
  let hO0 := hOpenRecon 12 2 66 3 (idxsOf 14 vf (incU1HoBase + 85)) (idxsOf_lt 14 vf _)
    clH0 FRef.incT.hLenH FRef.incT.haudH
    ((List.range 4).map fun j => challengeFp2Of (vf (incU1HoBase + j)))
    (levelsOfV vf 14 (4104 + 65535 + 5 + 32767 + 3 + 8191 + 1 + 15))
    (incU1AHViewOf vf v1).1.2 (incU1AHViewOf vf v1).2.2
  let eO0 := teOpenRecon (idxsOf 11 vf (incU1EoBase + 9)) (idxsOf_lt 11 vf _) c0
    ((List.range 1).map fun j => challengeFp2Of (vf (incU1EoBase + j))) (levelsOfV vf 11 0) (shdU1_ks_te vf ▸ v1.1)
  let seg0 : StageSeg := ⟨some (levelsOfV vf 15 4104).getRoot,
    ⟨(levelsOfV vf 14 (4104 + 65535 + 5)).getRoot,
     (levelsOfV vf 14 (4104 + 65535 + 5 + 32767 + 3 + 8191 + 1 + 15)).getRoot,
     (levelsOfV vf 12 (4104 + 65535 + 5 + 32767 + 3)).getRoot, sps0, mO0, aO0, hO0⟩, [eO0]⟩
  encStage (rcIncGeom V0 28) (vf 4101) (posTagOfV vf 4102) seg0 (posTagOfV vf (4104 + incSegFixedU1Len))

private noncomputable def shdU1_Rc_blk {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (vw : ShdView GF shdP_K shdU1_L1Spec shdP_L2Spec (shdU1_ks vf) (shdU1_qs vf)) (k : Fin 26) : List UInt8 :=
  let v1 := vw.1
  let v2 := vw.2
  let hc0 := shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
  let s : Fin 28 := ⟨k.val + 1, by omega⟩
  let Pk := shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val
  let clHk := (FRef.blkT k).acc.claims.h ++ [Pk.logupSumClaim]
  let clBPrev := shdU1_clB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  let clBNext := shdU1_clB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  let haudBPrev := shdU1_haudB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  let haudBNext := shdU1_haudB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  let blkCsV := blkU1CsFromView k (FRef.blkT k).acc.claims.a clHk clBPrev clBNext
    (FRef.blkT k).haudA (FRef.blkT k).hLenH (FRef.blkT k).haudH haudBPrev haudBNext v1
  let hqs : shdU1_qs vf s = (nodupCols (idxsOf 12 vf (blkU1MoBase k + 51))).length := shdU1_qs_blk vf k
  let spsK : List SlotProof := List.ofFn fun t : Fin (shdSegNS s) =>
    let bj := blkU1SlBase k + slotsFixedLen Pk 0 t.val
    let rhoFull := (List.range (slotN Pk t.val)).map (fun r => challengeFp2Of (vf (bj + Pk.draws t.val + 3 + 2 * r + 1)))
    let n := (Exec.Block.slotShape Pk t.val).1
    let tms := stgPrivValsFromView Pk blkCsV (rhoFull.take n) (rhoFull.drop n) ((FRef.blkT k).dfs (blkU1Fin k t)).tabs
    slotProofRecon (shdSegKind s) (shdSegHosts hc0 s)
      (fun u => (challengeFp2Of (vf (blkU1SlBase k + slotsFixedLen Pk 0 u.val + Pk.draws u.val + 1))).toK shdP_U)
      (v2 s).1.1 t tms
  let mOk := segMOpenRecon s (idxsOf 12 vf (blkU1MoBase k + 51)) (idxsOf_lt 12 vf _)
    (levelsOfV vf 12 (shdU1BlkBase k + 65535 + 5 + 65535 + 3)) (hqs ▸ (v2 s).1.2) (v2 s).2
  let aOk := stdOpenReconQ 14 1 280 2280 111 (idxsOfU1 vf (blkU1AoBase k + 2652)) (idxsOfU1_lt vf _)
    (FRef.blkT k).acc.claims.a (FRef.blkT k).haudA
    ((List.range 111).map fun j => challengeFp2Of (vf (blkU1AoBase k + j)))
    (levelsOfV vf 15 (shdU1BlkBase k + 65535 + 5)) ((blkU1AHViewOfK vf v1 k).1.1, (blkU1AHViewOfK vf v1 k).2.1)
  let hOk := hOpenReconQ 14 1 280 2514 44 (idxsOfU1 vf (blkU1HoBase k + 2661)) (idxsOfU1_lt vf _)
    clHk (FRef.blkT k).hLenH (FRef.blkT k).haudH
    ((List.range 45).map fun j => challengeFp2Of (vf (blkU1HoBase k + j)))
    (levelsOfV vf 15 (shdU1BlkBase k + 65535 + 5 + 65535 + 3 + 8191 + 1 + 3))
    (blkU1AHViewOfK vf v1 k).1.2 (blkU1AHViewOfK vf v1 k).2.2
  let clBk := (FRef.crAt ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).pending ++ (FRef.blkT k).acc.claims.inp
  let hksB : (shdU1_ks vf).bnd ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = (nodupCols (idxsOfU1 vf (blkU1BoBase k + 43))).length :=
    shdU1_ks_bnd_blk vf k
  let bOk := stdOpenReconQ 14 1 280 32 2 (idxsOfU1 vf (blkU1BoBase k + 43)) (idxsOfU1_lt vf _)
    clBk (FRef.blkT k).haudB
    ((List.range 2).map fun j => challengeFp2Of (vf (blkU1BoBase k + j)))
    (levelsOfV vf 15 (shdU1TreeBase (.bnd ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)))
    (hksB ▸ v1.2.1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
  let sg : SegGeom := ⟨shdU1_blkGeom50, shdU1_blkDim, 0, 28, k.val + 1, 38, 2⟩
  let stTag := if k.val = 0 then posTagOfV vf (4104 + incSegFixedU1Len)
    else posTagOfV vf (shdU1BlkBase ⟨k.val - 1, by omega⟩ + blkSegFixedU1Len)
  let endTag := posTagOfV vf (shdU1BlkBase k + blkSegFixedU1Len)
  let core : Exec.Block.Core := ⟨(levelsOfV vf 15 (shdU1BlkBase k + 65535 + 5)).getRoot,
    (levelsOfV vf 15 (shdU1BlkBase k + 65535 + 5 + 65535 + 3 + 8191 + 1 + 3)).getRoot,
    (levelsOfV vf 12 (shdU1BlkBase k + 65535 + 5 + 65535 + 3)).getRoot, spsK, mOk, aOk, hOk⟩
  let seg : Segment := ⟨some (levelsOfV vf 15 (shdU1BlkBase k)).getRoot, core, bOk, none⟩
  Exec.Block.encSeg (vf 4101) sg.l sg.k stTag seg endTag

private noncomputable def shdU1_Rc_outc {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (vw : ShdView GF shdP_K shdU1_L1Spec shdP_L2Spec (shdU1_ks vf) (shdU1_qs vf)) : List UInt8 :=
  let v1 := vw.1
  let v2 := vw.2
  let hc0 := shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
  let vRef := (classifySpecP Rp (refInput Rp hne verdict).1).getD 0
  let P27 := (shdU1Vo tag Rp wDigest bOutRow vRef).bp
  let clH27 := FRef.outcT.acc.claims.h ++ [(shdU1Vo tag Rp wDigest bOutRow vRef).lay.logupSumClaim]
  let clB26 := shdU1_clB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨26, by decide⟩
  let haudB26 := shdU1_haudB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨26, by decide⟩
  let outcCsV := outcU1CsFromView FRef.outcT.acc.claims.a clH27 clB26 FRef.outcT.haudA FRef.outcT.hLenH FRef.outcT.haudH haudB26 v1
  let sps27 : List SlotProof := List.ofFn fun t : Fin 8 =>
    let bj := outcU1SlBase + slotsFixedLen P27 0 t.val
    let rhoFull := (List.range (slotN P27 t.val)).map (fun r => challengeFp2Of (vf (bj + P27.draws t.val + 3 + 2 * r + 1)))
    let n := (Exec.Block.slotShape P27 t.val).1
    let tms := stgPrivValsFromView P27 outcCsV (rhoFull.take n) (rhoFull.drop n) (FRef.outcT.dfs t).tabs
    slotProofRecon (shdSegKind ⟨27, by decide⟩) (shdSegHosts hc0 ⟨27, by decide⟩)
      (fun u => (challengeFp2Of (vf (outcU1SlBase + slotsFixedLen P27 0 u.val + P27.draws u.val + 1))).toK shdP_U)
      (v2 ⟨27, by decide⟩).1.1 t tms
  let hqs27 : shdU1_qs vf ⟨27, by decide⟩ = (nodupCols (idxsOf 12 vf (outcU1MoBase + 21))).length := shdU1_qs_outc vf
  let mO27 := segMOpenRecon ⟨27, by decide⟩ (idxsOf 12 vf (outcU1MoBase + 21)) (idxsOf_lt 12 vf _)
    (levelsOfV vf 12 (shdU1OutcBase + 2 + 32767 + 3)) (hqs27 ▸ (v2 ⟨27, by decide⟩).1.2) (v2 ⟨27, by decide⟩).2
  let aO27 := stdOpenRecon 12 2 16 29 (idxsOf 14 vf (outcU1AoBase + 122)) (idxsOf_lt 14 vf _)
    FRef.outcT.acc.claims.a FRef.outcT.haudA
    ((List.range 29).map fun j => challengeFp2Of (vf (outcU1AoBase + j)))
    (levelsOfV vf 14 (shdU1OutcBase + 2)) ((outcU1AHViewOf vf v1).1.1, (outcU1AHViewOf vf v1).2.1)
  let hO27 := hOpenRecon 12 2 16 9 (idxsOf 14 vf (outcU1HoBase + 54)) (idxsOf_lt 14 vf _)
    clH27 FRef.outcT.hLenH FRef.outcT.haudH
    ((List.range 10).map fun j => challengeFp2Of (vf (outcU1HoBase + j)))
    (levelsOfV vf 14 (shdU1OutcBase + 2 + 32767 + 3 + 8191 + 1 + 2))
    (outcU1AHViewOf vf v1).1.2 (outcU1AHViewOf vf v1).2.2
  let clB26' := (FRef.crAt ⟨26, by decide⟩).pending ++ FRef.outcT.acc.claims.inp
  let hksB26 : (shdU1_ks vf).bnd ⟨26, by decide⟩ = (nodupCols (idxsOfU1 vf (outcU1BoBase + 43))).length :=
    shdU1_ks_bnd_outc vf
  let bO26 := stdOpenReconQ 14 1 280 32 2 (idxsOfU1 vf (outcU1BoBase + 43)) (idxsOfU1_lt vf _)
    clB26' FRef.outcT.haudB
    ((List.range 2).map fun j => challengeFp2Of (vf (outcU1BoBase + j)))
    (levelsOfV vf 15 (shdU1TreeBase (.bnd ⟨26, by decide⟩)))
    (hksB26 ▸ v1.2.1 ⟨26, by decide⟩)
  let seg27 : StageSeg := ⟨none,
    ⟨(levelsOfV vf 14 (shdU1OutcBase + 2)).getRoot,
     (levelsOfV vf 14 (shdU1OutcBase + 2 + 32767 + 3 + 8191 + 1 + 2)).getRoot,
     (levelsOfV vf 12 (shdU1OutcBase + 2 + 32767 + 3)).getRoot, sps27, mO27, aO27, hO27⟩, [bO26]⟩
  encStage (shdU1Go tag Rp wDigest bOutRow) (vf 4101)
    (posTagOfV vf (shdU1BlkBase ⟨25, by decide⟩ + blkSegFixedU1Len)) seg27
    (posTagOfV vf (shdU1OutcBase + outcSegFixedU1Len))

/-- **Pure view-and-`(verdict, vf)` W16R2 receipt reconstruction `shdU1_Rc`**: reconstructs the exact
statement `honestStmt hdr root verdict` and all 28 encoded segment byte vectors solely from
`(verdict, vf, FRef)` and `vw : ShdView GF shdP_K shdU1_L1Spec shdP_L2Spec`! -/
noncomputable def shdU1_Rc {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hdr : Hdr) (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (vw : ShdView GF shdP_K shdU1_L1Spec shdP_L2Spec (shdU1_ks vf) (shdU1_qs vf)) : ClsStmt Hdr × ClsReceipt :=
  (honestStmt hdr (levelsOfV vf 11 0).getRoot verdict,
   shdU1_Rc_inc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef vw ::
     (List.ofFn (shdU1_Rc_blk tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef vw) ++
      [shdU1_Rc_outc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef vw]))

/-! ### Private `M`-Table, `SlotProof`, and `Core` Congruence Helpers -/

private theorem core_mk_congr_u1 {rA rH rM : Dig} {sps₁ sps₂ mO₁ mO₂ aO₁ aO₂ hO₁ hO₂}
    (hsps : sps₁ = sps₂) (hmO : mO₁ = mO₂) (haO : aO₁ = aO₂) (hhO : hO₁ = hO₂) :
    Exec.Block.Core.mk rA rH rM sps₁ mO₁ aO₁ hO₁ = Exec.Block.Core.mk rA rH rM sps₂ mO₂ aO₂ hO₂ := by
  subst hsps; subst hmO; subst haO; subst hhO; rfl

private theorem mkMTable_congr_u1 {S₁ S₂ : ℕ} (hS : S₁ = S₂)
    (a₁ : Fin S₁ → Fin 512 → Fp2) (a₂ : Fin S₂ → Fin 512 → Fp2)
    (ha : ∀ (i : ℕ) (h1 : i < S₁) (h2 : i < S₂), a₁ ⟨i, h1⟩ = a₂ ⟨i, h2⟩)
    (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig) :
    mkMTable S₁ a₁ bRe bIm uRe uIm salts = mkMTable S₂ a₂ bRe bIm uRe uIm salts := by
  subst hS
  have hfun : a₁ = a₂ := funext fun i => ha i.val i.isLt i.isLt
  subst hfun; rfl

private theorem incU1_mRowKOf_eq (c : ShdU1Coins) :
    mRowKOf 4 (shdU1IncRndOf c).toR13.mA = mRowKOf (shdSegNS ⟨0, by decide⟩) (packSegMA ⟨0, by decide⟩ (c.2 ⟨0, by decide⟩)) := rfl

private theorem blkU1_mRowKOf_eq (c : ShdU1Coins) (k : Fin 26) :
    let s : Fin 28 := ⟨k.val + 1, by omega⟩
    mRowKOf 23 (shdU1BlkRndOf c k).mA = mRowKOf (shdSegNS s) (packSegMA s (c.2 s)) := by
  intro s
  have hns : shdSegNS s = 23 := by unfold shdSegNS s; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  funext i j; unfold mRowKOf; dsimp only [shdU1BlkRndOf]
  by_cases hj : j < 512
  · by_cases hi : i < 23
    · rw [dite_eq_left ⟨hi, hj⟩, dite_eq_left ⟨by omega, hj⟩]
    · rw [dite_eq_right (fun h => hi h.1), dite_eq_right (fun h => hi (by omega))]
  · rw [dite_eq_right (fun h => hj h.2), dite_eq_right (fun h => hj h.2)]

private theorem outcU1_mRowKOf_eq (c : ShdU1Coins) :
    mRowKOf 8 (shdU1OutcRndOf c).mA = mRowKOf (shdSegNS ⟨27, by decide⟩) (packSegMA ⟨27, by decide⟩ (c.2 ⟨27, by decide⟩)) := rfl

private theorem blkU1TM_eq_segMTable (c : ShdU1Coins) (k : Fin 26) :
    let s : Fin 28 := ⟨k.val + 1, by omega⟩
    blkU1TM (shdU1BlkRndOf c k) = mkMTable (shdSegNS s) (packSegMA s (c.2 s))
      ((c.2 s).1.2.2.1 true) ((c.2 s).1.2.2.1 false)
      ((c.2 s).1.2.2.2 true) ((c.2 s).1.2.2.2 false) (extSalt (c.2 s).2) := by
  intro s
  have hns : shdSegNS s = 23 := by unfold shdSegNS s; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact mkMTable_congr_u1 hns.symm _ _ (fun _ _ _ => rfl) _ _ _ _ _

private theorem maskPoly_cast_eq_u1 {mRow₁ mRow₂ : ℕ → ℕ → shdP_K} {slotIdx N n D d : ℕ}
    (hmRow : mRow₁ = mRow₂) (hN : N = n + 1) (hD : D = d) :
    (fun x : Fin (n + 1) → shdP_K => Link.maskPoly mRow₁ slotIdx N D (fun i => x (i.cast hN)))
      = Link.maskPoly mRow₂ slotIdx (n + 1) d := by
  subst hmRow; subst hN; subst hD; rfl

private theorem slotProof_ext_u1 {a b : Exec.Block.SlotProof}
    (h1 : a.scalar = b.scalar) (h2 : a.rounds = b.rounds) (h3 : a.terms = b.terms) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; rfl

private theorem shdSegL2Data_mOpen_eq_u1 {Dt Ω₁ V₁ : Type} {X₁ : Dt → Ω₁ → V₁}
    {ns : ℕ} {kind : Fin ns → Kind} {hosts : Fin ns → List (Fin ns × shdP_K)}
    {S : SegL2Spec ns} {q : ℕ}
    (D : ShdSegL2Data GF shdP_K Dt Ω₁ V₁ X₁ kind hosts shdP_U (7 : GF) S q)
    (y : Dt) (ω₁ : Ω₁) (c2 : SegL2Coins GF shdP_K S)
    {P : Hiding.MOpenPub GF S.mm S.r S.Q q}
    {w : ((t : Fin ns) → Hiding.CfsCoeffs shdP_K (S.n t) (S.d t)) → Fin S.r → Bool → Fin S.mm → GF}
    {h0 : 0 < S.mm} (hP : D.P = P) (hw : D.w = w) :
    Hiding.mOpenView (7 : GF) P h0 (w c2.1.1) c2.1.2 = (D.view y ω₁ c2).1.2 := by
  subst hP; subst hw; rfl

/-! ### Per-Segment Exact Byte-Level Equalities (`IN-C`, 26× `Blk`, `OUT-C`) -/

private theorem shdU1_hout_inc_eq {Hdr : Type}
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (Fy : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      y.1 c vf)
    (hIncInv : Fy.incT.ch = FRef.incT.ch ∧ Fy.incT.dfs = FRef.incT.dfs
      ∧ Fy.incT.acc.claims.a.map Block.ZClaim.parts = FRef.incT.acc.claims.a.map Block.ZClaim.parts
      ∧ Fy.incT.acc.claims.h.map Block.ZClaim.parts = FRef.incT.acc.claims.h.map Block.ZClaim.parts
      ∧ Fy.incT.acc.claims.inp.map Block.ZClaim.parts = FRef.incT.acc.claims.inp.map Block.ZClaim.parts
      ∧ (Fy.incT.acc.fs ++ Fy.incT.acc.hostFs).map Exec.Block.MaskFunctional.terms
        = (FRef.incT.acc.fs ++ FRef.incT.acc.hostFs).map Exec.Block.MaskFunctional.terms) :
    let D1 := shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
    let D2 := shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
    let G_in := rcIncGeom (shdVi tag Rp embDigest bInRow) 28
    let incSeg : StageSeg := ⟨some (levelsOfV vf 15 4104).getRoot,
      ⟨(levelsOfV vf 14 (4104 + 65535 + 5)).getRoot,
       (levelsOfV vf 14 (4104 + 65535 + 5 + 32767 + 3 + 8191 + 1 + 15)).getRoot,
       (levelsOfV vf 12 (4104 + 65535 + 5 + 32767 + 3)).getRoot,
       Fy.incT.sps, Fy.incT.mO, Fy.incT.aO, Fy.incT.hO⟩, [Fy.incT.eO]⟩
    encStage G_in (vf 4101) (posTagOfV vf 4102) incSeg (posTagOfV vf (4104 + incSegFixedU1Len))
      = shdU1_Rc_inc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
          (D1.view y c.1, fun s => (D2 s).view y c.1 (c.2 s)) := by
  intro D1 D2 G_in incSeg
  unfold shdU1_Rc_inc
  dsimp only [G_in, incSeg]
  have hVinc := shdU1_D1_view_incAH tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c
  have hVD2_0_fst := shdU1_D2_view_inc_fst tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c
  have hVD2_0_mO := shdU1_D2_view_inc_mOpen tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c
  have hVD2_0_snd := shdU1_D2_view_inc_snd tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c
  let D2r := shdU1_D2_inc_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
  refine congrArg (fun sg => encStage _ _ _ sg _) (congrArg₂ (StageSeg.mk _) ?_ (congrArg (fun e => [e]) ?_))
  · -- Core of IN-C (`sps`, `mO`, `aO`, `hO`)
    refine core_mk_congr_u1 ?_ ?_ ?_ ?_
    · -- `sps`: 4 slots
      refine List.ext_getElem (by rw [Fy.incT.sps_len, List.length_ofFn]) fun i hi1 hi2 => ?_
      rw [Fy.incT.sps_len] at hi1
      let t : Fin 4 := ⟨i, hi1⟩
      simp only [List.getElem_ofFn]
      have hspY := Fy.incT.slot_spec t
      dsimp only at hspY
      have hchEq := hIncInv.1
      have hdfEq : Fy.incT.dfs t = FRef.incT.dfs t := congrFun hIncInv.2.1 t
      let V0 := shdVi tag Rp embDigest bInRow
      let P0 := V0.bp (incCtx V0.pub FRef.incT.ch)
      let bj0 := incU1SlBase + slotsFixedLen P0 0 t.val
      let rhoFull0 := (List.range (slotN P0 t.val)).map (fun r => challengeFp2Of (vf (bj0 + P0.draws t.val + 3 + 2 * r + 1)))
      let n0 := (Exec.Block.slotShape P0 t.val).1
      let clH0 := FRef.incT.acc.claims.h ++ [V0.lay.logupSumClaim]
      let c0 := (incTeClaimU1_of_trace tag Rp embDigest bInRow _ default vf FRef.incT).choose
      let clB0 := shdU1_clB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨0, by decide⟩
      let haudB0 := shdU1_haudB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨0, by decide⟩
      let tms0 := stgPrivValsFromView (atLog P0 (incElog V0.pub 14 t.val))
        (incU1CsFromView FRef.incT.acc.claims.a clH0 c0 clB0 FRef.incT.haudA FRef.incT.hLenH FRef.incT.haudH haudB0 (D1.view y c.1))
        (rhoFull0.take n0) (rhoFull0.drop n0) (FRef.incT.dfs t).tabs
      have hscEq : (Fy.incT.sps[t.val]'(by rw [Fy.incT.sps_len]; exact t.isLt)).scalar
          = (slotProofRecon (shdSegKind ⟨0, by decide⟩)
              (shdSegHosts (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef) ⟨0, by decide⟩)
              (fun u => (challengeFp2Of (vf (incU1SlBase + slotsFixedLen P0 0 u.val + P0.draws u.val + 1))).toK shdP_U)
              ((D2 ⟨0, by decide⟩).view y c.1 (c.2 ⟨0, by decide⟩)).1.1 t tms0).scalar := by
        rw [hspY.2.2.2.1, show ((D2 ⟨0, by decide⟩).view y c.1 (c.2 ⟨0, by decide⟩)).1.1 = (D2r.view y c.1 (c.2 ⟨0, by decide⟩)).1.1 from hVD2_0_fst]
        dsimp only [shdP_incSlotData, polySlotData, slotProofRecon, ShdSegL2Data.view]
        rw [hchEq]
        have hnd := inc_slotND_eq tag Rp embDigest bInRow FRef.incT.ch t
        rw [hnd.1, hnd.2, incU1_mRowKOf_eq c, cubeSum_maskPoly_packSegMA_eq_cfsTotal ⟨0, by decide⟩ (c.2 ⟨0, by decide⟩) t]
        congr 1
      have hrdEq : (Fy.incT.sps[t.val]'(by rw [Fy.incT.sps_len]; exact t.isLt)).rounds
          = (slotProofRecon (shdSegKind ⟨0, by decide⟩)
              (shdSegHosts (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef) ⟨0, by decide⟩)
              (fun u => (challengeFp2Of (vf (incU1SlBase + slotsFixedLen P0 0 u.val + P0.draws u.val + 1))).toK shdP_U)
              ((D2 ⟨0, by decide⟩).view y c.1 (c.2 ⟨0, by decide⟩)).1.1 t tms0).rounds := by
        rw [hspY.2.2.2.2.1, show ((D2 ⟨0, by decide⟩).view y c.1 (c.2 ⟨0, by decide⟩)).1.1 = (D2r.view y c.1 (c.2 ⟨0, by decide⟩)).1.1 from hVD2_0_fst]
        dsimp only [shdP_incSlotData, polySlotData, slotProofRecon, ShdSegL2Data.view]
        rw [hchEq, hdfEq]
        have hnd := inc_slotND_eq tag Rp embDigest bInRow FRef.incT.ch t
        have hsc := scProve_honestW_cast_eq hnd.1 hnd.2
          (shdP_L2_slot_bounds ⟨0, by decide⟩ t).1
          (shdP_L2_slot_bounds ⟨0, by decide⟩ t).2.2.1
          (maskedOfKind (shdSegKind ⟨0, by decide⟩ t))
          (slotPolyK ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub FRef.incT.ch))
            (incElog (shdVi tag Rp embDigest bInRow).pub 14)
            (incCs (shdP_incTA y.1.1 (shdU1IncRndOf c).toR13)
              (shdP_incTH Rp embDigest y.1.1 (shdU1IncRndOf c).toR13 FRef.incT.ch)
              (shdP_epTable (Hdr := Hdr) tag y.1.1 (shdU1EpBase c)) (shdU1_incTB Rp y.1.1 (shdU1IncRndOf c)))
            t.val (FRef.incT.dfs t))
          (D2r.hf y c.1 t)
          (mRowKOf 4 (shdU1IncRndOf c).toR13.mA) t.val (D2r.c t) ((c.2 ⟨0, by decide⟩).1.1 t)
          ((maskPoly_cast_eq_u1 (incU1_mRowKOf_eq c) hnd.1 hnd.2).trans
            (maskPoly_packSegMA_eq_cfsEval ⟨0, by decide⟩ (c.2 ⟨0, by decide⟩) t))
          vf ⟨vf (bj0 + P0.draws t.val + 2), 0, none⟩ (bj0 + P0.draws t.val + 3)
        have hD2c : D2r.c t = (challengeFp2Of (vf (incU1SlBase + slotsFixedLen P0 0 t.val + P0.draws t.val + 1))).toK shdP_U := rfl
        have hD2rho : D2r.ρ t = vecK shdP_U ((shdP_L2Spec ⟨0, by decide⟩).n t + 1)
            ((List.range (slotN P0 t.val)).map
              (fun r => challengeFp2Of (vf (incU1SlBase + slotsFixedLen P0 0 t.val + P0.draws t.val + 3 + 2 * r + 1)))) := rfl
        have hvec' : D2r.ρ t = fun j : Fin ((shdP_L2Spec ⟨0, by decide⟩).n t + 1) =>
            (challengeFp2Of (vf (bj0 + P0.draws t.val + 3 + 2 * j.val + 1))).toK shdP_U := by
          rw [hD2rho, hnd.1]; exact vecK_range_eq _ _ _
        have hD2f : D2r.f y c.1 t = fun x => slotPolyK P0 (incElog V0.pub 14)
            (incCs (shdP_incTA y.1.1 (shdU1IncRndOf c).toR13)
              (shdP_incTH Rp embDigest y.1.1 (shdU1IncRndOf c).toR13 FRef.incT.ch)
              (shdP_epTable (Hdr := Hdr) tag y.1.1 (shdU1EpBase c)) (shdU1_incTB Rp y.1.1 (shdU1IncRndOf c)))
            t.val (FRef.incT.dfs t) (fun i => x (i.cast hnd.1)) := rfl
        rw [hvec', hD2f]
        simpa only [hD2c, bj0, P0, V0, incU1SlBase] using hsc
      have htmEq : (Fy.incT.sps[t.val]'(by rw [Fy.incT.sps_len]; exact t.isLt)).terms = tms0 := by
        rw [hspY.2.2.2.2.2.1]
        dsimp only [shdP_incSlotData, polySlotData]
        rw [hchEq, hdfEq]
        refine incU1_stgPrivVals_eq_fromView P0 (incElog V0.pub 14) t.val
          (shdP_incTA y.1.1 (shdU1IncRndOf c).toR13)
          (shdP_incTH Rp embDigest y.1.1 (shdU1IncRndOf c).toR13 FRef.incT.ch)
          (shdP_epTable (Hdr := Hdr) tag y.1.1 (shdU1EpBase c))
          (shdU1_incTB Rp y.1.1 (shdU1IncRndOf c))
          (shdP_incTA_rows_len _ _) (shdP_incTH_rows_len _ _ _ _ _)
          (shdP_epTable_rows_length _ _ _)
          (shdU1_bndTableAt_spec Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨0, by decide⟩).rows_len
          FRef.incT.acc.claims.a clH0 c0 clB0 FRef.incT.haudA FRef.incT.hLenH FRef.incT.haudH haudB0
          (D1.view y c.1)
          (shdU1_D1_hvec_incA tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c)
          (shdU1_D1_hvec_incH tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c)
          (shdU1_D1_hvec_te tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c)
          (shdU1_D1_hvec_bnd tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c ⟨0, by decide⟩)
          (rhoFull0.take n0) (rhoFull0.drop n0) (FRef.incT.dfs t).tabs
          (fun p hp => by
            have hclMem := (FRef.incT.slot_spec t).2.2.2.2.2.2 p hp
            dsimp only at hclMem ⊢
            cases hcm : p.cm with
            | a => rw [hcm] at hclMem; exact hclMem
            | h => rw [hcm] at hclMem; obtain ⟨z, hz, hzp⟩ := hclMem; exact ⟨z, List.mem_append_left _ hz, hzp⟩
            | inp =>
              rw [hcm] at hclMem
              have hc0Spec := (incTeClaimU1_of_trace tag Rp embDigest bInRow _ default vf FRef.incT).choose_spec.1
              rw [hc0Spec] at hclMem; exact hclMem
            | out =>
              rw [hcm] at hclMem; obtain ⟨z, hz, hzp⟩ := hclMem
              refine ⟨z, ?_, hzp⟩
              unfold clB0 shdU1_clB; rw [dite_eq_left (by decide : 0 < 26)]
              exact List.mem_append_left _ (by change z ∈ (FRef.crAt 0).pending; rw [FRef.crAt_zero]; exact hz))
      exact slotProof_ext_u1 hscEq hrdEq htmEq
    · -- `mO` of IN-C
      have hqEq := qPoly_eq_of_terms (shdP_incM (shdU1IncRndOf c).toR13) 4
        (Fy.incT.acc.fs ++ Fy.incT.acc.hostFs) (FRef.incT.acc.fs ++ FRef.incT.acc.hostFs)
        hIncInv.2.2.2.2.2 ((challengeFp2Of (vf incU1MoBase)).toK shdP_U)
      have hm := segMOpen_of_mOpenView ⟨0, by decide⟩ (c.2 ⟨0, by decide⟩)
        (FRef.incT.acc.fs ++ FRef.incT.acc.hostFs) (challengeFp2Of (vf incU1MoBase))
        ((List.range (2 * 4 + 2)).map fun j => challengeFp2Of (vf (incU1MoBase + 2 + j)))
        (idxsOf 12 vf (incU1MoBase + 13)) (idxsOf_lt 12 vf _)
        (levelsOfV vf 12 (4104 + 65535 + 5 + 32767 + 3))
      refine (Fy.incT.mO_eq.trans ?_).trans
        (hm.trans (congrArg₂ (segMOpenRecon ⟨0, by decide⟩ (idxsOf 12 vf (incU1MoBase + 13)) (idxsOf_lt 12 vf _)
          (levelsOfV vf 12 (4104 + 65535 + 5 + 32767 + 3))) ?_ hVD2_0_snd.symm))
      · rw [show (4104 + 65535 + 5 + 32767 + 3 + 8191 + 1 + 15 + 32767 + 3 + 167) = incU1MoBase from rfl, hqEq, idxsOf_mDom]; rfl
      · exact (shdSegL2Data_mOpen_eq_u1 D2r y c.1 (c.2 ⟨0, by decide⟩) rfl rfl).trans hVD2_0_mO.symm
    · -- `aO` of IN-C (`Q = 256`)
      have ha := stdOpen_of_view 12 2 33 3 (by norm_num) shdP_stgPrm rfl rfl rfl
        (idxsOf 14 vf (incU1AoBase + 48)) (idxsOf_length 14 vf _) (idxsOf_lt 14 vf _)
        Fy.incT.acc.claims.a FRef.incT.acc.claims.a hIncInv.2.2.1 FRef.incT.haudA
        ((List.range 3).map fun j => challengeFp2Of (vf (incU1AoBase + j)))
        ((List.range 41).map fun j => challengeFp2Of (vf (incU1AoBase + 3 + j)))
        (by rw [FRef.incT.hSumA]; simp) (by simp) FRef.incT.hDetA
        (fun y' : AdmAt Rp verdict => incADat y'.1.1) y
        ((c.1.2.2 ⟨0, by decide⟩).1.1, (c.1.2.2 ⟨0, by decide⟩).2.1)
        (shdP_incTA y.1.1 (shdU1IncRndOf c).toR13) (shdP_incTA_rows_len _ _)
        (shdU1_incTA_rows_eq y.1.1 c) (shdP_incTA_colsHonest _ _) (shdP_incTA_cols_canon _ _)
        (shdU1_incTA_salts_eq y.1.1 c) (levelsOfV vf 14 (4104 + 65535 + 5))
      refine (Fy.incT.aO_eq.trans ?_).trans
        (ha.trans (congrArg (stdOpenRecon 12 2 33 3 (idxsOf 14 vf (incU1AoBase + 48)) (idxsOf_lt 14 vf _)
          FRef.incT.acc.claims.a FRef.incT.haudA
          ((List.range 3).map fun j => challengeFp2Of (vf (incU1AoBase + j)))
          (levelsOfV vf 14 (4104 + 65535 + 5))) ?_))
      · rw [idxsOf_stgPrm]; rfl
      · refine Eq.trans ?_ (congrArg (fun v : PcsAHView GF shdP_K ⟨shdP_incASpec, shdP_incHSpec⟩ _ _ => (v.1.1, v.2.1)) hVinc.symm)
        unfold shdU1_D1_ah_inc
        exact pcsAHData_of_audit_view_A_u1.symm
    · -- `hO` of IN-C (`Q = 256`)
      have hh := hOpen_of_view 12 2 66 3 (by norm_num) shdP_stgPrm rfl rfl rfl
        (idxsOf 14 vf (incU1HoBase + 85)) (idxsOf_lt 14 vf _)
        (Fy.incT.acc.claims.h ++ [(shdVi tag Rp embDigest bInRow).lay.logupSumClaim])
        (FRef.incT.acc.claims.h ++ [(shdVi tag Rp embDigest bInRow).lay.logupSumClaim])
        (by rw [List.map_append, List.map_append, hIncInv.2.2.2.1])
        FRef.incT.hLenH FRef.incT.haudH
        ((List.range 4).map fun j => challengeFp2Of (vf (incU1HoBase + j)))
        ((List.range 76).map fun j => challengeFp2Of (vf (incU1HoBase + 4 + j)))
        (by rw [FRef.incT.hSumH]; simp) (by simp)
        (incHDat Rp embDigest FRef.incT.ch y.1.1) (c.1.2.2 ⟨0, by decide⟩).1.2 (c.1.2.2 ⟨0, by decide⟩).2.2
        (shdP_incTH Rp embDigest y.1.1 (shdU1IncRndOf c).toR13 FRef.incT.ch) (shdP_incTH_rows_len _ _ _ _ _)
        (shdU1_incTH_rows_eq Rp embDigest FRef.incT.ch y.1.1 c) (shdP_incTH_colsHonest _ _ _ _ _)
        (shdP_incTH_cols_canon _ _ _ _ _) (shdU1_incTH_salts_eq Rp embDigest FRef.incT.ch y.1.1 c)
        (levelsOfV vf 14 (4104 + 65535 + 5 + 32767 + 3 + 8191 + 1 + 15))
      refine (Fy.incT.hO_eq.trans ?_).trans
        (hh.trans (congrArg₂ (hOpenRecon 12 2 66 3 (idxsOf 14 vf (incU1HoBase + 85)) (idxsOf_lt 14 vf _)
          (FRef.incT.acc.claims.h ++ [(shdVi tag Rp embDigest bInRow).lay.logupSumClaim])
          FRef.incT.hLenH FRef.incT.haudH
          ((List.range 4).map fun j => challengeFp2Of (vf (incU1HoBase + j)))
          (levelsOfV vf 14 (4104 + 65535 + 5 + 32767 + 3 + 8191 + 1 + 15))) ?_ ?_))
      · rw [hIncInv.1, idxsOf_stgPrm]; rfl
      · refine Eq.trans ?_ (congrArg (fun v : PcsAHView GF shdP_K ⟨shdP_incASpec, shdP_incHSpec⟩ _ _ => v.1.2) hVinc.symm)
        symm
        unfold shdU1_D1_ah_inc
        dsimp only
        exact pcsAHData_of_audit_view_H_u1
      · refine Eq.trans ?_ (congrArg (fun v : PcsAHView GF shdP_K ⟨shdP_incASpec, shdP_incHSpec⟩ _ _ => v.2.2) hVinc.symm)
        rfl
  · -- `eO` of IN-C (`TE`, `Q = 256`)
    have hc0 := incTeClaimU1_of_trace tag Rp embDigest bInRow _ default vf FRef.incT
    have he := teOpen_of_view (idxsOf 11 vf (incU1EoBase + 9)) (idxsOf_length 11 vf _) (idxsOf_lt 11 vf _)
      Fy.incT.acc.claims.inp hc0.choose (by rw [← hc0.choose_spec.1]; exact hIncInv.2.2.2.2.1)
      hc0.choose_spec.2.1 hc0.choose_spec.2.2
      ((List.range 1).map fun j => challengeFp2Of (vf (incU1EoBase + j)))
      ((List.range 6).map fun j => challengeFp2Of (vf (incU1EoBase + 1 + j)))
      (by simp) (by simp) FRef.incT.hDetE
      (fun y' : AdmAt Rp verdict => teDatOf y'.1.1) y c.1.1
      (shdP_epTable (Hdr := Hdr) tag y.1.1 (shdU1EpBase c)) (shdP_epTable_rows_length _ _ _)
      (shdU1_epTable_rows_eq tag y.1.1 c) (shdP_epTable_colsHonest _ _ _) (shdP_epTable_cols_canon _ _ _)
      (shdU1_epTable_salts_eq tag y.1.1 c) (levelsOfV vf 11 0)
    have hVte := shdU1_D1_view_te tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c
    refine (Fy.incT.eO_eq.trans ?_).trans
      (he.trans (congrArg (teOpenRecon (idxsOf 11 vf (incU1EoBase + 9)) (idxsOf_lt 11 vf _) hc0.choose
        ((List.range 1).map fun j => challengeFp2Of (vf (incU1EoBase + j))) (levelsOfV vf 11 0)) hVte.symm))
    rw [idxsOf_epPrm]; rfl

private theorem shdU1_hout_blk_sps_eq {Hdr : Type}
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (Fy : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      y.1 c vf)
    (k : Fin 26)
    (hbgaEq : (Fy.blkT k).bga = (FRef.blkT k).bga)
    (hdfsEq : (Fy.blkT k).dfs = (FRef.blkT k).dfs) :
    let s : Fin 28 := ⟨k.val + 1, by omega⟩
    let Pk := shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val
    let hc := shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
    let clHk := (FRef.blkT k).acc.claims.h ++ [Pk.logupSumClaim]
    let clBPrev := shdU1_clB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    let clBNext := shdU1_clB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    let haudBPrev := shdU1_haudB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    let haudBNext := shdU1_haudB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    let D1 := shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
    let D2 := shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
    let csView := blkU1CsFromView k (FRef.blkT k).acc.claims.a clHk clBPrev clBNext
      (FRef.blkT k).haudA (FRef.blkT k).hLenH (FRef.blkT k).haudH haudBPrev haudBNext (D1.view y c.1)
    (Fy.blkT k).sps = List.ofFn fun t : Fin (shdSegNS s) =>
      let bj := blkU1SlBase k + slotsFixedLen Pk 0 t.val
      let rhoFull := (List.range (slotN Pk t.val)).map (fun r => challengeFp2Of (vf (bj + Pk.draws t.val + 3 + 2 * r + 1)))
      let n := (Exec.Block.slotShape Pk t.val).1
      let tms := stgPrivValsFromView Pk csView (rhoFull.take n) (rhoFull.drop n) ((FRef.blkT k).dfs (blkU1Fin k t)).tabs
      slotProofRecon (shdSegKind s) (shdSegHosts hc s)
        (fun u => (challengeFp2Of (vf (blkU1SlBase k + slotsFixedLen Pk 0 u.val + Pk.draws u.val + 1))).toK shdP_U)
        ((D2 s).view y c.1 (c.2 s)).1.1 t tms := by
  intro s Pk hc clHk clBPrev clBNext haudBPrev haudBNext D1 D2 csView
  have hVD2_fst := shdU1_D2_view_blk_fst tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c k
  let D2r := shdU1_D2_blk_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef k
  have hns : shdSegNS s = 23 := by unfold shdSegNS s; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine List.ext_getElem (by rw [(Fy.blkT k).sps_len, List.length_ofFn, hns]) fun ti hti1 hti2 => ?_
  rw [(Fy.blkT k).sps_len] at hti1
  let t : Fin (shdSegNS s) := ⟨ti, by omega⟩
  let t23 : Fin 23 := ⟨ti, hti1⟩
  simp only [List.getElem_ofFn]
  have hspY := (Fy.blkT k).slot_spec t23
  dsimp only at hspY
  have hdfEq : (Fy.blkT k).dfs t23 = (FRef.blkT k).dfs t23 := congrFun hdfsEq t23
  let bjK := blkU1SlBase k + slotsFixedLen Pk 0 t.val
  let rhoFullK := (List.range (slotN Pk t.val)).map (fun r => challengeFp2Of (vf (bjK + Pk.draws t.val + 3 + 2 * r + 1)))
  let nK := (Exec.Block.slotShape Pk t.val).1
  let tmsK := stgPrivValsFromView Pk csView (rhoFullK.take nK) (rhoFullK.drop nK) ((FRef.blkT k).dfs (blkU1Fin k t)).tabs
  let wK := shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) y.1.1 y.1.2 k.val k.isLt
  let csK := blkU1Cs (blkU1TA wK (shdU1BlkRndOf c k)) (blkU1TH wK (shdU1BlkRndOf c k) (FRef.blkT k).bga)
    (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
  have hnd := blkU1_slotND_eq tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k t
  have hD2c : D2r.c = fun u => (challengeFp2Of (vf (blkU1SlBase k + slotsFixedLen Pk 0 u.val + Pk.draws u.val + 1))).toK shdP_U := rfl
  have hD2f : D2r.f y c.1 t = fun x => blkU1SlotPolyK Pk csK t.val ((FRef.blkT k).dfs (blkU1Fin k t)) (fun i => x (i.cast hnd.1)) := by
    funext x
    have hb1 := shdU1_bndTableAt_cOfL1U1 Rp hR hweights hinPub y.1.1 y.1.2 c ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    have hb2 := shdU1_bndTableAt_cOfL1U1 Rp hR hweights hinPub y.1.1 y.1.2 c ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    exact congrArg (fun cs => blkU1SlotPolyK Pk cs t.val ((FRef.blkT k).dfs (blkU1Fin k t)) (fun i => x (i.cast hnd.1)))
      (congrArg₂ (blkU1Cs (blkU1TA wK (shdU1BlkRndOf c k)) (blkU1TH wK (shdU1BlkRndOf c k) (FRef.blkT k).bga)) hb1 hb2)
  have hscEq : ((Fy.blkT k).sps[ti]'((Fy.blkT k).sps_len ▸ hti1)).scalar
      = (slotProofRecon (shdSegKind s) (shdSegHosts hc s)
          (fun u => (challengeFp2Of (vf (blkU1SlBase k + slotsFixedLen Pk 0 u.val + Pk.draws u.val + 1))).toK shdP_U)
          ((D2 s).view y c.1 (c.2 s)).1.1 t tmsK).scalar := by
    rw [hspY.2.2.2.2.2.1, show ((D2 s).view y c.1 (c.2 s)).1.1 = (D2r.view y c.1 (c.2 s)).1.1 from hVD2_fst]
    dsimp only [blkU1SlotData, polySlotData, slotProofRecon, ShdSegL2Data.view]
    rw [hbgaEq, hdfEq]
    have hKindEq : Pk.kind t.val = match shdSegKind s t with
        | .standalone => SlotKind.standalone | .priv => SlotKind.priv | .host => SlotKind.host := by
      have h := (blkU1_slotShape_eq_L2 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k t23).2.2
      have hsk : shdSegKind s t = kindOf t23.val := by
        unfold shdSegKind; rw [dite_eq_right (by dsimp [s]; omega), dite_eq_right (by dsimp [s]; omega)]; rfl
      rw [hsk]; exact h
    have hsc := slotScalar_eq_slotProofRecon (shdSegKind s) (shdSegHosts hc s)
      D2r.hdc (shdSeg_hhosted _ s) D2r.c D2r.ρ (D2r.f y c.1) (D2r.hf y c.1) (D2r.hsumH y c.1)
      (c.2 s).1.1 t
    rw [hD2c] at hsc
    rw [hKindEq]
    cases hkS : shdSegKind s t with
    | standalone =>
      dsimp only; rw [hkS] at hsc; dsimp only at hsc
      rw [hnd.1, hnd.2, blkU1_mRowKOf_eq c k, cubeSum_maskPoly_packSegMA_eq_cfsTotal s (c.2 s) t]; rfl
    | priv =>
      dsimp only; dsimp only at hsc; rw [hkS, hD2f] at hsc
      have hcsC := cubeSum_cast hnd.1.symm (blkU1SlotPolyK Pk csK t.val ((FRef.blkT k).dfs t23))
      have hMsum : cubeSum (Link.maskPoly (mRowKOf 23 (shdU1BlkRndOf c k).mA) t23.val (slotN Pk t23.val) (slotD Pk t23.val))
          = Hiding.cfsTotal ((c.2 s).1.1 t) := by
        rw [hnd.1, hnd.2, blkU1_mRowKOf_eq c k]; exact cubeSum_maskPoly_packSegMA_eq_cfsTotal s (c.2 s) t
      rw [hMsum]
      exact congrArg (ofK shdP_U shdP_hbij) (by dsimp only [Exec.Block.histOf]; rw [← hcsC, hD2f, hD2c]; exact hsc)
    | host =>
      dsimp only; dsimp only at hsc; rw [hkS] at hsc
      rw [hnd.1, hnd.2, blkU1_mRowKOf_eq c k, cubeSum_maskPoly_packSegMA_eq_cfsTotal s (c.2 s) t]
      congr 1
      have hAlign := blkU1_hosted_align tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k hc
        (FRef.blkT k).dfs (fun j => ⟨_, _, ((FRef.blkT k).slot_spec j).2.1⟩) (fun _ _ => rfl) t
      have hmapH : (((FRef.blkT k).dfs t23).hosted.map fun hk =>
          hk.2.toK shdP_U * (((Fy.blkT k).accs t23).cs.getD hk.1 Fp2.zero).toK shdP_U
            * cubeSum (Link.maskPoly (mRowKOf 23 (shdU1BlkRndOf c k).mA) hk.1 (slotN Pk hk.1) (slotD Pk hk.1)))
        = (shdSegHosts hc s t).map fun p =>
            p.2 * ((challengeFp2Of (vf (blkU1SlBase k + slotsFixedLen Pk 0 p.1.val + Pk.draws p.1.val + 1))).toK shdP_U * Hiding.cfsTotal ((c.2 s).1.1 p.1)) := by
        let Gfn : ℕ × shdP_K → shdP_K := fun p =>
          if h : p.1 < shdSegNS s then
            p.2 * ((challengeFp2Of (vf (blkU1SlBase k + slotsFixedLen Pk 0 p.1 + Pk.draws p.1 + 1))).toK shdP_U * Hiding.cfsTotal ((c.2 s).1.1 ⟨p.1, h⟩))
          else 0
        have hL1 : (((FRef.blkT k).dfs t23).hosted.map fun hk =>
            hk.2.toK shdP_U * (((Fy.blkT k).accs t23).cs.getD hk.1 Fp2.zero).toK shdP_U
              * cubeSum (Link.maskPoly (mRowKOf 23 (shdU1BlkRndOf c k).mA) hk.1 (slotN Pk hk.1) (slotD Pk hk.1)))
            = (((FRef.blkT k).dfs t23).hosted.map (fun hk => (hk.1, hk.2.toK shdP_U))).map Gfn := by
          rw [List.map_map]
          refine List.map_congr_left fun hk hmem => ?_
          have hlt : hk.1 < t.val := hAlign.2 hk hmem
          have hltS : hk.1 < shdSegNS s := lt_trans hlt t.isLt
          simp only [Function.comp_apply, Gfn, dite_eq_left hltS]
          have hcsAcc : ((Fy.blkT k).accs t23).cs = (Fy.blkT k).acc.cs.take t.val := hspY.2.2.1
          have hcsGet : ((Fy.blkT k).accs t23).cs.getD hk.1 Fp2.zero
              = challengeFp2Of (vf (blkU1SlBase k + slotsFixedLen Pk 0 hk.1 + Pk.draws hk.1 + 1)) := by
            rw [hcsAcc, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt,
              List.getElem?_eq_getElem (by rw [(Fy.blkT k).cs_len]; omega), Option.getD_some]
            exact ((Fy.blkT k).slot_spec ⟨hk.1, by omega⟩).2.2.2.2.1
          have hndU := blkU1_slotND_eq tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k ⟨hk.1, hltS⟩
          rw [hcsGet, hndU.1, hndU.2, blkU1_mRowKOf_eq c k, cubeSum_maskPoly_packSegMA_eq_cfsTotal s (c.2 s) ⟨hk.1, hltS⟩, mul_assoc]
        rw [hL1, show blkU1Fin k t = t23 from Fin.ext rfl] at *
        rw [hAlign.1, List.map_map]
        refine List.map_congr_left fun p _ => by
          simp only [Function.comp_apply, Gfn, dite_eq_left (show p.1.val < shdSegNS s from p.1.isLt)]; rfl
      rw [blkU1_mRowKOf_eq c k] at hmapH
      dsimp only [Pk] at hmapH
      rw [hmapH, hD2c]; exact hsc
  have hrdEq : ((Fy.blkT k).sps[ti]'((Fy.blkT k).sps_len ▸ hti1)).rounds
      = (slotProofRecon (shdSegKind s) (shdSegHosts hc s)
          (fun u => (challengeFp2Of (vf (blkU1SlBase k + slotsFixedLen Pk 0 u.val + Pk.draws u.val + 1))).toK shdP_U)
          ((D2 s).view y c.1 (c.2 s)).1.1 t tmsK).rounds := by
    rw [hspY.2.2.2.2.2.2.1, show ((D2 s).view y c.1 (c.2 s)).1.1 = (D2r.view y c.1 (c.2 s)).1.1 from hVD2_fst]
    dsimp only [blkU1SlotData, polySlotData, slotProofRecon, ShdSegL2Data.view, Exec.Block.histOf]
    rw [hbgaEq, hdfEq, show ((FRef.blkT k).bga.1, (FRef.blkT k).bga.2.1, (FRef.blkT k).bga.2.2) = (FRef.blkT k).bga from rfl]
    have hsc := scProve_honestW_cast_eq hnd.1 hnd.2
      (shdP_L2_slot_bounds s t).1 (shdP_L2_slot_bounds s t).2.2.1
      (maskedOfKind (shdSegKind s t))
      (blkU1SlotPolyK Pk csK t.val ((FRef.blkT k).dfs (blkU1Fin k t)))
      (by rw [← hD2f]; exact D2r.hf y c.1 t)
      (mRowKOf 23 (shdU1BlkRndOf c k).mA) t.val (D2r.c t) ((c.2 s).1.1 t)
      ((maskPoly_cast_eq_u1 (blkU1_mRowKOf_eq c k) hnd.1 hnd.2).trans
        (maskPoly_packSegMA_eq_cfsEval s (c.2 s) t))
      vf ⟨vf (bjK + Pk.draws t.val + 2), 0, none⟩ (bjK + Pk.draws t.val + 3)
    have hD2rho : D2r.ρ t = vecK shdP_U ((shdP_L2Spec s).n t + 1)
        ((List.range (slotN Pk t.val)).map
          (fun r => challengeFp2Of (vf (blkU1SlBase k + slotsFixedLen Pk 0 t.val + Pk.draws t.val + 3 + 2 * r + 1)))) := rfl
    have hvec' : D2r.ρ t = fun j : Fin ((shdP_L2Spec s).n t + 1) =>
        (challengeFp2Of (vf (bjK + Pk.draws t.val + 3 + 2 * j.val + 1))).toK shdP_U := by
      rw [hD2rho, hnd.1]; exact vecK_range_eq _ _ _
    have ht23 : blkU1Fin k t = t23 := Fin.ext rfl
    rw [hvec', hD2f]
    rw [ht23, hD2c] at hsc ⊢
    exact hsc
  have htmEq : ((Fy.blkT k).sps[ti]'((Fy.blkT k).sps_len ▸ hti1)).terms = tmsK := by
    rw [hspY.2.2.2.2.2.2.2.1]
    dsimp only [blkU1SlotData, polySlotData, Exec.Block.histOf, tmsK, csView]
    rw [hbgaEq, hdfEq,
      show ((FRef.blkT k).bga.1, (FRef.blkT k).bga.2.1, (FRef.blkT k).bga.2.2) = (FRef.blkT k).bga from rfl,
      show shdU1BlkBase k + 65535 + 5 + 65535 + 3 + 8191 + 1 + 3 + 65535 + 3 = blkU1SlBase k from rfl,
      show blkU1Fin k t = t23 from Fin.ext rfl, show t.val = t23.val from rfl]
    refine blkU1_stgPrivVals_eq_fromView Pk k
      (blkU1TA wK (shdU1BlkRndOf c k)) (blkU1TH wK (shdU1BlkRndOf c k) (FRef.blkT k).bga)
      (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
      (blkU1TA_rows_len _ _) (blkU1TH_rows_len _ _ _)
      (shdU1_bndTableAt_spec _ _ _ _ _ _ _ _ _).rows_len (shdU1_bndTableAt_spec _ _ _ _ _ _ _ _ _).rows_len
      (FRef.blkT k).acc.claims.a clHk clBPrev clBNext
      (FRef.blkT k).haudA (FRef.blkT k).hLenH (FRef.blkT k).haudH haudBPrev haudBNext
      (D1.view y c.1)
      (shdU1_D1_hvec_blkA tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef k y c)
      (shdU1_D1_hvec_blkH tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef k y c)
      (shdU1_D1_hvec_bnd tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      (shdU1_D1_hvec_bnd tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
      (rhoFullK.take nK) (rhoFullK.drop nK) ((FRef.blkT k).dfs t23).tabs
      (fun p hp => by
        have hclMem := ((FRef.blkT k).slot_spec t23).2.2.2.2.2.2.2.2 p hp
        dsimp only at hclMem ⊢
        cases hcm : p.cm with
        | a => rw [hcm] at hclMem; exact hclMem
        | h => rw [hcm] at hclMem; obtain ⟨z, hz, hzp⟩ := hclMem; exact ⟨z, List.mem_append_left _ hz, hzp⟩
        | inp =>
          rw [hcm] at hclMem; obtain ⟨z, hz, hzp⟩ := hclMem
          refine ⟨z, ?_, hzp⟩
          unfold clBPrev shdU1_clB; rw [dite_eq_left k.isLt]; exact List.mem_append_right _ hz
        | out =>
          rw [hcm] at hclMem; obtain ⟨z, hz, hzp⟩ := hclMem
          refine ⟨z, ?_, hzp⟩
          unfold clBNext shdU1_clB
          by_cases hlt : k.val + 1 < 26
          · rw [dite_eq_left hlt]; exact List.mem_append_left _ (by rw [FRef.crAt_succ k]; exact hz)
          · rw [dite_eq_right hlt]
            have hfin : (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin 27) = ⟨26, by decide⟩ := Fin.ext (by change k.val + 1 = 26; have := k.isLt; omega)
            exact List.mem_append_left _ (by rw [← hfin, FRef.crAt_succ k]; exact hz))
  exact slotProof_ext_u1 hscEq hrdEq htmEq

private theorem shdU1_hout_blk_eq {Hdr : Type}
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (Fy : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      y.1 c vf)
    (k : Fin 26)
    (hCrInvK : (Fy.crAt ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).pending.map Block.ZClaim.parts
      = (FRef.crAt ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).pending.map Block.ZClaim.parts)
    (hBInv : (Fy.blkT k).bga = (FRef.blkT k).bga ∧ (Fy.blkT k).dfs = (FRef.blkT k).dfs
      ∧ (Fy.blkT k).acc.claims.a.map Block.ZClaim.parts = (FRef.blkT k).acc.claims.a.map Block.ZClaim.parts
      ∧ (Fy.blkT k).acc.claims.h.map Block.ZClaim.parts = (FRef.blkT k).acc.claims.h.map Block.ZClaim.parts
      ∧ (Fy.blkT k).acc.claims.inp.map Block.ZClaim.parts = (FRef.blkT k).acc.claims.inp.map Block.ZClaim.parts
      ∧ ((Fy.blkT k).acc.fs ++ (Fy.blkT k).acc.hostFs).map Exec.Block.MaskFunctional.terms
        = ((FRef.blkT k).acc.fs ++ (FRef.blkT k).acc.hostFs).map Exec.Block.MaskFunctional.terms) :
    let D1 := shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
    let D2 := shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
    let sg : SegGeom := ⟨shdU1_blkGeom50, shdU1_blkDim, 0, 28, k.val + 1, 38, 2⟩
    let stTag := if k.val = 0 then posTagOfV vf (4104 + incSegFixedU1Len) else posTagOfV vf (shdU1BlkBase ⟨k.val - 1, by omega⟩ + blkSegFixedU1Len)
    let eTag := posTagOfV vf (shdU1BlkBase k + blkSegFixedU1Len)
    let seg : Segment := ⟨some (levelsOfV vf 15 (shdU1BlkBase k)).getRoot,
      ⟨(levelsOfV vf 15 (shdU1BlkBase k + 65535 + 5)).getRoot,
       (levelsOfV vf 15 (shdU1BlkBase k + 65535 + 5 + 65535 + 3 + 8191 + 1 + 3)).getRoot,
       (levelsOfV vf 12 (shdU1BlkBase k + 65535 + 5 + 65535 + 3)).getRoot,
       (Fy.blkT k).sps, (Fy.blkT k).mO, (Fy.blkT k).aO, (Fy.blkT k).hO⟩, (Fy.blkT k).bO, none⟩
    Exec.Block.encSeg (vf 4101) sg.l sg.k stTag seg eTag
      = shdU1_Rc_blk tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
          (D1.view y c.1, fun s => (D2 s).view y c.1 (c.2 s)) k := by
  intro D1 D2 sg stTag eTag seg
  unfold shdU1_Rc_blk
  dsimp only [sg, stTag, eTag, seg]
  let s : Fin 28 := ⟨k.val + 1, by omega⟩
  have hVD2_mO := shdU1_D2_view_blk_mOpen tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c k
  have hVD2_snd := shdU1_D2_view_blk_snd tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c k
  have hVblk := shdU1_D1_view_blkAH tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c k
  let D2r := shdU1_D2_blk_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef k
  refine congrArg (fun sg => Exec.Block.encSeg _ _ _ _ sg _) (congrArg₂ (fun cr bO => Segment.mk _ cr bO none) ?_ ?_)
  · -- Core of block `k` (`sps`, `mO`, `aO`, `hO`)
    refine core_mk_congr_u1 ?_ ?_ ?_ ?_
    · -- `sps` (23 slots)
      exact shdU1_hout_blk_sps_eq tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
        hne verdict y c vf FRef Fy k hBInv.1 hBInv.2.1
    · -- `mO` of block `k`
      have hns : shdSegNS s = 23 := by unfold shdSegNS s; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hM := blkU1TM_eq_segMTable c k
      have hqEq := qPoly_eq_of_terms (blkU1TM (shdU1BlkRndOf c k)) 23
        ((Fy.blkT k).acc.fs ++ (Fy.blkT k).acc.hostFs) ((FRef.blkT k).acc.fs ++ (FRef.blkT k).acc.hostFs)
        hBInv.2.2.2.2.2 ((challengeFp2Of (vf (blkU1MoBase k))).toK shdP_U)
      have hm := segMOpen_of_mOpenView s (c.2 s)
        ((FRef.blkT k).acc.fs ++ (FRef.blkT k).acc.hostFs) (challengeFp2Of (vf (blkU1MoBase k)))
        ((List.range (2 * 23 + 2)).map fun j => challengeFp2Of (vf (blkU1MoBase k + 2 + j)))
        (idxsOf 12 vf (blkU1MoBase k + 51)) (idxsOf_lt 12 vf _)
        (levelsOfV vf 12 (shdU1BlkBase k + 65535 + 5 + 65535 + 3))
      refine ((Fy.blkT k).mO_eq.trans ?_).trans
        (hm.trans (congrArg₂ (segMOpenRecon s (idxsOf 12 vf (blkU1MoBase k + 51)) (idxsOf_lt 12 vf _)
          (levelsOfV vf 12 (shdU1BlkBase k + 65535 + 5 + 65535 + 3))) ?_ hVD2_snd.symm))
      · have hOff : blkU1MoBase k + 2 + (2 * 23 + 2) + 1 = blkU1MoBase k + 51 := by omega
        rw [show shdU1BlkBase k + 65535 + 5 + 65535 + 3 + 8191 + 1 + 3 + 65535 + 3 + 1258 = blkU1MoBase k from rfl,
          hqEq, hOff, idxsOf_mDom, ← hM, hns]
      · exact (shdSegL2Data_mOpen_eq_u1 D2r y c.1 (c.2 s) rfl rfl).trans hVD2_mO.symm
    · -- `aO` of block `k` (`Q = 280`, depth `15`, `2504` rows)
      have ha := stdOpen_of_view_u1 2280 111
        (idxsOfU1 vf (blkU1AoBase k + 2652)) (idxsOfU1_length vf _) (idxsOfU1_lt vf _)
        (Fy.blkT k).acc.claims.a (FRef.blkT k).acc.claims.a hBInv.2.2.1 (FRef.blkT k).haudA
        ((List.range 111).map fun j => challengeFp2Of (vf (blkU1AoBase k + j)))
        ((List.range 2504).map fun j => challengeFp2Of (vf (blkU1AoBase k + 111 + j)))
        (by rw [(FRef.blkT k).hSumA]; simp) (by simp) (FRef.blkT k).hDetA
        (fun y' : AdmAt Rp verdict => blkU1ADat Rp hR hweights hinPub k y'.1) y
        ((blkU1AHCoins c k).1.1, (blkU1AHCoins c k).2.1)
        (blkU1TA (shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) y.1.1 y.1.2 k.val k.isLt) (shdU1BlkRndOf c k))
        (blkU1TA_rows_len _ _) (blkU1TA_rows_eq_at Rp hR hweights hinPub y.1 c k)
        (blkU1TA_colsHonest _ _) (blkU1TA_cols_canon _ _) (blkU1TA_salts_eq _ c k)
        (levelsOfV vf 15 (shdU1BlkBase k + 65535 + 5))
      refine ((Fy.blkT k).aO_eq.trans ?_).trans
        (ha.trans (congrArg (stdOpenReconQ 14 1 280 2280 111 (idxsOfU1 vf (blkU1AoBase k + 2652)) (idxsOfU1_lt vf _)
          (FRef.blkT k).acc.claims.a (FRef.blkT k).haudA
          ((List.range 111).map fun j => challengeFp2Of (vf (blkU1AoBase k + j)))
          (levelsOfV vf 15 (shdU1BlkBase k + 65535 + 5))) ?_))
      · have hOff : shdU1BlkBase k + 65535 + 5 + 65535 + 3 + 8191 + 1 + 3 + 65535 + 3 + 1258 + 115 + 111 + 2504 + 36 + 1
            = blkU1AoBase k + 2652 := by
          unfold blkU1AoBase blkU1MoBase blkU1SlBase; omega
        rw [hOff, idxsOfU1_w16r2Prm_70]; rfl
      · refine Eq.trans ?_ (congrArg (fun v : PcsAHView GF shdP_K ⟨shdU1_blkASpec, shdU1_blkHSpec⟩ _ _ => (v.1.1, v.2.1)) hVblk.symm)
        unfold shdU1_D1_ah_blk blkAHPcsData_of_audit_u1 pcsAHData_of_audit_u1
        exact pcsAHData_of_audit_Q_view_A.symm
    · -- `hO` of block `k` (`Q = 280`, depth `15`, `2606` rows)
      have hh := hOpen_of_view_u1 2514 44
        (idxsOfU1 vf (blkU1HoBase k + 2661)) (idxsOfU1_lt vf _)
        ((Fy.blkT k).acc.claims.h ++ [(shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val).logupSumClaim])
        ((FRef.blkT k).acc.claims.h ++ [(shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val).logupSumClaim])
        (by rw [List.map_append, List.map_append, hBInv.2.2.2.1])
        (FRef.blkT k).hLenH (FRef.blkT k).haudH
        ((List.range 45).map fun j => challengeFp2Of (vf (blkU1HoBase k + j)))
        ((List.range 2606).map fun j => challengeFp2Of (vf (blkU1HoBase k + 45 + j)))
        (by rw [(FRef.blkT k).hSumH]; simp) (by simp)
        (blkU1HDat Rp hR hweights hinPub k (FRef.blkT k).bga y.1) (blkU1AHCoins c k).1.2 (blkU1AHCoins c k).2.2
        (blkU1TH (shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) y.1.1 y.1.2 k.val k.isLt) (shdU1BlkRndOf c k) (FRef.blkT k).bga)
        (blkU1TH_rows_len _ _ _) (blkU1TH_rows_eq_at Rp hR hweights hinPub y.1 c k (FRef.blkT k).bga)
        (blkU1TH_colsHonest _ _ _) (blkU1TH_cols_canon _ _ _) (blkU1TH_salts_eq _ c k (FRef.blkT k).bga)
        (levelsOfV vf 15 (shdU1BlkBase k + 65535 + 5 + 65535 + 3 + 8191 + 1 + 3))
      refine ((Fy.blkT k).hO_eq.trans ?_).trans
        (hh.trans (congrArg₂ (hOpenReconQ 14 1 280 2514 44 (idxsOfU1 vf (blkU1HoBase k + 2661)) (idxsOfU1_lt vf _)
          ((FRef.blkT k).acc.claims.h ++ [(shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp k.val).logupSumClaim])
          (FRef.blkT k).hLenH (FRef.blkT k).haudH
          ((List.range 45).map fun j => challengeFp2Of (vf (blkU1HoBase k + j)))
          (levelsOfV vf 15 (shdU1BlkBase k + 65535 + 5 + 65535 + 3 + 8191 + 1 + 3))) ?_ ?_))
      · have hOff : shdU1BlkBase k + 65535 + 5 + 65535 + 3 + 8191 + 1 + 3 + 65535 + 3 + 1258 + 115 + 2722 + 45 + 2606 + 9 + 1
            = blkU1HoBase k + 2661 := by
          unfold blkU1HoBase blkU1AoBase blkU1MoBase blkU1SlBase; omega
        rw [hBInv.1, hOff, idxsOfU1_w16r2Prm_70]; rfl
      · refine Eq.trans ?_ (congrArg (fun v : PcsAHView GF shdP_K ⟨shdU1_blkASpec, shdU1_blkHSpec⟩ _ _ => v.1.2) hVblk.symm)
        symm
        unfold shdU1_D1_ah_blk blkAHPcsData_of_audit_u1 pcsAHData_of_audit_u1
        dsimp only
        exact pcsAHData_of_audit_Q_view_H
      · refine Eq.trans ?_ (congrArg (fun v : PcsAHView GF shdP_K ⟨shdU1_blkASpec, shdU1_blkHSpec⟩ _ _ => v.2.2) hVblk.symm)
        rfl
  · -- `bO` of block `k` (boundary `k`, `Q = 280`, depth `15`)
    have hspecB := shdU1_bndTableAt_spec Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    have hb := stdOpen_of_view_u1 32 2
      (idxsOfU1 vf (blkU1BoBase k + 43)) (idxsOfU1_length vf _) (idxsOfU1_lt vf _)
      ((Fy.crAt ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).pending ++ (Fy.blkT k).acc.claims.inp)
      ((FRef.crAt ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).pending ++ (FRef.blkT k).acc.claims.inp)
      (by rw [List.map_append, List.map_append, hCrInvK, hBInv.2.2.2.2.1])
      (FRef.blkT k).haudB
      ((List.range 2).map fun j => challengeFp2Of (vf (blkU1BoBase k + j)))
      ((List.range 38).map fun j => challengeFp2Of (vf (blkU1BoBase k + 2 + j)))
      (by rw [(FRef.blkT k).hSumB]; simp) (by simp) (FRef.blkT k).hDetB
      (fun y' : AdmAt Rp verdict => bndU1DatAt Rp hR hweights hinPub ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ y'.1)
      y (c.1.2.1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      hspecB.rows_len (shdU1_bndTableAt_rows_eq Rp hR hweights hinPub y.1 c ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      hspecB.cols_honest hspecB.cols_canon (shdU1_bndTableAt_salts_eq Rp hR hweights hinPub y.1 c ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      (levelsOfV vf 15 (shdU1TreeBase (.bnd ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)))
    have hksB := shdU1_ks_bnd_blk vf k
    have hVbnd := shdU1_D1_view_bnd_blk tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c k hksB
    refine ((Fy.blkT k).bO_eq.trans ?_).trans
      (hb.trans (congrArg (stdOpenReconQ 14 1 280 32 2 (idxsOfU1 vf (blkU1BoBase k + 43)) (idxsOfU1_lt vf _)
        ((FRef.crAt ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).pending ++ (FRef.blkT k).acc.claims.inp) (FRef.blkT k).haudB
        ((List.range 2).map fun j => challengeFp2Of (vf (blkU1BoBase k + j)))
        (levelsOfV vf 15 (shdU1TreeBase (.bnd ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)))) hVbnd.symm))
    have hOff : shdU1BlkBase k + 65535 + 5 + 65535 + 3 + 8191 + 1 + 3 + 65535 + 3 + 1258 + 115 + 2722 + 2731 + 2 + 38 + 2 + 1
        = blkU1BoBase k + 43 := by
      unfold blkU1BoBase blkU1HoBase blkU1AoBase blkU1MoBase blkU1SlBase; omega
    rw [hOff, idxsOfU1_w16r2Prm_70]; rfl

private theorem shdU1_hout_outc_eq {Hdr : Type}
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (vf : ℕ → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default vf)
    (Fy : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      y.1 c vf)
    (hVerdRef : (classifySpecP Rp (refInput Rp hne verdict).1).getD 0 = (classifySpecP Rp y.1.1).getD 0)
    (hCrInv26 : (Fy.crAt ⟨26, by decide⟩).pending.map Block.ZClaim.parts
      = (FRef.crAt ⟨26, by decide⟩).pending.map Block.ZClaim.parts)
    (hOutInv : Fy.outcT.ch = FRef.outcT.ch ∧ Fy.outcT.dfs = FRef.outcT.dfs
      ∧ Fy.outcT.acc.claims.a.map Block.ZClaim.parts = FRef.outcT.acc.claims.a.map Block.ZClaim.parts
      ∧ Fy.outcT.acc.claims.h.map Block.ZClaim.parts = FRef.outcT.acc.claims.h.map Block.ZClaim.parts
      ∧ Fy.outcT.acc.claims.inp.map Block.ZClaim.parts = FRef.outcT.acc.claims.inp.map Block.ZClaim.parts
      ∧ (Fy.outcT.acc.fs ++ Fy.outcT.acc.hostFs).map Exec.Block.MaskFunctional.terms
        = (FRef.outcT.acc.fs ++ FRef.outcT.acc.hostFs).map Exec.Block.MaskFunctional.terms) :
    let D1 := shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
    let D2 := shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
    let G_out := shdU1Go tag Rp wDigest bOutRow
    let outSeg : StageSeg := ⟨none,
      ⟨(levelsOfV vf 14 (shdU1OutcBase + 2)).getRoot,
       (levelsOfV vf 14 (shdU1OutcBase + 2 + 32767 + 3 + 8191 + 1 + 2)).getRoot,
       (levelsOfV vf 12 (shdU1OutcBase + 2 + 32767 + 3)).getRoot,
       Fy.outcT.sps, Fy.outcT.mO, Fy.outcT.aO, Fy.outcT.hO⟩, [Fy.outcT.bO]⟩
    encStage G_out (vf 4101) (posTagOfV vf (shdU1BlkBase ⟨25, by decide⟩ + blkSegFixedU1Len))
        outSeg (posTagOfV vf (shdU1OutcBase + outcSegFixedU1Len))
      = shdU1_Rc_outc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
          (D1.view y c.1, fun s => (D2 s).view y c.1 (c.2 s)) := by
  intro D1 D2 G_out outSeg
  unfold shdU1_Rc_outc
  dsimp only [G_out, outSeg]
  have hVout := shdU1_D1_view_outcAH tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c
  have hVD2_27_fst := shdU1_D2_view_outc_fst tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c
  have hVD2_27_mO := shdU1_D2_view_outc_mOpen tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c
  have hVD2_27_snd := shdU1_D2_view_outc_snd tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c
  let D2r := shdU1_D2_outc_raw tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
  refine congrArg (fun sg => encStage _ _ _ sg _) (congrArg₂ (StageSeg.mk _) ?_ (congrArg (fun e => [e]) ?_))
  · -- Core of OUT-C (`sps`, `mO`, `aO`, `hO`)
    refine core_mk_congr_u1 ?_ ?_ ?_ ?_
    · -- `sps` (8 slots)
      refine List.ext_getElem (by rw [Fy.outcT.sps_len, List.length_ofFn]) fun ti hti1 hti2 => ?_
      rw [Fy.outcT.sps_len] at hti1
      obtain ⟨t, rfl⟩ : ∃ t : Fin 8, t.val = ti := ⟨⟨ti, hti1⟩, rfl⟩
      simp only [List.getElem_ofFn]
      have hspY := Fy.outcT.slot_spec t
      dsimp only at hspY
      have hchEq := hOutInv.1
      have hdfEq : Fy.outcT.dfs t = FRef.outcT.dfs t := congrFun hOutInv.2.1 t
      have hvY : (classifySpecP Rp y.1.1).getD 0 = (classifySpecP Rp (refInput Rp hne verdict).1).getD 0 := hVerdRef.symm
      have hvYEq : (outcWitness_of_adm Rp houtPub y.1.1 y.1.2).v = (classifySpecP Rp (refInput Rp hne verdict).1).getD 0 :=
        (outcWitness_of_adm_v Rp houtPub y.1.1 y.1.2).trans hvY
      let vRef := (classifySpecP Rp (refInput Rp hne verdict).1).getD 0
      let P27 := (shdU1Vo tag Rp wDigest bOutRow vRef).bp
      let bj27 := outcU1SlBase + slotsFixedLen P27 0 t.val
      let rhoFull27 := (List.range (slotN P27 t.val)).map (fun r => challengeFp2Of (vf (bj27 + P27.draws t.val + 3 + 2 * r + 1)))
      let n27 := (Exec.Block.slotShape P27 t.val).1
      let clH27 := FRef.outcT.acc.claims.h ++ [(shdU1Vo tag Rp wDigest bOutRow vRef).lay.logupSumClaim]
      let clB26 := shdU1_clB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨26, by decide⟩
      let haudB26 := shdU1_haudB tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef ⟨26, by decide⟩
      let tms27 := stgPrivValsFromView P27
        (outcU1CsFromView FRef.outcT.acc.claims.a clH27 clB26 FRef.outcT.haudA FRef.outcT.hLenH FRef.outcT.haudH haudB26 (D1.view y c.1))
        (rhoFull27.take n27) (rhoFull27.drop n27) (FRef.outcT.dfs t).tabs
      have hscEq : (Fy.outcT.sps[t.val]'(by rw [Fy.outcT.sps_len]; exact t.isLt)).scalar
          = (slotProofRecon (shdSegKind ⟨27, by decide⟩)
              (shdSegHosts (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef) ⟨27, by decide⟩)
              (fun u => (challengeFp2Of (vf (outcU1SlBase + slotsFixedLen P27 0 u.val + P27.draws u.val + 1))).toK shdP_U)
              ((D2 ⟨27, by decide⟩).view y c.1 (c.2 ⟨27, by decide⟩)).1.1 t tms27).scalar := by
        rw [hspY.2.2.2.2.2.1, show ((D2 ⟨27, by decide⟩).view y c.1 (c.2 ⟨27, by decide⟩)).1.1 = (D2r.view y c.1 (c.2 ⟨27, by decide⟩)).1.1 from hVD2_27_fst]
        dsimp only [shdP_outcSlotData, polySlotData, slotProofRecon, ShdSegL2Data.view]
        rw [hvY, hdfEq]
        have hnd := outcU1_slotND_eq tag Rp wDigest bOutRow vRef t
        have hsc := slotScalar_eq_slotProofRecon (shdSegKind ⟨27, by decide⟩)
          (shdSegHosts (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef) ⟨27, by decide⟩)
          D2r.hdc (shdSeg_hhosted _ ⟨27, by decide⟩) D2r.c D2r.ρ (D2r.f y c.1) (D2r.hf y c.1) (D2r.hsumH y c.1)
          (c.2 ⟨27, by decide⟩).1.1 t
        have hD2c : D2r.c = fun u => (challengeFp2Of (vf (outcU1SlBase + slotsFixedLen P27 0 u.val + P27.draws u.val + 1))).toK shdP_U := rfl
        have hD2f : D2r.f y c.1 t = fun x =>
            let w := outcWitness_of_adm Rp houtPub y.1.1 y.1.2
            let TB26 := shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨26, by decide⟩
            let cs := outcCs (shdP_outcTA Rp w (shdU1OutcRndOf c))
              (shdP_outcTH Rp w (shdU1OutcRndOf c) (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero)) TB26
            slotPolyK P27 (fun _ => 14) cs t.val (FRef.outcT.dfs t) (fun i => x (i.cast hnd.1)) := rfl
        rw [hD2c, hD2f] at hsc
        have hOA := outcU1Slot_arith tag Rp houtPub wDigest bOutRow (outcWitness_of_adm Rp houtPub y.1.1 y.1.2)
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨26, by decide⟩)
          (shdU1_bndTableAt_last_outcSpec Rp hR hweights hinPub houtPub _ _ y.1.1 y.1.2)
          (shdU1OutcRndOf c) FRef.outcT.ch
          (fun a ha => by rw [FRef.outcT.ch_eq] at ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact challengeFp2Of_canon _)
          FRef.outcT.hbad t (FRef.outcT.recs.take t.val)
          ((List.range (P27.draws t.val)).map fun j => challengeFp2Of (vf (bj27 + j)))
          (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact challengeFp2Of_canon _)
          (by simp only [List.length_map, List.length_range]; rw [hvYEq]) (FRef.outcT.dfs t)
          (by rw [hvYEq]; exact (FRef.outcT.slot_spec t).2.1)
        rw [hvYEq] at hOA
        dsimp only [bj27] at hOA
        have hKindEq : P27.kind t.val = match outcKind t with
            | .standalone => SlotKind.standalone | .priv => SlotKind.priv | .host => SlotKind.host :=
          (outcU1_slotShape_eq_L2 tag Rp wDigest bOutRow vRef t).2.2
        have hMsum : cubeSum (Link.maskPoly (mRowKOf 8 (shdU1OutcRndOf c).mA) t.val (slotN P27 t.val) (slotD P27 t.val))
            = Hiding.cfsTotal ((c.2 ⟨27, by decide⟩).1.1 t) := by
          rw [hnd.1, hnd.2, outcU1_mRowKOf_eq c]
          exact cubeSum_maskPoly_packSegMA_eq_cfsTotal ⟨27, by decide⟩ (c.2 ⟨27, by decide⟩) t
        dsimp only at hsc
        rw [shdSegKind_outc_u1 t, shdSegHosts_outc_u1 _ t] at hsc ⊢
        rw [show (shdVo tag Rp wDigest bOutRow vRef).bp = P27 from rfl]
        rw [hKindEq, hMsum]
        clear tms27 n27 rhoFull27 bj27 hMsum
        fin_cases t <;> dsimp only at hnd hsc hOA hspY ⊢
        · rfl
        · have hcsC := cubeSum_cast hnd.1.symm
            (slotPolyK P27 (fun _ => 14)
              (outcCs (shdP_outcTA Rp (outcWitness_of_adm Rp houtPub y.1.1 y.1.2) (shdU1OutcRndOf c))
                (shdP_outcTH Rp (outcWitness_of_adm Rp houtPub y.1.1 y.1.2) (shdU1OutcRndOf c) (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero))
                (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨26, by decide⟩))
              1 (FRef.outcT.dfs ⟨1, by decide⟩))
          have hp1 := hOA.2.2.1 rfl
          dsimp only [OutcV.bga] at hp1
          dsimp only [P27] at hcsC
          have hk1 : outcKind ⟨1, by decide⟩ = .priv := rfl
          rw [hk1] at hsc ⊢; dsimp only at hsc ⊢
          rw [hcsC, hp1] at hsc
          exact congrArg (ofK shdP_U shdP_hbij) hsc
        · have h2 := (hOA.2.2.2.1 rfl).2
          have hcsAcc : (Fy.outcT.accs ⟨2, by decide⟩).cs = Fy.outcT.acc.cs.take 2 := hspY.2.2.1
          have hcs1 : (Fy.outcT.accs ⟨2, by decide⟩).cs.getD 1 Fp2.zero
              = challengeFp2Of (vf (outcU1SlBase + slotsFixedLen P27 0 1 + P27.draws 1 + 1)) := by
            rw [hcsAcc, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by decide),
              List.getElem?_eq_getElem (by rw [Fy.outcT.cs_len]; decide), Option.getD_some]
            have hsp1 := (Fy.outcT.slot_spec ⟨1, by decide⟩).2.2.2.2.1
            rw [hvY] at hsp1; exact hsp1
          have hdr2 : (FRef.outcT.recs[2]'(by rw [FRef.outcT.recs_len]; omega)).draws
              = (List.range (P27.draws 2)).map (fun j => challengeFp2Of (vf (outcU1SlBase + slotsFixedLen P27 0 2 + j))) :=
            (FRef.outcT.slot_spec ⟨2, by decide⟩).2.2.2.1
          have hnd1 := outcU1_slotND_eq tag Rp wDigest bOutRow vRef ⟨1, by decide⟩
          have hMsum1 : cubeSum (Link.maskPoly (mRowKOf 8 (shdU1OutcRndOf c).mA) 1 (slotN P27 1) (slotD P27 1))
              = Hiding.cfsTotal ((c.2 ⟨27, by decide⟩).1.1 ⟨1, by decide⟩) := by
            rw [hnd1.1, hnd1.2, outcU1_mRowKOf_eq c]
            exact cubeSum_maskPoly_packSegMA_eq_cfsTotal ⟨27, by decide⟩ (c.2 ⟨27, by decide⟩) ⟨1, by decide⟩
          dsimp only [P27] at hcs1 hdr2
          have hk2 : outcKind ⟨2, by decide⟩ = .host := rfl
          have hh2 : outcHosts (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).νOut₂
              (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).νOut₄ ⟨2, by decide⟩
              = [(⟨1, by decide⟩, (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).νOut₂)] := rfl
          rw [hk2, hh2] at hsc ⊢; dsimp only at hsc ⊢
          rw [show shdU1OutcBase + 2 + 32767 + 3 + 8191 + 1 + 2 + 32767 + 3 = outcU1SlBase from rfl, h2]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcs1, hMsum1, mul_assoc]
          rw [← hdr2, hD2c]
          simp only [shdU1_hc] at hsc ⊢
          dsimp only [List.map, List.sum, List.foldr] at hsc ⊢
          simp only [add_zero] at hsc ⊢
          exact congrArg (ofK shdP_U shdP_hbij) hsc
        · have hcsC := cubeSum_cast hnd.1.symm
            (slotPolyK P27 (fun _ => 14)
              (outcCs (shdP_outcTA Rp (outcWitness_of_adm Rp houtPub y.1.1 y.1.2) (shdU1OutcRndOf c))
                (shdP_outcTH Rp (outcWitness_of_adm Rp houtPub y.1.1 y.1.2) (shdU1OutcRndOf c) (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero))
                (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨26, by decide⟩))
              3 (FRef.outcT.dfs ⟨3, by decide⟩))
          have hp3 := hOA.2.2.1 rfl
          dsimp only [OutcV.bga] at hp3
          dsimp only [P27] at hcsC
          have hk3 : outcKind ⟨3, by decide⟩ = .priv := rfl
          rw [hk3] at hsc ⊢; dsimp only at hsc ⊢
          rw [hcsC, hp3] at hsc
          exact congrArg (ofK shdP_U shdP_hbij) hsc
        · have h4 := (hOA.2.2.2.2 rfl).2
          have hcsAcc : (Fy.outcT.accs ⟨4, by decide⟩).cs = Fy.outcT.acc.cs.take 4 := hspY.2.2.1
          have hcs3 : (Fy.outcT.accs ⟨4, by decide⟩).cs.getD 3 Fp2.zero
              = challengeFp2Of (vf (outcU1SlBase + slotsFixedLen P27 0 3 + P27.draws 3 + 1)) := by
            rw [hcsAcc, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by decide),
              List.getElem?_eq_getElem (by rw [Fy.outcT.cs_len]; decide), Option.getD_some]
            have hsp3 := (Fy.outcT.slot_spec ⟨3, by decide⟩).2.2.2.2.1
            rw [hvY] at hsp3; exact hsp3
          have hdr4 : (FRef.outcT.recs[4]'(by rw [FRef.outcT.recs_len]; omega)).draws
              = (List.range (P27.draws 4)).map (fun j => challengeFp2Of (vf (outcU1SlBase + slotsFixedLen P27 0 4 + j))) :=
            (FRef.outcT.slot_spec ⟨4, by decide⟩).2.2.2.1
          have hnd3 := outcU1_slotND_eq tag Rp wDigest bOutRow vRef ⟨3, by decide⟩
          have hMsum3 : cubeSum (Link.maskPoly (mRowKOf 8 (shdU1OutcRndOf c).mA) 3 (slotN P27 3) (slotD P27 3))
              = Hiding.cfsTotal ((c.2 ⟨27, by decide⟩).1.1 ⟨3, by decide⟩) := by
            rw [hnd3.1, hnd3.2, outcU1_mRowKOf_eq c]
            exact cubeSum_maskPoly_packSegMA_eq_cfsTotal ⟨27, by decide⟩ (c.2 ⟨27, by decide⟩) ⟨3, by decide⟩
          dsimp only [P27] at hcs3 hdr4
          have hk4 : outcKind ⟨4, by decide⟩ = .host := rfl
          have hh4 : outcHosts (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).νOut₂
              (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).νOut₄ ⟨4, by decide⟩
              = [(⟨3, by decide⟩, (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef).νOut₄)] := rfl
          rw [hk4, hh4] at hsc ⊢; dsimp only at hsc ⊢
          rw [show shdU1OutcBase + 2 + 32767 + 3 + 8191 + 1 + 2 + 32767 + 3 = outcU1SlBase from rfl, h4]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcs3, hMsum3, mul_assoc]
          rw [← hdr4, hD2c]
          simp only [shdU1_hc] at hsc ⊢
          dsimp only [List.map, List.sum, List.foldr] at hsc ⊢
          simp only [add_zero] at hsc ⊢
          exact congrArg (ofK shdP_U shdP_hbij) hsc
        · rfl
        · rfl
        · rfl
      have hrdEq : (Fy.outcT.sps[t.val]'(by rw [Fy.outcT.sps_len]; exact t.isLt)).rounds
          = (slotProofRecon (shdSegKind ⟨27, by decide⟩)
              (shdSegHosts (shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef) ⟨27, by decide⟩)
              (fun u => (challengeFp2Of (vf (outcU1SlBase + slotsFixedLen P27 0 u.val + P27.draws u.val + 1))).toK shdP_U)
              ((D2 ⟨27, by decide⟩).view y c.1 (c.2 ⟨27, by decide⟩)).1.1 t tms27).rounds := by
        rw [hspY.2.2.2.2.2.2.1, show ((D2 ⟨27, by decide⟩).view y c.1 (c.2 ⟨27, by decide⟩)).1.1 = (D2r.view y c.1 (c.2 ⟨27, by decide⟩)).1.1 from hVD2_27_fst]
        dsimp only [shdP_outcSlotData, polySlotData, slotProofRecon, ShdSegL2Data.view, OutcV.bga, Exec.Block.histOf]
        rw [hvY, hchEq, hdfEq]
        have hnd := outcU1_slotND_eq tag Rp wDigest bOutRow vRef t
        let w27 := outcWitness_of_adm Rp houtPub y.1.1 y.1.2
        let TB26 := shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨26, by decide⟩
        let cs27 := outcCs (shdP_outcTA Rp w27 (shdU1OutcRndOf c))
          (shdP_outcTH Rp w27 (shdU1OutcRndOf c) (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero)) TB26
        have hsc := scProve_honestW_cast_eq hnd.1 hnd.2
          (shdP_L2_slot_bounds ⟨27, by decide⟩ t).1 (shdP_L2_slot_bounds ⟨27, by decide⟩ t).2.2.1
          (maskedOfKind (shdSegKind ⟨27, by decide⟩ t))
          (slotPolyK P27 (fun _ => 14) cs27 t.val (FRef.outcT.dfs t))
          (D2r.hf y c.1 t)
          (mRowKOf 8 (shdU1OutcRndOf c).mA) t.val (D2r.c t) ((c.2 ⟨27, by decide⟩).1.1 t)
          ((maskPoly_cast_eq_u1 (outcU1_mRowKOf_eq c) hnd.1 hnd.2).trans
            (maskPoly_packSegMA_eq_cfsEval ⟨27, by decide⟩ (c.2 ⟨27, by decide⟩) t))
          vf ⟨vf (bj27 + P27.draws t.val + 2), 0, none⟩ (bj27 + P27.draws t.val + 3)
        have hD2c : D2r.c t = (challengeFp2Of (vf (outcU1SlBase + slotsFixedLen P27 0 t.val + P27.draws t.val + 1))).toK shdP_U := rfl
        have hD2rho : D2r.ρ t = vecK shdP_U ((shdP_L2Spec ⟨27, by decide⟩).n t + 1)
            ((List.range (slotN P27 t.val)).map
              (fun r => challengeFp2Of (vf (outcU1SlBase + slotsFixedLen P27 0 t.val + P27.draws t.val + 3 + 2 * r + 1)))) := rfl
        have hvec' : D2r.ρ t = fun j : Fin ((shdP_L2Spec ⟨27, by decide⟩).n t + 1) =>
            (challengeFp2Of (vf (bj27 + P27.draws t.val + 3 + 2 * j.val + 1))).toK shdP_U := by
          rw [hD2rho, hnd.1]; exact vecK_range_eq _ _ _
        have hD2f : D2r.f y c.1 t = fun x =>
            slotPolyK P27 (fun _ => 14) cs27 t.val (FRef.outcT.dfs t) (fun i => x (i.cast hnd.1)) := rfl
        rw [hvec', hD2f]
        rw [hD2c] at hsc ⊢
        dsimp only [bj27, P27, outcU1SlBase, cs27, TB26, w27] at hsc ⊢
        exact hsc
      have htmEq : (Fy.outcT.sps[t.val]'(by rw [Fy.outcT.sps_len]; exact t.isLt)).terms = tms27 := by
        rw [hspY.2.2.2.2.2.2.2.1]
        dsimp only [shdP_outcSlotData, polySlotData, OutcV.bga, Exec.Block.histOf, tms27, rhoFull27, bj27, n27, P27]
        rw [hvY, hchEq, hdfEq,
          show shdU1OutcBase + 2 + 32767 + 3 + 8191 + 1 + 2 + 32767 + 3 = outcU1SlBase from rfl]
        let w27 := outcWitness_of_adm Rp houtPub y.1.1 y.1.2
        refine outcU1_stgPrivVals_eq_fromView P27
          (shdP_outcTA Rp w27 (shdU1OutcRndOf c))
          (shdP_outcTH Rp w27 (shdU1OutcRndOf c) (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero))
          (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨26, by decide⟩)
          (shdP_outcTA_rows_len _ _ _) (shdP_outcTH_rows_len _ _ _ _ _)
          (shdU1_bndTableAt_spec _ _ _ _ _ _ _ _ _).rows_len
          FRef.outcT.acc.claims.a clH27 clB26 FRef.outcT.haudA FRef.outcT.hLenH FRef.outcT.haudH haudB26
          (D1.view y c.1)
          (shdU1_D1_hvec_outcA tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c)
          (shdU1_D1_hvec_outcH tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c)
          (shdU1_D1_hvec_bnd tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c ⟨26, by decide⟩)
          (rhoFull27.take n27) (rhoFull27.drop n27) (FRef.outcT.dfs t).tabs
          (fun p hp => by
            have hclMem := (FRef.outcT.slot_spec t).2.2.2.2.2.2.2.2 p hp
            dsimp only at hclMem ⊢
            cases hcm : p.cm with
            | a => rw [hcm] at hclMem; exact hclMem
            | h => rw [hcm] at hclMem; obtain ⟨z, hz, hzp⟩ := hclMem; exact ⟨z, List.mem_append_left _ hz, hzp⟩
            | inp =>
              rw [hcm] at hclMem; obtain ⟨z, hz, hzp⟩ := hclMem
              refine ⟨z, ?_, hzp⟩
              unfold clB26 shdU1_clB; rw [dite_eq_right (by decide : ¬ (26 < 26))]; exact List.mem_append_right _ hz
            | out => trivial)
      exact slotProof_ext_u1 hscEq hrdEq htmEq
    · -- `mO` of OUT-C
      have hqEq := qPoly_eq_of_terms (shdP_outcM (shdU1OutcRndOf c)) 8
        (Fy.outcT.acc.fs ++ Fy.outcT.acc.hostFs) (FRef.outcT.acc.fs ++ FRef.outcT.acc.hostFs)
        hOutInv.2.2.2.2.2 ((challengeFp2Of (vf outcU1MoBase)).toK shdP_U)
      have hm := segMOpen_of_mOpenView ⟨27, by decide⟩ (c.2 ⟨27, by decide⟩)
        (FRef.outcT.acc.fs ++ FRef.outcT.acc.hostFs) (challengeFp2Of (vf outcU1MoBase))
        ((List.range (2 * 8 + 2)).map fun j => challengeFp2Of (vf (outcU1MoBase + 2 + j)))
        (idxsOf 12 vf (outcU1MoBase + 21)) (idxsOf_lt 12 vf _)
        (levelsOfV vf 12 (shdU1OutcBase + 2 + 32767 + 3))
      refine (Fy.outcT.mO_eq.trans ?_).trans
        (hm.trans (congrArg₂ (segMOpenRecon ⟨27, by decide⟩ (idxsOf 12 vf (outcU1MoBase + 21)) (idxsOf_lt 12 vf _)
          (levelsOfV vf 12 (shdU1OutcBase + 2 + 32767 + 3))) ?_ hVD2_27_snd.symm))
      · have hOff : outcU1MoBase + 2 + (2 * 8 + 2) + 1 = outcU1MoBase + 21 := by omega
        rw [show shdU1OutcBase + 2 + 32767 + 3 + 8191 + 1 + 2 + 32767 + 3 + 290 = outcU1MoBase from rfl, hqEq, hOff, idxsOf_mDom]; rfl
      · exact (shdSegL2Data_mOpen_eq_u1 D2r y c.1 (c.2 ⟨27, by decide⟩) rfl rfl).trans hVD2_27_mO.symm
    · -- `aO` of OUT-C (`Q = 256`)
      have ha := stdOpen_of_view 12 2 16 29 (by norm_num) shdP_stgPrm rfl rfl rfl
        (idxsOf 14 vf (outcU1AoBase + 122)) (idxsOf_length 14 vf _) (idxsOf_lt 14 vf _)
        Fy.outcT.acc.claims.a FRef.outcT.acc.claims.a hOutInv.2.2.1 FRef.outcT.haudA
        ((List.range 29).map fun j => challengeFp2Of (vf (outcU1AoBase + j)))
        ((List.range 76).map fun j => challengeFp2Of (vf (outcU1AoBase + 29 + j)))
        (by rw [FRef.outcT.hSumA]; simp) (by simp) FRef.outcT.hDetA
        (fun y' : AdmAt Rp verdict => outcADat Rp houtPub y'.1) y
        ((c.1.2.2 ⟨27, by decide⟩).1.1, (c.1.2.2 ⟨27, by decide⟩).2.1)
        (shdP_outcTA Rp (outcWitness_of_adm Rp houtPub y.1.1 y.1.2) (shdU1OutcRndOf c))
        (shdP_outcTA_rows_len _ _ _) (shdU1_outcTA_rows_eq Rp houtPub y.1 c)
        (shdP_outcTA_colsHonest _ _ _) (shdP_outcTA_cols_canon _ _ _) (shdU1_outcTA_salts_eq Rp houtPub y.1 c)
        (levelsOfV vf 14 (shdU1OutcBase + 2))
      refine (Fy.outcT.aO_eq.trans ?_).trans
        (ha.trans (congrArg (stdOpenRecon 12 2 16 29 (idxsOf 14 vf (outcU1AoBase + 122)) (idxsOf_lt 14 vf _)
          FRef.outcT.acc.claims.a FRef.outcT.haudA
          ((List.range 29).map fun j => challengeFp2Of (vf (outcU1AoBase + j)))
          (levelsOfV vf 14 (shdU1OutcBase + 2))) ?_))
      · have hOff : shdU1OutcBase + 2 + 32767 + 3 + 8191 + 1 + 2 + 32767 + 3 + 290 + 85 + 29 + 76 + 16 + 1 = outcU1AoBase + 122 := by
          unfold outcU1AoBase outcU1MoBase outcU1SlBase; omega
        rw [hOff, idxsOf_stgPrm]; rfl
      · refine Eq.trans ?_ (congrArg (fun v : PcsAHView GF shdP_K ⟨shdP_outcASpec, shdP_outcHSpec⟩ _ _ => (v.1.1, v.2.1)) hVout.symm)
        unfold shdU1_D1_ah_outc
        exact pcsAHData_of_audit_view_A_u1.symm
    · -- `hO` of OUT-C (`Q = 256`)
      have hh := hOpen_of_view 12 2 16 9 (by norm_num) shdP_stgPrm rfl rfl rfl
        (idxsOf 14 vf (outcU1HoBase + 54)) (idxsOf_lt 14 vf _)
        (Fy.outcT.acc.claims.h ++ [(shdU1Vo tag Rp wDigest bOutRow ((classifySpecP Rp (refInput Rp hne verdict).1).getD 0)).lay.logupSumClaim])
        (FRef.outcT.acc.claims.h ++ [(shdU1Vo tag Rp wDigest bOutRow ((classifySpecP Rp (refInput Rp hne verdict).1).getD 0)).lay.logupSumClaim])
        (by rw [List.map_append, List.map_append, hOutInv.2.2.2.1])
        FRef.outcT.hLenH FRef.outcT.haudH
        ((List.range 10).map fun j => challengeFp2Of (vf (outcU1HoBase + j)))
        ((List.range 38).map fun j => challengeFp2Of (vf (outcU1HoBase + 10 + j)))
        (by rw [FRef.outcT.hSumH]; simp) (by simp)
        (outcHDat Rp houtPub (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero) y.1)
        (c.1.2.2 ⟨27, by decide⟩).1.2 (c.1.2.2 ⟨27, by decide⟩).2.2
        (shdP_outcTH Rp (outcWitness_of_adm Rp houtPub y.1.1 y.1.2) (shdU1OutcRndOf c) (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero))
        (shdP_outcTH_rows_len _ _ _ _ _)
        (shdU1_outcTH_rows_eq Rp houtPub (FRef.outcT.ch.getD 0 Fp2.zero) (FRef.outcT.ch.getD 1 Fp2.zero) y.1 c)
        (shdP_outcTH_colsHonest _ _ _ _ _) (shdP_outcTH_cols_canon _ _ _ _ _)
        (shdU1_outcTH_salts_eq Rp houtPub _ _ y.1 c)
        (levelsOfV vf 14 (shdU1OutcBase + 2 + 32767 + 3 + 8191 + 1 + 2))
      refine (Fy.outcT.hO_eq.trans ?_).trans
        (hh.trans (congrArg₂ (hOpenRecon 12 2 16 9 (idxsOf 14 vf (outcU1HoBase + 54)) (idxsOf_lt 14 vf _)
          (FRef.outcT.acc.claims.h ++ [(shdU1Vo tag Rp wDigest bOutRow ((classifySpecP Rp (refInput Rp hne verdict).1).getD 0)).lay.logupSumClaim])
          FRef.outcT.hLenH FRef.outcT.haudH
          ((List.range 10).map fun j => challengeFp2Of (vf (outcU1HoBase + j)))
          (levelsOfV vf 14 (shdU1OutcBase + 2 + 32767 + 3 + 8191 + 1 + 2))) ?_ ?_))
      · have hOff : shdU1OutcBase + 2 + 32767 + 3 + 8191 + 1 + 2 + 32767 + 3 + 290 + 85 + 186 + 10 + 38 + 5 + 1 = outcU1HoBase + 54 := by
          unfold outcU1HoBase outcU1AoBase outcU1MoBase outcU1SlBase; omega
        rw [hOutInv.1, hVerdRef.symm, hOff, idxsOf_stgPrm]; rfl
      · refine Eq.trans ?_ (congrArg (fun v : PcsAHView GF shdP_K ⟨shdP_outcASpec, shdP_outcHSpec⟩ _ _ => v.1.2) hVout.symm)
        symm
        unfold shdU1_D1_ah_outc
        dsimp only
        exact pcsAHData_of_audit_view_H_u1
      · refine Eq.trans ?_ (congrArg (fun v : PcsAHView GF shdP_K ⟨shdP_outcASpec, shdP_outcHSpec⟩ _ _ => v.2.2) hVout.symm)
        rfl
  · -- `bO` of OUT-C (boundary `26`, `Q = 280`, depth `15`)
    have hspecB := shdU1_bndTableAt_spec Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨26, by decide⟩
    have hb := stdOpen_of_view_u1 32 2
      (idxsOfU1 vf (outcU1BoBase + 43)) (idxsOfU1_length vf _) (idxsOfU1_lt vf _)
      ((Fy.crAt ⟨26, by decide⟩).pending ++ Fy.outcT.acc.claims.inp)
      ((FRef.crAt ⟨26, by decide⟩).pending ++ FRef.outcT.acc.claims.inp)
      (by rw [List.map_append, List.map_append, hCrInv26, hOutInv.2.2.2.2.1])
      FRef.outcT.haudB
      ((List.range 2).map fun j => challengeFp2Of (vf (outcU1BoBase + j)))
      ((List.range 38).map fun j => challengeFp2Of (vf (outcU1BoBase + 2 + j)))
      (by rw [FRef.outcT.hSumB]; simp) (by simp) FRef.outcT.hDetB
      (fun y' : AdmAt Rp verdict => bndU1DatAt Rp hR hweights hinPub ⟨26, by decide⟩ y'.1)
      y (c.1.2.1 ⟨26, by decide⟩)
      (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) y.1.1 y.1.2 ⟨26, by decide⟩)
      hspecB.rows_len (shdU1_bndTableAt_rows_eq Rp hR hweights hinPub y.1 c ⟨26, by decide⟩)
      hspecB.cols_honest hspecB.cols_canon (shdU1_bndTableAt_salts_eq Rp hR hweights hinPub y.1 c ⟨26, by decide⟩)
      (levelsOfV vf 15 (shdU1TreeBase (.bnd ⟨26, by decide⟩)))
    have hksB := shdU1_ks_bnd_outc vf
    have hVbnd := shdU1_D1_view_bnd_outc tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef y c hksB
    refine (Fy.outcT.bO_eq.trans ?_).trans
      (hb.trans (congrArg (stdOpenReconQ 14 1 280 32 2 (idxsOfU1 vf (outcU1BoBase + 43)) (idxsOfU1_lt vf _)
        ((FRef.crAt ⟨26, by decide⟩).pending ++ FRef.outcT.acc.claims.inp) FRef.outcT.haudB
        ((List.range 2).map fun j => challengeFp2Of (vf (outcU1BoBase + j)))
        (levelsOfV vf 15 (shdU1TreeBase (.bnd ⟨26, by decide⟩)))) hVbnd.symm))
    have hOff : shdU1OutcBase + 2 + 32767 + 3 + 8191 + 1 + 2 + 32767 + 3 + 290 + 85 + 186 + 118 + 2 + 38 + 2 + 1
        = outcU1BoBase + 43 := by
      unfold outcU1BoBase outcU1HoBase outcU1AoBase outcU1MoBase outcU1SlBase; omega
    rw [hOff, idxsOfU1_w16r2Prm_70]; rfl

/-- **Exact byte-level W16R2 receipt equality `shdU1_hout`** at any active `(y : AdmAt Rp verdict, c : ShdU1Coins)`
and `v : Fin shdU1_zkResPts → Dig`! -/
theorem shdU1_hout {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (v : Fin shdU1_zkResPts → Dig)
    (FRef : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      (refInput Rp hne verdict) default (shdU1ExtV v))
    (Fy : FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
      y.1 c (shdU1ExtV v)) :
    let vf := shdU1ExtV v
    let D1 := shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
    let D2 := shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
    PProg.outOf (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig y.1 c) v
      = shdU1_Rc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hdr hne verdict vf FRef
          (D1.view y c.1, fun s => (D2 s).view y c.1 (c.2 s)) := by
  intro vf D1 D2
  have hVerdRef : (classifySpecP Rp (refInput Rp hne verdict).1).getD 0 = (classifySpecP Rp y.1.1).getD 0 :=
    refInput_verdict_eq Rp hne verdict y
  have hInv := fullRunTraceU1_inv tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
    hne verdict y c vf Fy FRef
  obtain ⟨hIncInv, hCrInv, hBlkInv, hOutInv⟩ := hInv
  rw [Fy.outOf_eq hL20 key hw hdr hfit refused blkDig v rfl]
  unfold shdU1_Rc
  refine Prod.ext (by rw [y.2]) ?_
  refine congrArg₂ List.cons
    (shdU1_hout_inc_eq tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict y c vf FRef Fy hIncInv)
    (congrArg₂ List.append
      (List.ext_getElem (by simp) fun ki hki1 hki2 => by
        simp only [List.getElem_ofFn]
        let k : Fin 26 := ⟨ki, by simpa using hki1⟩
        exact shdU1_hout_blk_eq tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict y c vf FRef Fy k (hCrInv ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (hBlkInv k))
      (congrArg (fun b => [b])
        (shdU1_hout_outc_eq tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          hne verdict y c vf FRef Fy hVerdRef (hCrInv ⟨26, by decide⟩) hOutInv)))

/-- Convenience wrapper: `shdU1_hout` directly from 3-way `fullRunActiveU1Of` at `(refInput, default)` and `(y, c)`. -/
theorem shdU1_hout_of_active {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (v : Fin shdU1_zkResPts → Dig)
    (hActRef : fullRunActiveU1Of
      ((incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow (refInput Rp hne verdict).1 default
        (levelsOfV (shdU1ExtV v) 11 0) (shdU1ExtV v 4101) (posTagOfV (shdU1ExtV v) 4102) ⟨shdU1ExtV v 4101, 0, key⟩).res
        (fun _ => default) (shdU1ExtV v) 4104)
      (fun act cr trB t => (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        (refInput Rp hne verdict).1 (refInput Rp hne verdict).2 default 0 26 (by omega) act cr trB
        (shdU1ExtV v 4101) (posTagOfV (shdU1ExtV v) (4104 + incSegFixedU1Len)) t).res
        (fun _ => default) (shdU1ExtV v) (4104 + incSegFixedU1Len + 2))
      (fun act cr trB st t => (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
        (refInput Rp hne verdict).1 (refInput Rp hne verdict).2 default act cr trB (shdU1ExtV v 4101) st t).res
        (fun _ => default) (shdU1ExtV v) (4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26)))
    (hActY : fullRunActiveU1Of
      ((incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow y.1.1 c
        (levelsOfV (shdU1ExtV v) 11 0) (shdU1ExtV v 4101) (posTagOfV (shdU1ExtV v) 4102) ⟨shdU1ExtV v 4101, 0, key⟩).res
        (fun _ => default) (shdU1ExtV v) 4104)
      (fun act cr trB t => (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
        y.1.1 y.1.2 c 0 26 (by omega) act cr trB
        (shdU1ExtV v 4101) (posTagOfV (shdU1ExtV v) (4104 + incSegFixedU1Len)) t).res
        (fun _ => default) (shdU1ExtV v) (4104 + incSegFixedU1Len + 2))
      (fun act cr trB st t => (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
        y.1.1 y.1.2 c act cr trB (shdU1ExtV v 4101) st t).res
        (fun _ => default) (shdU1ExtV v) (4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26))) :
    let vf := shdU1ExtV v
    let FRef := extractFullRunTraceU1_of_active (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig (refInput Rp hne verdict) default vf hActRef
    let D1 := shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
    let D2 := shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
    PProg.outOf (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig y.1 c) v
      = shdU1_Rc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hdr hne verdict vf FRef
          (D1.view y c.1, fun s => (D2 s).view y c.1 (c.2 s)) :=
  shdU1_hout Lq hL20 tag key Rp hR hV131072 hweights hinPub houtPub hw hdr hfit refused
    ioIn ioOut embDigest bInRow wDigest bOutRow blkDig hne verdict y c v
    (extractFullRunTraceU1_of_active (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig (refInput Rp hne verdict) default (shdU1ExtV v) hActRef)
    (extractFullRunTraceU1_of_active (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig y.1 c (shdU1ExtV v) hActY)

/-- Convenience wrapper: `shdU1_hout` directly from `PProg.outOf ... ≠ (refused, [])` at `(refInput, default)` and `(y, c)`. -/
theorem shdU1_hout_of_not_refused {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (hne : Nonempty {x // (classifyModelP Rp).admissible x}) (verdict : ℕ)
    (y : AdmAt Rp verdict) (c : ShdU1Coins) (v : Fin shdU1_zkResPts → Dig)
    (hNRRef : PProg.outOf (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig (refInput Rp hne verdict) default) v ≠ (refused, []))
    (hNRY : PProg.outOf (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig y.1 c) v ≠ (refused, [])) :
    let vf := shdU1ExtV v
    let FRef := extractFullRunTraceU1 Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig (refInput Rp hne verdict) default v hNRRef
    let D1 := shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
    let D2 := shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict vf FRef
    PProg.outOf (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig y.1 c) v
      = shdU1_Rc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hdr hne verdict vf FRef
          (D1.view y c.1, fun s => (D2 s).view y c.1 (c.2 s)) :=
  shdU1_hout Lq hL20 tag key Rp hR hV131072 hweights hinPub houtPub hw hdr hfit refused
    ioIn ioOut embDigest bInRow wDigest bOutRow blkDig hne verdict y c v
    (extractFullRunTraceU1 Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig (refInput Rp hne verdict) default v hNRRef)
    (extractFullRunTraceU1 Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
      ioIn ioOut embDigest bInRow wDigest bOutRow blkDig y.1 c v hNRY)

open Classical in
/-- **Complete `ShdU1ZKProgWitness` lift from any `ShdU1ZKCountWitness` over `ShdU1Coins`**:
discharges the ENTIRE two-level `hHV` factorization (`π`, `hπ`, `ks`, `qs`, `hc`, `D1`, `D2`, `Rc`,
`hout`) for `shdU1_runFixedProg` in a single call! -/
noncomputable def shdU1_zkProgWitness_of_count {Hdr Salt : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (V : RunV Hdr) (P : RunP Hdr (shieldS0.Tok → ℕ) ShdU1Coins)
    (Cin : PlaneCommit (shieldS0.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : ShdU1Coins → Salt)
    (Wc : ShdU1ZKCountWitness Rp Lq hL20 tag key domain shape V P Cin h64 hr base)
    (hprog_ne : Nonempty {x // (classifyModelP Rp).admissible x} →
      Wc.prog = shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig)
    (hact_ne : Nonempty {x // (classifyModelP Rp).admissible x} →
      ∀ (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) (v : Fin shdU1_zkResPts → Dig),
        ¬ Wc.visSpec.G v →
        fullRunActiveU1Of
          ((incSegFixedU1Prog (Hdr := Hdr) Lq hL20 tag key Rp embDigest bInRow x.1 c
            (levelsOfV (shdU1ExtV v) 11 0) (shdU1ExtV v 4101) (posTagOfV (shdU1ExtV v) 4102) ⟨shdU1ExtV v 4101, 0, key⟩).res
            (fun _ => default) (shdU1ExtV v) 4104)
          (fun act cr trB t => (blkChainFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub ioIn ioOut blkDig
            x.1 x.2 c 0 26 (by omega) act cr trB
            (shdU1ExtV v 4101) (posTagOfV (shdU1ExtV v) (4104 + incSegFixedU1Len)) t).res
            (fun _ => default) (shdU1ExtV v) (4104 + incSegFixedU1Len + 2))
          (fun act cr trB st t => (outcSegFixedU1Prog Lq hL20 tag key Rp hR hweights hinPub houtPub wDigest bOutRow
            x.1 x.2 c act cr trB (shdU1ExtV v 4101) st t).res
            (fun _ => default) (shdU1ExtV v) (4104 + incSegFixedU1Len + 2 + blkStepFixedU1Len * 26)))
    (hempty : ¬ Nonempty {x // (classifyModelP Rp).admissible x} → ∀ v, Wc.visSpec.G v) :
    ShdU1ZKProgWitness Rp Lq hL20 tag key domain shape V P Cin h64 hr base :=
  if hne : Nonempty {x // (classifyModelP Rp).admissible x} then
    let mkFRef : (verdict : ℕ) → (v : Fin shdU1_zkResPts → Dig) → ¬ Wc.visSpec.G v →
        FullRunTraceU1 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow
          (refInput Rp hne verdict) default (shdU1ExtV v) := fun verdict v hg =>
      extractFullRunTraceU1_of_active (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub
        ioIn ioOut embDigest bInRow wDigest bOutRow blkDig (refInput Rp hne verdict) default (shdU1ExtV v)
        (hact_ne hne (refInput Rp hne verdict) default v hg)
    { toShdU1ZKCountWitness := Wc
      π := id
      hπ := shdU1Coins_hpi
      ks := fun _ v _ => shdU1_ks (shdU1ExtV v)
      qs := fun _ v _ => shdU1_qs (shdU1ExtV v)
      hc := fun verdict v hg =>
        shdU1_hc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict (shdU1ExtV v) (mkFRef verdict v hg)
      D1 := fun verdict v hg =>
        shdU1_D1 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict (shdU1ExtV v) (mkFRef verdict v hg)
      D2 := fun verdict v hg s =>
        shdU1_D2 tag Rp hR hV131072 hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hne verdict (shdU1ExtV v) (mkFRef verdict v hg) s
      Rc := fun verdict v hg vw =>
        shdU1_Rc tag Rp hR hweights hinPub houtPub ioIn ioOut embDigest bInRow wDigest bOutRow hdr hne verdict (shdU1ExtV v) (mkFRef verdict v hg) vw
      hout := fun verdict y c v hg => by
        rw [hprog_ne hne]
        exact shdU1_hout Lq hL20 tag key Rp hR hV131072 hweights hinPub houtPub hw hdr hfit refused
          ioIn ioOut embDigest bInRow wDigest bOutRow blkDig hne verdict y c v (mkFRef verdict v hg)
          (extractFullRunTraceU1_of_active (Hdr := Hdr) Lq hL20 tag key Rp hR hweights hinPub houtPub
            ioIn ioOut embDigest bInRow wDigest bOutRow blkDig y.1 c (shdU1ExtV v) (hact_ne hne y.1 c v hg)) }
  else
    { toShdU1ZKCountWitness := Wc
      π := id
      hπ := shdU1Coins_hpi
      ks := fun _ v hg => absurd (hempty hne v) hg
      qs := fun _ v hg => absurd (hempty hne v) hg
      hc := fun _ v hg => absurd (hempty hne v) hg
      D1 := fun _ v hg => absurd (hempty hne v) hg
      D2 := fun _ v hg _ => absurd (hempty hne v) hg
      Rc := fun _ v hg _ => absurd (hempty hne v) hg
      hout := fun _ _ _ v hg => absurd (hempty hne v) hg }

end ReceiptReconAndHoutU1

end ZK60.HonestShieldU1
