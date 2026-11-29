/-
D63 Item (7), Wave 4B-prep (`HonestShieldU1ZKProgHelpers.lean`):
W16R2 Shieldstral-1.0-3B T128 (`export_u1`, `w16r2Prm = ⟨14, 2, 280, 280⟩`, depth `15`, `Q = 280`,
`A = 2504` rows, `H = 2606` rows) ZK program helpers:
1. **W16R2 Row-by-Row `stdRowOfQ`/`hRowOfQ` Bridges (`Q = 280`, `logN = 14`, `lr = 1`), `Q = 256`
   `ShdU1Coins` Wrappers, & Salt-Matching Lemmas**:
   - `cOfL1U1`, `shdU1_L1Spec_ah_blk`, `blkU1AHCoins`, `shdU1ToR13StgCoins`.
   - `shdU1_bndDataGF`, `shdU1_bndTable_rows_eq`, `shdU1_incTB_rows_eq`, `bndU1DatAt`,
     `shdU1_bndTableAt_rows_eq`.
   - `blkU1TA_datGF`, `blkU1ADat`, `blkU1TA_rows_eq`, `blkU1TA_rows_eq_at`,
     `blkU1TH_datGF`, `blkU1HDat`, `blkU1TH_rows_eq`, `blkU1TH_rows_eq_at`.
   - 2-line `ShdU1Coins` wrappers reusing R13 `Q = 256` bridges verbatim (`shdU1_epTable_rows_eq`,
     `shdU1_incTA_rows_eq`, `shdU1_incTH_rows_eq`, `shdU1_outcTA_rows_eq`, `shdU1_outcTH_rows_eq`),
     plus uniform salt-matching lemmas across all 84 PCS tables.
2. **W16R2 `hdH` / `codeFuns` / Slot-Shape & Hosted-Alignment Bridges**:
   - `shdU1_Pk0_logupSumClaim`, `shdU1_blk_logupSumClaim_shape`, `blkU1_hdH_of_audit`,
     `blkU1_hdH_of_audit_at`, `incU1_hdH_of_audit`, `outcU1_hdH_of_audit`.
   - `shdU1_blk_hosted_fst`, `blkU1Fin`, `blkU1_slotShape_eq_L2`, `blkU1_slotND_eq`,
     `outcU1_slotShape_eq_L2`, `outcU1_slotND_eq`, `shdU1_L2_slotN_lt_64`,
     `blkU1_hosted_align`, `blkU1_acc_fs_eq_codeFuns`.
3. **W16R2 Unified Per-Segment Slot Arithmetic**:
   - `blkU1Slot_arith` (all 23 W16R2 slots: `IndDegLE`, standalone vanishing, hosted structure, and
     host `cubeSum` expressed directly in terms of `cubeSum (blkU1SlotPolyK ...)`),
     `blkU1Slot_host_cubeSum_eq_shdSegHosts`.
   - `incU1Slot_arith` & `outcU1Slot_arith` (thin wrappers reusing R13's `incSlot_arith` /
     `outcSlot_arith` via `shdU1_incCs_eq`, `shdU1Vo_bp_eq`, and `BndTableSpecU1.r13Proxy`).
4. **Pure `ShdL1View GF shdP_K shdU1_L1Spec` Claim-Value Lookup & Terminal Polynomial /
   `SlotProof.terms` Bridges**:
   - `blkU1AHViewOf`, `blkU1CsFromView`, `blkU1Cs_eq_fromView`, `blkU1_stgPrivVals_eq_fromView`,
     `blkU1SlotPolyK_at_vecK_eq_fromView` (all 4 block tables at `Q = 280` via `lookupClaimValQ`).
   - `incU1CsFromView`, `incU1Cs_eq_fromView`, `incU1_stgPrivVals_eq_fromView`,
     `incU1SlotPolyK_at_vecK_eq_fromView` (`A_0/H_0/TE` at `Q = 256` via `lookupClaimVal`,
     `B_0` at `Q = 280` via `lookupClaimValQ`).
   - `outcU1CsFromView`, `outcU1Cs_eq_fromView`, `outcU1_stgPrivVals_eq_fromView`,
     `outcU1SlotPolyK_at_vecK_eq_fromView` (`A_27/H_27` at `Q = 256` via `lookupClaimVal`,
     `B_26` at `Q = 280` via `lookupClaimValQ`).

Maximizes reuse of `HonestShieldZKTraceExtract`, `HonestShieldZKProgHelpers`,
`HonestShieldU1ZKViewBridge`, `HonestShieldU1ZKCoins`, and `HonestShieldU1Hooks`.
Only standard Lean/Mathlib foundations (`propext`, `Classical.choice`, `Quot.sound`); all proofs complete.
-/
import ZK60Formal.HonestShieldZKProgHelpers
import ZK60Formal.HonestShieldU1ZKViewBridge
import ZK60Formal.HonestShieldU1ZKCoins
import ZK60Formal.HonestShieldU1Hooks

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.Hiding
open ZK60.ZKW16 ZK60.ZKLinks ZK60.ZKHonest ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestRun ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP ZK60.TokenRun
open ZK60.HonestShield
open ZK60.Circuit (gP GF)
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifySpecP)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Block (BlockPublic i16)
open ZK60.Exec.Block (BlockParams Cm Hist Acc SlotDef SlotProof SlotRec SlotKind Tab)
open ZK60.Exec.Block.Join.R13H (numSlot_fields)
open ZK60.Exec.Block.Join.W16U1 (cfgU1 c0 progW16_slot logupSumW16_cfgU1)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1)
open ZK60.Exec.Slot.W16R2 (Kind kindOf hostsOf nSlots)

/-! ## 1. W16R2 Coin Helpers, `stdRowOfQ`/`hRowOfQ` Row Bridges (`Q = 280`), & `Q = 256` Wrappers -/

section U1TableRowBridges

/-- Canonical lift of W16R2 Level-1 coins `ω₁` to full `ShdU1Coins` (Level-1 tables `TE`, `B_0..26`,
`A_0..27`, `H_0..27` depend ONLY on `.1`, never on `.2`). -/
noncomputable def cOfL1U1 (ω₁ : ShdL1Coins GF shdU1_L1Spec) : ShdU1Coins :=
  (ω₁, fun s => Classical.choice (instNonemptySegL2Coins GF shdP_K (shdP_L2Spec s)))

/-- Interior W16R2 block `k : Fin 26` (`s = k + 1`) has `(A, H)` spec `⟨shdU1_blkASpec, shdU1_blkHSpec⟩`. -/
theorem shdU1_L1Spec_ah_blk (k : Fin 26) :
    shdU1_L1Spec.ah ⟨k.val + 1, by omega⟩ = ⟨shdU1_blkASpec, shdU1_blkHSpec⟩ := by
  dsimp only [shdU1_L1Spec]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Cast `c.1.2.2 ⟨k.val + 1, _⟩` to `PcsAHCoins GF ⟨shdU1_blkASpec, shdU1_blkHSpec⟩`. -/
def blkU1AHCoins (c : ShdU1Coins) (k : Fin 26) : PcsAHCoins GF ⟨shdU1_blkASpec, shdU1_blkHSpec⟩ :=
  shdU1_L1Spec_ah_blk k ▸ c.1.2.2 ⟨k.val + 1, by omega⟩

/-- Embed the `Q = 256` stage/endpoint components (`TE`, `IN-C A/H`, `OUT-C A/H`, and Level-2 coins)
of `c : ShdU1Coins` into R13 `ShdCoins` so ALL `Q = 256` R13 row bridges apply verbatim! -/
noncomputable def shdU1ToR13StgCoins (c : ShdU1Coins) : ShdCoins :=
  ((c.1.1,
    fun _ => Classical.choice inferInstance,
    fun s =>
      if h0 : s.val = 0 then
        have hL : shdU1_L1Spec.ah s = shdP_L1Spec.ah s := by
          dsimp only [shdU1_L1Spec, shdP_L1Spec]; rw [ite_eq_left h0, ite_eq_left h0]
        hL ▸ c.1.2.2 s
      else if h27 : s.val = 27 then
        have hL : shdU1_L1Spec.ah s = shdP_L1Spec.ah s := by
          dsimp only [shdU1_L1Spec, shdP_L1Spec]
          rw [ite_eq_right h0, ite_eq_left h27, ite_eq_right h0, ite_eq_left h27]
        hL ▸ c.1.2.2 s
      else Classical.choice inferInstance),
   c.2)

private theorem shdU1ToR13StgCoins_te (c : ShdU1Coins) :
    (shdU1ToR13StgCoins c).1.1 = c.1.1 := rfl

private theorem shdU1ToR13StgCoins_ah0 (c : ShdU1Coins) :
    (shdU1ToR13StgCoins c).1.2.2 ⟨0, by decide⟩ = c.1.2.2 ⟨0, by decide⟩ := rfl

private theorem shdU1ToR13StgCoins_ah27 (c : ShdU1Coins) :
    (shdU1ToR13StgCoins c).1.2.2 ⟨27, by decide⟩ = c.1.2.2 ⟨27, by decide⟩ := rfl

private theorem shdU1EpBase_eq_r13 (c : ShdU1Coins) :
    shdU1EpBase c = shdEpBase (shdU1ToR13StgCoins c) := rfl

private theorem shdU1_incTA_eq_r13 (x : shieldS0.Tok → ℕ) (c : ShdU1Coins) :
    shdP_incTA x (shdU1IncRndOf c).toR13 = shdP_incTA x (shdIncRndOf (shdU1ToR13StgCoins c)) := rfl

private theorem shdU1_incTH_eq_r13 (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig)
    (x : shieldS0.Tok → ℕ) (c : ShdU1Coins) (ch : List Fp2) :
    shdP_incTH Rp embDigest x (shdU1IncRndOf c).toR13 ch
      = shdP_incTH Rp embDigest x (shdIncRndOf (shdU1ToR13StgCoins c)) ch := rfl

private theorem shdU1OutcRndOf_eq_r13 (c : ShdU1Coins) :
    shdU1OutcRndOf c = shdOutcRndOf (shdU1ToR13StgCoins c) := rfl

private theorem mkPcsTable_rows_eq_u1 (logN lr q : ℕ) (h : logN ≤ 32)
    (rows : List (List Fp)) (salts : ℕ → Dig) :
    (mkPcsTable logN lr q h rows salts).rows = rows := rfl

/-! ### 1a. Boundary tables `shdU1_bndTable`, `shdU1_incTB`, and `shdU1_bndTableAt` (`Q = 280`) -/

/-- Pure `GF` data rows (`32 × 16384`) of any W16R2 boundary table for state `y : shieldS0.Pos → ℤ`. -/
noncomputable def shdU1_bndDataGF (y : shieldS0.Pos → ℤ) (i : Fin 32) (col : Fin 16384) : GF :=
  let idx := i.val * 16384 + col.val
  let t := idx / 4096
  let ch := idx % 4096
  if hc : ch < 3072 then
    (Fp.fromI64 (y (⟨t, show t < 128 by have := i.isLt; have := col.isLt; omega⟩, ⟨ch, hc⟩))).toGF
  else 0

/-- Exact row-by-row agreement between `shdU1_bndTable y (shdU1BndRndOf c idx)` and
`stdRowOfQ (n := 16384) (Q := 280) (d := 32) (g := 2)`. -/
theorem shdU1_bndTable_rows_eq (y : shieldS0.Pos → ℤ) (c : ShdU1Coins) (idx : Fin 27)
    (r : Fin 38) (k : ℕ) (hk : k < 16384 + 280) :
    (((shdU1_bndTable y (shdU1BndRndOf c idx)).rows.getD r.val []).getD k Fp.zero).toGF
      = rowAt (stdRowOfQ (shdU1_bndDataGF y) (c.1.2.1 idx).1 r) k := by
  unfold shdU1_bndTable
  rw [mkPcsTable_rows_eq_u1]
  refine mkRows_std_eq_Q (n := 16384) (Q := 280) (d := 32) (g := 2)
    (shdU1_bndDataGF y) (c.1.2.1 idx).1 (shdP_outcBndData y (shdU1BndRndOf c idx).toR13)
    ?_ ?_ ?_ r k hk
  · intro i col
    unfold shdU1_bndDataGF shdP_outcBndData
    dsimp only
    rw [dite_eq_left i.isLt]
    split_ifs with hc
    · rfl
    · exact fp_zero_toGF
  · intro r' h1 h2 col
    unfold shdP_outcBndData; dsimp only
    rw [dite_eq_right h1, dite_eq_left h2, Fp.toGF_ofGF]; rfl
  · intro r' h1 col
    unfold shdP_outcBndData; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right h1, Fp.toGF_ofGF]; rfl

/-- Exact row-by-row agreement for Stage IN-C's W16R2 output boundary table
`B_0 = shdU1_incTB Rp x (shdU1IncRndOf c)` at `Q = 280`. -/
theorem shdU1_incTB_rows_eq (Rp : ClassifyRunPublicP shieldS0) (x : shieldS0.Tok → ℕ)
    (c : ShdU1Coins) (r : Fin 38) (k : ℕ) (hk : k < 16384 + 280) :
    (((shdU1_incTB Rp x (shdU1IncRndOf c)).rows.getD r.val []).getD k Fp.zero).toGF
      = rowAt (stdRowOfQ (shdU1_bndDataGF (fun p => Rp.inp.emb (x p.1) p.2))
          (c.1.2.1 ⟨0, by decide⟩).1 r) k := by
  unfold shdU1_incTB
  rw [mkPcsTable_rows_eq_u1]
  refine mkRows_std_eq_Q (n := 16384) (Q := 280) (d := 32) (g := 2)
    (shdU1_bndDataGF (fun p => Rp.inp.emb (x p.1) p.2)) (c.1.2.1 ⟨0, by decide⟩).1
    (shdP_incTBData Rp x (shdU1IncRndOf c).toR13) ?_ ?_ ?_ r k hk
  · intro i col
    unfold shdU1_bndDataGF shdP_incTBData
    dsimp only
    rw [dite_eq_left i.isLt]
    split_ifs with hc
    · rfl
    · exact fp_zero_toGF
  · intro r' h1 h2 col
    unfold shdP_incTBData; dsimp only
    rw [dite_eq_right h1, dite_eq_left h2, Fp.toGF_ofGF]; rfl
  · intro r' h1 col
    unfold shdP_incTBData; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right h1, Fp.toGF_ofGF]; rfl

/-- Pure `GF` data-row extractor for W16R2 boundary `idx : Fin 27` on admissible input `x`. -/
noncomputable def bndU1DatAt (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (idx : Fin 27) (x : {x // (classifyModelP Rp).admissible x}) (i : Fin 32) (col : Fin 16384) : GF :=
  shdU1_bndDataGF (shdU1_blkState Rp hR hweights hinPub x.1 x.2 idx) i col

/-- All 27 W16R2 boundary tables `B_0..26` (`shdU1_bndTableAt`) uniformly match
`stdRowOfQ (bndU1DatAt ... idx x) (c.1.2.1 idx).1` at `Q = 280`! -/
theorem shdU1_bndTableAt_rows_eq (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) (idx : Fin 27)
    (r : Fin 38) (k : ℕ) (hk : k < 16384 + 280) :
    (((shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x.1 x.2 idx).rows.getD r.val []).getD k Fp.zero).toGF
      = rowAt (stdRowOfQ (bndU1DatAt Rp hR hweights hinPub idx x) (c.1.2.1 idx).1 r) k := by
  rcases idx with ⟨j, hj⟩
  cases j with
  | zero =>
    change (((shdU1_incTB Rp x.1 (shdU1IncRndOf c)).rows.getD r.val []).getD k Fp.zero).toGF = _
    have hst0 : shdU1_blkState Rp hR hweights hinPub x.1 x.2 ⟨0, hj⟩ = fun p => Rp.inp.emb (x.1 p.1) p.2 :=
      funext fun ⟨t, ch⟩ => shdU1_blkState_zero Rp hR hweights hinPub x.1 x.2 t ch
    have hdat : bndU1DatAt Rp hR hweights hinPub ⟨0, hj⟩ x
        = shdU1_bndDataGF (fun p => Rp.inp.emb (x.1 p.1) p.2) := by
      unfold bndU1DatAt; rw [hst0]
    rw [hdat]
    exact shdU1_incTB_rows_eq Rp x.1 c r k hk
  | succ m =>
    change (((shdU1_bndTable (shdU1_blkState Rp hR hweights hinPub x.1 x.2 ⟨m + 1, hj⟩)
      (shdU1BndRndOf c ⟨m + 1, hj⟩)).rows.getD r.val []).getD k Fp.zero).toGF = _
    exact shdU1_bndTable_rows_eq (shdU1_blkState Rp hR hweights hinPub x.1 x.2 ⟨m + 1, hj⟩)
      c ⟨m + 1, hj⟩ r k hk

/-! ### 1b. W16R2 Block `A` (`2504` rows, `d = 2280, g = 111, Q = 280`) and `H` (`2606` rows, `d = 2514, g = 44, Q = 280`) -/

private theorem blkU1TAData_indep_rnd {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (r₁ r₂ : BlkU1Rand)
    (i : Fin 2280) (col : Fin 16384) :
    blkU1TAData w r₁ ⟨i.val, by omega⟩ col = blkU1TAData w r₂ ⟨i.val, by omega⟩ col := by
  unfold blkU1TAData; dsimp only
  have hlt := i.isLt
  by_cases h0 : i.val = 0; · simp only [h0, ↓reduceIte]
  simp only [h0, ↓reduceIte]
  by_cases h1 : i.val = 1; · simp only [h1, ↓reduceIte]
  simp only [h1, ↓reduceIte]
  by_cases h2 : i.val = 2; · simp only [h2, ↓reduceIte]
  simp only [h2, ↓reduceIte]
  by_cases h3 : i.val = 3; · simp only [h3, ↓reduceIte]
  simp only [h3, ↓reduceIte]
  by_cases h4 : i.val = 4; · simp only [h4, ↓reduceIte]
  simp only [h4, ↓reduceIte]
  by_cases h5 : i.val = 5; · simp only [h5, ↓reduceIte]
  simp only [h5, ↓reduceIte]
  by_cases h6 : i.val = 6; · simp only [h6, ↓reduceIte]
  simp only [h6, ↓reduceIte]
  by_cases h7 : i.val = 7; · simp only [h7, ↓reduceIte]
  simp only [h7, ↓reduceIte]
  by_cases h8 : i.val < 616; · simp only [h8, ↓reduceIte]
  simp only [h8, ↓reduceIte]
  by_cases h9 : i.val < 808; · simp only [h9, ↓reduceIte]
  simp only [h9, ↓reduceIte]
  by_cases h10 : i.val < 856; · simp only [h10, ↓reduceIte]
  simp only [h10, ↓reduceIte]
  by_cases h11 : i.val < 1112; · simp only [h11, ↓reduceIte]
  simp only [h11, ↓reduceIte]
  by_cases h12 : i.val < 2264; · simp only [h12, ↓reduceIte]
  simp only [h12, ↓reduceIte, dite_eq_left hlt]

/-- Pure `GF` data rows (`2280 × 16384`) of W16R2 block `A` for any witness `w : BlkU1Witness`. -/
noncomputable def blkU1TA_datGF {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut)
    (i : Fin 2280) (col : Fin 16384) : GF :=
  (blkU1TAData w (shdU1BlkRndOf default ⟨0, by decide⟩) ⟨i.val, by omega⟩ col).toGF

/-- Pure `GF` data rows of W16R2 block `k : Fin 26` `A` on admissible input `x`. -/
noncomputable def blkU1ADat (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (k : Fin 26) (x : {x // (classifyModelP Rp).admissible x}) (i : Fin 2280) (col : Fin 16384) : GF :=
  blkU1TA_datGF (shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) x.1 x.2 k.val k.isLt) i col

/-- Exact row-by-row agreement between `blkU1TA w (shdU1BlkRndOf c k)` and
`stdRowOfQ (d := 2280, g := 111, Q := 280)` at `(blkU1AHCoins c k).1.1`! -/
theorem blkU1TA_rows_eq {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut)
    (c : ShdU1Coins) (k : Fin 26) (r : Fin 2504) (j : ℕ) (hj : j < 16384 + 280) :
    (((blkU1TA w (shdU1BlkRndOf c k)).rows.getD r.val []).getD j Fp.zero).toGF
      = rowAt (stdRowOfQ (blkU1TA_datGF w) (blkU1AHCoins c k).1.1 r) j := by
  unfold blkU1TA
  rw [mkPcsTable_rows_eq_u1]
  have hpads : (shdU1BlkRndOf c k).aPads = packStdPadsQ (blkU1AHCoins c k).1.1 := rfl
  rw [hpads]
  refine mkRows_std_eq_Q (n := 16384) (Q := 280) (d := 2280) (g := 111)
    (blkU1TA_datGF w) (blkU1AHCoins c k).1.1 (blkU1TAData w (shdU1BlkRndOf c k))
    (fun i col => congrArg Fp.toGF (blkU1TAData_indep_rnd w (shdU1BlkRndOf c k)
      (shdU1BlkRndOf default ⟨0, by decide⟩) i col))
    ?_ ?_ r j hj
  · intro r' h1 h2 col
    unfold blkU1TAData; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), dite_eq_right h1, dite_eq_left h2, Fp.toGF_ofGF]
    rfl
  · intro r' h1 col
    unfold blkU1TAData; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right h1, Fp.toGF_ofGF]
    rfl

/-- Specialization of `blkU1TA_rows_eq` to block `k : Fin 26` on admissible input `x`. -/
theorem blkU1TA_rows_eq_at (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) (k : Fin 26)
    (r : Fin 2504) (j : ℕ) (hj : j < 16384 + 280) :
    let w := shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) x.1 x.2 k.val k.isLt
    (((blkU1TA w (shdU1BlkRndOf c k)).rows.getD r.val []).getD j Fp.zero).toGF
      = rowAt (stdRowOfQ (blkU1ADat Rp hR hweights hinPub k x) (blkU1AHCoins c k).1.1 r) j :=
  blkU1TA_rows_eq _ c k r j hj

private theorem blkU1HValK_indep_rnd {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (r₁ r₂ : BlkU1Rand)
    (bga : Fp2 × Fp2 × Fp2) (hp idx : ℕ) (hlt : hp < 43) :
    blkU1HValK w r₁ bga hp idx = blkU1HValK w r₂ bga hp idx := by
  unfold blkU1HValK
  by_cases h0 : hp < 1; · simp only [h0, ↓reduceIte]
  simp only [h0, ↓reduceIte]
  by_cases h1 : hp < 10; · simp only [h1, ↓reduceIte]
  simp only [h1, ↓reduceIte]
  by_cases h2 : hp = 10; · simp only [h2, ↓reduceIte]
  simp only [h2, ↓reduceIte]
  by_cases h3 : hp < 14; · simp only [h3, ↓reduceIte]
  simp only [h3, ↓reduceIte]
  by_cases h4 : hp < 17; · simp only [h4, ↓reduceIte]
  simp only [h4, ↓reduceIte]
  by_cases h5 : hp < 20; · simp only [h5, ↓reduceIte]
  simp only [h5, ↓reduceIte]
  by_cases h6 : hp = 20; · simp only [h6, ↓reduceIte]
  simp only [h6, ↓reduceIte]
  by_cases h7 : hp = 21; · simp only [h7, ↓reduceIte]
  simp only [h7, ↓reduceIte]
  by_cases h8 : hp < 25; · simp only [h8, ↓reduceIte]
  simp only [h8, ↓reduceIte]
  by_cases h9 : hp = 25; · simp only [h9, ↓reduceIte]
  simp only [h9, ↓reduceIte]
  by_cases h10 : hp = 26; · simp only [h10, ↓reduceIte]
  simp only [h10, ↓reduceIte, dite_eq_left hlt]

private theorem shdU1HRowDecode_lt_43 {r : ℕ} (hr : r < 2514) : (shdU1HRowDecode r).1 < 43 := by
  unfold shdU1HRowDecode
  split_ifs <;> dsimp only <;> omega

private theorem shdU1HRowDecode_2514 : shdU1HRowDecode 2514 = (43, false, 0) := by decide
private theorem shdU1HRowDecode_2515 : shdU1HRowDecode 2515 = (43, true, 0) := by decide

/-- Pure `GF` data rows (`2514 × 16384`) of W16R2 block `H` for any witness `w : BlkU1Witness`
and LogUp challenge triple `bga`. -/
noncomputable def blkU1TH_datGF {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut)
    (bga : Fp2 × Fp2 × Fp2) (i : Fin 2514) (col : Fin 16384) : GF :=
  (blkU1THData w (shdU1BlkRndOf default ⟨0, by decide⟩) bga ⟨i.val, by omega⟩ col).toGF

/-- Pure `GF` data rows of W16R2 block `k : Fin 26` `H` at `bga` on admissible input `x`. -/
noncomputable def blkU1HDat (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (k : Fin 26) (bga : Fp2 × Fp2 × Fp2) (x : {x // (classifyModelP Rp).admissible x})
    (i : Fin 2514) (col : Fin 16384) : GF :=
  blkU1TH_datGF (shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) x.1 x.2 k.val k.isLt) bga i col

/-- Exact row-by-row agreement between `blkU1TH w (shdU1BlkRndOf c k) bga` and
`hRowOfQ (d := 2514, g := 44, Q := 280)` (with zero-sum `H_U` at rows `2514, 2515`) at
`(blkU1AHCoins c k).1.2`! -/
theorem blkU1TH_rows_eq {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut)
    (c : ShdU1Coins) (k : Fin 26) (bga : Fp2 × Fp2 × Fp2)
    (r : Fin 2606) (j : ℕ) (hj : j < 16384 + 280) :
    (((blkU1TH w (shdU1BlkRndOf c k) bga).rows.getD r.val []).getD j Fp.zero).toGF
      = rowAt (hRowOfQ (blkU1TH_datGF w bga) (blkU1AHCoins c k).1.2 r) j := by
  unfold blkU1TH
  rw [mkPcsTable_rows_eq_u1]
  have hpads : (shdU1BlkRndOf c k).hPads = packHPadsQ (blkU1AHCoins c k).1.2 := rfl
  rw [hpads]
  refine mkRows_h_eq_Q (n := 16384) (Q := 280) (d := 2514) (g := 44)
    (blkU1TH_datGF w bga) (blkU1AHCoins c k).1.2 (blkU1THData w (shdU1BlkRndOf c k) bga)
    ?_ ?_ ?_ ?_ r j hj
  · intro i col
    have hblkTH_lt : ∀ (rnd' : BlkU1Rand),
        blkU1THData w rnd' bga ⟨i.val, by omega⟩ col
          = let dec := shdU1HRowDecode i.val
            let v := ofK shdP_U shdP_hbij (blkU1HValK w rnd' bga dec.1 (dec.2.2 * 16384 + col.val))
            if dec.2.1 then v.c1 else v.c0 := fun rnd' => by
      unfold blkU1THData; dsimp only; rw [ite_eq_left (by omega : i.val < 2516)]
    unfold blkU1TH_datGF
    rw [hblkTH_lt, hblkTH_lt]
    dsimp only
    rw [blkU1HValK_indep_rnd w (shdU1BlkRndOf c k) (shdU1BlkRndOf default ⟨0, by decide⟩)
      bga _ _ (shdU1HRowDecode_lt_43 i.isLt)]
  · intro b col
    have hfp2 : ∀ (p : GF × GF),
        ofK shdP_U shdP_hbij (algebraMap GF shdP_K p.1 + shdP_U * algebraMap GF shdP_K p.2)
          = ⟨Fp.ofGF p.1, Fp.ofGF p.2⟩ := fun p => by
      refine Fp2.toK_injective shdP_U shdP_hU (ofK_canon shdP_U shdP_hbij _)
        ⟨Fp.ofGF_canon _, Fp.ofGF_canon _⟩ ?_
      rw [toK_ofK shdP_U shdP_hbij]
      simp [Fp2.toK, Hiding.fp2, Fp.toGF_ofGF]
    have h43 : blkU1HValK w (shdU1BlkRndOf c k) bga 43 (0 * 16384 + col.val)
        = algebraMap GF shdP_K (blkU1HUVal (shdU1BlkRndOf c k) col).1
          + shdP_U * algebraMap GF shdP_K (blkU1HUVal (shdU1BlkRndOf c k) col).2 := by
      unfold blkU1HValK
      simp only [show ¬ (43 : ℕ) < 1 by omega, show ¬ (43 : ℕ) < 10 by omega,
        show (43 : ℕ) ≠ 10 by omega, show ¬ (43 : ℕ) < 14 by omega,
        show ¬ (43 : ℕ) < 17 by omega, show ¬ (43 : ℕ) < 20 by omega,
        show (43 : ℕ) ≠ 20 by omega, show (43 : ℕ) ≠ 21 by omega,
        show ¬ (43 : ℕ) < 25 by omega, show (43 : ℕ) ≠ 25 by omega,
        show (43 : ℕ) ≠ 26 by omega, show ¬ (43 : ℕ) < 43 by omega,
        ↓reduceIte, ↓reduceDIte, Nat.zero_mul, Nat.zero_add]
      have hmod : (⟨col.val % 16384, Nat.mod_lt col.val (by norm_num)⟩ : Fin 16384) = col :=
        Fin.ext (Nat.mod_eq_of_lt col.isLt)
      rw [hmod]
    cases b with
    | true =>
      have hidx : (⟨if true then 2514 else 2514 + 1, by simp only [↓reduceIte]; omega⟩ : Fin 2606)
          = ⟨2514, by omega⟩ := Fin.ext rfl
      rw [hidx]
      unfold blkU1THData
      rw [ite_eq_left (by omega : (2514 : ℕ) < 2516), shdU1HRowDecode_2514]
      rw [ite_eq_right Bool.false_ne_true, h43, hfp2, Fp.toGF_ofGF]
      exact congrArg Prod.fst (huVal_eq_zsGen (n := 16384) (by norm_num) (shdU1BlkRndOf c k).hURaw col)
    | false =>
      have hidx : (⟨if false then 2514 else 2514 + 1, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩ : Fin 2606)
          = ⟨2515, by omega⟩ := Fin.ext rfl
      rw [hidx]
      unfold blkU1THData
      rw [ite_eq_left (by omega : (2515 : ℕ) < 2516), shdU1HRowDecode_2515]
      rw [ite_eq_left rfl, h43, hfp2, Fp.toGF_ofGF]
      exact congrArg Prod.snd (huVal_eq_zsGen (n := 16384) (by norm_num) (shdU1BlkRndOf c k).hURaw col)
  · intro r' h1 h2 col
    unfold blkU1THData; dsimp only
    rw [ite_eq_right h1, dite_eq_left h2, Fp.toGF_ofGF]; rfl
  · intro r' h1 col
    unfold blkU1THData; dsimp only
    rw [ite_eq_right (by omega), dite_eq_right h1, Fp.toGF_ofGF]; rfl

/-- Specialization of `blkU1TH_rows_eq` to block `k : Fin 26` on admissible input `x`. -/
theorem blkU1TH_rows_eq_at (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) (k : Fin 26)
    (bga : Fp2 × Fp2 × Fp2) (r : Fin 2606) (j : ℕ) (hj : j < 16384 + 280) :
    let w := shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) x.1 x.2 k.val k.isLt
    (((blkU1TH w (shdU1BlkRndOf c k) bga).rows.getD r.val []).getD j Fp.zero).toGF
      = rowAt (hRowOfQ (blkU1HDat Rp hR hweights hinPub k bga x) (blkU1AHCoins c k).1.2 r) j :=
  blkU1TH_rows_eq _ c k bga r j hj

/-! ### 1c. 2-Line `ShdU1Coins` Wrappers Reusing R13 `Q = 256` Bridges (`TE`, `IN-C A/H`, `OUT-C A/H`) -/

/-- Endpoint `TE` (`Q = 256`) row agreement on `c : ShdU1Coins`, reusing `shdP_epTable_rows_eq` verbatim. -/
theorem shdU1_epTable_rows_eq {Hdr : Type} (tag : MTag) (x : shieldS0.Tok → ℕ) (c : ShdU1Coins)
    (r : Fin 6) (k : ℕ) (hk : k < 256 + 256) :
    (((shdP_epTable (Hdr := Hdr) tag x (shdU1EpBase c)).rows.getD r.val []).getD k Fp.zero).toGF
      = rowAt (teRowOf (teDatOf x) c.1.1.1 r) k :=
  shdP_epTable_rows_eq (Hdr := Hdr) tag x (shdU1ToR13StgCoins c) r k hk

/-- Stage IN-C `TA` (`Q = 256`) row agreement on `c : ShdU1Coins`, reusing `shdP_incTA_rows_eq` verbatim. -/
theorem shdU1_incTA_rows_eq (x : shieldS0.Tok → ℕ) (c : ShdU1Coins)
    (r : Fin 41) (k : ℕ) (hk : k < 4096 + 256) :
    (((shdP_incTA x (shdU1IncRndOf c).toR13).rows.getD r.val []).getD k Fp.zero).toGF
      = rowAt (stdRowOf (incADat x) (c.1.2.2 ⟨0, by decide⟩).1.1 r) k :=
  shdP_incTA_rows_eq x (shdU1ToR13StgCoins c) r k hk

/-- Stage IN-C `TH` (`Q = 256`) row agreement on `c : ShdU1Coins`, reusing `shdP_incTH_rows_eq` verbatim. -/
theorem shdU1_incTH_rows_eq (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (ch : List Fp2)
    (x : shieldS0.Tok → ℕ) (c : ShdU1Coins) (r : Fin 76) (k : ℕ) (hk : k < 4096 + 256) :
    (((shdP_incTH Rp embDigest x (shdU1IncRndOf c).toR13 ch).rows.getD r.val []).getD k Fp.zero).toGF
      = rowAt (hRowOf (incHDat Rp embDigest ch x) (c.1.2.2 ⟨0, by decide⟩).1.2 r) k :=
  shdP_incTH_rows_eq Rp embDigest ch x (shdU1ToR13StgCoins c) r k hk

/-- Stage OUT-C `TA` (`Q = 256`) row agreement on `c : ShdU1Coins`, reusing `shdP_outcTA_rows_eq` verbatim. -/
theorem shdU1_outcTA_rows_eq (Rp : ClassifyRunPublicP shieldS0) (houtPub : Rp.out.Valid)
    (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins)
    (r : Fin 76) (k : ℕ) (hk : k < 4096 + 256) :
    (((shdP_outcTA Rp (outcWitness_of_adm Rp houtPub x.1 x.2) (shdU1OutcRndOf c)).rows.getD r.val []).getD k Fp.zero).toGF
      = rowAt (stdRowOf (outcADat Rp houtPub x) (c.1.2.2 ⟨27, by decide⟩).1.1 r) k :=
  shdP_outcTA_rows_eq Rp houtPub x (shdU1ToR13StgCoins c) r k hk

/-- Stage OUT-C `TH` (`Q = 256`) row agreement on `c : ShdU1Coins`, reusing `shdP_outcTH_rows_eq` verbatim. -/
theorem shdU1_outcTH_rows_eq (Rp : ClassifyRunPublicP shieldS0) (houtPub : Rp.out.Valid)
    (gamma alpha : Fp2) (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins)
    (r : Fin 38) (k : ℕ) (hk : k < 4096 + 256) :
    (((shdP_outcTH Rp (outcWitness_of_adm Rp houtPub x.1 x.2) (shdU1OutcRndOf c) gamma alpha).rows.getD r.val []).getD k Fp.zero).toGF
      = rowAt (hRowOf (outcHDat Rp houtPub gamma alpha x) (c.1.2.2 ⟨27, by decide⟩).1.2 r) k :=
  shdP_outcTH_rows_eq Rp houtPub gamma alpha x (shdU1ToR13StgCoins c) r k hk

/-! ### 1d. Exact Leaf-Salt Matching Across All 84 PCS Tables -/

theorem shdU1_epTable_salts_eq {Hdr : Type} (tag : MTag) (x : shieldS0.Tok → ℕ) (c : ShdU1Coins)
    (j : ℕ) (hj : j < 2 ^ 11) :
    (shdP_epTable (Hdr := Hdr) tag x (shdU1EpBase c)).salts j = c.1.1.2 ⟨j, hj⟩ :=
  dite_eq_left hj

theorem shdU1_bndTable_salts_eq (y : shieldS0.Pos → ℤ) (c : ShdU1Coins) (idx : Fin 27)
    (j : ℕ) (hj : j < 2 ^ 15) :
    (shdU1_bndTable y (shdU1BndRndOf c idx)).salts j = (c.1.2.1 idx).2 ⟨j, hj⟩ :=
  extSalt_lt (c.1.2.1 idx).2 hj

theorem shdU1_incTB_salts_eq (Rp : ClassifyRunPublicP shieldS0) (x : shieldS0.Tok → ℕ) (c : ShdU1Coins)
    (j : ℕ) (hj : j < 2 ^ 15) :
    (shdU1_incTB Rp x (shdU1IncRndOf c)).salts j = (c.1.2.1 ⟨0, by decide⟩).2 ⟨j, hj⟩ :=
  extSalt_lt (c.1.2.1 ⟨0, by decide⟩).2 hj

theorem shdU1_bndTableAt_salts_eq (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) (idx : Fin 27)
    (j : ℕ) (hj : j < 2 ^ 15) :
    (shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x.1 x.2 idx).salts j
      = (c.1.2.1 idx).2 ⟨j, hj⟩ := by
  rcases idx with ⟨i, hi⟩
  cases i with
  | zero => exact shdU1_incTB_salts_eq Rp x.1 c j hj
  | succ m => exact shdU1_bndTable_salts_eq _ c ⟨m + 1, hi⟩ j hj

theorem shdU1_incTA_salts_eq (x : shieldS0.Tok → ℕ) (c : ShdU1Coins) (j : ℕ) (hj : j < 2 ^ 14) :
    (shdP_incTA x (shdU1IncRndOf c).toR13).salts j = (c.1.2.2 ⟨0, by decide⟩).2.1 ⟨j, hj⟩ :=
  extSalt_lt (c.1.2.2 ⟨0, by decide⟩).2.1 hj

theorem shdU1_incTH_salts_eq (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (ch : List Fp2)
    (x : shieldS0.Tok → ℕ) (c : ShdU1Coins) (j : ℕ) (hj : j < 2 ^ 14) :
    (shdP_incTH Rp embDigest x (shdU1IncRndOf c).toR13 ch).salts j = (c.1.2.2 ⟨0, by decide⟩).2.2 ⟨j, hj⟩ :=
  extSalt_lt (c.1.2.2 ⟨0, by decide⟩).2.2 hj

theorem blkU1TA_salts_eq {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut)
    (c : ShdU1Coins) (k : Fin 26) (j : ℕ) (hj : j < 2 ^ 15) :
    (blkU1TA w (shdU1BlkRndOf c k)).salts j = (blkU1AHCoins c k).2.1 ⟨j, hj⟩ :=
  extSalt_lt (blkU1AHCoins c k).2.1 hj

theorem blkU1TH_salts_eq {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut)
    (c : ShdU1Coins) (k : Fin 26) (bga : Fp2 × Fp2 × Fp2) (j : ℕ) (hj : j < 2 ^ 15) :
    (blkU1TH w (shdU1BlkRndOf c k) bga).salts j = (blkU1AHCoins c k).2.2 ⟨j, hj⟩ :=
  extSalt_lt (blkU1AHCoins c k).2.2 hj

theorem shdU1_outcTA_salts_eq (Rp : ClassifyRunPublicP shieldS0) (houtPub : Rp.out.Valid)
    (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) (j : ℕ) (hj : j < 2 ^ 14) :
    (shdP_outcTA Rp (outcWitness_of_adm Rp houtPub x.1 x.2) (shdU1OutcRndOf c)).salts j
      = (c.1.2.2 ⟨27, by decide⟩).2.1 ⟨j, hj⟩ :=
  extSalt_lt (c.1.2.2 ⟨27, by decide⟩).2.1 hj

theorem shdU1_outcTH_salts_eq (Rp : ClassifyRunPublicP shieldS0) (houtPub : Rp.out.Valid)
    (gamma alpha : Fp2) (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins)
    (j : ℕ) (hj : j < 2 ^ 14) :
    (shdP_outcTH Rp (outcWitness_of_adm Rp houtPub x.1 x.2) (shdU1OutcRndOf c) gamma alpha).salts j
      = (c.1.2.2 ⟨27, by decide⟩).2.2 ⟨j, hj⟩ :=
  extSalt_lt (c.1.2.2 ⟨27, by decide⟩).2.2 hj

end U1TableRowBridges

/-! ## 2. W16R2 `hdH`, `codeFuns`, Slot-Shape, and Hosted-Alignment Bridges -/

section U1HdHAndCodeFuns

/-- Every index `k : ℕ` of `shdU1_Pk0` has `.logupSumClaim = Exec.Block.DefW16.logupSumW16 c0`
(unconditionally via `shdU1_Pk0_exists_blkParams` and `logupSumW16_cfgU1`). -/
theorem shdU1_Pk0_logupSumClaim (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).logupSumClaim = Exec.Block.DefW16.logupSumW16 c0 := by
  obtain ⟨Ly, Pb, hPb⟩ := shdU1_Pk0_exists_blkParams tag ioIn ioOut checkOpening Rp k
  rw [hPb]
  exact logupSumW16_cfgU1 Ly.cnA Ly.cnM

private theorem logupSumW16_c0_shape :
    (Exec.Block.DefW16.logupSumW16 c0).value = Fp2.zero
      ∧ (Exec.Block.DefW16.logupSumW16 c0).parts ≠ []
      ∧ ∀ p ∈ (Exec.Block.DefW16.logupSumW16 c0).parts, p.point = [] ∧ 14 ≤ p.logSize := by
  refine ⟨rfl, by decide +kernel, ?_⟩
  have hall : (Exec.Block.DefW16.logupSumW16 c0).parts.all
      (fun p => p.point.isEmpty && decide (14 ≤ p.logSize)) = true := by decide +kernel
  intro p hp
  have hb := List.all_eq_true.mp hall p hp
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hb
  exact hb

/-- W16R2 block `logupSumClaim` parts have `value = 0`, nonempty parts, `point = []`, and `logSize ≥ 14`. -/
theorem shdU1_blk_logupSumClaim_shape (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    let z := (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k).logupSumClaim
    z.value = Fp2.zero ∧ z.parts ≠ [] ∧ ∀ p ∈ z.parts, p.point = [] ∧ 14 ≤ p.logSize := by
  dsimp only
  rw [shdU1_Pk0_logupSumClaim]
  exact logupSumW16_c0_shape

/-- **W16R2 Block `H` `hdH` discharge** for ANY witness `w : BlkU1Witness` via
`hdH_of_audit_logupSum_Q` + `blkU1TH_rows_eq` + `blkU1_logupSumClaim_true`! -/
theorem blkU1_hdH_of_audit {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut)
    (bga : Fp2 × Fp2 × Fp2) (clH : List Block.ZClaim) (hLen : clH.length = 45)
    (haud : auditClaims clH (2 ^ 14) 2606 (List.range' 2516 88) (some (2514, 2515)) 2604 = .ok ())
    (hLast : clH[44] = Exec.Block.DefW16.logupSumW16 c0) :
    ∑ col : Fin (2 ^ 14), ∑ i : Fin 2514,
      (claimWeight 14 clH[44] i.val).toK shdP_U * algebraMap GF shdP_K (blkU1TH_datGF w bga i col) = 0 := by
  let c0' : ShdU1Coins := default
  let k0 : Fin 26 := ⟨0, by decide⟩
  exact hdH_of_audit_logupSum_Q (logN := 14) (Q := 280) (d := 2514) (g := 44)
    (blkU1TH_datGF w bga) (blkU1AHCoins c0' k0).1.2
    (blkU1TH w (shdU1BlkRndOf c0' k0) bga).rows (blkU1TH_rows_len w (shdU1BlkRndOf c0' k0) bga)
    (fun r j hj => blkU1TH_rows_eq w c0' k0 bga r j hj)
    clH hLen haud
    (by rw [hLast]; exact logupSumW16_c0_shape.1)
    (by rw [hLast]; exact logupSumW16_c0_shape.2.1)
    (by rw [hLast]; exact logupSumW16_c0_shape.2.2)
    (by rw [hLast]; exact blkU1_logupSumClaim_true w (shdU1BlkRndOf c0' k0) bga)

/-- Specialization of `blkU1_hdH_of_audit` to W16R2 block `k : Fin 26` on admissible input `x`
with `clH = clH_acc ++ [(shdU1_Pk0 ...).logupSumClaim]`. -/
theorem blkU1_hdH_of_audit_at (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (k : Fin 26) (bga : Fp2 × Fp2 × Fp2) (x : {x // (classifyModelP Rp).admissible x})
    (clHAcc : List Block.ZClaim)
    (hLen : (clHAcc ++ [(shdU1_Pk0 tag ioIn ioOut checkOpening Rp k.val).logupSumClaim]).length = 45)
    (haud : auditClaims (clHAcc ++ [(shdU1_Pk0 tag ioIn ioOut checkOpening Rp k.val).logupSumClaim])
      (2 ^ 14) 2606 (List.range' 2516 88) (some (2514, 2515)) 2604 = .ok ()) :
    let clH := clHAcc ++ [(shdU1_Pk0 tag ioIn ioOut checkOpening Rp k.val).logupSumClaim]
    ∑ col : Fin (2 ^ 14), ∑ i : Fin 2514,
      (claimWeight 14 clH[44] i.val).toK shdP_U
        * algebraMap GF shdP_K (blkU1HDat Rp hR hweights hinPub k bga x i col) = 0 := by
  refine blkU1_hdH_of_audit
    (shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) x.1 x.2 k.val k.isLt)
    bga (clHAcc ++ [(shdU1_Pk0 tag ioIn ioOut checkOpening Rp k.val).logupSumClaim]) hLen haud ?_
  have haccLen : clHAcc.length = 44 := by simp only [List.length_append, List.length_singleton] at hLen; omega
  rw [List.getElem_append_right (by omega)]
  simp only [haccLen, Nat.sub_self, List.getElem_cons_zero]
  exact shdU1_Pk0_logupSumClaim tag ioIn ioOut checkOpening Rp k.val

/-- **W16R2 Stage IN-C `H` `hdH` discharge** (2-line wrapper reusing R13's `hdH_of_audit_logupSum`
and `shdP_inc_logupSumClaim_shape`). -/
theorem incU1_hdH_of_audit (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (ch : List Fp2) (x : shieldS0.Tok → ℕ)
    (hxV : ∀ t, x t < Rp.inp.V) (hV131072 : Rp.inp.V = 131072)
    (clHAcc : List Block.ZClaim)
    (hLen : (clHAcc ++ [(shdVi tag Rp embDigest bInRow).lay.logupSumClaim]).length = 4)
    (haud : auditClaims (clHAcc ++ [(shdVi tag Rp embDigest bInRow).lay.logupSumClaim])
      (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ()) :
    let clH := clHAcc ++ [(shdVi tag Rp embDigest bInRow).lay.logupSumClaim]
    ∑ col : Fin (2 ^ 12), ∑ i : Fin 66,
      (claimWeight 12 clH[3] i.val).toK shdP_U
        * algebraMap GF shdP_K (incHDat Rp embDigest ch x i col) = 0 := by
  have hshape := shdP_inc_logupSumClaim_shape tag Rp embDigest bInRow
  have haccLen : clHAcc.length = 3 := by simp only [List.length_append, List.length_singleton] at hLen; omega
  have hlast : (clHAcc ++ [(shdVi tag Rp embDigest bInRow).lay.logupSumClaim])[3]'(by omega)
      = (shdVi tag Rp embDigest bInRow).lay.logupSumClaim := by
    rw [List.getElem_append_right (by omega)]
    simp only [haccLen, Nat.sub_self, List.getElem_cons_zero]
  let c0' : ShdU1Coins := default
  exact hdH_of_audit_logupSum (logN := 12) (d := 66) (g := 3)
    (incHDat Rp embDigest ch x) (c0'.1.2.2 ⟨0, by decide⟩).1.2
    (shdP_incTH Rp embDigest x (shdU1IncRndOf c0').toR13 ch).rows
    (shdP_incTH_rows_len Rp embDigest x (shdU1IncRndOf c0').toR13 ch)
    (fun r k hk => shdU1_incTH_rows_eq Rp embDigest ch x c0' r k hk)
    (clHAcc ++ [(shdVi tag Rp embDigest bInRow).lay.logupSumClaim]) hLen haud
    (by rw [hlast]; exact hshape.1)
    (by rw [hlast]; exact hshape.2.1)
    (by rw [hlast]; exact hshape.2.2)
    (by rw [hlast]; exact shdP_inc_logupSumClaim_true tag Rp embDigest bInRow x (fun t => hV131072 ▸ hxV t) (shdU1IncRndOf c0').toR13 ch)

/-- **W16R2 Stage OUT-C `H` `hdH` discharge** (2-line wrapper reusing R13's `hdH_of_audit_logupSum`
and `shdP_outc_logupSumClaim_shape`). -/
theorem outcU1_hdH_of_audit (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (houtPub : Rp.out.Valid)
    (wDigest : Dig) (bOutRow : ℕ) (v : ℕ) (gamma alpha : Fp2)
    (x : {x // (classifyModelP Rp).admissible x})
    (clHAcc : List Block.ZClaim)
    (hLen : (clHAcc ++ [(shdU1Vo tag Rp wDigest bOutRow v).lay.logupSumClaim]).length = 10)
    (haud : auditClaims (clHAcc ++ [(shdU1Vo tag Rp wDigest bOutRow v).lay.logupSumClaim])
      (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ()) :
    let clH := clHAcc ++ [(shdU1Vo tag Rp wDigest bOutRow v).lay.logupSumClaim]
    ∑ col : Fin (2 ^ 12), ∑ i : Fin 16,
      (claimWeight 12 clH[9] i.val).toK shdP_U
        * algebraMap GF shdP_K (outcHDat Rp houtPub gamma alpha x i col) = 0 := by
  have hshape := shdP_outc_logupSumClaim_shape tag Rp wDigest bOutRow v
  have haccLen : clHAcc.length = 9 := by simp only [List.length_append, List.length_singleton] at hLen; omega
  have hlast : (clHAcc ++ [(shdU1Vo tag Rp wDigest bOutRow v).lay.logupSumClaim])[9]'(by omega)
      = (shdVo tag Rp wDigest bOutRow v).lay.logupSumClaim := by
    rw [List.getElem_append_right (by omega)]
    simp only [haccLen, Nat.sub_self, List.getElem_cons_zero]
    rfl
  let c0' : ShdU1Coins := default
  exact hdH_of_audit_logupSum (logN := 12) (d := 16) (g := 9)
    (outcHDat Rp houtPub gamma alpha x) (c0'.1.2.2 ⟨27, by decide⟩).1.2
    (shdP_outcTH Rp (outcWitness_of_adm Rp houtPub x.1 x.2) (shdU1OutcRndOf c0') gamma alpha).rows
    (shdP_outcTH_rows_len Rp (outcWitness_of_adm Rp houtPub x.1 x.2) (shdU1OutcRndOf c0') gamma alpha)
    (fun r k hk => shdU1_outcTH_rows_eq Rp houtPub gamma alpha x c0' r k hk)
    (clHAcc ++ [(shdU1Vo tag Rp wDigest bOutRow v).lay.logupSumClaim]) hLen haud
    (by rw [hlast]; exact hshape.1)
    (by rw [hlast]; exact hshape.2.1)
    (by rw [hlast]; exact hshape.2.2)
    (by
      rw [hlast]
      exact shdP_outc_logupSumClaim_true tag Rp wDigest bOutRow v
        (outcWitness_of_adm Rp houtPub x.1 x.2) (shdU1OutcRndOf c0') [gamma, alpha])

/-! ### 2b. W16R2 Block Hosted Indices, Slot Shape Alignment, and `codeFuns` Bridge -/

private theorem rawSlotU1_c0_hosted_eq_hostsOf :
    ∀ s : Fin 23, (Exec.Block.DefW16.rawSlot c0 s.val).hosted.map Prod.fst = hostsOf s.val := by
  decide +kernel

/-- For any accepted W16R2 block `df`, `df.hosted.map Prod.fst = hostsOf s`. -/
theorem shdU1_blk_hosted_fst (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (s : ℕ) (hs : s < 23) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdf : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s hist dr = .ok df) :
    df.hosted.map Prod.fst = hostsOf s := by
  obtain ⟨_, hdfEq⟩ := Exec.Block.defineS_ok hdf
  obtain ⟨ak, hk', hslot⟩ := progW16_slot (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut s hs
  have h1 : df.hosted.map Prod.fst = (Exec.Block.DefW16.rawSlot (cfgU1 Ly.cnA Ly.cnM) s).hosted.map Prod.fst := by
    have hhosted : df.hosted =
        ((Exec.Block.DefW16.progW16 (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut).getD s Exec.Block.SlotS.empty).hosted.map
          fun h => (h.1, h.2.eval hist s dr) := congrArg SlotDef.hosted hdfEq
    rw [hhosted, hslot, (numSlot_fields _ _ _ _ _ _ _).2.1, List.map_map]
    rfl
  rw [h1, rawSlot_shieldU1_hosted Ly.cnA Ly.cnM s]
  exact rawSlotU1_c0_hosted_eq_hostsOf ⟨s, hs⟩

/-- Cast `Fin (shdSegNS ⟨k.val + 1, _⟩)` to `Fin 23` for interior W16R2 block `k : Fin 26`. -/
def blkU1Fin (k : Fin 26) (t : Fin (shdSegNS ⟨k.val + 1, by omega⟩)) : Fin 23 :=
  ⟨t.val, by
    have hns : shdSegNS ⟨k.val + 1, by omega⟩ = 23 := by
      unfold shdSegNS; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    omega⟩

/-- Slot shape & kind alignment between W16R2 `shdU1_Pk0` and `shdP_L2Spec` (`shdU1_slots_eq_r13 = rfl`). -/
theorem blkU1_slotShape_eq_L2 (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : Fin 26) (t : Fin 23) :
    let s : Fin 28 := ⟨k.val + 1, by omega⟩
    let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k.val
    (Exec.Block.slotShape P t.val).1 + (Exec.Block.slotShape P t.val).2.1
        = (shdP_L2Spec s).n ⟨t.val, by dsimp [shdSegNS, s, nSlots]; split_ifs <;> omega⟩ + 1
      ∧ (Exec.Block.slotShape P t.val).2.2
        = (shdP_L2Spec s).d ⟨t.val, by dsimp [shdSegNS, s, nSlots]; split_ifs <;> omega⟩
      ∧ P.kind t.val = match kindOf t.val with
          | .standalone => SlotKind.standalone | .priv => SlotKind.priv | .host => SlotKind.host := by
  intro s P
  obtain ⟨Ly, Pb, hPb⟩ := shdU1_Pk0_exists_blkParams tag ioIn ioOut checkOpening Rp k.val
  have hPgeom : P.geom.slots = Exec.Block.R13.shieldSlots := by
    change (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k.val).geom.slots = _
    rw [hPb]; exact shdU1_slots_eq_r13
  have hPkind : P.kind t.val = shdP_slotKind t.val := by
    change (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k.val).kind t.val = _
    rw [hPb]; rfl
  have hs0 : s.val ≠ 0 := by dsimp [s]; omega
  have hs27 : s.val ≠ 27 := by dsimp [s]; omega
  have hL2 : shdP_segSlotShape s ⟨t.val, by dsimp [shdSegNS, s, nSlots]; split_ifs <;> omega⟩
      = Exec.Block.R13.shieldSlots.getD t.val (0, 0, 0) := by
    unfold shdP_segSlotShape; rw [ite_eq_right hs0, ite_eq_right hs27]
  rw [hPkind]
  fin_cases t <;> simp [Exec.Block.slotShape, hPgeom, shdP_L2Spec, hL2, Exec.Block.R13.shieldSlots,
    shdP_slotKind, kindOf]

theorem blkU1_slotND_eq (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : Fin 26) (t : Fin (shdSegNS ⟨k.val + 1, by omega⟩)) :
    let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k.val
    slotN P t.val = (shdP_L2Spec ⟨k.val + 1, by omega⟩).n t + 1
      ∧ slotD P t.val = (shdP_L2Spec ⟨k.val + 1, by omega⟩).d t := by
  have h := blkU1_slotShape_eq_L2 tag ioIn ioOut checkOpening Rp k (blkU1Fin k t)
  exact ⟨h.1, h.2.1⟩

/-- Stage OUT-C slot shape & kind alignment for `shdU1Vo` (1-line reuse of `outc_slotShape_eq_L2`). -/
theorem outcU1_slotShape_eq_L2 (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (wDigest : Dig) (bOutRow : ℕ) (v : ℕ) (t : Fin 8) :
    let P := (shdU1Vo tag Rp wDigest bOutRow v).bp
    (Exec.Block.slotShape P t.val).1 + (Exec.Block.slotShape P t.val).2.1 = (shdP_L2Spec ⟨27, by decide⟩).n t + 1
      ∧ (Exec.Block.slotShape P t.val).2.2 = (shdP_L2Spec ⟨27, by decide⟩).d t
      ∧ P.kind t.val = match outcKind t with
          | .standalone => SlotKind.standalone | .priv => SlotKind.priv | .host => SlotKind.host :=
  outc_slotShape_eq_L2 tag Rp wDigest bOutRow v t

theorem outcU1_slotND_eq (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (wDigest : Dig) (bOutRow : ℕ) (v : ℕ) (t : Fin 8) :
    let P := (shdU1Vo tag Rp wDigest bOutRow v).bp
    slotN P t.val = (shdP_L2Spec ⟨27, by decide⟩).n t + 1
      ∧ slotD P t.val = (shdP_L2Spec ⟨27, by decide⟩).d t :=
  let h := outcU1_slotShape_eq_L2 tag Rp wDigest bOutRow v t
  ⟨h.1, h.2.1⟩

/-- Uniform slot-variable bound `(shdP_L2Spec s).n t + 1 < 64` across all 28 segments (`max = 22`). -/
theorem shdU1_L2_slotN_lt_64 (s : Fin 28) (t : Fin (shdSegNS s)) :
    (shdP_L2Spec s).n t + 1 < 64 := by
  have hInc : ∀ u : Fin 4,
      let sh := shdP_incSlots.getD u.val (0, 0, 0)
      sh.1 + sh.2.1 - 1 + 1 < 64 := by decide
  have hOut : ∀ u : Fin 8,
      let sh := Exec.StageFS.outcSlotsR1.getD u.val (0, 0, 0)
      sh.1 + sh.2.1 - 1 + 1 < 64 := by decide
  have hBlk : ∀ u : Fin nSlots,
      let sh := Exec.Block.R13.shieldSlots.getD u.val (0, 0, 0)
      sh.1 + sh.2.1 - 1 + 1 < 64 := by decide
  by_cases h0 : s.val = 0
  · have hns : shdSegNS s = 4 := by unfold shdSegNS; exact ite_eq_left h0
    have ht : t.val < 4 := hns ▸ t.isLt
    simpa only [shdP_L2Spec, shdP_segSlotShape, ite_eq_left h0] using hInc ⟨t.val, ht⟩
  · by_cases h27 : s.val = 27
    · have hns : shdSegNS s = 8 := by unfold shdSegNS; rw [ite_eq_right h0]; exact ite_eq_left h27
      have ht : t.val < 8 := hns ▸ t.isLt
      simpa only [shdP_L2Spec, shdP_segSlotShape, ite_eq_right h0, ite_eq_left h27] using hOut ⟨t.val, ht⟩
    · have hns : shdSegNS s = nSlots := by unfold shdSegNS; rw [ite_eq_right h0]; exact ite_eq_right h27
      have ht : t.val < nSlots := hns ▸ t.isLt
      simpa only [shdP_L2Spec, shdP_segSlotShape, ite_eq_right h0, ite_eq_right h27] using hBlk ⟨t.val, ht⟩

/-- Align any W16R2 block `k : Fin 26` slot definition `dfs` with `shdSegHosts hc ⟨k + 1, _⟩`
whenever `hc.νBlk k t u` extracts the host coefficient for `(dfs t).hosted`. -/
theorem blkU1_hosted_align (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : Fin 26) (hc : ShdHostCoeffs shdP_K)
    (dfs : Fin 23 → SlotDef)
    (hdef : ∀ t : Fin 23, ∃ hist dr, (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k.val).define t.val hist dr = .ok (dfs t))
    (hhc : ∀ (t : Fin 23) (u : ℕ),
      hc.νBlk k t u = (((dfs t).hosted.find? (fun p => p.1 == u)).map (fun p => p.2.toK shdP_U)).getD 0)
    (t : Fin (shdSegNS ⟨k.val + 1, by omega⟩)) :
    (dfs (blkU1Fin k t)).hosted.map (fun hk => (hk.1, hk.2.toK shdP_U))
      = (shdSegHosts hc ⟨k.val + 1, by omega⟩ t).map (fun p => (p.1.val, p.2))
    ∧ ∀ hk ∈ (dfs (blkU1Fin k t)).hosted, hk.1 < t.val := by
  let s : Fin 28 := ⟨k.val + 1, by omega⟩
  have hns : shdSegNS s = 23 := by unfold shdSegNS s; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hfst : (dfs (blkU1Fin k t)).hosted.map Prod.fst = hostsOf t.val := by
    obtain ⟨Ly, Pb, hPb⟩ := shdU1_Pk0_exists_blkParams tag ioIn ioOut checkOpening Rp k.val
    obtain ⟨hist, dr, hdf⟩ := hdef (blkU1Fin k t)
    rw [hPb] at hdf
    exact shdU1_blk_hosted_fst tag ioIn ioOut checkOpening Ly Pb t.val (blkU1Fin k t).isLt hist dr _ hdf
  refine ⟨?_, ?_⟩
  · have hm := hosted_map_eq_w16Hosts (dfs (blkU1Fin k t)).hosted (blkU1Fin k t) hfst
    unfold shdSegHosts
    rw [dite_eq_right (by dsimp [s]; omega), dite_eq_right (by dsimp [s]; omega), List.map_map]
    have hkSub : (⟨s.val - 1, by dsimp [s]; omega⟩ : Fin 26) = k := Fin.ext (Nat.add_sub_cancel k.val 1)
    have htCast : (t.cast (by dsimp only [shdSegNS, s]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]) : Fin nSlots)
        = blkU1Fin k t := Fin.ext rfl
    rw [hkSub, htCast]
    have hcomp : ((fun p : Fin (shdSegNS s) × shdP_K => (p.1.val, p.2)) ∘
        fun p : Fin nSlots × shdP_K => (p.1.cast hns.symm, p.2)) = fun p : Fin nSlots × shdP_K => (p.1.val, p.2) := rfl
    rw [hcomp]
    have hnu : w16Hosts (hc.νBlk k) (blkU1Fin k t)
        = w16Hosts (fun _ u => (((dfs (blkU1Fin k t)).hosted.find? (fun p => p.1 == u)).map
            (fun p => p.2.toK shdP_U)).getD 0) (blkU1Fin k t) := by
      unfold w16Hosts
      refine List.filterMap_congr fun u _ => ?_
      split_ifs with hlt
      · exact congrArg (fun x => some ((⟨u, hlt⟩ : Fin nSlots), x)) (hhc (blkU1Fin k t) u)
      · rfl
    rw [hnu]
    exact hm
  · intro hk hmem
    have hmemH : hk.1 ∈ hostsOf t.val := by rw [← hfst]; exact List.mem_map.mpr ⟨hk, hmem, rfl⟩
    have hltHosts : ∀ u < 23, ∀ v ∈ hostsOf u, v < u := by decide
    exact hltHosts t.val (blkU1Fin k t).isLt hk.1 hmemH

/-- **W16R2 Block `acc.fs ++ acc.hostFs` ↔ `codeFuns` 1-to-1 bridge**: aligns all 34 mask functionals
of W16R2 interior block `k : Fin 26` (`s = k + 1`) with `codeFuns (shdSegNS s) (shdSegKind s) (shdSegHosts hc s)`
so `segMOpenPub_hW` and `segMOpenPub_hlay` apply verbatim! -/
theorem blkU1_acc_fs_eq_codeFuns (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : Fin 26) (hc : ShdHostCoeffs shdP_K)
    (ch0 : Fin 23 → Fp2) (rhos : Fin 23 → List Fp2) (dfs : Fin 23 → SlotDef) (accs : Fin 23 → Acc)
    (hrhoLen : ∀ t : Fin 23, (rhos t).length = slotN (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k.val) t.val)
    (hdef : ∀ t : Fin 23, ∃ hist dr, (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k.val).define t.val hist dr = .ok (dfs t))
    (hhc : ∀ (t : Fin 23) (u : ℕ),
      hc.νBlk k t u = (((dfs t).hosted.find? (fun p => p.1 == u)).map (fun p => p.2.toK shdP_U)).getD 0)
    (hAccCs : ∀ (t : Fin 23) (u : ℕ) (hu : u < t.val),
      (accs t).cs.getD u Fp2.zero = ch0 ⟨u, lt_trans hu t.isLt⟩)
    (fs : List Exec.Block.MaskFunctional)
    (hFsTerms :
      let P0 := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k.val
      fs.map Exec.Block.MaskFunctional.terms =
        (List.finRange 23).flatMap (fun t =>
          let nd := Exec.Block.slotShape P0 t.val
          let sw := (Cfs.sumWeights (nd.1 + nd.2.1) nd.2.2).map (fun w => w.mul (ch0 t))
          let ev := [(t.val, Cfs.evalWeights (rhos t) nd.2.2)]
          match P0.kind t.val with | .standalone => [[(t.val, sw)], ev] | _ => [ev])
        ++ (List.finRange 23).filterMap (fun t =>
          let nd := Exec.Block.slotShape P0 t.val
          let sw := (Cfs.sumWeights (nd.1 + nd.2.1) nd.2.2).map (fun w => w.mul (ch0 t))
          match P0.kind t.val with
          | .host =>
            some ((t.val, sw) :: (dfs t).hosted.map fun hk =>
              (hk.1, (Cfs.sumWeights ((Exec.Block.slotShape P0 hk.1).1 + (Exec.Block.slotShape P0 hk.1).2.1)
                (Exec.Block.slotShape P0 hk.1).2.2).map
                  (fun w => w.mul (hk.2.mul ((accs t).cs.getD hk.1 Fp2.zero)).neg)))
          | _ => none)) :
    let s : Fin 28 := ⟨k.val + 1, by omega⟩
    (∀ f ∈ fs, ∀ tm ∈ f.terms, ∃ hlt : tm.1 < shdSegNS s, tm.2.length ≤ shdP_slotMaskLen s ⟨tm.1, hlt⟩)
    ∧ fs.length = (codeFuns (shdSegNS s) (shdSegKind s) (shdSegHosts hc s)).length
    ∧ ∀ (a : (t : Fin (shdSegNS s)) → Hiding.CfsCoeffs shdP_K ((shdP_L2Spec s).n t) ((shdP_L2Spec s).d t))
        (i : Fin (codeFuns (shdSegNS s) (shdSegKind s) (shdSegHosts hc s)).length)
        (hi : i.val < fs.length),
        let aCoeffs := packSegMA s ((a, (fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0)), fun _ => zeroDig)
        (fs[i.val].terms.map (Block.mdot shdP_U (mRowKOf (shdSegNS s) aCoeffs) 512)).sum
          = mfMask (fun t => (ch0 (blkU1Fin k t)).toK shdP_U)
              (fun t => vecK shdP_U ((shdP_L2Spec s).n t + 1) (rhos (blkU1Fin k t)))
              (codeFunsAt (shdSegNS s) (shdSegKind s) (shdSegHosts hc s) i) a := by
  intro s
  let P0 := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k.val
  have hns : shdSegNS s = 23 := by unfold shdSegNS s; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hHostAlign : ∀ t : Fin (shdSegNS s),
      (dfs (blkU1Fin k t)).hosted.map (fun hk => (hk.1, hk.2.toK shdP_U))
        = (shdSegHosts hc s t).map (fun p => (p.1.val, p.2))
      ∧ ∀ hk ∈ (dfs (blkU1Fin k t)).hosted, hk.1 < t.val :=
    blkU1_hosted_align tag ioIn ioOut checkOpening Rp k hc dfs hdef hhc
  have hKindEq : ∀ t : Fin (shdSegNS s), P0.kind t.val = match shdSegKind s t with
      | .standalone => SlotKind.standalone | .priv => SlotKind.priv | .host => SlotKind.host := fun t => by
    have h := (blkU1_slotShape_eq_L2 tag ioIn ioOut checkOpening Rp k (blkU1Fin k t)).2.2
    have hsk : shdSegKind s t = kindOf (blkU1Fin k t).val := by
      unfold shdSegKind; rw [dite_eq_right (by dsimp [s]; omega), dite_eq_right (by dsimp [s]; omega)]; rfl
    rw [hsk]; exact h
  have hFsTermsS : fs.map Exec.Block.MaskFunctional.terms =
      (List.finRange (shdSegNS s)).flatMap (fun t =>
        let nd := Exec.Block.slotShape P0 t.val
        let sw := (Cfs.sumWeights (nd.1 + nd.2.1) nd.2.2).map (fun w => w.mul (ch0 (blkU1Fin k t)))
        let ev := [(t.val, Cfs.evalWeights (rhos (blkU1Fin k t)) nd.2.2)]
        match P0.kind t.val with | .standalone => [[(t.val, sw)], ev] | _ => [ev])
      ++ (List.finRange (shdSegNS s)).filterMap (fun t =>
        let nd := Exec.Block.slotShape P0 t.val
        let sw := (Cfs.sumWeights (nd.1 + nd.2.1) nd.2.2).map (fun w => w.mul (ch0 (blkU1Fin k t)))
        match P0.kind t.val with
        | .host =>
          some ((t.val, sw) :: (dfs (blkU1Fin k t)).hosted.map fun hk =>
            (hk.1, (Cfs.sumWeights ((Exec.Block.slotShape P0 hk.1).1 + (Exec.Block.slotShape P0 hk.1).2.1)
              (Exec.Block.slotShape P0 hk.1).2.2).map
                (fun w => w.mul (hk.2.mul (if h : hk.1 < shdSegNS s then ch0 (blkU1Fin k ⟨hk.1, h⟩) else Fp2.zero)).neg)))
        | _ => none) := by
    rw [hFsTerms]
    have hfinEq : ∀ {α : Type} (f : Fin (shdSegNS s) → α) (g : Fin 23 → α),
        (∀ t : Fin (shdSegNS s), f t = g (blkU1Fin k t)) →
        (List.finRange (shdSegNS s)).map f = (List.finRange 23).map g := fun f g hfg => by
      refine List.ext_getElem (by simp [hns]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_finRange]
      exact hfg ⟨i, by simpa using hi1⟩
    have h1 : (List.finRange 23).flatMap (fun t : Fin 23 =>
          let nd := Exec.Block.slotShape P0 t.val
          let sw := (Cfs.sumWeights (nd.1 + nd.2.1) nd.2.2).map (fun w => w.mul (ch0 t))
          let ev := [(t.val, Cfs.evalWeights (rhos t) nd.2.2)]
          match P0.kind t.val with | .standalone => [[(t.val, sw)], ev] | _ => [ev])
        = (List.finRange (shdSegNS s)).flatMap (fun t =>
          let nd := Exec.Block.slotShape P0 t.val
          let sw := (Cfs.sumWeights (nd.1 + nd.2.1) nd.2.2).map (fun w => w.mul (ch0 (blkU1Fin k t)))
          let ev := [(t.val, Cfs.evalWeights (rhos (blkU1Fin k t)) nd.2.2)]
          match P0.kind t.val with | .standalone => [[(t.val, sw)], ev] | _ => [ev]) := by
      have hfm : ∀ {α β : Type} (f : α → List β) (l : List α), l.flatMap f = (l.map f).flatten := fun f l => by
        induction l with | nil => rfl | cons a as ih => simp [ih]
      rw [hfm, hfm]
      exact congrArg List.flatten (hfinEq _ _ fun _ => rfl).symm
    have h2 : (List.finRange 23).filterMap (fun t : Fin 23 =>
          let nd := Exec.Block.slotShape P0 t.val
          let sw := (Cfs.sumWeights (nd.1 + nd.2.1) nd.2.2).map (fun w => w.mul (ch0 t))
          match P0.kind t.val with
          | .host =>
            some ((t.val, sw) :: (dfs t).hosted.map fun hk =>
              (hk.1, (Cfs.sumWeights ((Exec.Block.slotShape P0 hk.1).1 + (Exec.Block.slotShape P0 hk.1).2.1)
                (Exec.Block.slotShape P0 hk.1).2.2).map
                  (fun w => w.mul (hk.2.mul ((accs t).cs.getD hk.1 Fp2.zero)).neg)))
          | _ => none)
        = (List.finRange (shdSegNS s)).filterMap (fun t =>
          let nd := Exec.Block.slotShape P0 t.val
          let sw := (Cfs.sumWeights (nd.1 + nd.2.1) nd.2.2).map (fun w => w.mul (ch0 (blkU1Fin k t)))
          match P0.kind t.val with
          | .host =>
            some ((t.val, sw) :: (dfs (blkU1Fin k t)).hosted.map fun hk =>
              (hk.1, (Cfs.sumWeights ((Exec.Block.slotShape P0 hk.1).1 + (Exec.Block.slotShape P0 hk.1).2.1)
                (Exec.Block.slotShape P0 hk.1).2.2).map
                  (fun w => w.mul (hk.2.mul (if h : hk.1 < shdSegNS s then ch0 (blkU1Fin k ⟨hk.1, h⟩) else Fp2.zero)).neg)))
          | _ => none) := by
      have hfm2 : ∀ {α β : Type} (f : α → Option β) (l : List α), l.filterMap f = (l.map f).filterMap id := fun f l => by
        simp [List.filterMap_map]
      rw [hfm2 (l := List.finRange 23), hfm2 (l := List.finRange (shdSegNS s))]
      refine congrArg (List.filterMap id) (hfinEq _ _ fun t => ?_).symm
      dsimp only [blkU1Fin]
      cases hkP : P0.kind t.val with
      | standalone => rfl
      | priv => rfl
      | host =>
        refine congrArg Option.some (congrArg ((t.val, _) :: ·) (List.map_congr_left fun hk hmem => ?_))
        have hlt := (hHostAlign t).2 hk hmem
        have hltS : hk.1 < shdSegNS s := lt_trans hlt t.isLt
        rw [dite_eq_left hltS]
        have hcsGet := hAccCs (blkU1Fin k t) hk.1 hlt
        dsimp only [blkU1Fin] at hcsGet
        rw [hcsGet]
    exact congrArg₂ List.append h1 h2
  have hcode := slotAcc_codeFuns_hW_hlay s P0 hc hKindEq
    (fun t => blkU1_slotND_eq tag ioIn ioOut checkOpening Rp k t)
    (shdU1_L2_slotN_lt_64 s)
    (fun t => ch0 (blkU1Fin k t)) (fun t => rhos (blkU1Fin k t))
    (fun t => (hrhoLen (blkU1Fin k t)).trans (blkU1_slotND_eq tag ioIn ioOut checkOpening Rp k t).1)
    (fun t => dfs (blkU1Fin k t))
    (fun t _ => hHostAlign t)
    fs hFsTermsS
  exact ⟨hcode.1, hcode.2.1, fun a i _ => hcode.2.2 a i⟩

end U1HdHAndCodeFuns

/-! ## 3. W16R2 Unified Per-Segment Slot Arithmetic (`blkU1Slot_arith`, `incU1Slot_arith`, `outcU1Slot_arith`) -/

section U1SlotArith

/-- **Unified W16R2 interior block slot arithmetic across all 23 slots (`t : Fin 23`)**:
discharges individual degree (`IndDegLE`), standalone vanishing (`cubeSum = 0`), hosted-slot
structure, AND host cube-sum equality expressed directly in terms of `cubeSum (blkU1SlotPolyK ...)`! -/
theorem blkU1Slot_arith (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (hxIn : ∀ p, i16 (xIn p)) (hxOut : ∀ p, i16 (xOut p))
    (w : BlkU1Witness Ly Pb xIn xOut)
    (TB_prev TB_next : Table) (hTB_prev : FullBndTableSpecU1 xIn TB_prev) (hTB_next : FullBndTableSpecU1 xOut TB_next)
    (rnd : BlkU1Rand) (bga : Fp2 × Fp2 × Fp2)
    (hβ : bga.1.Canon) (hα : bga.2.2.Canon) (hbad : blkU1AlphaBad Ly Pb bga = false)
    (recs : List SlotRec) (hrecsLen : recs.length = 23) (dfs : Fin 23 → SlotDef)
    (hdefAll : ∀ j : Fin 23,
      (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define j.val
        (Exec.Block.histOf bga.1 bga.2.1 bga.2.2 (recs.take j.val))
        (recs[j.val]'(by omega)).draws = .ok (dfs j))
    (t : Fin 23) :
    let P := shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb
    let cs := blkU1Cs (blkU1TA w rnd) (blkU1TH w rnd bga) TB_prev TB_next
    IndDegLE (slotD P t.val) (blkU1SlotPolyK P cs t.val (dfs t))
      ∧ (P.kind t.val = SlotKind.standalone → cubeSum (blkU1SlotPolyK P cs t.val (dfs t)) = 0)
      ∧ ((P.kind t.val = SlotKind.host ↔ (dfs t).hosted ≠ [])
          ∧ (P.kind t.val ≠ SlotKind.host → (dfs t).hosted = [])
          ∧ (∀ hk ∈ (dfs t).hosted, hk.1 < t.val ∧ hk.1 < 23 ∧ P.kind hk.1 = SlotKind.priv ∧ hk.2.Canon))
      ∧ (P.kind t.val = SlotKind.host →
          cubeSum (blkU1SlotPolyK P cs t.val (dfs t))
            = ((dfs t).hosted.map fun hk =>
                hk.2.toK shdP_U *
                  if hlt : hk.1 < 23 then cubeSum (blkU1SlotPolyK P cs hk.1 (dfs ⟨hk.1, hlt⟩)) else 0).sum) := by
  intro P cs
  have hdefT := hdefAll t
  refine ⟨blkU1_slot_indDeg tag ioIn ioOut checkOpening w TB_prev TB_next rnd bga t.val t.isLt _ _ _ hdefT,
    fun hkSa => blkU1_standalone_cubeSum_eq_zero tag ioIn ioOut checkOpening w TB_prev TB_next rnd bga
      hTB_prev hTB_next hxIn hxOut hα hbad t.val t.isLt hkSa _ rfl _ _ hdefT,
    shdU1_blk_hosted_spec tag ioIn ioOut checkOpening Ly Pb t.val t.isLt _ _ _ hdefT,
    fun hkH => ?_⟩
  have htakeLen : (recs.take t.val).length = t.val := by rw [List.length_take, hrecsLen]; omega
  have hrecsDef : ∀ j r, (recs.take t.val)[j]? = some r →
      ∃ df', P.define j (Exec.Block.histOf bga.1 bga.2.1 bga.2.2 ((recs.take t.val).take j)) r.draws = .ok df'
        ∧ (P.kind j = SlotKind.host ↔ df'.hosted ≠ []) := by
    intro j r hjr
    have hjlt : j < t.val := by
      by_contra hge
      rw [List.getElem?_eq_none (by rw [htakeLen]; omega)] at hjr; cases hjr
    have hj23 : j < 23 := lt_trans hjlt t.isLt
    rw [List.getElem?_take_of_lt hjlt, List.getElem?_eq_getElem (by omega)] at hjr
    have hrEq : r = recs[j]'(by omega) := (Option.some.inj hjr).symm
    have htake : (recs.take t.val).take j = recs.take j := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjlt)]
    have hdefJ := hdefAll ⟨j, hj23⟩
    refine ⟨dfs ⟨j, hj23⟩, ?_, (shdU1_blk_hosted_spec tag ioIn ioOut checkOpening Ly Pb j hj23 _ _ _ hdefJ).1⟩
    rw [htake, hrEq]
    exact hdefJ
  have hH := blkU1_host_cubeSum_eq_hosted tag ioIn ioOut checkOpening w TB_prev TB_next rnd bga
    hβ hα hbad t.val t.isLt hkH (recs.take t.val) htakeLen hrecsDef _ _ hdefT
  let prog := Exec.Block.DefW16.progW16 (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut
  let pubs := pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (shieldShape Ly).nG
  let DS := blkU1CmData P rfl rfl (blkU1TA w rnd) (blkU1TH w rnd bga) TB_prev TB_next
  have hH' : cubeSum (blkU1SlotPolyK P cs t.val (dfs t))
      = ((dfs t).hosted.map (fun hk => hk.2.toK shdP_U
          * Exec.Block.spSum P (Exec.Block.polyS shdP_U P DS prog pubs) bga (recs.take t.val) hk.1)).sum := hH
  rw [hH']
  have hprogOK : Exec.Block.progOKb (Exec.Block.rowLog P) prog P.geom.slots = true :=
    Exec.Block.DefW16.progW16_shieldU1_okP P rfl (by show 0 < 14; norm_num) (by show 0 < 14; norm_num)
      Ly.cnA Ly.cnM ioIn ioOut
  refine congrArg List.sum (List.map_congr_left fun hk hmem => ?_)
  have hltT : hk.1 < t.val := ((shdU1_blk_hosted_spec tag ioIn ioOut checkOpening Ly Pb t.val t.isLt _ _ _ hdefT).2.2 hk hmem).1
  have hlt23 : hk.1 < 23 := lt_trans hltT t.isLt
  rw [dite_eq_left hlt23]
  refine congrArg (hk.2.toK shdP_U * ·) ?_
  unfold Exec.Block.spSum
  refine congrArg cubeSum (funext fun x => ?_)
  have hdefJ := hdefAll ⟨hk.1, hlt23⟩
  have hAt : (recs.take t.val)[hk.1]? = some (recs[hk.1]'(by omega)) := by
    rw [List.getElem?_take_of_lt hltT, List.getElem?_eq_getElem (by omega)]
  have hTake : (recs.take t.val).take hk.1 = recs.take hk.1 := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hltT)]
  exact (blkU1SlotPolyK_eq_polyS P DS cs (blkU1Cs_eq_claimSem P rfl rfl _ _ _ _) prog pubs rfl hprogOK
    hk.1 (Exec.Block.seenOf bga (recs.take t.val) hk.1) (dfs ⟨hk.1, hlt23⟩)
    (by rw [Exec.Block.histSeen_seenOf, hTake, Exec.Block.drSeen_seenOf _ _ _ _ hAt]; exact hdefJ)
    (shdU1_blk_tabsLenOk tag ioIn ioOut checkOpening Ly Pb hk.1 hlt23 _ _ _ hdefJ) x).symm

/-- Direct `ShdSegL2Data.hsumH` bridge for W16R2 block `k : Fin 26`: turns `blkU1Slot_arith`'s host
cube-sum identity into the exact `(shdSegHosts hc s t).map ...` sum required by `shdU1_full_twoLevel_hHV`! -/
theorem blkU1Slot_host_cubeSum_eq_shdSegHosts (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (k : Fin 26) (hc : ShdHostCoeffs shdP_K)
    (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins)
    (bga : Fp2 × Fp2 × Fp2) (hβ : bga.1.Canon) (hα : bga.2.2.Canon)
    (hbad : blkU1AlphaBad (shdU1_layer k.val k.isLt) (shdU1_blkPub Rp hR k.val k.isLt) bga = false)
    (recs : List SlotRec) (hrecsLen : recs.length = 23) (dfs : Fin 23 → SlotDef)
    (hdefAll : ∀ j : Fin 23,
      (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k.val).define j.val
        (Exec.Block.histOf bga.1 bga.2.1 bga.2.2 (recs.take j.val))
        (recs[j.val]'(by omega)).draws = .ok (dfs j))
    (hhc : ∀ (t : Fin 23) (u : ℕ),
      hc.νBlk k t u = (((dfs t).hosted.find? (fun p => p.1 == u)).map (fun p => p.2.toK shdP_U)).getD 0)
    (t : Fin (shdSegNS ⟨k.val + 1, by omega⟩))
    (hkind : shdSegKind ⟨k.val + 1, by omega⟩ t = .host) :
    let s : Fin 28 := ⟨k.val + 1, by omega⟩
    let P0 := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k.val
    let w := shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) x.1 x.2 k.val k.isLt
    let TBp := shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x.1 x.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    let TBn := shdU1_bndTableAt Rp hR hweights hinPub (shdU1IncRndOf c) (shdU1BlkRndOf c) x.1 x.2 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    let cs := blkU1Cs (blkU1TA w (shdU1BlkRndOf c k)) (blkU1TH w (shdU1BlkRndOf c k) bga) TBp TBn
    cubeSum (fun z => blkU1SlotPolyK P0 cs t.val (dfs (blkU1Fin k t))
        (fun i => z (i.cast (blkU1_slotND_eq tag ioIn ioOut checkOpening Rp k t).1)))
      = ((shdSegHosts hc s t).map fun p =>
          p.2 * cubeSum (fun z => blkU1SlotPolyK P0 cs p.1.val (dfs (blkU1Fin k p.1))
            (fun i => z (i.cast (blkU1_slotND_eq tag ioIn ioOut checkOpening Rp k p.1).1)))).sum := by
  intro s P0 w TBp TBn cs
  have hP0eq : P0 = shdU1_blkParams tag ioIn ioOut checkOpening
      (shdU1_layer k.val k.isLt) (shdU1_blkPub Rp hR k.val k.isLt) :=
    shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k.val k.isLt
  have hnd := (blkU1_slotND_eq tag ioIn ioOut checkOpening Rp k t).1
  have hL : cubeSum (fun z => blkU1SlotPolyK P0 cs t.val (dfs (blkU1Fin k t)) (fun i => z (i.cast hnd)))
      = cubeSum (blkU1SlotPolyK P0 cs t.val (dfs (blkU1Fin k t))) :=
    cubeSum_cast hnd.symm _
  have hdefAll' : ∀ j : Fin 23,
      (shdU1_blkParams tag ioIn ioOut checkOpening (shdU1_layer k.val k.isLt) (shdU1_blkPub Rp hR k.val k.isLt)).define
        j.val (Exec.Block.histOf bga.1 bga.2.1 bga.2.2 (recs.take j.val)) (recs[j.val]'(by omega)).draws = .ok (dfs j) := by
    intro j; rw [← hP0eq]; exact hdefAll j
  have hkH : (shdU1_blkParams tag ioIn ioOut checkOpening (shdU1_layer k.val k.isLt) (shdU1_blkPub Rp hR k.val k.isLt)).kind t.val
      = SlotKind.host := by
    rw [← hP0eq]
    have hsk : shdSegKind s t = kindOf (blkU1Fin k t).val := by
      unfold shdSegKind; rw [dite_eq_right (by dsimp [s]; omega), dite_eq_right (by dsimp [s]; omega)]; rfl
    have hEq := (blkU1_slotShape_eq_L2 tag ioIn ioOut checkOpening Rp k (blkU1Fin k t)).2.2
    rw [← hsk, hkind] at hEq
    exact hEq
  have harith := (blkU1Slot_arith tag ioIn ioOut checkOpening
    (shdU1_blkState_i16 Rp hR hweights hinPub x.1 x.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    (shdU1_blkState_i16 Rp hR hweights hinPub x.1 x.2 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
    w TBp TBn
    (shdU1_bndTableAt_spec Rp hR hweights hinPub _ _ x.1 x.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    (shdU1_bndTableAt_spec Rp hR hweights hinPub _ _ x.1 x.2 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
    (shdU1BlkRndOf c k) bga hβ hα hbad recs hrecsLen dfs hdefAll' (blkU1Fin k t)).2.2.2 hkH
  rw [hL]
  have hH' : cubeSum (blkU1SlotPolyK P0 cs t.val (dfs (blkU1Fin k t)))
      = ((dfs (blkU1Fin k t)).hosted.map fun hk =>
          hk.2.toK shdP_U *
            if hlt : hk.1 < 23 then cubeSum (blkU1SlotPolyK P0 cs hk.1 (dfs ⟨hk.1, hlt⟩)) else 0).sum := by
    have hEqP : ∀ (P' : BlockParams), P0 = P' →
        (cubeSum (blkU1SlotPolyK P' cs t.val (dfs (blkU1Fin k t)))
          = ((dfs (blkU1Fin k t)).hosted.map fun hk =>
              hk.2.toK shdP_U *
                if hlt : hk.1 < 23 then cubeSum (blkU1SlotPolyK P' cs hk.1 (dfs ⟨hk.1, hlt⟩)) else 0).sum) →
        cubeSum (blkU1SlotPolyK P0 cs t.val (dfs (blkU1Fin k t)))
          = ((dfs (blkU1Fin k t)).hosted.map fun hk =>
              hk.2.toK shdP_U *
                if hlt : hk.1 < 23 then cubeSum (blkU1SlotPolyK P0 cs hk.1 (dfs ⟨hk.1, hlt⟩)) else 0).sum := by
      rintro P' hP h; rw [hP]; exact h
    exact hEqP _ hP0eq harith
  rw [hH']
  have hAlign := blkU1_hosted_align tag ioIn ioOut checkOpening Rp k hc dfs
    (fun j => ⟨_, _, hdefAll j⟩) hhc t
  let Gfn : ℕ × shdP_K → shdP_K := fun p =>
    if h : p.1 < shdSegNS s then
      p.2 * cubeSum (fun z => blkU1SlotPolyK P0 cs p.1 (dfs (blkU1Fin k ⟨p.1, h⟩))
        (fun i => z (i.cast (blkU1_slotND_eq tag ioIn ioOut checkOpening Rp k ⟨p.1, h⟩).1)))
    else 0
  have hL1 : ((dfs (blkU1Fin k t)).hosted.map fun hk =>
        hk.2.toK shdP_U *
          if hlt : hk.1 < 23 then cubeSum (blkU1SlotPolyK P0 cs hk.1 (dfs ⟨hk.1, hlt⟩)) else 0)
      = ((dfs (blkU1Fin k t)).hosted.map (fun hk => (hk.1, hk.2.toK shdP_U))).map Gfn := by
    rw [List.map_map]
    refine List.map_congr_left fun hk hmem => ?_
    have hlt := hAlign.2 hk hmem
    have hltS : hk.1 < shdSegNS s := lt_trans hlt t.isLt
    have hlt23 : hk.1 < 23 := lt_trans hlt (blkU1Fin k t).isLt
    dsimp only [Function.comp_apply, Gfn]
    rw [dite_eq_left hltS, dite_eq_left hlt23]
    refine congrArg (hk.2.toK shdP_U * ·) ?_
    exact (cubeSum_cast (blkU1_slotND_eq tag ioIn ioOut checkOpening Rp k ⟨hk.1, hltS⟩).1.symm
      (blkU1SlotPolyK P0 cs hk.1 (dfs ⟨hk.1, hlt23⟩))).symm
  have hR1 : ((shdSegHosts hc s t).map (fun p => (p.1.val, p.2))).map Gfn
      = (shdSegHosts hc s t).map fun p =>
          p.2 * cubeSum (fun z => blkU1SlotPolyK P0 cs p.1.val (dfs (blkU1Fin k p.1))
            (fun i => z (i.cast (blkU1_slotND_eq tag ioIn ioOut checkOpening Rp k p.1).1))) := by
    rw [List.map_map]
    refine List.map_congr_left fun p _ => by
      dsimp only [Function.comp_apply, Gfn]
      rw [dite_eq_left p.1.isLt]
  rw [hL1, hAlign.1, hR1]

/-- **W16R2 Stage IN-C unified slot arithmetic** (2-line wrapper around R13's `incSlot_arith`
via `shdU1_incCs_eq`). -/
theorem incU1Slot_arith {Hdr : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (hinPub : Rp.inp.Valid) (hV131072 : Rp.inp.V = 131072) (embDigest : Dig) (bInRow : ℕ)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (epR : EpxSalt 6) (rnd : IncRandU1)
    (ch : List Fp2) (hchLen : ch.length = 15) (hchCan : ∀ a ∈ ch, a.Canon)
    (hbad : incAlphaBad (incCtx (shdP_incPub Rp embDigest (embFoldL Rp.inp)) ch) = false)
    (t : Fin 4) (hist : Hist) (dr : List Fp2) (hdrCan : ∀ a ∈ dr, a.Canon)
    (hdrLen : dr.length = ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub ch)).draws t.val)
    (df : SlotDef)
    (hdef : ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub ch)).define t.val hist dr = .ok df) :
    let V := shdVi tag Rp embDigest bInRow
    let P := V.bp (incCtx V.pub ch)
    let elog := incElog V.pub 14
    let cs := incCs (shdP_incTA x rnd.toR13) (shdP_incTH Rp embDigest x rnd.toR13 ch)
      (shdP_epTable (Hdr := Hdr) tag x epR) (shdU1_incTB Rp x rnd)
    IndDegLE ((shdP_L2Spec 0).d t) (slotPolyK P elog cs t.val df)
      ∧ cubeSum (slotPolyK P elog cs t.val df) = 0 := by
  dsimp only
  rw [shdU1_incCs_eq]
  exact incSlot_arith (Hdr := Hdr) tag Rp hinPub hV131072 embDigest bInRow x hx epR rnd.toR13
    ch hchLen hchCan hbad t hist dr hdrCan hdrLen df hdef

/-- **W16R2 Stage OUT-C unified slot arithmetic** (2-line wrapper around R13's `outcSlot_arith`
via `shdU1Vo_bp_eq` and `BndTableSpecU1.r13Proxy`). -/
theorem outcU1Slot_arith (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hOut : Rp.out.Valid)
    (wDigest : Dig) (bOutRow : ℕ) {x : shieldS0.Tok → ℕ} (w : OutcWitness Rp x)
    (TB : Table) (hTB : BndTableSpecU1 w.y25 Rp.row TB) (rnd : OutcRand)
    (ch : List Fp2) (hchCan : ∀ a ∈ ch, a.Canon) (hbad : outcAlphaBad ch = false)
    (t : Fin 8) (recs : List SlotRec) (dr : List Fp2) (hdrCan : ∀ a ∈ dr, a.Canon)
    (hdrLen : dr.length = (shdU1Vo tag Rp wDigest bOutRow w.v).bp.draws t.val)
    (df : SlotDef)
    (hdef : (shdU1Vo tag Rp wDigest bOutRow w.v).bp.define t.val
      (Exec.Block.histOf (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 recs) dr = .ok df) :
    let V := shdU1Vo tag Rp wDigest bOutRow w.v
    let P := V.bp
    let cs := outcCs (shdP_outcTA Rp w rnd) (shdP_outcTH Rp w rnd (OutcV.bga ch).2.1 (OutcV.bga ch).2.2) TB
    IndDegLE ((shdP_L2Spec ⟨27, by decide⟩).d t) (slotPolyK P (fun _ => 14) cs t.val df)
      ∧ (outcKind t = .standalone → cubeSum (slotPolyK P (fun _ => 14) cs t.val df) = 0)
      ∧ (outcKind t = .priv → cubeSum (slotPolyK P (fun _ => 14) cs t.val df) = outcPrivSum Rp w t.val)
      ∧ (t.val = 2 → cubeSum (slotPolyK P (fun _ => 14) cs t.val df) = (dr.getD 5 Fp2.zero).toK shdP_U * outcPrivSum Rp w 1
            ∧ df.hosted = [(1, dr.getD 5 Fp2.zero)])
      ∧ (t.val = 4 → cubeSum (slotPolyK P (fun _ => 14) cs t.val df) = (dr.getD 14 Fp2.zero).toK shdP_U * outcPrivSum Rp w 3
            ∧ df.hosted = [(3, dr.getD 14 Fp2.zero)]) := by
  have hcs : outcCs (shdP_outcTA Rp w rnd) (shdP_outcTH Rp w rnd (OutcV.bga ch).2.1 (OutcV.bga ch).2.2) TB
      = outcCs (shdP_outcTA Rp w rnd) (shdP_outcTH Rp w rnd (OutcV.bga ch).2.1 (OutcV.bga ch).2.2)
          (BndTableSpecU1.r13Proxy TB) := by
    funext cm z; cases cm <;> rfl
  dsimp only
  rw [hcs]
  exact outcSlot_arith tag Rp hOut wDigest bOutRow w (BndTableSpecU1.r13Proxy TB) hTB.r13Proxy_spec
    rnd ch hchCan hbad t recs dr hdrCan hdrLen df hdef

end U1SlotArith

/-! ## 4. Pure `ShdL1View GF shdP_K shdU1_L1Spec` Claim-Value Lookup & Terminal Polynomial Bridges -/

section U1ViewLookup

/-- Project interior W16R2 block `k : Fin 26`'s `(A, H)` PCS view (`⟨shdU1_blkASpec, shdU1_blkHSpec⟩`)
out of any `v1 : ShdL1View GF shdP_K shdU1_L1Spec ks`. -/
def blkU1AHViewOf {ks : ShdL1OpenK} (v1 : ShdL1View GF shdP_K shdU1_L1Spec ks) (k : Fin 26) :
    PcsAHView GF shdP_K ⟨shdU1_blkASpec, shdU1_blkHSpec⟩
      (ks.kA ⟨k.val + 1, by omega⟩) (ks.kH ⟨k.val + 1, by omega⟩) :=
  shdU1_L1Spec_ah_blk k ▸ v1.2.2 ⟨k.val + 1, by omega⟩

/-! ### 4a. W16R2 Interior Block `k : Fin 26` (`A`, `H`, `B_k`, `B_{k+1}` all at `Q = 280`) -/

/-- Pure `ShdL1View GF shdP_K shdU1_L1Spec ks` 4-commitment claim-value lookup for W16R2 block `k : Fin 26`
using `lookupClaimValQ` at `Q = 280` across all 4 tables (`A`, `H`, `B_k`, `B_{k+1}`). -/
noncomputable def blkU1CsFromView {ks : ShdL1OpenK} (k : Fin 26)
    (clA clH clBPrev clBNext : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ 14) 2504 (List.range' 2280 222) none 2502 = .ok ())
    (hLenH : clH.length = 45)
    (haudH : auditClaims clH (2 ^ 14) 2606 (List.range' 2516 88) (some (2514, 2515)) 2604 = .ok ())
    (haudBPrev : auditClaims clBPrev (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (haudBNext : auditClaims clBNext (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (v1 : ShdL1View GF shdP_K shdU1_L1Spec ks) : Cm → List Block.ZPart → shdP_K
  | .a =>
      let permA := stdAuditPerm 14 2280 111 clA haudA
      lookupClaimValQ 2504 14 280 clA (fun i => (blkU1AHViewOf v1 k).1.1.1 (permA.symm i))
  | .h =>
      let permH := hAuditPerm 14 2514 44 clH hLenH haudH
      lookupClaimValQ 2606 14 280 clH (hClaimVecOfViewQ clH hLenH permH (blkU1AHViewOf v1 k).1.2)
  | .inp =>
      let permB := stdAuditPerm 14 32 2 clBPrev haudBPrev
      lookupClaimValQ 38 14 280 clBPrev (fun i => (v1.2.1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1.1 (permB.symm i))
  | .out =>
      let permB := stdAuditPerm 14 32 2 clBNext haudBNext
      lookupClaimValQ 38 14 280 clBNext (fun i => (v1.2.1 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).1.1 (permB.symm i))

/-- Exact `blkU1Cs TA TH TB_prev TB_next cm z = blkU1CsFromView ... v1 cm z.parts` whenever `v1`'s
4 claim-vector views match `combAt` on `TA`, `TH`, `TB_prev`, `TB_next` and `z.parts` appears in the
corresponding audited claim list! -/
theorem blkU1Cs_eq_fromView {ks : ShdL1OpenK} (k : Fin 26)
    (TA TH TB_prev TB_next : Table)
    (hTA : TA.rows.length = 2504) (hTH : TH.rows.length = 2606)
    (hTBPrev : TB_prev.rows.length = 38) (hTBNext : TB_next.rows.length = 38)
    (clA clH clBPrev clBNext : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ 14) 2504 (List.range' 2280 222) none 2502 = .ok ())
    (hLenH : clH.length = 45)
    (haudH : auditClaims clH (2 ^ 14) 2606 (List.range' 2516 88) (some (2514, 2515)) 2604 = .ok ())
    (haudBPrev : auditClaims clBPrev (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (haudBNext : auditClaims clBNext (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (v1 : ShdL1View GF shdP_K shdU1_L1Spec ks)
    (hvecA : ∀ (i : Fin clA.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clA[i.val]) 2504 14).1 TA.rows t.val).toK shdP_U
        = (blkU1AHViewOf v1 k).1.1.1 ((stdAuditPerm 14 2280 111 clA haudA).symm i) (Sum.inl t))
    (hvecH : ∀ (i : Fin clH.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clH[i.val]) 2606 14).1 TH.rows t.val).toK shdP_U
        = hClaimVecOfViewQ clH hLenH (hAuditPerm 14 2514 44 clH hLenH haudH) (blkU1AHViewOf v1 k).1.2 i (Sum.inl t))
    (hvecBPrev : ∀ (i : Fin clBPrev.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clBPrev[i.val]) 38 14).1 TB_prev.rows t.val).toK shdP_U
        = (v1.2.1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1.1 ((stdAuditPerm 14 32 2 clBPrev haudBPrev).symm i) (Sum.inl t))
    (hvecBNext : ∀ (i : Fin clBNext.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clBNext[i.val]) 38 14).1 TB_next.rows t.val).toK shdP_U
        = (v1.2.1 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).1.1 ((stdAuditPerm 14 32 2 clBNext haudBNext).symm i) (Sum.inl t))
    (cm : Cm) (z : Block.ZClaim)
    (hmem : match cm with
      | .a => ∃ z' ∈ clA, z'.parts = z.parts
      | .h => ∃ z' ∈ clH, z'.parts = z.parts
      | .inp => ∃ z' ∈ clBPrev, z'.parts = z.parts
      | .out => ∃ z' ∈ clBNext, z'.parts = z.parts) :
    blkU1Cs TA TH TB_prev TB_next cm z
      = blkU1CsFromView k clA clH clBPrev clBNext haudA hLenH haudH haudBPrev haudBNext v1 cm z.parts := by
  cases cm with
  | a => exact lookupClaimValQ_eq_claimSem 2504 14 280 TA.rows hTA clA clA rfl _ hvecA z hmem
  | h => exact lookupClaimValQ_eq_claimSem 2606 14 280 TH.rows hTH clH clH rfl _ hvecH z hmem
  | inp => exact lookupClaimValQ_eq_claimSem 38 14 280 TB_prev.rows hTBPrev clBPrev clBPrev rfl _ hvecBPrev z hmem
  | out => exact lookupClaimValQ_eq_claimSem 38 14 280 TB_next.rows hTBNext clBNext clBNext rfl _ hvecBNext z hmem

/-- **W16R2 Block `SlotProof.terms` (`stgPrivVals`) as a pure function of `ShdL1View GF shdP_K shdU1_L1Spec ks`**:
expresses `stgPrivVals` (and hence `(blkU1SlotData ...).terms`) purely via `blkU1CsFromView`! -/
theorem blkU1_stgPrivVals_eq_fromView {ks : ShdL1OpenK} (P : BlockParams) (k : Fin 26)
    (TA TH TB_prev TB_next : Table)
    (hTA : TA.rows.length = 2504) (hTH : TH.rows.length = 2606)
    (hTBPrev : TB_prev.rows.length = 38) (hTBNext : TB_next.rows.length = 38)
    (clA clH clBPrev clBNext : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ 14) 2504 (List.range' 2280 222) none 2502 = .ok ())
    (hLenH : clH.length = 45)
    (haudH : auditClaims clH (2 ^ 14) 2606 (List.range' 2516 88) (some (2514, 2515)) 2604 = .ok ())
    (haudBPrev : auditClaims clBPrev (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (haudBNext : auditClaims clBNext (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (v1 : ShdL1View GF shdP_K shdU1_L1Spec ks)
    (hvecA : ∀ (i : Fin clA.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clA[i.val]) 2504 14).1 TA.rows t.val).toK shdP_U
        = (blkU1AHViewOf v1 k).1.1.1 ((stdAuditPerm 14 2280 111 clA haudA).symm i) (Sum.inl t))
    (hvecH : ∀ (i : Fin clH.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clH[i.val]) 2606 14).1 TH.rows t.val).toK shdP_U
        = hClaimVecOfViewQ clH hLenH (hAuditPerm 14 2514 44 clH hLenH haudH) (blkU1AHViewOf v1 k).1.2 i (Sum.inl t))
    (hvecBPrev : ∀ (i : Fin clBPrev.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clBPrev[i.val]) 38 14).1 TB_prev.rows t.val).toK shdP_U
        = (v1.2.1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1.1 ((stdAuditPerm 14 32 2 clBPrev haudBPrev).symm i) (Sum.inl t))
    (hvecBNext : ∀ (i : Fin clBNext.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clBNext[i.val]) 38 14).1 TB_next.rows t.val).toK shdP_U
        = (v1.2.1 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).1.1 ((stdAuditPerm 14 32 2 clBNext haudBNext).symm i) (Sum.inl t))
    (rho es : List Fp2) (tabs : List Tab)
    (hmem : ∀ p, Tab.priv p ∈ tabs →
      let z0 := Exec.Block.buildClaim P p (Exec.Block.claimPoint p rho)
        (Exec.Block.oneMinusProd es) (Exec.Block.maskCoef es p.extRound) Fp2.zero
      match p.cm with
      | .a => ∃ z' ∈ clA, z'.parts = z0.parts
      | .h => ∃ z' ∈ clH, z'.parts = z0.parts
      | .inp => ∃ z' ∈ clBPrev, z'.parts = z0.parts
      | .out => ∃ z' ∈ clBNext, z'.parts = z0.parts) :
    stgPrivVals shdP_U shdP_hbij P (blkU1Cs TA TH TB_prev TB_next) rho es tabs
      = stgPrivValsFromView P
          (blkU1CsFromView k clA clH clBPrev clBNext haudA hLenH haudH haudBPrev haudBNext v1)
          rho es tabs :=
  stgPrivVals_eq_fromView P (blkU1Cs TA TH TB_prev TB_next)
    (blkU1CsFromView k clA clH clBPrev clBNext haudA hLenH haudH haudBPrev haudBNext v1)
    rho es tabs fun p hp =>
      blkU1Cs_eq_fromView k TA TH TB_prev TB_next hTA hTH hTBPrev hTBNext
        clA clH clBPrev clBNext haudA hLenH haudH haudBPrev haudBNext v1
        hvecA hvecH hvecBPrev hvecBNext p.cm _ (hmem p hp)

/-- **W16R2 Block `blkU1SlotPolyK` at `vecK rhoFull` as a pure function of `ShdL1View GF shdP_K shdU1_L1Spec ks`**:
discharges `ShdSegL2Data.hterm` for all 26 W16R2 interior blocks! -/
theorem blkU1SlotPolyK_at_vecK_eq_fromView {ks : ShdL1OpenK} (P : BlockParams) (k : Fin 26)
    (TA TH TB_prev TB_next : Table)
    (hTA : TA.rows.length = 2504) (hTH : TH.rows.length = 2606)
    (hTBPrev : TB_prev.rows.length = 38) (hTBNext : TB_next.rows.length = 38)
    (clA clH clBPrev clBNext : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ 14) 2504 (List.range' 2280 222) none 2502 = .ok ())
    (hLenH : clH.length = 45)
    (haudH : auditClaims clH (2 ^ 14) 2606 (List.range' 2516 88) (some (2514, 2515)) 2604 = .ok ())
    (haudBPrev : auditClaims clBPrev (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (haudBNext : auditClaims clBNext (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (v1 : ShdL1View GF shdP_K shdU1_L1Spec ks)
    (hvecA : ∀ (i : Fin clA.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clA[i.val]) 2504 14).1 TA.rows t.val).toK shdP_U
        = (blkU1AHViewOf v1 k).1.1.1 ((stdAuditPerm 14 2280 111 clA haudA).symm i) (Sum.inl t))
    (hvecH : ∀ (i : Fin clH.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clH[i.val]) 2606 14).1 TH.rows t.val).toK shdP_U
        = hClaimVecOfViewQ clH hLenH (hAuditPerm 14 2514 44 clH hLenH haudH) (blkU1AHViewOf v1 k).1.2 i (Sum.inl t))
    (hvecBPrev : ∀ (i : Fin clBPrev.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clBPrev[i.val]) 38 14).1 TB_prev.rows t.val).toK shdP_U
        = (v1.2.1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1.1 ((stdAuditPerm 14 32 2 clBPrev haudBPrev).symm i) (Sum.inl t))
    (hvecBNext : ∀ (i : Fin clBNext.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clBNext[i.val]) 38 14).1 TB_next.rows t.val).toK shdP_U
        = (v1.2.1 ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).1.1 ((stdAuditPerm 14 32 2 clBNext haudBNext).symm i) (Sum.inl t))
    (s : ℕ) (df : SlotDef) (rhoFull : List Fp2)
    (hlen : rhoFull.length = slotN P s) (hcan : ∀ a ∈ rhoFull, a.Canon)
    (hmem : ∀ p, Tab.priv p ∈ df.tabs →
      let n := (Exec.Block.slotShape P s).1
      let rho := rhoFull.take n
      let es := rhoFull.drop n
      let z0 := Exec.Block.buildClaim P p (Exec.Block.claimPoint p rho)
        (Exec.Block.oneMinusProd es) (Exec.Block.maskCoef es p.extRound) Fp2.zero
      match p.cm with
      | .a => ∃ z' ∈ clA, z'.parts = z0.parts
      | .h => ∃ z' ∈ clH, z'.parts = z0.parts
      | .inp => ∃ z' ∈ clBPrev, z'.parts = z0.parts
      | .out => ∃ z' ∈ clBNext, z'.parts = z0.parts) :
    blkU1SlotPolyK P (blkU1Cs TA TH TB_prev TB_next) s df (vecK shdP_U (slotN P s) rhoFull)
      = blkSlotPolyFromView P
          (blkU1CsFromView k clA clH clBPrev clBNext haudA hLenH haudH haudBPrev haudBNext v1)
          s df rhoFull :=
  blkSlotPolyK_at_vecK_eq_fromView P (blkU1Cs TA TH TB_prev TB_next)
    (blkU1CsFromView k clA clH clBPrev clBNext haudA hLenH haudH haudBPrev haudBNext v1)
    s df rhoFull hlen hcan fun p hp =>
      blkU1Cs_eq_fromView k TA TH TB_prev TB_next hTA hTH hTBPrev hTBNext
        clA clH clBPrev clBNext haudA hLenH haudH haudBPrev haudBNext v1
        hvecA hvecH hvecBPrev hvecBNext p.cm _ (hmem p hp)

/-! ### 4b. W16R2 Stage IN-C (`A_0, H_0, TE` at `Q = 256` via `lookupClaimVal`, `B_0` at `Q = 280` via `lookupClaimValQ`) -/

/-- Pure `ShdL1View GF shdP_K shdU1_L1Spec ks` 4-commitment claim-value lookup for W16R2 Stage IN-C:
bridges `B_0` at `Q = 280` via `lookupClaimValQ` alongside `A_0`/`H_0`/`TE` at `Q = 256` via `lookupClaimVal`. -/
noncomputable def incU1CsFromView {ks : ShdL1OpenK}
    (clA clH : List Block.ZClaim) (c0 : Block.ZClaim) (clB0 : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ())
    (hLenH : clH.length = 4)
    (haudH : auditClaims clH (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (haudB0 : auditClaims clB0 (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (v1 : ShdL1View GF shdP_K shdU1_L1Spec ks) : Cm → List Block.ZPart → shdP_K
  | .a =>
      let permA := stdAuditPerm 12 33 3 clA haudA
      lookupClaimVal 41 12 clA (fun i => (v1.2.2 ⟨0, by decide⟩).1.1.1 (permA.symm i))
  | .h =>
      let permH := hAuditPerm 12 66 3 clH hLenH haudH
      lookupClaimVal 76 12 clH (hClaimVecOfView clH hLenH permH (v1.2.2 ⟨0, by decide⟩).1.2)
  | .inp =>
      lookupClaimVal 6 8 [c0] (fun _ => v1.1.1.1 ⟨0, by decide⟩)
  | .out =>
      let permB := stdAuditPerm 14 32 2 clB0 haudB0
      lookupClaimValQ 38 14 280 clB0 (fun i => (v1.2.1 ⟨0, by decide⟩).1.1 (permB.symm i))

theorem incU1Cs_eq_fromView {ks : ShdL1OpenK}
    (TA TH TE TB0 : Table)
    (hTA : TA.rows.length = 41) (hTH : TH.rows.length = 76)
    (hTE : TE.rows.length = 6) (hTB0 : TB0.rows.length = 38)
    (clA clH : List Block.ZClaim) (c0 : Block.ZClaim) (clB0 : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ())
    (hLenH : clH.length = 4)
    (haudH : auditClaims clH (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (haudB0 : auditClaims clB0 (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (v1 : ShdL1View GF shdP_K shdU1_L1Spec ks)
    (hvecA : ∀ (i : Fin clA.length) (t : Fin (2 ^ 12)),
      (combAt (claimWeights (toZClaim clA[i.val]) 41 12).1 TA.rows t.val).toK shdP_U
        = (v1.2.2 ⟨0, by decide⟩).1.1.1 ((stdAuditPerm 12 33 3 clA haudA).symm i) (Sum.inl t))
    (hvecH : ∀ (i : Fin clH.length) (t : Fin (2 ^ 12)),
      (combAt (claimWeights (toZClaim clH[i.val]) 76 12).1 TH.rows t.val).toK shdP_U
        = hClaimVecOfView clH hLenH (hAuditPerm 12 66 3 clH hLenH haudH) (v1.2.2 ⟨0, by decide⟩).1.2 i (Sum.inl t))
    (hvecE : ∀ (t : Fin (2 ^ 8)),
      (combAt (claimWeights (toZClaim c0) 6 8).1 TE.rows t.val).toK shdP_U
        = v1.1.1.1 ⟨0, by decide⟩ (Sum.inl t))
    (hvecB0 : ∀ (i : Fin clB0.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clB0[i.val]) 38 14).1 TB0.rows t.val).toK shdP_U
        = (v1.2.1 ⟨0, by decide⟩).1.1 ((stdAuditPerm 14 32 2 clB0 haudB0).symm i) (Sum.inl t))
    (cm : Cm) (z : Block.ZClaim)
    (hmem : match cm with
      | .a => ∃ z' ∈ clA, z'.parts = z.parts
      | .h => ∃ z' ∈ clH, z'.parts = z.parts
      | .inp => ∃ z' ∈ [c0], z'.parts = z.parts
      | .out => ∃ z' ∈ clB0, z'.parts = z.parts) :
    incCs TA TH TE TB0 cm z
      = incU1CsFromView clA clH c0 clB0 haudA hLenH haudH haudB0 v1 cm z.parts := by
  cases cm with
  | a => exact lookupClaimVal_eq_claimSem 41 12 TA.rows hTA clA clA rfl _ hvecA z hmem
  | h => exact lookupClaimVal_eq_claimSem 76 12 TH.rows hTH clH clH rfl _ hvecH z hmem
  | inp =>
    unfold incU1CsFromView
    refine lookupClaimVal_eq_claimSem 6 8 TE.rows hTE [c0] [c0] rfl
      (fun _ => v1.1.1.1 ⟨0, by decide⟩) (fun i t => ?_) z hmem
    have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    simp only [hi0, List.getElem_cons_zero]
    exact hvecE t
  | out => exact lookupClaimValQ_eq_claimSem 38 14 280 TB0.rows hTB0 clB0 clB0 rfl _ hvecB0 z hmem

/-- **W16R2 Stage IN-C `SlotProof.terms` (`stgPrivVals`) as a pure function of `ShdL1View GF shdP_K shdU1_L1Spec ks`**. -/
theorem incU1_stgPrivVals_eq_fromView {ks : ShdL1OpenK} (P : BlockParams) (elog : ℕ → ℕ) (s : ℕ)
    (TA TH TE TB0 : Table)
    (hTA : TA.rows.length = 41) (hTH : TH.rows.length = 76)
    (hTE : TE.rows.length = 6) (hTB0 : TB0.rows.length = 38)
    (clA clH : List Block.ZClaim) (c0 : Block.ZClaim) (clB0 : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ())
    (hLenH : clH.length = 4)
    (haudH : auditClaims clH (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (haudB0 : auditClaims clB0 (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (v1 : ShdL1View GF shdP_K shdU1_L1Spec ks)
    (hvecA : ∀ (i : Fin clA.length) (t : Fin (2 ^ 12)),
      (combAt (claimWeights (toZClaim clA[i.val]) 41 12).1 TA.rows t.val).toK shdP_U
        = (v1.2.2 ⟨0, by decide⟩).1.1.1 ((stdAuditPerm 12 33 3 clA haudA).symm i) (Sum.inl t))
    (hvecH : ∀ (i : Fin clH.length) (t : Fin (2 ^ 12)),
      (combAt (claimWeights (toZClaim clH[i.val]) 76 12).1 TH.rows t.val).toK shdP_U
        = hClaimVecOfView clH hLenH (hAuditPerm 12 66 3 clH hLenH haudH) (v1.2.2 ⟨0, by decide⟩).1.2 i (Sum.inl t))
    (hvecE : ∀ (t : Fin (2 ^ 8)),
      (combAt (claimWeights (toZClaim c0) 6 8).1 TE.rows t.val).toK shdP_U
        = v1.1.1.1 ⟨0, by decide⟩ (Sum.inl t))
    (hvecB0 : ∀ (i : Fin clB0.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clB0[i.val]) 38 14).1 TB0.rows t.val).toK shdP_U
        = (v1.2.1 ⟨0, by decide⟩).1.1 ((stdAuditPerm 14 32 2 clB0 haudB0).symm i) (Sum.inl t))
    (rho es : List Fp2) (tabs : List Tab)
    (hmem : ∀ p, Tab.priv p ∈ tabs →
      let z0 := Exec.Block.buildClaim (atLog P (elog s)) p (Exec.Block.claimPoint p rho)
        (Exec.Block.oneMinusProd es) (Exec.Block.maskCoef es p.extRound) Fp2.zero
      match p.cm with
      | .a => ∃ z' ∈ clA, z'.parts = z0.parts
      | .h => ∃ z' ∈ clH, z'.parts = z0.parts
      | .inp => ∃ z' ∈ [c0], z'.parts = z0.parts
      | .out => ∃ z' ∈ clB0, z'.parts = z0.parts) :
    stgPrivVals shdP_U shdP_hbij (atLog P (elog s)) (incCs TA TH TE TB0) rho es tabs
      = stgPrivValsFromView (atLog P (elog s))
          (incU1CsFromView clA clH c0 clB0 haudA hLenH haudH haudB0 v1)
          rho es tabs :=
  stgPrivVals_eq_fromView (atLog P (elog s)) (incCs TA TH TE TB0)
    (incU1CsFromView clA clH c0 clB0 haudA hLenH haudH haudB0 v1)
    rho es tabs fun p hp =>
      incU1Cs_eq_fromView TA TH TE TB0 hTA hTH hTE hTB0 clA clH c0 clB0 haudA hLenH haudH haudB0
        v1 hvecA hvecH hvecE hvecB0 p.cm _ (hmem p hp)

/-- **W16R2 Stage IN-C `slotPolyK` at `vecK rhoFull` as a pure function of `ShdL1View GF shdP_K shdU1_L1Spec ks`**. -/
theorem incU1SlotPolyK_at_vecK_eq_fromView {ks : ShdL1OpenK} (P : BlockParams) (elog : ℕ → ℕ)
    (TA TH TE TB0 : Table)
    (hTA : TA.rows.length = 41) (hTH : TH.rows.length = 76)
    (hTE : TE.rows.length = 6) (hTB0 : TB0.rows.length = 38)
    (clA clH : List Block.ZClaim) (c0 : Block.ZClaim) (clB0 : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ())
    (hLenH : clH.length = 4)
    (haudH : auditClaims clH (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (haudB0 : auditClaims clB0 (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (v1 : ShdL1View GF shdP_K shdU1_L1Spec ks)
    (hvecA : ∀ (i : Fin clA.length) (t : Fin (2 ^ 12)),
      (combAt (claimWeights (toZClaim clA[i.val]) 41 12).1 TA.rows t.val).toK shdP_U
        = (v1.2.2 ⟨0, by decide⟩).1.1.1 ((stdAuditPerm 12 33 3 clA haudA).symm i) (Sum.inl t))
    (hvecH : ∀ (i : Fin clH.length) (t : Fin (2 ^ 12)),
      (combAt (claimWeights (toZClaim clH[i.val]) 76 12).1 TH.rows t.val).toK shdP_U
        = hClaimVecOfView clH hLenH (hAuditPerm 12 66 3 clH hLenH haudH) (v1.2.2 ⟨0, by decide⟩).1.2 i (Sum.inl t))
    (hvecE : ∀ (t : Fin (2 ^ 8)),
      (combAt (claimWeights (toZClaim c0) 6 8).1 TE.rows t.val).toK shdP_U
        = v1.1.1.1 ⟨0, by decide⟩ (Sum.inl t))
    (hvecB0 : ∀ (i : Fin clB0.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clB0[i.val]) 38 14).1 TB0.rows t.val).toK shdP_U
        = (v1.2.1 ⟨0, by decide⟩).1.1 ((stdAuditPerm 14 32 2 clB0 haudB0).symm i) (Sum.inl t))
    (s : ℕ) (df : SlotDef) (rhoFull : List Fp2)
    (hlen : rhoFull.length = slotN P s) (hcan : ∀ a ∈ rhoFull, a.Canon)
    (hmem : ∀ p, Tab.priv p ∈ df.tabs →
      let n := (Exec.Block.slotShape P s).1
      let rho := rhoFull.take n
      let es := rhoFull.drop n
      let z0 := Exec.Block.buildClaim (atLog P (elog s)) p (Exec.Block.claimPoint p rho)
        (Exec.Block.oneMinusProd es) (Exec.Block.maskCoef es p.extRound) Fp2.zero
      match p.cm with
      | .a => ∃ z' ∈ clA, z'.parts = z0.parts
      | .h => ∃ z' ∈ clH, z'.parts = z0.parts
      | .inp => ∃ z' ∈ [c0], z'.parts = z0.parts
      | .out => ∃ z' ∈ clB0, z'.parts = z0.parts) :
    slotPolyK P elog (incCs TA TH TE TB0) s df (vecK shdP_U (slotN P s) rhoFull)
      = slotPolyFromView P elog
          (incU1CsFromView clA clH c0 clB0 haudA hLenH haudH haudB0 v1)
          s df rhoFull :=
  slotPolyK_at_vecK_eq_fromView P elog (incCs TA TH TE TB0)
    (incU1CsFromView clA clH c0 clB0 haudA hLenH haudH haudB0 v1)
    s df rhoFull hlen hcan fun p hp =>
      incU1Cs_eq_fromView TA TH TE TB0 hTA hTH hTE hTB0 clA clH c0 clB0 haudA hLenH haudH haudB0
        v1 hvecA hvecH hvecE hvecB0 p.cm _ (hmem p hp)

/-! ### 4c. W16R2 Stage OUT-C (`A_27, H_27` at `Q = 256` via `lookupClaimVal`, `B_26` at `Q = 280` via `lookupClaimValQ`) -/

/-- Pure `ShdL1View GF shdP_K shdU1_L1Spec ks` 4-commitment claim-value lookup for W16R2 Stage OUT-C:
bridges `B_26` at `Q = 280` via `lookupClaimValQ` alongside `A_27`/`H_27` at `Q = 256` via `lookupClaimVal`. -/
noncomputable def outcU1CsFromView {ks : ShdL1OpenK}
    (clA clH clB26 : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (hLenH : clH.length = 10)
    (haudH : auditClaims clH (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (haudB26 : auditClaims clB26 (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (v1 : ShdL1View GF shdP_K shdU1_L1Spec ks) : Cm → List Block.ZPart → shdP_K
  | .a =>
      let permA := stdAuditPerm 12 16 29 clA haudA
      lookupClaimVal 76 12 clA (fun i => (v1.2.2 ⟨27, by decide⟩).1.1.1 (permA.symm i))
  | .h =>
      let permH := hAuditPerm 12 16 9 clH hLenH haudH
      lookupClaimVal 38 12 clH (hClaimVecOfView clH hLenH permH (v1.2.2 ⟨27, by decide⟩).1.2)
  | .inp =>
      let permB := stdAuditPerm 14 32 2 clB26 haudB26
      lookupClaimValQ 38 14 280 clB26 (fun i => (v1.2.1 ⟨26, by decide⟩).1.1 (permB.symm i))
  | .out => fun _ => 0

theorem outcU1Cs_eq_fromView {ks : ShdL1OpenK}
    (TA TH TB26 : Table)
    (hTA : TA.rows.length = 76) (hTH : TH.rows.length = 38) (hTB26 : TB26.rows.length = 38)
    (clA clH clB26 : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (hLenH : clH.length = 10)
    (haudH : auditClaims clH (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (haudB26 : auditClaims clB26 (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (v1 : ShdL1View GF shdP_K shdU1_L1Spec ks)
    (hvecA : ∀ (i : Fin clA.length) (t : Fin (2 ^ 12)),
      (combAt (claimWeights (toZClaim clA[i.val]) 76 12).1 TA.rows t.val).toK shdP_U
        = (v1.2.2 ⟨27, by decide⟩).1.1.1 ((stdAuditPerm 12 16 29 clA haudA).symm i) (Sum.inl t))
    (hvecH : ∀ (i : Fin clH.length) (t : Fin (2 ^ 12)),
      (combAt (claimWeights (toZClaim clH[i.val]) 38 12).1 TH.rows t.val).toK shdP_U
        = hClaimVecOfView clH hLenH (hAuditPerm 12 16 9 clH hLenH haudH) (v1.2.2 ⟨27, by decide⟩).1.2 i (Sum.inl t))
    (hvecB26 : ∀ (i : Fin clB26.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clB26[i.val]) 38 14).1 TB26.rows t.val).toK shdP_U
        = (v1.2.1 ⟨26, by decide⟩).1.1 ((stdAuditPerm 14 32 2 clB26 haudB26).symm i) (Sum.inl t))
    (cm : Cm) (z : Block.ZClaim)
    (hmem : match cm with
      | .a => ∃ z' ∈ clA, z'.parts = z.parts
      | .h => ∃ z' ∈ clH, z'.parts = z.parts
      | .inp => ∃ z' ∈ clB26, z'.parts = z.parts
      | .out => True) :
    outcCs TA TH TB26 cm z
      = outcU1CsFromView clA clH clB26 haudA hLenH haudH haudB26 v1 cm z.parts := by
  cases cm with
  | a => exact lookupClaimVal_eq_claimSem 76 12 TA.rows hTA clA clA rfl _ hvecA z hmem
  | h => exact lookupClaimVal_eq_claimSem 38 12 TH.rows hTH clH clH rfl _ hvecH z hmem
  | inp => exact lookupClaimValQ_eq_claimSem 38 14 280 TB26.rows hTB26 clB26 clB26 rfl _ hvecB26 z hmem
  | out => rfl

/-- **W16R2 Stage OUT-C `SlotProof.terms` (`stgPrivVals`) as a pure function of `ShdL1View GF shdP_K shdU1_L1Spec ks`**. -/
theorem outcU1_stgPrivVals_eq_fromView {ks : ShdL1OpenK} (P : BlockParams)
    (TA TH TB26 : Table)
    (hTA : TA.rows.length = 76) (hTH : TH.rows.length = 38) (hTB26 : TB26.rows.length = 38)
    (clA clH clB26 : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (hLenH : clH.length = 10)
    (haudH : auditClaims clH (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (haudB26 : auditClaims clB26 (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (v1 : ShdL1View GF shdP_K shdU1_L1Spec ks)
    (hvecA : ∀ (i : Fin clA.length) (t : Fin (2 ^ 12)),
      (combAt (claimWeights (toZClaim clA[i.val]) 76 12).1 TA.rows t.val).toK shdP_U
        = (v1.2.2 ⟨27, by decide⟩).1.1.1 ((stdAuditPerm 12 16 29 clA haudA).symm i) (Sum.inl t))
    (hvecH : ∀ (i : Fin clH.length) (t : Fin (2 ^ 12)),
      (combAt (claimWeights (toZClaim clH[i.val]) 38 12).1 TH.rows t.val).toK shdP_U
        = hClaimVecOfView clH hLenH (hAuditPerm 12 16 9 clH hLenH haudH) (v1.2.2 ⟨27, by decide⟩).1.2 i (Sum.inl t))
    (hvecB26 : ∀ (i : Fin clB26.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clB26[i.val]) 38 14).1 TB26.rows t.val).toK shdP_U
        = (v1.2.1 ⟨26, by decide⟩).1.1 ((stdAuditPerm 14 32 2 clB26 haudB26).symm i) (Sum.inl t))
    (rho es : List Fp2) (tabs : List Tab)
    (hmem : ∀ p, Tab.priv p ∈ tabs →
      let z0 := Exec.Block.buildClaim P p (Exec.Block.claimPoint p rho)
        (Exec.Block.oneMinusProd es) (Exec.Block.maskCoef es p.extRound) Fp2.zero
      match p.cm with
      | .a => ∃ z' ∈ clA, z'.parts = z0.parts
      | .h => ∃ z' ∈ clH, z'.parts = z0.parts
      | .inp => ∃ z' ∈ clB26, z'.parts = z0.parts
      | .out => True) :
    stgPrivVals shdP_U shdP_hbij P (outcCs TA TH TB26) rho es tabs
      = stgPrivValsFromView P
          (outcU1CsFromView clA clH clB26 haudA hLenH haudH haudB26 v1)
          rho es tabs :=
  stgPrivVals_eq_fromView P (outcCs TA TH TB26)
    (outcU1CsFromView clA clH clB26 haudA hLenH haudH haudB26 v1)
    rho es tabs fun p hp =>
      outcU1Cs_eq_fromView TA TH TB26 hTA hTH hTB26 clA clH clB26 haudA hLenH haudH haudB26
        v1 hvecA hvecH hvecB26 p.cm _ (hmem p hp)

/-- **W16R2 Stage OUT-C `slotPolyK` at `vecK rhoFull` as a pure function of `ShdL1View GF shdP_K shdU1_L1Spec ks`**. -/
theorem outcU1SlotPolyK_at_vecK_eq_fromView {ks : ShdL1OpenK} (P : BlockParams)
    (TA TH TB26 : Table)
    (hTA : TA.rows.length = 76) (hTH : TH.rows.length = 38) (hTB26 : TB26.rows.length = 38)
    (clA clH clB26 : List Block.ZClaim)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (hLenH : clH.length = 10)
    (haudH : auditClaims clH (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (haudB26 : auditClaims clB26 (2 ^ 14) 38 (List.range' 32 4) none 36 = .ok ())
    (v1 : ShdL1View GF shdP_K shdU1_L1Spec ks)
    (hvecA : ∀ (i : Fin clA.length) (t : Fin (2 ^ 12)),
      (combAt (claimWeights (toZClaim clA[i.val]) 76 12).1 TA.rows t.val).toK shdP_U
        = (v1.2.2 ⟨27, by decide⟩).1.1.1 ((stdAuditPerm 12 16 29 clA haudA).symm i) (Sum.inl t))
    (hvecH : ∀ (i : Fin clH.length) (t : Fin (2 ^ 12)),
      (combAt (claimWeights (toZClaim clH[i.val]) 38 12).1 TH.rows t.val).toK shdP_U
        = hClaimVecOfView clH hLenH (hAuditPerm 12 16 9 clH hLenH haudH) (v1.2.2 ⟨27, by decide⟩).1.2 i (Sum.inl t))
    (hvecB26 : ∀ (i : Fin clB26.length) (t : Fin (2 ^ 14)),
      (combAt (claimWeights (toZClaim clB26[i.val]) 38 14).1 TB26.rows t.val).toK shdP_U
        = (v1.2.1 ⟨26, by decide⟩).1.1 ((stdAuditPerm 14 32 2 clB26 haudB26).symm i) (Sum.inl t))
    (s : ℕ) (df : SlotDef) (rhoFull : List Fp2)
    (hlen : rhoFull.length = slotN P s) (hcan : ∀ a ∈ rhoFull, a.Canon)
    (hmem : ∀ p, Tab.priv p ∈ df.tabs →
      let n := (Exec.Block.slotShape P s).1
      let rho := rhoFull.take n
      let es := rhoFull.drop n
      let z0 := Exec.Block.buildClaim (atLog P 14) p (Exec.Block.claimPoint p rho)
        (Exec.Block.oneMinusProd es) (Exec.Block.maskCoef es p.extRound) Fp2.zero
      match p.cm with
      | .a => ∃ z' ∈ clA, z'.parts = z0.parts
      | .h => ∃ z' ∈ clH, z'.parts = z0.parts
      | .inp => ∃ z' ∈ clB26, z'.parts = z0.parts
      | .out => True) :
    slotPolyK P (fun _ => 14) (outcCs TA TH TB26) s df (vecK shdP_U (slotN P s) rhoFull)
      = slotPolyFromView P (fun _ => 14)
          (outcU1CsFromView clA clH clB26 haudA hLenH haudH haudB26 v1)
          s df rhoFull :=
  slotPolyK_at_vecK_eq_fromView P (fun _ => 14) (outcCs TA TH TB26)
    (outcU1CsFromView clA clH clB26 haudA hLenH haudH haudB26 v1)
    s df rhoFull hlen hcan fun p hp =>
      outcU1Cs_eq_fromView TA TH TB26 hTA hTH hTB26 clA clH clB26 haudA hLenH haudH haudB26
        v1 hvecA hvecH hvecB26 p.cm _ (hmem p hp)

end U1ViewLookup

end ZK60.HonestShieldU1
