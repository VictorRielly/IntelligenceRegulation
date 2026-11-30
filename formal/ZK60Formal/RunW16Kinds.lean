/-
D63 Item 6, Wave 1A: **W16R2 opening geometry, run kinds, kinds data validity, 11-kind budget, and boundary/block PCS
contracts** for the W16R2 Shieldstral `export_u1` 28-segment run-level soundness proof.

This file provides the W16R2 (`N = 2^15`, `lc = 14`, `Q = 280`, `e = 8052`, `mI = 70`, `opA ≤ 2^-111`,
`opB ≤ 2^-113`) twins of the R13 run-level building blocks without modifying any existing file:

* **`ZK60.Exec.Link`**: `ogW16`, `ogW16_radius`, `bin_radius_w16`, `OGeo.OkW`, `ogW16_okW`, `ogStage_okW`, `ogEp_okW`;
* **`ZK60.ProtocolClassify`**:
  - `RtOpen.ValidW`, `RtOpen.opA_rbrW`, `RtOpen.opB_rbrW`, `RtOpen.opA_epsW`, `RtKPart.ofOpAW`, `RtKPart.ofOpBW`;
  - `RtKData.ValidW`, `rtKslW`, `rtKMW`, `rtKAW`, `rtKBW`, `rtKR0W`, `rtKR1W`, `rtKH0W`, `rtKH1W`, `rtKLUW`,
    `rtK_formsW`, `rtK_chainW`, `rtKoW`, `rtKoW_mem`;
  - `RkGeo.OkW`, `rkW16`, `rkAt_okW`, `rkW16_okW`, `rkW16_lc`, `rkOpen_validW`, `ebOpen_validW`,
    `RkPart.OkW`, `rkData_validW`, `ebData_validW`;
  - `nine_lin_w16u1`, `eb_bud_w16u1` (`55,828,314 ≤ 2^26 = 67,108,864`);
  - `rcPcsAt_w16`, `rcOutcAt_pX_bndW`, `cbBndOpenW`, `cbBndPcsW`, `cbBndPcsW_at`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.RunEpBOpen
import ZK60Formal.RunCloseBPcs

set_option autoImplicit false

namespace ZK60.Exec.Link

open ZK60.Sound
open ZK60.Exec
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## W16R2 opening geometry -/

/-- **The block/boundary code geometry at W16R2**: codewords of `2^15`, `2^14` message columns, `280` queries and pads,
unique-decoding radius `8052`, `70` index squeezes (`(280 + 3) / 4 = 70`). -/
def ogW16 : OGeo := ⟨15, 14, 280, 8052, 70, by norm_num⟩

/-- **W16R2's unique-decoding radius**: `2·8052 + (2^14 + 280) = 2^15` exactly. -/
theorem ogW16_radius : 2 * ogW16.e + (2 ^ ogW16.lc + ogW16.Q) = 2 ^ ogW16.h := by
  show 2 * 8052 + (2 ^ 14 + 280) = 2 ^ 15
  norm_num

/-- **W16R2's strict unique-decoding radius inequality**: `2·8052 < 2^15 - (2^14 + 280 - 1)`. -/
theorem bin_radius_w16 : 2 * 8052 < 2 ^ 15 - (2 ^ 14 + 280 - 1) := by norm_num

/-- **W16R2 opening geometry numeric side conditions**: `h ≤ 15`, at least one query, unique-decoding radius
(`2e + (2^lc + Q) ≤ 2^h`), column round within `2^-113`, and `(Q + 3) / 4 = mI`. -/
structure OGeo.OkW (g : OGeo) : Prop where
  hh : g.h ≤ 15
  hQ0 : 0 < g.Q
  he : 2 * g.e + (2 ^ g.lc + g.Q) ≤ 2 ^ g.h
  hεB : (((Fintype.card (Fin (2 ^ g.h)) - (g.e + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin (2 ^ g.h))) ^ g.Q * 1
    ≤ (2⁻¹ : ℝ≥0∞) ^ 113
  hm : (g.Q + 3) / 4 = g.mI

/-- **W16R2's block/boundary geometry meets `OGeo.OkW`** (`h = 15`, radius `8052`, column round `≤ 2^-113`). -/
theorem ogW16_okW : ogW16.OkW := by
  have h1 : ogW16.h = 15 := rfl
  have h3 : ogW16.Q = 280 := rfl
  have h4 : ogW16.e = 8052 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show 15 ≤ 15
    exact le_rfl
  · show 0 < 280
    norm_num
  · show 2 * 8052 + (2 ^ 14 + 280) ≤ 2 ^ 15
    norm_num
  · rw [h1, h3, h4]
    exact opB_eps_w16r2
  · show (280 + 3) / 4 = 70
    norm_num

/-- **The stage geometry meets `OGeo.OkW`** (`h = 14 ≤ 15`, column round `≤ 2^-169 ≤ 2^-113`). -/
theorem ogStage_okW : ogStage.OkW := by
  have h1 : ogStage.h = 14 := rfl
  have h3 : ogStage.Q = 256 := rfl
  have h4 : ogStage.e = 6016 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show 14 ≤ 15
    norm_num
  · show 0 < 256
    norm_num
  · show 2 * 6016 + (2 ^ 12 + 256) ≤ 2 ^ 14
    norm_num
  · rw [h1, h3, h4]
    exact opB_eps_stage.trans (og_inv_two_pow_le (by norm_num))
  · show (256 + 3) / 4 = 64
    norm_num

/-- **The input endpoint geometry meets `OGeo.OkW`** (`h = 11 ≤ 15`, column round `≤ 2^-173 ≤ 2^-113`). -/
theorem ogEp_okW : ogEp.OkW := by
  have h1 : ogEp.h = 11 := rfl
  have h3 : ogEp.Q = 256 := rfl
  have h4 : ogEp.e = 768 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show 11 ≤ 15
    norm_num
  · show 0 < 256
    norm_num
  · show 2 * 768 + (2 ^ 8 + 256) ≤ 2 ^ 11
    norm_num
  · rw [h1, h3, h4]
    exact opB_eps_ep.trans (og_inv_two_pow_le (by norm_num))
  · show (256 + 3) / 4 = 64
    norm_num

end ZK60.Exec.Link

namespace ZK60.ProtocolClassify

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.Exec.StageV
open ZK60.Circuit (gP GF)

/-! ## W16R2 opening validity and opening kind parts -/

section OpenW

variable {K : Type} [Field K] [Algebra GF K] {Lq : ℕ}
variable [Fintype K] [DecidableEq K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **W16R2 opening side conditions**: `h ≤ 15`, at least one query, unique-decoding radius
(`2e + (2^lc + Q) ≤ 2^h`), a batching run of at most `2^61` squeezes, the column round within `2^-113`, and an
extracted matrix that reads the log through cuts. -/
structure RtOpen.ValidW (o : RtOpen K Lq) (absOf : QB Lq → Option (List UInt8)) : Prop where
  hh : o.h ≤ 15
  hQ0 : 0 < o.Q
  he : 2 * o.e + (2 ^ o.lc + o.Q) ≤ 2 ^ o.h
  hw : o.nC + o.rows ≤ 2 ^ 61
  hεB : (((Fintype.card (Fin (2 ^ o.h)) - (o.e + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin (2 ^ o.h))) ^ o.Q * 1
    ≤ (2⁻¹ : ℝ≥0∞) ^ 113
  hcut : CutReads absOf o.Ux

/-- **`opA` is round-by-round sound under `RtOpen.ValidW`.** -/
theorem RtOpen.opA_rbrW (o : RtOpen K Lq) (absOf : QB Lq → Option (List UInt8)) (hv : o.ValidW absOf) (aO : ℕ)
    (P : List (QB Lq × Dig)) :
    RbrWide (o.opA U hbij aO P).R.n (o.opA U hbij aO P).R.w (o.opA U hbij aO P).St (o.opA U hbij aO P).ε := by
  have h1 := hv.hh
  have h2 := hv.hQ0
  have h3 := hv.he
  have hpts := ptsG_injective (K := K) o.h (by omega)
  have hs := og_side (n := 2 ^ o.lc) h2 h3
  have hd := encLin_minDist (Q := o.Q) (ptsG (K := K) o.h) hpts (RWL o.lc) (Nat.two_pow_pos o.lc)
  have hca := encLin_caOn (Q := o.Q) (e := o.e) (ptsG (K := K) o.h) hpts (RWL o.lc) (Nat.two_pow_pos o.lc)
    hs.2.1
  exact opACSub_rbr (encGL (K := K) o.lc o.h o.Q) hd hs.1 hs.2.2.2 hca o.cl (o.Ux P) dg0 (o.nC + o.rows)
    (lrCode gP (Equiv.ofBijective _ hbij) (finSumFinEquiv.symm : Fin (o.nC + o.rows) ≃ Fin o.nC ⊕ Fin o.rows)) _
    (lrCode_prob_le gP (Equiv.ofBijective _ hbij) _) aO

omit [Fintype K] in
/-- **`opB` is round-by-round sound under `RtOpen.ValidW`.** -/
theorem RtOpen.opB_rbrW (W : UInt64 → ℕ) (o : RtOpen K Lq) (absOf : QB Lq → Option (List UInt8)) (hv : o.ValidW absOf)
    (aO aB : ℕ) (P : List (QB Lq × Dig)) :
    RbrWide (o.opB U hbij W aO aB P).R.n (o.opB U hbij W aO aB P).R.w (o.opB U hbij W aO aB P).St
      (o.opB U hbij W aO aB P).ε := by
  have h1 := hv.hh
  have h2 := hv.hQ0
  have h3 := hv.he
  have hpts := ptsG_injective (K := K) o.h (by omega)
  have hs := og_side (n := 2 ^ o.lc) h2 h3
  have hd := encLin_minDist (Q := o.Q) (ptsG (K := K) o.h) hpts (RWL o.lc) (Nat.two_pow_pos o.lc)
  exact opBCSub_rbr W aO (o.nC + o.rows) (encGL (K := K) o.lc o.h o.Q)
    (encGL_injective o.lc o.h o.Q (by omega) hs.2.2.1) hd
    hs.1 o.cl (o.Ux P) (vRd U (2 ^ o.lc + o.Q) o.vpos) dg0
    (lrCode gP (Equiv.ofBijective _ hbij) (finSumFinEquiv.symm : Fin (o.nC + o.rows) ≃ Fin o.nC ⊕ Fin o.rows)) o.mI
    (idxCode o.h o.hQm) 1 (idxCode_prob_le (by omega) o.hQm) Block.labPcsProx (proxDec U (2 ^ o.lc + o.Q)) aB

omit [Field K] [Algebra GF K] [DecidableEq K] in
/-- **`opA`'s error is within `2^-111`** for `h ≤ 15` (`opA_eps_w16r2`: `|K| = p²`, at most `2^61` batching
squeezes). -/
theorem RtOpen.opA_epsW (o : RtOpen K Lq) (hK : Fintype.card K = gP ^ 2) (hh : o.h ≤ 15)
    (hw : o.nC + o.rows ≤ 2 ^ 61) :
    ((2 ^ o.h : ℕ) : ℝ≥0∞) / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ (2 * (o.nC + o.rows))
      ≤ (2⁻¹ : ℝ≥0∞) ^ 111 :=
  le_trans (mul_le_mul' (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) hh)) _)
    le_rfl) (opA_eps_w16r2 gP (by norm_num [gP]) (by norm_num [gP]) hK hw)

/-- **A part's openings, first halves (W16R2)**: one round each, error `≤ 2^-111`. -/
noncomputable def RtKPart.ofOpAW (absOf : QB Lq → Option (List UInt8)) (W : UInt64 → ℕ) (lo hi : ℕ)
    (l : List (RtOpen K Lq × ℕ × ℕ)) (hK : Fintype.card K = gP ^ 2)
    (hl : ∀ x ∈ l, x.1.ValidW absOf ∧ lo ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧ x.2.2 ≤ hi)
    (hord : l.Pairwise (fun x y => x.2.1 ≤ y.2.1)) :
    RtKPart Lq absOf W ((2⁻¹ : ℝ≥0∞) ^ 111) (((1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 111) lo hi :=
  RtKPart.ofMap Lq absOf W _ _ lo hi l (fun x P => x.1.opA U hbij x.2.1 P)
    (fun x hx _ => ⟨(hl x hx).2.1, (hl x hx).2.2.1.trans (hl x hx).2.2.2⟩) (fun _ => hord)
    (fun x hx P => x.1.opA_rbrW U hbij absOf (hl x hx).1 x.2.1 P)
    (fun x hx _ => x.1.opA_epsW hK (hl x hx).1.hh (hl x hx).1.hw) (fun _ _ _ _ h => h)
    (fun x hx _ => mul_le_mul' le_rfl (x.1.opA_epsW hK (hl x hx).1.hh (hl x hx).1.hw))
    (fun x hx P P' τ h => agreeOn_opACSub _ _ _ _ _ _ _ _ _ _ W τ
      ((hl x hx).1.hcut P P' _ (cutEq_take absOf τ P P' h x.2.1)))

/-- **A part's openings, second halves (W16R2)**: one round each, error `≤ 2^-113`. -/
noncomputable def RtKPart.ofOpBW (absOf : QB Lq → Option (List UInt8)) (W : UInt64 → ℕ) (lo hi : ℕ)
    (l : List (RtOpen K Lq × ℕ × ℕ))
    (hl : ∀ x ∈ l, x.1.ValidW absOf ∧ lo ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧ x.2.2 ≤ hi)
    (hord : l.Pairwise (fun x y => x.2.2 ≤ y.2.2)) :
    RtKPart Lq absOf W ((2⁻¹ : ℝ≥0∞) ^ 113) (((1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 113) lo hi :=
  RtKPart.ofMap Lq absOf W _ _ lo hi l (fun x P => x.1.opB U hbij W x.2.1 x.2.2 P)
    (fun x hx _ => ⟨(hl x hx).2.1.trans (hl x hx).2.2.1, (hl x hx).2.2.2⟩) (fun _ => hord)
    (fun x hx P => x.1.opB_rbrW U hbij W absOf (hl x hx).1 x.2.1 x.2.2 P)
    (fun x hx _ => (hl x hx).1.hεB) (fun _ _ _ _ h => h)
    (fun x hx _ => mul_le_mul' le_rfl (hl x hx).1.hεB)
    (fun x hx P P' τ h => agreeOn_opBCSub W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ
      ((hl x hx).1.hcut P P' _ (cutEq_take absOf _ P P' (cutEq_take absOf τ P P' h x.2.2) x.2.1)))

end OpenW

/-! ## W16R2 kinds data validity and the nine run kinds -/

section NineW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **The kinds data's side conditions at a profile (W16R2)**: exact twin of `RtKData.Valid` with `RtOpen.ValidW`
in `opV` (`h ≤ 15`, column round `≤ 2^-113`), preserving stage bounds (`slDeg (7, 7·370)`, define schedules
`(80, 80·451)`, `eL ≤ 2^26`). -/
structure RtKData.ValidW {Lq : ℕ} (D : RtKData K Lq) (absOf : QB Lq → Option (List UInt8)) (pf : RtProf) : Prop where
  hK : Fintype.card K = gP ^ 2
  slCut : ∀ i, i < pf.parts.length → ∀ sl ∈ D.sls i, CutReads absOf sl.stmt
  slDeg : ∀ i, i < pf.parts.length → ∀ sl ∈ D.sls i, sl.d < gP ∧ sl.d ≤ 7 ∧ sl.n * sl.d ≤ 7 * 370
  slWin : ∀ i, i < pf.parts.length → ∀ (k : ℕ) (sl : SlotX K Lq), (D.sls i)[k]? = some sl →
    pf.off i ≤ slotsLenX ((D.sls i).take k) + sl.s ∧ slotsLenX ((D.sls i).take k) + sl.s ≤ pf.off (i + 1)
  mK : ∀ i, i < pf.parts.length → 0 < (D.msk i).k ∧ (D.msk i).k ≤ 2 ^ 20 ∧ 2 * (D.msk i).S + 2 ≤ 2 ^ 20
  mCut : ∀ i, i < pf.parts.length → CutReads absOf (D.msk i).Dm
  mS : ∀ i, i < pf.parts.length → (D.msk i).S = (pf.part i).S
  opV : ∀ i, i < pf.parts.length → (D.opA i).ValidW absOf ∧ (D.opH i).ValidW absOf ∧ (D.opX i).ValidW absOf
  opW : ∀ i, i < pf.parts.length →
    ((D.opA i).nC + (D.opA i).rows = (pf.part i).wA ∧ (D.opA i).mI = (pf.part i).mA)
      ∧ ((D.opH i).nC + (D.opH i).rows = (pf.part i).wH ∧ (D.opH i).mI = (pf.part i).mH)
      ∧ ((D.opX i).nC + (D.opX i).rows = (pf.part i).wX ∧ (D.opX i).mI = (pf.part i).mX)
  r0 : RtSqOk absOf pf 80 (80 * 451) D.r0
  r1 : RtSqOk absOf pf 80 (80 * 451) D.r1
  h0 : RtSqOk absOf pf 80 (80 * 451) D.h0
  h1 : RtSqOk absOf pf 80 (80 * 451) D.h1
  lu : RtSqOk absOf pf D.eL (3 * D.eL) D.lu
  heL : D.eL ≤ 2 ^ 26

variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (D : RtKData K Lq)

variable (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)

/-- **The slots' kind (W16R2)**: in each part, `slotSubs` of the part's slots. -/
noncomputable def rtKslW : KindRun (rtTr key domain Lq pf rd) :=
  rtKind1 key domain hs Lq hL pf rd hL64 hv _ _ (fun i =>
    if hi : i < pf.parts.length then
      RtKPart.ofSlots U hbij _ W1 7 (7 * 370) _ _ (D.sls i) (hD.slCut i hi) (hD.slDeg i hi) (hD.slWin i hi)
    else RtKPart.nil Lq _ W1 _ _ _ _)

/-- **`M`'s kind (W16R2)**: in each part, `M` at the part's `M` window. -/
noncomputable def rtKMW : KindRun (rtTr key domain Lq pf rd) :=
  rtKind2 key domain hs Lq hL pf rd hL64 hv _ _ (fun i =>
    if hi : i < pf.parts.length then
      RtKPart.ofMask U hbij _ (rtW pf.sqs) _ _ (D.msk i) (pf.off i + (pf.part i).pre) hD.hK (hD.mK i hi).1
        (hD.mK i hi).2.1 (hD.mK i hi).2.2 (hD.mCut i hi)
        ⟨Nat.le_add_right _ _, by
          rw [pf.off_succ i hi]
          simp only [RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
          omega⟩
    else RtKPart.nil Lq _ (rtW pf.sqs) _ _ _ _)

/-- **The openings' first halves' kind (W16R2)**: in each part, `opA` of `A`, `H`, and the closing opening. -/
noncomputable def rtKAW : KindRun (rtTr key domain Lq pf rd) :=
  rtKind2 key domain hs Lq hL pf rd hL64 hv _ _ (fun i =>
    if hi : i < pf.parts.length then
      RtKPart.ofOpAW U hbij _ (rtW pf.sqs) _ _ (rtOps pf D i) hD.hK
        (fun x hx => by
          have hw := (rtOps_win pf D i hi).1 x hx
          have hV := hD.opV i hi
          simp only [rtOps, List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨hV.1, hw⟩
          · exact ⟨hV.2.1, hw⟩
          · exact ⟨hV.2.2, hw⟩)
        (rtOps_win pf D i hi).2.1
    else RtKPart.nil Lq _ (rtW pf.sqs) _ _ _ _)

/-- **The openings' second halves' kind (W16R2)**: in each part, `opB` of `A`, `H`, and the closing opening. -/
noncomputable def rtKBW : KindRun (rtTr key domain Lq pf rd) :=
  rtKind2 key domain hs Lq hL pf rd hL64 hv _ _ (fun i =>
    if hi : i < pf.parts.length then
      RtKPart.ofOpBW U hbij _ (rtW pf.sqs) _ _ (rtOps pf D i)
        (fun x hx => by
          have hw := (rtOps_win pf D i hi).1 x hx
          have hV := hD.opV i hi
          simp only [rtOps, List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨hV.1, hw⟩
          · exact ⟨hV.2.1, hw⟩
          · exact ⟨hV.2.2, hw⟩)
        (rtOps_win pf D i hi).2.2
    else RtKPart.nil Lq _ (rtW pf.sqs) _ _ _ _)

/-- The first relation schedule's define draws (W16R2). -/
noncomputable def rtKR0W : KindRun (rtTr key domain Lq pf rd) :=
  rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.r0 hD.r0

/-- The second relation schedule's define draws (W16R2). -/
noncomputable def rtKR1W : KindRun (rtTr key domain Lq pf rd) :=
  rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.r1 hD.r1

/-- The first host schedule's define draws (W16R2). -/
noncomputable def rtKH0W : KindRun (rtTr key domain Lq pf rd) :=
  rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.h0 hD.h0

/-- The second host schedule's define draws (W16R2). -/
noncomputable def rtKH1W : KindRun (rtTr key domain Lq pf rd) :=
  rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.h1 hD.h1

/-- LogUp's kind (W16R2). -/
noncomputable def rtKLUW : KindRun (rtTr key domain Lq pf rd) :=
  rtKsq key domain hs Lq hL pf rd hL64 hv U hbij D.eL (3 * D.eL) D.lu hD.lu

/-- **The nine kinds' forms at W16R2**: slots `SqForm 7 (7·370)`, `M` `PowForm 3 106`, `opA` `PowForm 1 111`,
`opB` `PowForm 1 113`, each define schedule `SqForm 80 (80·451)`, LogUp `SqForm eL (3·eL)`. -/
theorem rtK_formsW :
    (rtKslW key domain hs Lq hL pf rd hL64 hv U hbij D hD).SqForm 7 (7 * 370)
      ∧ (rtKMW key domain hs Lq hL pf rd hL64 hv U hbij D hD).PowForm 3 106
      ∧ (rtKAW key domain hs Lq hL pf rd hL64 hv U hbij D hD).PowForm 1 111
      ∧ (rtKBW key domain hs Lq hL pf rd hL64 hv U hbij D hD).PowForm 1 113
      ∧ (rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD).SqForm 80 (80 * 451)
      ∧ (rtKR1W key domain hs Lq hL pf rd hL64 hv U hbij D hD).SqForm 80 (80 * 451)
      ∧ (rtKH0W key domain hs Lq hL pf rd hL64 hv U hbij D hD).SqForm 80 (80 * 451)
      ∧ (rtKH1W key domain hs Lq hL pf rd hL64 hv U hbij D hD).SqForm 80 (80 * 451)
      ∧ (rtKLUW key domain hs Lq hL pf rd hL64 hv U hbij D hD).SqForm D.eL (3 * D.eL) :=
  ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩,
    ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

/-- **The nine kinds' chains (W16R2)**: each kind's parse has at most `2^21` items and `np = pf.parts.length`. -/
theorem rtK_chainW :
    ∀ K' ∈ [rtKslW key domain hs Lq hL pf rd hL64 hv U hbij D hD, rtKMW key domain hs Lq hL pf rd hL64 hv U hbij D hD,
        rtKAW key domain hs Lq hL pf rd hL64 hv U hbij D hD, rtKBW key domain hs Lq hL pf rd hL64 hv U hbij D hD,
        rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD, rtKR1W key domain hs Lq hL pf rd hL64 hv U hbij D hD,
        rtKH0W key domain hs Lq hL pf rd hL64 hv U hbij D hD, rtKH1W key domain hs Lq hL pf rd hL64 hv U hbij D hD,
        rtKLUW key domain hs Lq hL pf rd hL64 hv U hbij D hD],
      K'.RC.ℓ ≤ 2 ^ 21 ∧ K'.np = pf.parts.length := by
  intro K' hK'
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hK'
  rcases hK' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨le_rfl, rfl⟩

/-- **The nine kinds in the order of dependence (W16R2)**: `opB`, `M`, `opA`, slots, relation draws, host draws,
LogUp. -/
noncomputable def rtKoW : List (KindRun (rtTr key domain Lq pf rd)) :=
  [rtKBW key domain hs Lq hL pf rd hL64 hv U hbij D hD, rtKMW key domain hs Lq hL pf rd hL64 hv U hbij D hD,
    rtKAW key domain hs Lq hL pf rd hL64 hv U hbij D hD, rtKslW key domain hs Lq hL pf rd hL64 hv U hbij D hD,
    rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD, rtKR1W key domain hs Lq hL pf rd hL64 hv U hbij D hD,
    rtKH0W key domain hs Lq hL pf rd hL64 hv U hbij D hD, rtKH1W key domain hs Lq hL pf rd hL64 hv U hbij D hD,
    rtKLUW key domain hs Lq hL pf rd hL64 hv U hbij D hD]

/-- The ordered list holds exactly the nine W16R2 kinds. -/
theorem rtKoW_mem :
    ∀ K' ∈ rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD,
      K' ∈ [rtKslW key domain hs Lq hL pf rd hL64 hv U hbij D hD, rtKMW key domain hs Lq hL pf rd hL64 hv U hbij D hD,
        rtKAW key domain hs Lq hL pf rd hL64 hv U hbij D hD, rtKBW key domain hs Lq hL pf rd hL64 hv U hbij D hD,
        rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD, rtKR1W key domain hs Lq hL pf rd hL64 hv U hbij D hD,
        rtKH0W key domain hs Lq hL pf rd hL64 hv U hbij D hD, rtKH1W key domain hs Lq hL pf rd hL64 hv U hbij D hD,
        rtKLUW key domain hs Lq hL pf rd hL64 hv U hbij D hD] := by
  intro K' hK'
  simp only [rtKoW, List.mem_cons, List.mem_nil_iff, or_false] at hK'
  rcases hK' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))))))

end NineW

/-! ## W16R2 run geometry, part validity, and `rkData` / `ebData` validity -/

/-- **W16R2 run opening geometry numeric conditions** (`RtOpen.ValidW` without the batching bound and cut reading). -/
structure RkGeo.OkW (g : RkGeo) : Prop where
  hh : g.h ≤ 15
  hQ0 : 0 < g.Q
  he : 2 * g.e + (2 ^ g.lc + g.Q) ≤ 2 ^ g.h
  hεB : (((Fintype.card (Fin (2 ^ g.h)) - (g.e + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin (2 ^ g.h))) ^ g.Q * 1
    ≤ (2⁻¹ : ℝ≥0∞) ^ 113

/-- **W16R2's run geometry**: `ogW16` with `rows` rows and root absorbed at `ipos`. -/
def rkW16 (rows ipos : ℕ) : RkGeo := rkAt ogW16 rows ipos

/-- `rkAt g` meets `RkGeo.OkW` when `g` meets `OGeo.OkW`. -/
theorem rkAt_okW (g : OGeo) (hg : g.OkW) (rows ipos : ℕ) : (rkAt g rows ipos).OkW :=
  ⟨hg.hh, hg.hQ0, hg.he, hg.hεB⟩

/-- W16R2's run geometry meets `RkGeo.OkW`. -/
theorem rkW16_okW (rows ipos : ℕ) : (rkW16 rows ipos).OkW :=
  rkAt_okW ogW16 ogW16_okW rows ipos

/-- W16R2's run geometry has message width `lc = 14`. -/
theorem rkW16_lc (rows ipos : ℕ) : (rkW16 rows ipos).lc = 14 := rfl

section ReadersW

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **`rkOpen` meets `RtOpen.ValidW`** when its geometry meets `RkGeo.OkW` and its batching run is at most `2^61`. -/
theorem rkOpen_validW (g : RkGeo) (hg : g.OkW) (nC : ℕ) (clr : List (TItem × Dig) → List Block.ZClaim) (vpos : ℕ)
    (hw : nC + g.rows ≤ 2 ^ 61) :
    (rkOpen U tag Lq h64 key domain hs hL g nC clr vpos).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) :=
  ⟨hg.hh, hg.hQ0, hg.he, hw, hg.hεB, rkOpen_cut U tag Lq h64 key domain hs hL g nC clr vpos⟩

/-- **`ebOpen` meets `RtOpen.ValidW`** when its geometry meets `RkGeo.OkW` and its batching run is at most `2^61`. -/
theorem ebOpen_validW (rdx : List UInt8 → Option Dig) (g : RkGeo) (hg : g.OkW) (nC : ℕ)
    (clr : List (TItem × Dig) → List Block.ZClaim) (vpos : ℕ) (hw : nC + g.rows ≤ 2 ^ 61) :
    (ebOpen U tag Lq h64 key domain hs hL rdx g nC clr vpos).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) :=
  ⟨hg.hh, hg.hQ0, hg.he, hw, hg.hεB, ebOpen_cut U tag Lq h64 key domain hs hL rdx g nC clr vpos⟩

end ReadersW

section ValidW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **One part's numeric facts at a profile (W16R2)**: exact twin of `RkPart.Ok` with `gA/gH/gX : RkGeo.OkW`. -/
structure RkPart.OkW {Lq : ℕ} (absOf : QB Lq → Option (List UInt8)) (pf : RtProf) (eL i : ℕ) (p : RkPart K Lq) :
    Prop where
  slCut : ∀ sl ∈ p.sls, CutReads absOf sl.stmt
  slDeg : ∀ sl ∈ p.sls, sl.d < gP ∧ sl.d ≤ 7 ∧ sl.n * sl.d ≤ 7 * 370
  slWin : ∀ (k : ℕ) (sl : SlotX K Lq), p.sls[k]? = some sl →
    pf.off i ≤ slotsLenX (p.sls.take k) + sl.s ∧ slotsLenX (p.sls.take k) + sl.s ≤ pf.off (i + 1)
  mK : 0 < p.k ∧ p.k ≤ 2 ^ 20 ∧ 2 * p.S + 2 ≤ 2 ^ 20
  mS : p.S = (pf.part i).S
  gA : p.gA.OkW
  gH : p.gH.OkW
  gX : p.gX.OkW
  wA : p.nA + p.gA.rows = (pf.part i).wA ∧ p.gA.mI = (pf.part i).mA
  wH : p.nH + p.gH.rows = (pf.part i).wH ∧ p.gH.mI = (pf.part i).mH
  wX : p.nX + p.gX.rows = (pf.part i).wX ∧ p.gX.mI = (pf.part i).mX
  r0 : RkSqOk absOf (pf.off i) (pf.off (i + 1)) 80 (80 * 451) p.r0
  r1 : RkSqOk absOf (pf.off i) (pf.off (i + 1)) 80 (80 * 451) p.r1
  h0 : RkSqOk absOf (pf.off i) (pf.off (i + 1)) 80 (80 * 451) p.h0
  h1 : RkSqOk absOf (pf.off i) (pf.off (i + 1)) 80 (80 * 451) p.h1
  lu : RkSqOk absOf (pf.off i) (pf.off (i + 1)) eL (3 * eL) p.lu

variable (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

omit [DecidableEq K] in
/-- **`rkData` meets `RtKData.ValidW`** from the parts' `RkPart.OkW` facts. -/
theorem rkData_validW (pf : RtProf) (hv : pf.Valid) (ps : ℕ → RkPart K Lq) (acc : ℕ → List (TItem × Dig) → Block.Acc)
    (lsc : ℕ → Block.ZClaim) (eL : ℕ) (hK : Fintype.card K = gP ^ 2)
    (hp : ∀ i, i < pf.parts.length → (ps i).OkW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf eL i)
    (heL : eL ≤ 2 ^ 26) :
    (rkData U tag Lq h64 key domain hs hL pf ps acc lsc eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf where
  hK := hK
  slCut := fun i hi => (hp i hi).slCut
  slDeg := fun i hi => (hp i hi).slDeg
  slWin := fun i hi => (hp i hi).slWin
  mK := fun i hi => (hp i hi).mK
  mCut := fun i _ => rkMask_cut U tag Lq h64 key domain hs hL _ _ _ _
  mS := fun i hi => (hp i hi).mS
  opV := fun i hi => by
    have hw := rk_w_le pf hv i hi
    refine ⟨rkOpen_validW U tag Lq h64 key domain hs hL _ (hp i hi).gA _ _ _ ?_,
      rkOpen_validW U tag Lq h64 key domain hs hL _ (hp i hi).gH _ _ _ ?_,
      rkOpen_validW U tag Lq h64 key domain hs hL _ (hp i hi).gX _ _ _ ?_⟩
    · rw [(hp i hi).wA.1]
      exact hw.1
    · rw [(hp i hi).wH.1]
      exact hw.2.1
    · rw [(hp i hi).wX.1]
      exact hw.2.2
  opW := fun i hi => ⟨(hp i hi).wA, (hp i hi).wH, (hp i hi).wX⟩
  r0 := fun i hi => ⟨fun sx h => (hp i hi).r0.1 sx h, (hp i hi).r0.2⟩
  r1 := fun i hi => ⟨fun sx h => (hp i hi).r1.1 sx h, (hp i hi).r1.2⟩
  h0 := fun i hi => ⟨fun sx h => (hp i hi).h0.1 sx h, (hp i hi).h0.2⟩
  h1 := fun i hi => ⟨fun sx h => (hp i hi).h1.1 sx h, (hp i hi).h1.2⟩
  lu := fun i hi => ⟨fun sx h => (hp i hi).lu.1 sx h, (hp i hi).lu.2⟩
  heL := heL

omit [DecidableEq K] in
/-- **`ebData` meets `RtKData.ValidW`** from the parts' `RkPart.OkW` facts. -/
theorem ebData_validW (rdx : List UInt8 → Option Dig) (pf : RtProf) (hv : pf.Valid) (ps : ℕ → RkPart K Lq)
    (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim) (eL : ℕ) (hK : Fintype.card K = gP ^ 2)
    (hp : ∀ i, i < pf.parts.length → (ps i).OkW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf eL i)
    (heL : eL ≤ 2 ^ 26) :
    (ebData U tag Lq h64 key domain hs hL rdx pf ps acc lsc eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf := by
  have h0 := rkData_validW U tag Lq h64 key domain hs hL pf hv ps acc lsc eL hK hp heL
  exact
    { hK := h0.hK
      slCut := h0.slCut
      slDeg := h0.slDeg
      slWin := h0.slWin
      mK := h0.mK
      mCut := h0.mCut
      mS := h0.mS
      opV := fun i hi => by
        rcases i with _ | i
        · refine ⟨(h0.opV 0 hi).1, (h0.opV 0 hi).2.1, ?_⟩
          have hw := (rk_w_le pf hv 0 hi).2.2
          rw [← (hp 0 hi).wX.1] at hw
          exact ebOpen_validW U tag Lq h64 key domain hs hL rdx _ (hp 0 hi).gX _ _ _ hw
        · exact h0.opV (i + 1) hi
      opW := fun i hi => by
        rcases i with _ | i
        · exact h0.opW 0 hi
        · exact h0.opW (i + 1) hi
      r0 := h0.r0
      r1 := h0.r1
      h0 := h0.h0
      h1 := h0.h1
      lu := h0.lu
      heL := h0.heL }

end ValidW

/-! ## W16R2 11-kind budget -/

section BudgetW

variable {Lq : ℕ} {α : Type} {tr : (QB Lq → Dig) → α → List (TItem × Dig)}

/-- **The nine kinds' linear parts at W16R2 `export_u1`**: slots `SqForm 7 (7·370)`, `M` `PowForm 3 106`,
`opA` `PowForm 1 111`, `opB` `PowForm 1 113`, the four define schedules `SqForm 80 (80·451)`, LogUp
`SqForm eL (3·eL)` with `eL ≤ 2^26`: every `q·εmax + B` within its `u126` constant. -/
theorem nine_lin_w16u1 (Ksl KM KA KB KR₀ KR₁ KH₀ KH₁ KLU : KindRun tr) (hsl : Ksl.SqForm 7 (7 * 370))
    (hM : KM.PowForm 3 106) (hA : KA.PowForm 1 111) (hB : KB.PowForm 1 113) (hR₀ : KR₀.SqForm 80 (80 * 451))
    (hR₁ : KR₁.SqForm 80 (80 * 451)) (hH₀ : KH₀.SqForm 80 (80 * 451)) (hH₁ : KH₁.SqForm 80 (80 * 451)) (eL : ℕ)
    (heL : eL ≤ 2 ^ 26) (hLU : KLU.SqForm eL (3 * eL)) :
    ∀ q : ℕ, ∀ p ∈ [(Ksl, 7 + 7 * 370), (KM, 3 * 2 ^ 20), (KA, 2 ^ 15), (KB, 2 ^ 13), (KR₀, 80 + 80 * 451),
      (KR₁, 80 + 80 * 451), (KH₀, 80 + 80 * 451), (KH₁, 80 + 80 * 451), (KLU, 50331700)],
      (q : ℝ≥0∞) * p.1.εmax + p.1.B ≤ u126 q p.2 := by
  intro q p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lin_of_sqForm Ksl 7 (7 * 370) hsl q
  · exact (lin_of_powForm KM 3 106 (by norm_num) (by norm_num) hM q).trans_eq (by norm_num)
  · exact (lin_of_powForm KA 1 111 (by norm_num) (by norm_num) hA q).trans_eq (by norm_num)
  · exact (lin_of_powForm KB 1 113 (by norm_num) (by norm_num) hB q).trans_eq (by norm_num)
  · exact lin_of_sqForm KR₀ 80 (80 * 451) hR₀ q
  · exact lin_of_sqForm KR₁ 80 (80 * 451) hR₁ q
  · exact lin_of_sqForm KH₀ 80 (80 * 451) hH₀ q
  · exact lin_of_sqForm KH₁ 80 (80 * 451) hH₁ q
  · exact lin_lk_r13 KLU eL heL hLU q

/-- **W16R2 `export_u1` 11-kind budget with both extraction events**: `55,828,314 ≤ 2^26 = 67,108,864`.
Note: the four define-schedule terms `80 + 80 * 451 = 36,160` inherit R13's conservative `451` draw
bound (`RunBlkU1Doom.shieldDraws_u1_le_451`; W16R2's tight per-slot max is `39` via
`shieldDraws_u1_le_39`), contributing `144,640` vs tight `12,800` (`131,840` slack, `< 0.24%` of
`55,828,314`, with zero effect on the `≤ 2^26` threshold or `εsTarget`). -/
theorem eb_bud_w16u1 (Ksl KM KA KB KR₀ KR₁ KH₀ KH₁ KLU : KindRun tr) (KxA KxB : FirstKind Lq α) :
    partConst (kindsFK [(Ksl, 7 + 7 * 370), (KM, 3 * 2 ^ 20), (KA, 2 ^ 15), (KB, 2 ^ 13), (KR₀, 80 + 80 * 451),
        (KR₁, 80 + 80 * 451), (KH₀, 80 + 80 * 451), (KH₁, 80 + 80 * 451), (KLU, 50331700)]
      ++ [(KxA, 2 ^ 16), (KxB, 1)]) ((2 ^ 16 + 2 ^ 18) + (2 ^ 16 + 2 ^ 18)) ≤ 2 ^ 26 := by
  simp only [kindsFK, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [partConst_eleven]
  norm_num

end BudgetW

/-! ## W16R2 boundary and block PCS contracts -/

section BndW

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag)

/-- **L29's `pcsAt` at W16R2's geometry meets `RkPcsAt ogW16`** (`log_cols 14`, rate `1/2`, `280` checks and pads:
`N = 2^15`, coset `7·G_{2^15}`, column evaluator `colEncLag (rootFp 14) (2^14) 280` meeting `ColEncSpec` at
`RWL 14`). -/
theorem rcPcsAt_w16 {ι : Type}
    (V : ι → (HIn → Dig) → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr) (logN rows : ℕ)
    (hV : ∀ (i : ι) (H : HIn → Dig) (root : Dig) (cl : List Block.ZClaim) (o : Block.OpeningZk) (t : Tr),
      V i H root cl o t = pcsAt tag logN 1 280 H root rows cl o t)
    (hq : 0 < 280) (h15 : 2 ^ logN + 280 ≤ 2 ^ 15) (hl : logN = 14) :
    RkPcsAt U tag ogW16 (rcPcsAt V tag logN 1 280 rows hV hq h15) := by
  subst hl
  exact
    { hQ := rfl
      hN := by
        show 2 ^ 14 * 2 ^ 1 = 2 ^ 15
        norm_num
      hlc := rfl
      hlc' := rfl
      hpt := rfl
      hspec := by
        show ColEncSpec U (RWL (K := K) 14) 280 (cosetPt (rootFp 15)) (colEncLag (rootFp 14) (2 ^ 14) 280)
        rw [RWL_of_le 14 (by norm_num)]
        exact colEncLag_spec U (Nat.two_pow_pos 14) (by norm_num) (pow_dvd_pow 2 (by norm_num : 14 ≤ 15)) rfl
          (by norm_num) _ _ (rootFp_isPrimitiveRoot (by norm_num)) (rootFp_isPrimitiveRoot (by norm_num))
      htag := rfl }

variable {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)

/-- **Stage OUT-C's closing opening (`B_out`) at W16R2** (`rcOutcAt` with `geo.bLogN = 14`, `blr = 1`, `bq = 280`):
`RkPcsAt ogW16`. -/
theorem rcOutcAt_pX_bndW (O : OutcPub) (geo : OutcGeo) (blk bd : Block.Dim) (idx lr q total pend : ℕ) (hq : 0 < q)
    (hbq : 0 < 280) (h15 : 2 ^ O.lt + q ≤ 2 ^ 15) (hb15 : 2 ^ geo.bLogN + 280 ≤ 2 ^ 15) (hb : geo.bLogN = 14) :
    RkPcsAt U tag ogW16
      (rcOutcAt (Hdr := Hdr) Lq hL20 tag O geo blk bd idx lr 1 q 280 total pend hq hbq h15 hb15).pX :=
  rcPcsAt_w16 U tag _ _ _ (fun _ _ _ _ _ _ => rfl) hbq hb15 hb

/-- **W16R2 boundary opening as the run's `bndOpen`**: `pcs::verify_zk_tagged` at `log_n 14`, rate `1/2`, `280`
checks, `rows` rows. -/
def cbBndOpenW {St : Type} (rows : ℕ) : (HIn → Dig) → St → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr →
    Except String Tr :=
  fun H _ _ root cl o t => pcsAt tag 14 1 280 H root rows cl o t

/-- **Its contract (`RtPcs`)** wrapping `cbBndOpenW`. -/
def cbBndPcsW {St : Type} (rows k : ℕ) :
    RtPcs (fun (s : St) H root cl o t => cbBndOpenW tag rows H s k root cl o t) :=
  rcPcsAt _ tag 14 1 280 rows (fun _ _ _ _ _ _ => rfl) (by norm_num) (by norm_num)

/-- **Its numbers at W16R2's geometry**: `RkPcsAt ogW16`. -/
theorem cbBndPcsW_at {St : Type} (rows k : ℕ) : RkPcsAt U tag ogW16 (cbBndPcsW (St := St) tag rows k) :=
  rcPcsAt_w16 U tag _ 14 rows (fun _ _ _ _ _ _ => rfl) (by norm_num) (by norm_num) rfl

end BndW

end ZK60.ProtocolClassify
