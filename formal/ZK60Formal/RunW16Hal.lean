/-
D63 Item 6, Wave 2A (file 1 of 2): **W16R2 Shieldstral `export_u1` run-level aliveness, doom covers, wire semantics,
and generic block opening acceptance** at `RtKData.ValidW` / `rtK*W` / `rxDblkG`.

Provides, without modifying any existing file:
* `rxDblkG`, `rxDblk_eq`, `rx_dblkG_pos`: block `k`'s `M`/`A`/`H` data at any block opening geometry `g : OGeo`;
* Aliveness wrappers for `ValidW` / `rtK*W`:
  - `rh_KBW_al`, `rh_hal_opBW`, `eb_hal_opBW`;
  - `rh_KMW_al`, `rh_hal_MW`, `eb_hal_MW`;
  - `rh_KAW_al`, `rh_hal_opAW`;
  - `ra_kslW_cs`, `ra_kslW_cs_out`, `ra_KslW_al`, `ra_KslW_ent`;
  - `rtKR0W_eq_rtKsq`, `rtKR1W_eq_rtKsq`, `rtKH0W_eq_rtKsq`, `rtKH1W_eq_rtKsq`, `rtKLUW_eq_rtKsq`;
  - `ra_KR0W_al`, `ra_KR1W_al`, `ra_KH0W_al`, `ra_KH1W_al`, `ra_KLUW_al`;
  - `ra_KR0W_ent`, `ra_KR1W_ent`, `ra_KH0W_ent`, `ra_KH1W_ent`, `ra_KLUW_ent`;
  - `ra_hal_slW`, `ra_hal_slBW`, `ra_hal_r0BW`, `ra_hal_r1BW`, `ra_hal_h0BW`, `ra_hal_h1BW`, `ra_hal_luBW`;
* Doom-cover wrappers for `ValidW` / `rtKoW` (note: `stg_hal_sl`, `stg_hal_r0`, `stg_hal_lu`, `stg_hal_nil`,
  `stg_hal_slV`, `stg_hal_r0V`, `stg_hal_luV` do not take `D.Valid` and are reused verbatim):
  - `rd_some_sqW`, `rd_def_someW`, `rd_lu_someW`, `rd_cover_of_sqW`, `rd_defB_someW`, `rd_luB_someW`;
  - `stg_some_slW`, `stg_cover_rdW`, `stg_hal_doomW`, `stg_cover_rdVW`, `stg_hal_doomVW`;
* Wire semantics and slot-argument wiring:
  - `wr_ndAW`, `wr_ndMW`, `wr_hsemW`, `bnd_hsl_evB_of_argsG`, `bnd_hsl_evB_of_argsW`;
* Generic block opening acceptance (no `OGeo.Ok`, taking raw `hQ0`, `hm`, `RkPcsAt`):
  - `rh_blk_opAG_seg`, `rh_blk_opAG`, `rh_blk_opHG_seg`, `rh_blk_opHG`, `rh_blk_M_seg`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.RunW16Kinds
import ZK60Formal.RunHalOpA
import ZK60Formal.RunHalOpB
import ZK60Formal.RunHalM
import ZK60Formal.RunHalBlk
import ZK60Formal.RunAliveRed
import ZK60Formal.RunAliveHal
import ZK60Formal.RunBndHal
import ZK60Formal.RunBndDef
import ZK60Formal.RunBndArgs
import ZK60Formal.RunWireSem
import ZK60Formal.RunStgHal
import ZK60Formal.RunStgDoom
import ZK60Formal.RunStgAlgRun
import ZK60Formal.RunStgJoinLk
import ZK60Formal.RunExtractParts

set_option autoImplicit false

namespace ZK60.ProtocolClassify

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.Exec.StageV (IncV OutcV StageGeom classifyRunV incHeadDraws IncCtx incCtx)
open ZK60.Circuit (gP GF)

/-! ## 1. Block `M`/`A`/`H` data at any opening geometry -/

/-- **Block `k`'s `M`, `A`, `H` data at any code geometry `g`**: roots at `5`, `8`, `12` after part `k + 1`'s start
(`rxDblk` is the instance `g = ogR13`). -/
def rxDblkG (g : OGeo) (pf : RtProf) (k S kM rA rH nA nH : ℕ) : RxMAH :=
  ⟨S, kM, pf.off (k + 1) + (5 + 3), rkAt g rA (pf.off (k + 1) + 5), rkAt g rH (pf.off (k + 1) + (5 + 7)), nA, nH⟩

theorem rxDblk_eq (pf : RtProf) (k S kM rA rH nA nH : ℕ) :
    rxDblk pf k S kM rA rH nA nH = rxDblkG ogR13 pf k S kM rA rH nA nH := rfl

/-- **Block `k`'s positions in `rxDblkG`**: `A`'s root at `off (k + 1) + 5`, `H`'s at `+ 12`, `M`'s at `+ 8`. -/
theorem rx_dblkG_pos (g : OGeo) (pf : RtProf) (k S kM rA rH nA nH : ℕ) :
    (rxDblkG g pf k S kM rA rH nA nH).gA.ipos = pf.off (k + 1) + 5
      ∧ (rxDblkG g pf k S kM rA rH nA nH).gH.ipos = pf.off (k + 1) + 5 + 7
      ∧ (rxDblkG g pf k S kM rA rH nA nH).mpos = pf.off (k + 1) + 5 + 3 :=
  ⟨rfl, show pf.off (k + 1) + (5 + 7) = pf.off (k + 1) + 5 + 7 by omega,
    show pf.off (k + 1) + (5 + 3) = pf.off (k + 1) + 5 + 3 by omega⟩

/-! ## 2. Aliveness wrappers for `ValidW` / `rtK*W` -/

section OpBMHalW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **`opB`'s kind (W16R2) is alive** when, in every part of the run, the three openings' second halves are alive at
their windows. -/
theorem rh_KBW_al (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf) (n : ℕ)
    (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length → ∀ x ∈ rtOps pf D i,
      subSt (rtW pf.sqs) (x.1.opB U hbij (rtW pf.sqs) x.2.1 x.2.2 lg) τ) :
    (rtKBW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al n lg τ := by
  intro i _ k c hc
  by_cases hi : i < pf.parts.length
  · have hc' : ((rtOps pf D i).map (fun x => x.1.opB U hbij (rtW pf.sqs) x.2.1 x.2.2 lg))[k]? = some c := by
      simpa [rtKBW, rtKind2, hi, RtKPart.ofOpBW, RtKPart.ofMap] using hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc')
    exact h i hi x hx
  · simp [rtKBW, rtKind2, hi, RtKPart.nil] at hc

/-- **`M`'s kind (W16R2) is alive** when, in every part of the run, `M` at the part's `M` window is alive. -/
theorem rh_KMW_al (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf) (n : ℕ)
    (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length →
      subSt (rtW pf.sqs) ((D.msk i).sub U hbij (pf.off i + (pf.part i).pre) lg) τ) :
    (rtKMW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al n lg τ := by
  intro i _ k c hc
  by_cases hi : i < pf.parts.length
  · have hc' : [(D.msk i).sub U hbij (pf.off i + (pf.part i).pre) lg][k]? = some c := by
      simpa [rtKMW, rtKind2, hi, RtKPart.ofMask, RtKPart.ofMap] using hc
    have hmem := List.mem_of_getElem? hc'
    rw [List.mem_singleton] at hmem
    rw [hmem]
    exact h i hi
  · simp [rtKMW, rtKind2, hi, RtKPart.nil] at hc

/-- **`opA`'s kind (W16R2) is alive** when every opening's windows are step ends inside the transcript and `opB`'s
kind has no doomed entrant among the first `n ≥` (number of parts) parts (`opening_split`). -/
theorem rh_KAW_al (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf) (n : ℕ)
    (hn : pf.parts.length ≤ n) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hw : ∀ i, i < pf.parts.length → ∀ x ∈ rtOps pf D i, tRem (rtW pf.sqs) (τ.take x.2.1) = some 0
      ∧ x.2.2 ≤ τ.length ∧ tRem (rtW pf.sqs) (τ.take x.2.2) = some 0)
    (hB : ¬ (rtKBW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) :
    (rtKAW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al n lg τ := by
  intro i _ k c hc
  by_cases hi : i < pf.parts.length
  · have hc' : ((rtOps pf D i).map (fun x => x.1.opA U hbij x.2.1 lg))[k]? = some c := by
      simpa [rtKAW, rtKind2, hi, RtKPart.ofOpAW, RtKPart.ofMap] using hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc')
    obtain ⟨hA1, hB0, hB1⟩ := hw i hi x hx
    have hab : x.2.1 ≤ x.2.2 := ((rtOps_win pf D i hi).1 x hx).2.1
    rcases opening_split (rtW pf.sqs) x.2.1 x.2.2 hab (encGL (K := K) x.1.lc x.1.h x.1.Q) x.1.e x.1.cl (x.1.Ux lg)
        (vRd U (2 ^ x.1.lc + x.1.Q) x.1.vpos) dg0 (x.1.nC + x.1.rows)
        (lrCode gP (Equiv.ofBijective _ hbij) (finSumFinEquiv.symm : Fin (x.1.nC + x.1.rows) ≃ Fin x.1.nC ⊕ Fin x.1.rows))
        x.1.mI (idxCode x.1.h x.1.hQm) Block.labPcsProx (proxDec U (2 ^ x.1.lc + x.1.Q))
        (((2 ^ x.1.h : ℕ) : ℝ≥0∞) / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞))
          ^ (2 * (x.1.nC + x.1.rows)))
        ((((Fintype.card (Fin (2 ^ x.1.h)) - (x.1.e + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin (2 ^ x.1.h))) ^ x.1.Q * 1)
        τ hA1 hB0 with hal | hdoom
    · exact hal
    · exfalso
      apply hB
      refine ⟨i, lt_of_lt_of_le hi hn, x.1.opB U hbij (rtW pf.sqs) x.2.1 x.2.2 lg, ?_, hB0, hB1, hdoom⟩
      have hm : x.1.opB U hbij (rtW pf.sqs) x.2.1 x.2.2 lg
          ∈ (rtOps pf D i).map (fun y => y.1.opB U hbij (rtW pf.sqs) y.2.1 y.2.2 lg) :=
        List.mem_map.mpr ⟨x, hx, rfl⟩
      simpa [rtKBW, rtKind2, hi, RtKPart.ofOpBW, RtKPart.ofMap] using hm
  · simp [rtKAW, rtKind2, hi, RtKPart.nil] at hc

/-- **`hal_opA` (W16R2)**: on any output of the profile's shape with no doomed `opB` entrant, `opA`'s kind is alive at
the end. -/
theorem rh_hal_opAW (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf) (n : ℕ)
    (hn : pf.parts.length ≤ n) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (o : α) (h : RtGood Lq pf (rd o))
    (hB : ¬ (rtKBW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg (rtTr key domain Lq pf rd G o)) :
    (rtKAW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al n lg (rtTr key domain Lq pf rd G o) :=
  rh_KAW_al key domain hs Lq hL pf rd hL64 hv U hbij D hD n hn lg _
    (fun i hi => rh_win key domain Lq pf rd hv G o h D i hi) hB

variable (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ Lq)

include hU in
/-- **`hal_opB` at `rkData` (W16R2)**. -/
theorem rh_hal_opBW (ps : ℕ → RkPart K Lq) (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim)
    (eL : ℕ)
    (hD : (rkData U tag Lq h64 key domain hs hL pf ps acc lsc eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (n : ℕ) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length →
      Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW pf.sqs) (ps i).gA (ps i).nA (fun hdr => (acc i hdr).claims.a)
          (pf.off i + (pf.part i).oA) (pf.off i + (pf.part i).oBA)
          (pf.off i + (pf.part i).oA + ((ps i).nA + (ps i).gA.rows)) lg G τ)
        ∧ Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW pf.sqs) (ps i).gH (ps i).nH
          (fun hdr => (acc i hdr).claims.h ++ [lsc i])
          (pf.off i + (pf.part i).oH) (pf.off i + (pf.part i).oBH)
          (pf.off i + (pf.part i).oH + ((ps i).nH + (ps i).gH.rows)) lg G τ)
        ∧ Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW pf.sqs) (ps i).gX (ps i).nX
          (fun hdr => rkPend acc i hdr ++ (acc i hdr).claims.inp)
          (pf.off i + (pf.part i).oX) (pf.off i + (pf.part i).oBX)
          (pf.off i + (pf.part i).oX + ((ps i).nX + (ps i).gX.rows)) lg G τ)) :
    (rtKBW key domain hs Lq hL pf rd hL64 hv U hbij (rkData U tag Lq h64 key domain hs hL pf ps acc lsc eL) hD).Al
      n lg τ := by
  refine rh_KBW_al key domain hs Lq hL pf rd hL64 hv U hbij _ hD n lg τ (fun i hi x hx => ?_)
  obtain ⟨⟨wA⟩, ⟨wH⟩, ⟨wX⟩⟩ := h i hi
  simp only [rtOps, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact rh_opB_of U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ _ lg G τ wA
  · exact rh_opB_of U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ _ lg G τ wH
  · exact rh_opB_of U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ _ lg G τ wX

include hU in
/-- **`hal_opB` at `ebData` (W16R2)** (repair B: `RhOpWM` at part `0`, `RhOpW` elsewhere). -/
theorem eb_hal_opBW (rdx : List UInt8 → Option Dig) (ps : ℕ → RkPart K Lq)
    (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim) (eL : ℕ)
    (hD : (ebData U tag Lq h64 key domain hs hL rdx pf ps acc lsc eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (n : ℕ) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length →
      Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW pf.sqs) (ps i).gA (ps i).nA (fun hdr => (acc i hdr).claims.a)
          (pf.off i + (pf.part i).oA) (pf.off i + (pf.part i).oBA)
          (pf.off i + (pf.part i).oA + ((ps i).nA + (ps i).gA.rows)) lg G τ)
        ∧ Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW pf.sqs) (ps i).gH (ps i).nH
          (fun hdr => (acc i hdr).claims.h ++ [lsc i])
          (pf.off i + (pf.part i).oH) (pf.off i + (pf.part i).oBH)
          (pf.off i + (pf.part i).oH + ((ps i).nH + (ps i).gH.rows)) lg G τ)
        ∧ (EbXW U tag Lq h64 key domain hs hL rdx i (rtW pf.sqs) (ps i).gX (ps i).nX
          (fun hdr => rkPend acc i hdr ++ (acc i hdr).claims.inp)
          (pf.off i + (pf.part i).oX) (pf.off i + (pf.part i).oBX)
          (pf.off i + (pf.part i).oX + ((ps i).nX + (ps i).gX.rows)) lg G τ)) :
    (rtKBW key domain hs Lq hL pf rd hL64 hv U hbij (ebData U tag Lq h64 key domain hs hL rdx pf ps acc lsc eL) hD).Al
      n lg τ := by
  refine rh_KBW_al key domain hs Lq hL pf rd hL64 hv U hbij _ hD n lg τ (fun i hi x hx => ?_)
  obtain ⟨⟨wA⟩, ⟨wH⟩, hX⟩ := h i hi
  simp only [rtOps, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact rh_opB_of U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ _ lg G τ wA
  · exact rh_opB_of U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ _ lg G τ wH
  · rcases i with _ | i
    · obtain ⟨wX⟩ := hX
      exact eb_opB_of U hU hbij tag Lq h64 key domain hs hL rdx _ _ _ _ _ _ _ lg G τ wX
    · obtain ⟨wX⟩ := hX
      exact rh_opB_of U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ _ lg G τ wX

include hU in
/-- **`hal_M` at `rkData` (W16R2)**. -/
theorem rh_hal_MW (ps : ℕ → RkPart K Lq) (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim)
    (eL : ℕ)
    (hD : (rkData U tag Lq h64 key domain hs hL pf ps acc lsc eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (n : ℕ) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length →
      Nonempty (RhMW tag Lq h64 key domain hs hL (rtW pf.sqs) (ps i).S (ps i).k (ps i).mpos
        (fun hdr => (acc i hdr).fs ++ (acc i hdr).hostFs) (pf.off i + (pf.part i).pre) lg G τ)) :
    (rtKMW key domain hs Lq hL pf rd hL64 hv U hbij (rkData U tag Lq h64 key domain hs hL pf ps acc lsc eL) hD).Al
      n lg τ := by
  refine rh_KMW_al key domain hs Lq hL pf rd hL64 hv U hbij _ hD n lg τ (fun i hi => ?_)
  obtain ⟨w⟩ := h i hi
  exact rh_M_of U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ lg G τ w

include hU in
/-- **`hal_M` at `ebData` (W16R2)**. -/
theorem eb_hal_MW (rdx : List UInt8 → Option Dig) (ps : ℕ → RkPart K Lq)
    (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim) (eL : ℕ)
    (hD : (ebData U tag Lq h64 key domain hs hL rdx pf ps acc lsc eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (n : ℕ) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length →
      Nonempty (RhMW tag Lq h64 key domain hs hL (rtW pf.sqs) (ps i).S (ps i).k (ps i).mpos
        (fun hdr => (acc i hdr).fs ++ (acc i hdr).hostFs) (pf.off i + (pf.part i).pre) lg G τ)) :
    (rtKMW key domain hs Lq hL pf rd hL64 hv U hbij (ebData U tag Lq h64 key domain hs hL rdx pf ps acc lsc eL) hD).Al
      n lg τ := by
  refine rh_KMW_al key domain hs Lq hL pf rd hL64 hv U hbij _ hD n lg τ (fun i hi => ?_)
  obtain ⟨w⟩ := h i hi
  exact rh_M_of U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ lg G τ w

end OpBMHalW

/-! ## 3. Slots and squeeze-kind reductions for `ValidW` -/

section AliveRedW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)

/-- **The slots' kind's part `i` (W16R2) is the part's slots** at the log. -/
theorem ra_kslW_cs (i : ℕ) (hi : i < pf.parts.length) (P : List (QB Lq × Dig)) :
    (rtKslW key domain hs Lq hL pf rd hL64 hv U hbij D hD).cs i P = slotSubs U (slotsAt (D.sls i) P) := by
  unfold rtKslW rtKind1
  simp only [hi, ↓reduceDIte]
  rfl

/-- Past the profile's parts the slots' kind (W16R2) has none. -/
theorem ra_kslW_cs_out (i : ℕ) (hi : ¬ i < pf.parts.length) (P : List (QB Lq × Dig)) :
    (rtKslW key domain hs Lq hL pf rd hL64 hv U hbij D hD).cs i P = [] := by
  unfold rtKslW rtKind1
  simp only [hi, ↓reduceDIte]
  rfl

/-- **The slots' kind (W16R2) is alive at the end** when every slot of every part of the profile is. -/
theorem ra_KslW_al (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length → ∀ (k : ℕ) (sl : SlotX K Lq), (D.sls i)[k]? = some sl →
      subSt W1 (slotSub U (sl.at lg) (slotsLenX ((D.sls i).take k) + sl.s)) τ) :
    (rtKslW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al n lg τ := by
  intro i _ k c hc
  by_cases hi : i < pf.parts.length
  · rw [ra_kslW_cs key domain hs Lq hL pf rd hL64 hv U hbij D hD i hi, rt_slotSubs_getElem?] at hc
    obtain ⟨sl, hsl, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact h i hi k sl hsl
  · rw [ra_kslW_cs_out key domain hs Lq hL pf rd hL64 hv U hbij D hD i hi] at hc
    simp at hc

/-- **No doomed slot (W16R2)**: every slot of a part whose window the transcript reaches entered alive. -/
theorem ra_KslW_ent (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hnd : ¬ (rtKslW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) (i : ℕ) (hin : i < n)
    (hi : i < pf.parts.length) (k : ℕ) (sl : SlotX K Lq) (hk : (D.sls i)[k]? = some sl)
    (ha : slotsLenX ((D.sls i).take k) + sl.s ≤ τ.length) :
    (slotSub U (sl.at lg) (slotsLenX ((D.sls i).take k) + sl.s)).St
      (τ.take (slotsLenX ((D.sls i).take k) + sl.s)) [] := by
  by_contra hn
  apply hnd
  refine ⟨i, hin, slotSub U (sl.at lg) (slotsLenX ((D.sls i).take k) + sl.s), ?_, ha, tRem_W1 _, hn⟩
  rw [ra_kslW_cs key domain hs Lq hL pf rd hL64 hv U hbij D hD i hi]
  exact List.mem_of_getElem? (by rw [rt_slotSubs_getElem?, hk]; rfl)

theorem rtKR0W_eq_rtKsq :
    rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD
      = rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.r0 hD.r0 := rfl

theorem rtKR1W_eq_rtKsq :
    rtKR1W key domain hs Lq hL pf rd hL64 hv U hbij D hD
      = rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.r1 hD.r1 := rfl

theorem rtKH0W_eq_rtKsq :
    rtKH0W key domain hs Lq hL pf rd hL64 hv U hbij D hD
      = rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.h0 hD.h0 := rfl

theorem rtKH1W_eq_rtKsq :
    rtKH1W key domain hs Lq hL pf rd hL64 hv U hbij D hD
      = rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.h1 hD.h1 := rfl

theorem rtKLUW_eq_rtKsq :
    rtKLUW key domain hs Lq hL pf rd hL64 hv U hbij D hD
      = rtKsq key domain hs Lq hL pf rd hL64 hv U hbij D.eL (3 * D.eL) D.lu hD.lu := rfl

/-- `hal_R0`'s conclusion (W16R2) from every `r0` squeeze run's. -/
theorem ra_KR0W_al (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length → ∀ sx ∈ D.r0 i, subSt W1 (sqSub U sx lg) τ) :
    (rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al n lg τ :=
  ra_Ksq_al key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.r0 hD.r0 n lg τ h

/-- `hal_R1`'s conclusion (W16R2) from every `r1` squeeze run's. -/
theorem ra_KR1W_al (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length → ∀ sx ∈ D.r1 i, subSt W1 (sqSub U sx lg) τ) :
    (rtKR1W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al n lg τ :=
  ra_Ksq_al key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.r1 hD.r1 n lg τ h

/-- `hal_H0`'s conclusion (W16R2) from every `h0` squeeze run's. -/
theorem ra_KH0W_al (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length → ∀ sx ∈ D.h0 i, subSt W1 (sqSub U sx lg) τ) :
    (rtKH0W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al n lg τ :=
  ra_Ksq_al key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.h0 hD.h0 n lg τ h

/-- `hal_H1`'s conclusion (W16R2) from every `h1` squeeze run's. -/
theorem ra_KH1W_al (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length → ∀ sx ∈ D.h1 i, subSt W1 (sqSub U sx lg) τ) :
    (rtKH1W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al n lg τ :=
  ra_Ksq_al key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.h1 hD.h1 n lg τ h

/-- `hal_LU`'s conclusion (W16R2) from every LogUp run's. -/
theorem ra_KLUW_al (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length → ∀ sx ∈ D.lu i, subSt W1 (sqSub U sx lg) τ) :
    (rtKLUW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al n lg τ :=
  ra_Ksq_al key domain hs Lq hL pf rd hL64 hv U hbij D.eL (3 * D.eL) D.lu hD.lu n lg τ h

theorem ra_KR0W_ent (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hnd : ¬ (rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) (i : ℕ) (hin : i < n)
    (hi : i < pf.parts.length) (sx : SqX K Lq) (hmem : sx ∈ D.r0 i) (ha : sx.a ≤ τ.length) :
    sx.St lg (τ.take sx.a) [] :=
  ra_Ksq_ent key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.r0 hD.r0 n lg τ hnd i hin hi sx hmem ha

theorem ra_KR1W_ent (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hnd : ¬ (rtKR1W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) (i : ℕ) (hin : i < n)
    (hi : i < pf.parts.length) (sx : SqX K Lq) (hmem : sx ∈ D.r1 i) (ha : sx.a ≤ τ.length) :
    sx.St lg (τ.take sx.a) [] :=
  ra_Ksq_ent key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.r1 hD.r1 n lg τ hnd i hin hi sx hmem ha

theorem ra_KH0W_ent (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hnd : ¬ (rtKH0W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) (i : ℕ) (hin : i < n)
    (hi : i < pf.parts.length) (sx : SqX K Lq) (hmem : sx ∈ D.h0 i) (ha : sx.a ≤ τ.length) :
    sx.St lg (τ.take sx.a) [] :=
  ra_Ksq_ent key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.h0 hD.h0 n lg τ hnd i hin hi sx hmem ha

theorem ra_KH1W_ent (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hnd : ¬ (rtKH1W key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) (i : ℕ) (hin : i < n)
    (hi : i < pf.parts.length) (sx : SqX K Lq) (hmem : sx ∈ D.h1 i) (ha : sx.a ≤ τ.length) :
    sx.St lg (τ.take sx.a) [] :=
  ra_Ksq_ent key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.h1 hD.h1 n lg τ hnd i hin hi sx hmem ha

theorem ra_KLUW_ent (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hnd : ¬ (rtKLUW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) (i : ℕ) (hin : i < n)
    (hi : i < pf.parts.length) (sx : SqX K Lq) (hmem : sx ∈ D.lu i) (ha : sx.a ≤ τ.length) :
    sx.St lg (τ.take sx.a) [] :=
  ra_Ksq_ent key domain hs Lq hL pf rd hL64 hv U hbij D.eL (3 * D.eL) D.lu hD.lu n lg τ hnd i hin hi sx hmem ha

end AliveRedW

/-! ## 4. Classify-run slot, define, and LogUp alive conclusions for `ValidW` -/

section AliveHalW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Hdr : Type} {key : Option Dig} {domain : List UInt8} {Lq : ℕ}
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq) (hL64 : Lq < 2 ^ 64)
  (Lb : ℕ) (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
  (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
  (Pk : ℕ → Block.BlockParams) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
  (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
  (bndCheck : ClsStmt Hdr → ℕ → List Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- **`hal_slots`'s conclusion on the classify run (W16R2)** for `blockSchedX` (`ra_hal_sl` at `ValidW`). -/
theorem ra_hal_slW (hU : U ^ 2 = algebraMap GF K 7) (hL81 : 81 ≤ Lq)
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom) (absOf : QB Lq → Option (List UInt8))
    (F : (k : ℕ) → Block.Cuts3 Lq → Block.RootsO → (j : ℕ) → Block.Seen →
      (Fin ((Block.slotShape (Pk k) j).1 + (Block.slotShape (Pk k) j).2.1) → K) → K)
    (hslB : ∀ k, k < Lb → D.sls (k + 1) = Block.blockSchedX (Pk k) (R.pf.off (k + 1) + 5) absOf (F k))
    (n : ℕ) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (s : ClsStmt Hdr) (segs : ClsReceipt)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G) s segs = .ok ())
    (hterm : ∀ k, k < Lb → RaTermAt U key domain (Pk k) (R.pf.off (k + 1) + 5) absOf (F k) G lg (R.tr G (s, segs)))
    (hS0 : allSt W1 (slotSubs U (slotsAt (D.sls 0) lg)) (R.tr G (s, segs)))
    (hS1 : allSt W1 (slotSubs U (slotsAt (D.sls (Lb + 1)) lg)) (R.tr G (s, segs))) :
    (rtKslW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Al n lg (R.tr G (s, segs)) := by
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  have h64' : Lq < 18446744073709551616 := by
    have h := hL64
    norm_num at h
    exact h
  have hgeomB : ∀ k j, j < (Pk k).geom.slots.length → 1 ≤ (Block.slotShape (Pk k) j).2.2
      ∧ (Block.slotShape (Pk k) j).2.2 < gP ∧ 56 + 16 * ((Block.slotShape (Pk k) j).2.2 + 1) ≤ Lq
      ∧ 55 + 16 * Block.slotTerms (Pk k) j ≤ Lq := by
    intro k j hj
    obtain ⟨h1, h2, h3⟩ := (bp k).hgeomL j hj
    refine ⟨h1, ?_, h2, h3⟩
    show (Block.slotShape (Pk k) j).2.2 < 18446744069414584321
    omega
  intro i _
  by_cases hi : i < R.pf.parts.length
  · rw [ra_kslW_cs key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD i hi]
    rcases i with _ | k
    · exact hS0
    · by_cases hk : k < Lb
      · obtain ⟨hdr, core, bga, rs, acc, T, hsa, hT, htr⟩ := ra_blk_acc Pk sgeom check paths digest bRows bLogN
          bndCheck bndOpen R hv G s segs hE (k + 1) k _
          (ra_blk_seg Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN bndCheck bndOpen
            R cx0 pin pout bp wXk gXk mXk hσ k hk) (bp k) (hgeo k)
        rw [hslB k hk, htr]
        exact ra_blk_slots_alive U hU key domain hs hL hL64 hL81 (Pk k) _ absOf (F k) (hgeomB k) (bp k).hgt G lg hdr
          core bga rs acc hsa (hterm k hk hdr core bga rs acc T hsa hT htr) T hT
      · have hk' : k = Lb := by omega
        rw [hk']
        exact hS1
  · rw [ra_kslW_cs_out key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD i hi]
    intro j c hc
    simp at hc

/-- **`hal_slots`'s conclusion on the classify run (W16R2)** for `blockSchedXB` (`ra_hal_slB` at `ValidW`). -/
theorem ra_hal_slBW (hU : U ^ 2 = algebraMap GF K 7) (hL81 : 81 ≤ Lq)
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom) (absOf : QB Lq → Option (List UInt8))
    (F : (k : ℕ) → Block.Cuts3 Lq → Block.RootsO → Block.HdrX Lq → (j : ℕ) → Block.Seen →
      (Fin ((Block.slotShape (Pk k) j).1 + (Block.slotShape (Pk k) j).2.1) → K) → K)
    (hslB : ∀ k, k < Lb → D.sls (k + 1) = Block.blockSchedXB (Pk k) (R.pf.off (k + 1) + 5) absOf (F k))
    (n : ℕ) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (s : ClsStmt Hdr) (segs : ClsReceipt)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G) s segs = .ok ())
    (hterm : ∀ k, k < Lb → RaTermAtB U key domain (Pk k) (R.pf.off (k + 1) + 5) absOf (F k) G lg (R.tr G (s, segs)))
    (hS0 : allSt W1 (slotSubs U (slotsAt (D.sls 0) lg)) (R.tr G (s, segs)))
    (hS1 : allSt W1 (slotSubs U (slotsAt (D.sls (Lb + 1)) lg)) (R.tr G (s, segs))) :
    (rtKslW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Al n lg (R.tr G (s, segs)) := by
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  have h64' : Lq < 18446744073709551616 := by
    have h := hL64
    norm_num at h
    exact h
  have hgeomB : ∀ k j, j < (Pk k).geom.slots.length → 1 ≤ (Block.slotShape (Pk k) j).2.2
      ∧ (Block.slotShape (Pk k) j).2.2 < gP ∧ 56 + 16 * ((Block.slotShape (Pk k) j).2.2 + 1) ≤ Lq
      ∧ 55 + 16 * Block.slotTerms (Pk k) j ≤ Lq := by
    intro k j hj
    obtain ⟨h1, h2, h3⟩ := (bp k).hgeomL j hj
    refine ⟨h1, ?_, h2, h3⟩
    show (Block.slotShape (Pk k) j).2.2 < 18446744069414584321
    omega
  intro i _
  by_cases hi : i < R.pf.parts.length
  · rw [ra_kslW_cs key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD i hi]
    rcases i with _ | k
    · exact hS0
    · by_cases hk : k < Lb
      · obtain ⟨hdr, core, bga, rs, acc, T, hsa, hT, htr⟩ := ra_blk_acc Pk sgeom check paths digest bRows bLogN
          bndCheck bndOpen R hv G s segs hE (k + 1) k _
          (ra_blk_seg Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN bndCheck bndOpen
            R cx0 pin pout bp wXk gXk mXk hσ k hk) (bp k) (hgeo k)
        have hterm' := hterm k hk hdr core bga rs acc T hsa hT htr
        rw [ra_blk_hdrX key domain (Pk k) _ absOf G lg _ hdr core bga rs acc T hsa htr] at hterm'
        rw [hslB k hk, htr]
        exact ra_blk_slots_aliveB U hU key domain hs hL hL64 hL81 (Pk k) _ absOf (F k) (hgeomB k) (bp k).hgt G lg hdr
          core bga rs acc hsa hterm' T hT
      · have hk' : k = Lb := by omega
        rw [hk']
        exact hS1
  · rw [ra_kslW_cs_out key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD i hi]
    intro j c hc
    simp at hc

/-- **`hal_R0` (W16R2)** via verbatim `ra_hal_defB`. -/
theorem ra_hal_r0BW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom) (absOf : QB Lq → Option (List UInt8))
    (n : ℕ) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (s : ClsStmt Hdr) (segs : ClsReceipt)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G) s segs = .ok ())
    (hB : ∀ k, k < Lb → ∀ sx ∈ D.r0 (k + 1),
      RaDefAtB U key domain (Pk k) (R.pf.off (k + 1) + 5) absOf G lg (R.tr G (s, segs)) sx)
    (hS0 : ∀ sx ∈ D.r0 0, subSt W1 (sqSub U sx lg) (R.tr G (s, segs)))
    (hS1 : ∀ sx ∈ D.r0 (Lb + 1), subSt W1 (sqSub U sx lg) (R.tr G (s, segs))) :
    (rtKR0W key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Al n lg (R.tr G (s, segs)) :=
  ra_hal_defB U hbij hs hL hL64 Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN
    bndCheck bndOpen 80 (80 * 451) D.r0 R hv hD.r0 cx0 pin pout bp wXk gXk mXk hσ hgeo absOf n lg G s segs hE hB hS0 hS1

/-- **`hal_R1` (W16R2)** via verbatim `ra_hal_defB`. -/
theorem ra_hal_r1BW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom) (absOf : QB Lq → Option (List UInt8))
    (n : ℕ) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (s : ClsStmt Hdr) (segs : ClsReceipt)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G) s segs = .ok ())
    (hB : ∀ k, k < Lb → ∀ sx ∈ D.r1 (k + 1),
      RaDefAtB U key domain (Pk k) (R.pf.off (k + 1) + 5) absOf G lg (R.tr G (s, segs)) sx)
    (hS0 : ∀ sx ∈ D.r1 0, subSt W1 (sqSub U sx lg) (R.tr G (s, segs)))
    (hS1 : ∀ sx ∈ D.r1 (Lb + 1), subSt W1 (sqSub U sx lg) (R.tr G (s, segs))) :
    (rtKR1W key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Al n lg (R.tr G (s, segs)) :=
  ra_hal_defB U hbij hs hL hL64 Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN
    bndCheck bndOpen 80 (80 * 451) D.r1 R hv hD.r1 cx0 pin pout bp wXk gXk mXk hσ hgeo absOf n lg G s segs hE hB hS0 hS1

/-- **`hal_H0` (W16R2)** via verbatim `ra_hal_defB`. -/
theorem ra_hal_h0BW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom) (absOf : QB Lq → Option (List UInt8))
    (n : ℕ) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (s : ClsStmt Hdr) (segs : ClsReceipt)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G) s segs = .ok ())
    (hB : ∀ k, k < Lb → ∀ sx ∈ D.h0 (k + 1),
      RaDefAtB U key domain (Pk k) (R.pf.off (k + 1) + 5) absOf G lg (R.tr G (s, segs)) sx)
    (hS0 : ∀ sx ∈ D.h0 0, subSt W1 (sqSub U sx lg) (R.tr G (s, segs)))
    (hS1 : ∀ sx ∈ D.h0 (Lb + 1), subSt W1 (sqSub U sx lg) (R.tr G (s, segs))) :
    (rtKH0W key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Al n lg (R.tr G (s, segs)) :=
  ra_hal_defB U hbij hs hL hL64 Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN
    bndCheck bndOpen 80 (80 * 451) D.h0 R hv hD.h0 cx0 pin pout bp wXk gXk mXk hσ hgeo absOf n lg G s segs hE hB hS0 hS1

/-- **`hal_H1` (W16R2)** via verbatim `ra_hal_defB`. -/
theorem ra_hal_h1BW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom) (absOf : QB Lq → Option (List UInt8))
    (n : ℕ) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (s : ClsStmt Hdr) (segs : ClsReceipt)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G) s segs = .ok ())
    (hB : ∀ k, k < Lb → ∀ sx ∈ D.h1 (k + 1),
      RaDefAtB U key domain (Pk k) (R.pf.off (k + 1) + 5) absOf G lg (R.tr G (s, segs)) sx)
    (hS0 : ∀ sx ∈ D.h1 0, subSt W1 (sqSub U sx lg) (R.tr G (s, segs)))
    (hS1 : ∀ sx ∈ D.h1 (Lb + 1), subSt W1 (sqSub U sx lg) (R.tr G (s, segs))) :
    (rtKH1W key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Al n lg (R.tr G (s, segs)) :=
  ra_hal_defB U hbij hs hL hL64 Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN
    bndCheck bndOpen 80 (80 * 451) D.h1 R hv hD.h1 cx0 pin pout bp wXk gXk mXk hσ hgeo absOf n lg G s segs hE hB hS0 hS1

/-- **`hal_LU` (W16R2)** via verbatim `ra_hal_luB`. -/
theorem ra_hal_luBW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (hgeo : ∀ k s, (sgeom s k).g = (Pk k).geom) (absOf : QB Lq → Option (List UInt8))
    {ι π κ : ℕ → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (π k)] [∀ k, Fintype (κ k)]
    (Alk : (k : ℕ) → List (QB Lq × Dig) × Option (List UInt8) → ι k ⊕ (π k ⊕ π k) → Tup K) (T : (k : ℕ) → κ k → Tup K)
    (mlk : (k : ℕ) → List (QB Lq × Dig) × Option (List UInt8) → κ k → K)
    (n : ℕ) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (s : ClsStmt Hdr) (segs : ClsReceipt)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G) s segs = .ok ())
    (hB : ∀ k, k < Lb → ∀ sx ∈ D.lu (k + 1),
      RaLkAtB U key domain (Pk k) (R.pf.off (k + 1) + 5) absOf (Alk k) (T k) (mlk k) G lg (R.tr G (s, segs)) sx)
    (hS0 : ∀ sx ∈ D.lu 0, subSt W1 (sqSub U sx lg) (R.tr G (s, segs)))
    (hS1 : ∀ sx ∈ D.lu (Lb + 1), subSt W1 (sqSub U sx lg) (R.tr G (s, segs))) :
    (rtKLUW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD).Al n lg (R.tr G (s, segs)) :=
  ra_hal_luB U hbij hs hL hL64 Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN
    bndCheck bndOpen D.eL (3 * D.eL) D.lu R hv hD.lu cx0 pin pout bp wXk gXk mXk hσ hgeo absOf Alk T mlk n lg G s
    segs hE hB hS0 hS1

end AliveHalW

/-! ## 5. Doom covers for `ValidW` / `rtKoW` -/

section DoomW

open ZK60.Exec.Block (defSq defSqB tHistD defPos lkSq lkSqB Hist rootsAt cuts3 cutO absAt Cuts3 RootsO HdrX hdrX)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)

/-- **A squeeze run of part `i`'s define or LogUp lists with a false header state is a doomed entrant of `rtKoW`.** -/
theorem rd_some_sqW (n i : ℕ) (hi : i < pf.parts.length) (hin : i < n) (lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) (sx : SqX K Lq)
    (hsx : sx ∈ D.r0 i ∨ sx ∈ D.r1 i ∨ sx ∈ D.h0 i ∨ sx ∈ D.h1 i ∨ sx ∈ D.lu i)
    (ha : sx.a ≤ τ.length) (hn : ¬ sx.St lg (τ.take sx.a) []) :
    RcSome (rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD) n lg τ := by
  have he := rd_entD_sq Lq U sx lg τ ha hn
  rcases hsx with h | h | h | h | h
  · refine ⟨rtKR0W key domain hs Lq hL pf rd hL64 hv U hbij D hD, ?_, i, hin, sqSub U sx lg, ?_, he⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))
    · show sqSub U sx lg ∈ (rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.r0 hD.r0).cs i lg
      rw [rd_ksq_cs key domain hs Lq hL pf rd hL64 hv U hbij _ _ _ _ i hi]
      exact List.mem_map_of_mem h
  · refine ⟨rtKR1W key domain hs Lq hL pf rd hL64 hv U hbij D hD, ?_, i, hin, sqSub U sx lg, ?_, he⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
    · show sqSub U sx lg ∈ (rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.r1 hD.r1).cs i lg
      rw [rd_ksq_cs key domain hs Lq hL pf rd hL64 hv U hbij _ _ _ _ i hi]
      exact List.mem_map_of_mem h
  · refine ⟨rtKH0W key domain hs Lq hL pf rd hL64 hv U hbij D hD, ?_, i, hin, sqSub U sx lg, ?_, he⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · show sqSub U sx lg ∈ (rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.h0 hD.h0).cs i lg
      rw [rd_ksq_cs key domain hs Lq hL pf rd hL64 hv U hbij _ _ _ _ i hi]
      exact List.mem_map_of_mem h
  · refine ⟨rtKH1W key domain hs Lq hL pf rd hL64 hv U hbij D hD, ?_, i, hin, sqSub U sx lg, ?_, he⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · show sqSub U sx lg ∈ (rtKsq key domain hs Lq hL pf rd hL64 hv U hbij 80 (80 * 451) D.h1 hD.h1).cs i lg
      rw [rd_ksq_cs key domain hs Lq hL pf rd hL64 hv U hbij _ _ _ _ i hi]
      exact List.mem_map_of_mem h
  · refine ⟨rtKLUW key domain hs Lq hL pf rd hL64 hv U hbij D hD, ?_, i, hin, sqSub U sx lg, ?_, he⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self)))))))
    · show sqSub U sx lg ∈ (rtKsq key domain hs Lq hL pf rd hL64 hv U hbij D.eL (3 * D.eL) D.lu hD.lu).cs i lg
      rw [rd_ksq_cs key domain hs Lq hL pf rd hL64 hv U hbij _ _ _ _ i hi]
      exact List.mem_map_of_mem h

/-- **`rd_def_some` at `ValidW` / `rtKoW`.** -/
theorem rd_def_someW (n i : ℕ) (hi : i < pf.parts.length) (hin : i < n) (lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) {P : ZK60.Exec.Block.BlockParams} {hdrLen : ℕ} {absOf : QB Lq → Option (List UInt8)}
    (Φ : Cuts3 Lq → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K) (dg : ℕ → ℕ) (s : ℕ)
    (Gd : Cuts3 Lq → RootsO → ℕ → Hist → Prop) (hΦ : ∀ cu rt h, (∀ y, Φ cu rt s h y = 0) → Gd cu rt s h)
    (hmem : defSq P hdrLen absOf Φ dg s ∈ D.r0 i ∨ defSq P hdrLen absOf Φ dg s ∈ D.r1 i
      ∨ defSq P hdrLen absOf Φ dg s ∈ D.h0 i ∨ defSq P hdrLen absOf Φ dg s ∈ D.h1 i)
    (hlen : defPos P hdrLen s ≤ τ.length) (h : Hist) (rest : List (TItem × Dig))
    (hh : tHistD P hdrLen s (τ.take (defPos P hdrLen s)) = some (h, rest))
    (hg : ¬ Gd (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ) s h) :
    RcSome (rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD) n lg τ := by
  have hr : rootsAt hdrLen (τ.take (defPos P hdrLen s)) = rootsAt hdrLen τ :=
    rd_rootsAt_take τ hdrLen _ (by unfold defPos; omega)
  have hg' : ¬ Gd (cuts3 absOf lg (rootsAt hdrLen (τ.take (defPos P hdrLen s))))
      (rootsAt hdrLen (τ.take (defPos P hdrLen s))) s h := by
    rw [hr]
    exact hg
  have hn : ¬ (defSq P hdrLen absOf Φ dg s).St lg (τ.take (defPos P hdrLen s)) [] :=
    rd_defSq_doom (dg := dg) Gd hΦ lg _ h rest hh hg'
  refine rd_some_sqW key domain hs Lq hL pf rd hL64 hv U hbij D hD n i hi hin lg τ _ ?_ hlen hn
  rcases hmem with h' | h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr (Or.inl h'))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h')))

/-- **`rd_lu_some` at `ValidW` / `rtKoW`.** -/
theorem rd_lu_someW {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ] (n i : ℕ) (hi : i < pf.parts.length)
    (hin : i < n) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) (hdrLen : ℕ)
    (absOf : QB Lq → Option (List UInt8)) (Alk : List (QB Lq × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K)
    (mlk : List (QB Lq × Dig) → κ → K) (hmem : lkSq hdrLen absOf Alk T mlk ∈ D.lu i)
    (hlen : hdrLen + 4 ≤ τ.length) (hout : ∃ l, ∀ j, T j ≠ Alk (cutO absOf (absAt τ hdrLen) lg) l) :
    RcSome (rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD) n lg τ := by
  have hn : ¬ (lkSq hdrLen absOf Alk T mlk).St lg (τ.take (lkSq hdrLen absOf Alk T mlk).a) [] := by
    refine rd_lkSq_doom hdrLen absOf Alk T mlk lg _ ?_
    show ∃ l, ∀ j, T j ≠ Alk (cutO absOf (absAt (τ.take (hdrLen + 4)) hdrLen) lg) l
    rw [rd_absAt_take τ (hdrLen + 4) hdrLen (by omega)]
    exact hout
  exact rd_some_sqW key domain hs Lq hL pf rd hL64 hv U hbij D hD n i hi hin lg τ _
    (Or.inr (Or.inr (Or.inr (Or.inr hmem)))) hlen hn

/-- **`rd_defB_some` at `ValidW` / `rtKoW`** (for `defSqB`). -/
theorem rd_defB_someW (n i : ℕ) (hi : i < pf.parts.length) (hin : i < n) (lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) {P : ZK60.Exec.Block.BlockParams} {hdrLen : ℕ} {absOf : QB Lq → Option (List UInt8)}
    (Φ : Cuts3 Lq → RootsO → HdrX Lq → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K) (dg : ℕ → ℕ) (s : ℕ)
    (Gd : Cuts3 Lq → RootsO → HdrX Lq → ℕ → Hist → Prop)
    (hΦ : ∀ cu rt hx h, (∀ y, Φ cu rt hx s h y = 0) → Gd cu rt hx s h)
    (hmem : defSqB P hdrLen absOf Φ dg s ∈ D.r0 i ∨ defSqB P hdrLen absOf Φ dg s ∈ D.r1 i
      ∨ defSqB P hdrLen absOf Φ dg s ∈ D.h0 i ∨ defSqB P hdrLen absOf Φ dg s ∈ D.h1 i)
    (hlen : defPos P hdrLen s ≤ τ.length) (h : Hist) (rest : List (TItem × Dig))
    (hh : tHistD P hdrLen s (τ.take (defPos P hdrLen s)) = some (h, rest))
    (hg : ¬ Gd (cuts3 absOf lg (rootsAt hdrLen τ)) (rootsAt hdrLen τ) (hdrX absOf lg hdrLen τ) s h) :
    RcSome (rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD) n lg τ := by
  have hr : rootsAt hdrLen (τ.take (defPos P hdrLen s)) = rootsAt hdrLen τ :=
    rd_rootsAt_take τ hdrLen _ (by unfold defPos; omega)
  have hhx : hdrX absOf lg hdrLen (τ.take (defPos P hdrLen s)) = hdrX absOf lg hdrLen τ :=
    rd_hdrX_take absOf lg τ hdrLen _ (by unfold defPos; omega)
  have hg' : ¬ Gd (cuts3 absOf lg (rootsAt hdrLen (τ.take (defPos P hdrLen s))))
      (rootsAt hdrLen (τ.take (defPos P hdrLen s))) (hdrX absOf lg hdrLen (τ.take (defPos P hdrLen s))) s h := by
    rw [hr, hhx]
    exact hg
  have hn : ¬ (defSqB P hdrLen absOf Φ dg s).St lg (τ.take (defPos P hdrLen s)) [] :=
    rd_defSqB_doom (dg := dg) Gd hΦ lg _ h rest hh hg'
  refine rd_some_sqW key domain hs Lq hL pf rd hL64 hv U hbij D hD n i hi hin lg τ _ ?_ hlen hn
  rcases hmem with h' | h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr (Or.inl h'))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h')))

/-- **`rd_luB_some` at `ValidW` / `rtKoW`** (for `lkSqB`). -/
theorem rd_luB_someW {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ] (n i : ℕ) (hi : i < pf.parts.length)
    (hin : i < n) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) (hdrLen : ℕ)
    (absOf : QB Lq → Option (List UInt8))
    (Alk : List (QB Lq × Dig) × Option (List UInt8) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K)
    (mlk : List (QB Lq × Dig) × Option (List UInt8) → κ → K)
    (hmem : lkSqB hdrLen absOf Alk T mlk ∈ D.lu i)
    (hlen : hdrLen + 4 ≤ τ.length)
    (hout : ∃ l, ∀ j, T j ≠ Alk (cutO absOf (absAt τ hdrLen) lg, absAt τ hdrLen) l) :
    RcSome (rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD) n lg τ := by
  have hn : ¬ (lkSqB hdrLen absOf Alk T mlk).St lg (τ.take (lkSqB hdrLen absOf Alk T mlk).a) [] := by
    refine rd_lkSqB_doom hdrLen absOf Alk T mlk lg _ ?_
    show ∃ l, ∀ j, T j ≠ Alk (cutO absOf (absAt (τ.take (hdrLen + 4)) hdrLen) lg, absAt (τ.take (hdrLen + 4)) hdrLen) l
    rw [rd_absAt_take τ (hdrLen + 4) hdrLen (by omega)]
    exact hout
  exact rd_some_sqW key domain hs Lq hL pf rd hL64 hv U hbij D hD n i hi hin lg τ _
    (Or.inr (Or.inr (Or.inr (Or.inr hmem)))) hlen hn

/-- **`rd_cover_of_sq` at `ValidW` / `rtKoW`.** -/
theorem rd_cover_of_sqW (n : ℕ) (Acc Bad : OC (QB Lq) Dig α → (QB Lq → Dig) → Prop)
    (hsq : ∀ (A : OC (QB Lq) Dig α) (G : QB Lq → Dig), Acc A G → Bad A G →
      ∃ j, j < pf.parts.length ∧ j < n ∧ ∃ sx : SqX K Lq,
        (sx ∈ D.r0 j ∨ sx ∈ D.r1 j ∨ sx ∈ D.h0 j ∨ sx ∈ D.h1 j ∨ sx ∈ D.lu j)
        ∧ sx.a ≤ (rtTr key domain Lq pf rd G (A.run G)).length
        ∧ ¬ sx.St (A.runLog G).2 ((rtTr key domain Lq pf rd G (A.run G)).take sx.a) []) :
    ∀ (A : OC (QB Lq) Dig α) (G : QB Lq → Dig), Acc A G → Bad A G →
      ∃ K' ∈ rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD,
        K'.Dm n (A.runLog G).2 (rtTr key domain Lq pf rd G (A.run G)) := by
  intro A G hacc hbad
  obtain ⟨j, hj, hjn, sx, hmem, ha, hst⟩ := hsq A G hacc hbad
  exact rd_some_sqW key domain hs Lq hL pf rd hL64 hv U hbij D hD n j hj hjn _ _ sx hmem ha hst

/-- **A slot of part `i`'s list with a false header state is a doomed entrant of `rtKoW`.** -/
theorem stg_some_slW (n i : ℕ) (hi : i < pf.parts.length) (hin : i < n) (lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig)) (k : ℕ) (sl : SlotX K Lq) (hk : (D.sls i)[k]? = some sl)
    (ha : slotsLenX ((D.sls i).take k) + sl.s ≤ τ.length)
    (hn : ¬ (slotSub U (sl.at lg) (slotsLenX ((D.sls i).take k) + sl.s)).St
      (τ.take (slotsLenX ((D.sls i).take k) + sl.s)) []) :
    RcSome (rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD) n lg τ := by
  refine ⟨rtKslW key domain hs Lq hL pf rd hL64 hv U hbij D hD, ?_, i, hin,
    slotSub U (sl.at lg) (slotsLenX ((D.sls i).take k) + sl.s), ?_, ha, tRem_W1 _, hn⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · rw [ra_kslW_cs key domain hs Lq hL pf rd hL64 hv U hbij D hD i hi]
    exact List.mem_of_getElem? (by rw [rt_slotSubs_getElem?, hk]; rfl)

/-- **A stage's doom at a reading is a doomed entrant of `rtKoW`** (`stg_cover_rd` at `ValidW`). -/
theorem stg_cover_rdW (n i : ℕ) (hi : i < pf.parts.length) (hin : i < n) (P0 : Block.BlockParams)
    (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (hostOf : ℕ → List (ℕ × ℕ)) (absOf : QB Lq → Option (List UInt8))
    (F : (ℕ → List (QB Lq × Dig)) → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (Φ : (ℕ → List (QB Lq × Dig)) → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K)
    (dg : ℕ → ℕ) (e : ℕ) (Λ : (ℕ → List (QB Lq × Dig)) → List (List UInt8 × K) → Prop)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) (hdr : List Op) (core : Block.Core)
    (ch : List Fp2) (rs : List Block.SlotRec) (hrd : StgRd key domain Lq Pof m hdrLen bgaOf G τ hdr core ch rs)
    (hP : StgSame P0 (Pof ch)) (hgt : (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hS : D.sls i = stgSchedX P0 m hdrLen hostOf absOf F) (hR : D.r0 i = stgDefs P0 m hdrLen absOf Φ dg)
    (hLU : D.lu i = [stgLkSq m hdrLen e absOf Λ])
    (hdoom : StgDoomAt U key domain P0 Pof m hdrLen bgaOf hostOf absOf F Φ dg e Λ G lg τ) :
    RcSome (rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD) n lg τ := by
  have hslen : core.slots.length = (Pof ch).geom.slots.length := hrd.2.2.2.1.1
  rcases hdoom hdr core ch rs hrd with ⟨k, hk, hn⟩ | hn | ⟨k, q, hq, hn⟩
  · have hkl : k < core.slots.length := by
      rw [hslen, ← hP.2]
      exact List.mem_range.mp (List.mem_filter.mp hk).1
    obtain ⟨q, hq⟩ : ∃ q, core.slots[k]? = some q := ⟨_, List.getElem?_eq_getElem hkl⟩
    obtain ⟨h1, h2⟩ := stg_rd_def key domain Pof m hdrLen bgaOf G τ hdr core ch rs hrd hgt k q hq
    have ha : (stgDefSq P0 m hdrLen absOf Φ dg k).a = stgDefPos (Pof ch) m hdrLen k := stg_stgDefPos hP m hdrLen k
    refine rd_some_sqW key domain hs Lq hL pf rd hL64 hv U hbij D hD n i hi hin lg τ
      (stgDefSq P0 m hdrLen absOf Φ dg k) (Or.inl ?_) (by rw [ha]; exact h2) ?_
    · rw [hR]
      exact List.mem_map_of_mem hk
    · rw [ha, h1]
      exact hn
  · obtain ⟨h1, h2⟩ := stg_rd_head key domain Pof m hdrLen bgaOf G τ hdr core ch rs hrd
    refine rd_some_sqW key domain hs Lq hL pf rd hL64 hv U hbij D hD n i hi hin lg τ
      (stgLkSq m hdrLen e absOf Λ) (Or.inr (Or.inr (Or.inr (Or.inr ?_)))) h2 ?_
    · rw [hLU]
      exact List.mem_singleton_self _
    · show ¬ (stgLkSq m hdrLen e absOf Λ).St lg (τ.take (hdrLen + 4)) []
      rw [h1]
      exact hn
  · have hkl : k < core.slots.length := (List.getElem?_eq_some_iff.mp hq).1
    have hk0 : k < P0.geom.slots.length := by rw [hP.2, ← hslen]; exact hkl
    obtain ⟨h1, h2⟩ := stg_rd_slot key domain Pof m hdrLen bgaOf G τ hdr core ch rs hrd hgt k q hq
    have hsl : (D.sls i)[k]? = some (stgSlotX P0 m hdrLen hostOf absOf F k) := by
      rw [hS]
      exact (stgSchedX_get P0 m hdrLen hostOf absOf F k _).mpr ⟨hk0, rfl⟩
    have hwin : slotsLenX ((D.sls i).take k) + (stgSlotX P0 m hdrLen hostOf absOf F k).s
        = stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3) := by
      rw [hS, stg_win P0 m hdrLen hostOf absOf F k hk0.le, stg_stgDefPos hP, hP.1]
    have hwin0 : stgDefPos P0 m hdrLen k + (P0.draws k + 3)
        = stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3) := by
      rw [stg_stgDefPos hP, hP.1]
    refine stg_some_slW key domain hs Lq hL pf rd hL64 hv U hbij D hD n i hi hin lg τ k _ hsl
      (by rw [hwin]; exact h2) ?_
    rw [hwin, h1, ← hwin0]
    exact hn

/-- **A stage's view doom at a reading is a doomed entrant of `rtKoW`** (`stg_cover_rdV` at `ValidW`). -/
theorem stg_cover_rdVW (n i : ℕ) (hi : i < pf.parts.length) (hin : i < n) (P0 : Block.BlockParams)
    (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (hostOf : ℕ → List (ℕ × ℕ)) (absOf : QB Lq → Option (List UInt8))
    (F : StgVw Lq → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (Φ : StgVw Lq → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K)
    (dg : ℕ → ℕ) (e : ℕ) (Λ : StgVw Lq → List (List UInt8 × K) → Prop)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) (hdr : List Op) (core : Block.Core)
    (ch : List Fp2) (rs : List Block.SlotRec) (hrd : StgRd key domain Lq Pof m hdrLen bgaOf G τ hdr core ch rs)
    (hP : StgSame P0 (Pof ch)) (hgt : (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hS : D.sls i = stgSchedV P0 m hdrLen hostOf absOf F) (hR : D.r0 i = stgDefsV P0 m hdrLen absOf Φ dg)
    (hLU : D.lu i = [stgLkSqV m hdrLen e absOf Λ])
    (hdoom : StgDoomAtV U key domain P0 Pof m hdrLen bgaOf hostOf absOf F Φ dg e Λ G lg τ) :
    RcSome (rtKoW key domain hs Lq hL pf rd hL64 hv U hbij D hD) n lg τ := by
  have hslen : core.slots.length = (Pof ch).geom.slots.length := hrd.2.2.2.1.1
  rcases hdoom hdr core ch rs hrd with ⟨k, hk, hn⟩ | hn | ⟨k, q, hq, hn⟩
  · have hkl : k < core.slots.length := by
      rw [hslen, ← hP.2]
      exact List.mem_range.mp (List.mem_filter.mp hk).1
    obtain ⟨q, hq⟩ : ∃ q, core.slots[k]? = some q := ⟨_, List.getElem?_eq_getElem hkl⟩
    obtain ⟨h1, h2⟩ := stg_rd_def key domain Pof m hdrLen bgaOf G τ hdr core ch rs hrd hgt k q hq
    have ha : (stgDefSqV P0 m hdrLen absOf Φ dg k).a = stgDefPos (Pof ch) m hdrLen k := stg_stgDefPos hP m hdrLen k
    refine rd_some_sqW key domain hs Lq hL pf rd hL64 hv U hbij D hD n i hi hin lg τ
      (stgDefSqV P0 m hdrLen absOf Φ dg k) (Or.inl ?_) (by rw [ha]; exact h2) ?_
    · rw [hR]
      exact List.mem_map_of_mem hk
    · rw [ha, h1]
      exact hn
  · obtain ⟨h1, h2⟩ := stg_rd_head key domain Pof m hdrLen bgaOf G τ hdr core ch rs hrd
    refine rd_some_sqW key domain hs Lq hL pf rd hL64 hv U hbij D hD n i hi hin lg τ
      (stgLkSqV m hdrLen e absOf Λ) (Or.inr (Or.inr (Or.inr (Or.inr ?_)))) h2 ?_
    · rw [hLU]
      exact List.mem_singleton_self _
    · show ¬ (stgLkSqV m hdrLen e absOf Λ).St lg (τ.take (hdrLen + 4)) []
      rw [h1]
      exact hn
  · have hkl : k < core.slots.length := (List.getElem?_eq_some_iff.mp hq).1
    have hk0 : k < P0.geom.slots.length := by rw [hP.2, ← hslen]; exact hkl
    obtain ⟨h1, h2⟩ := stg_rd_slot key domain Pof m hdrLen bgaOf G τ hdr core ch rs hrd hgt k q hq
    have hsl : (D.sls i)[k]? = some (stgSlotV P0 m hdrLen hostOf absOf F k) := by
      rw [hS]
      exact (stgSchedV_get P0 m hdrLen hostOf absOf F k _).mpr ⟨hk0, rfl⟩
    have hwin : slotsLenX ((D.sls i).take k) + (stgSlotV P0 m hdrLen hostOf absOf F k).s
        = stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3) := by
      rw [hS, stgV_win P0 m hdrLen hostOf absOf F k hk0.le, stg_stgDefPos hP, hP.1]
    have hwin0 : stgDefPos P0 m hdrLen k + (P0.draws k + 3)
        = stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3) := by
      rw [stg_stgDefPos hP, hP.1]
    refine stg_some_slW key domain hs Lq hL pf rd hL64 hv U hbij D hD n i hi hin lg τ k _ hsl
      (by rw [hwin]; exact h2) ?_
    rw [hwin, h1, ← hwin0]
    exact hn

end DoomW

section StgHalDoomW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Hdr : Type} {key : Option Dig} {domain : List UInt8} {Lq : ℕ}
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq) (hL64 : Lq < 2 ^ 64)
  (Lb : ℕ) (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
  (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
  (Pk : ℕ → Block.BlockParams) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
  (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
  (bndCheck : ClsStmt Hdr → ℕ → List Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- **`stg_hal_doom` at `ValidW` / `rtKoW`.** -/
theorem stg_hal_doomW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (Iin : RtInc Lq inc incG pin) (Oout : RtOutc Lq outc outcG pout) (mIn : ℕ)
    (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (P0in P0out : Block.BlockParams) (hostIn hostOut : ℕ → List (ℕ × ℕ))
    (FI : (ℕ → List (QB Lq × Dig)) → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0in k) → K) → K)
    (FO : (ℕ → List (QB Lq × Dig)) → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0out k) → K) → K)
    (ΦI : (ℕ → List (QB Lq × Dig)) → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0in.draws k) → K) → K)
    (ΦO : (ℕ → List (QB Lq × Dig)) → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0out.draws k) → K) → K)
    (dgI dgO : ℕ → ℕ) (eI eO : ℕ) (ΛI ΛO : (ℕ → List (QB Lq × Dig)) → List (List UInt8 × K) → Prop)
    (hPin : ∀ hd cx, StgSame P0in ((inc hd).bp cx)) (hPout : ∀ hd v, StgSame P0out (outc hd v).bp)
    (hS0 : D.sls 0 = stgSchedX P0in mIn (R.pf.off 0 + 5) hostIn (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) FI)
    (hR0 : D.r0 0 = stgDefs P0in mIn (R.pf.off 0 + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) ΦI dgI)
    (hL0 : D.lu 0 = [stgLkSq mIn (R.pf.off 0 + 5) eI (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) ΛI])
    (hS1 : D.sls (Lb + 1) = stgSchedX P0out 2 (R.pf.off (Lb + 1) + 2) hostOut
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) FO)
    (hR1 : D.r0 (Lb + 1) = stgDefs P0out 2 (R.pf.off (Lb + 1) + 2) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      ΦO dgO)
    (hL1 : D.lu (Lb + 1) = [stgLkSq 2 (R.pf.off (Lb + 1) + 2) eO (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      ΛO])
    (n : ℕ) (hn : Lb + 2 = n) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (s : ClsStmt Hdr) (segs : ClsReceipt)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G) s segs = .ok ())
    (hdoom : StgDoomAt U key domain P0in (fun ch => (inc s.hdr).bp (incCtx (inc s.hdr).pub ch)) mIn (R.pf.off 0 + 5)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) hostIn (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) FI ΦI dgI
        eI ΛI G lg (R.tr G (s, segs))
      ∨ StgDoomAt U key domain P0out (fun _ => (outc s.hdr s.verdict).bp) 2 (R.pf.off (Lb + 1) + 2) OutcV.bga hostOut
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) FO ΦO dgO eO ΛO G lg (R.tr G (s, segs))) :
    RcSome (rtKoW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD) n lg (R.tr G (s, segs)) := by
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  obtain ⟨⟨hdr, core, ch, rs, hrd⟩, ⟨hdr', core', ch', rs', hrd'⟩⟩ := stg_rds Lb preA preB start inc incG outc outcG
    Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv cx0 pin pout bp wXk gXk mXk hσ Iin Oout mIn hmIn G s
    segs hE
  rcases hdoom with h | h
  · exact stg_cover_rdW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD n 0 (by omega) (by omega) P0in _ mIn _ _
      hostIn _ FI ΦI dgI eI ΛI G lg _ hdr core ch rs hrd (hPin s.hdr _) (Iin.hgt s.hdr) hS0 hR0 hL0 h
  · exact stg_cover_rdW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD n (Lb + 1) (by omega) (by omega) P0out _ 2 _
      _ hostOut _ FO ΦO dgO eO ΛO G lg _ hdr' core' ch' rs' hrd' (hPout s.hdr s.verdict) (Oout.hgt s.hdr s.verdict) hS1
      hR1 hL1 h

/-- **`stg_hal_doomV` at `ValidW` / `rtKoW`** (stage view doom covers for `hdin` / `hdout` / `hdzero`). -/
theorem stg_hal_doomVW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (Iin : RtInc Lq inc incG pin) (Oout : RtOutc Lq outc outcG pout) (mIn : ℕ)
    (hmIn : ∀ hd, incHeadDraws (inc hd).pub = mIn)
    (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (P0in P0out : Block.BlockParams) (hostIn hostOut : ℕ → List (ℕ × ℕ))
    (FI : StgVw Lq → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0in k) → K) → K)
    (FO : StgVw Lq → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0out k) → K) → K)
    (ΦI : StgVw Lq → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0in.draws k) → K) → K)
    (ΦO : StgVw Lq → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0out.draws k) → K) → K)
    (dgI dgO : ℕ → ℕ) (eI eO : ℕ) (ΛI ΛO : StgVw Lq → List (List UInt8 × K) → Prop)
    (hPin : ∀ hd cx, StgSame P0in ((inc hd).bp cx)) (hPout : ∀ hd v, StgSame P0out (outc hd v).bp)
    (hS0 : D.sls 0 = stgSchedV P0in mIn (R.pf.off 0 + 5) hostIn (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) FI)
    (hR0 : D.r0 0 = stgDefsV P0in mIn (R.pf.off 0 + 5) (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) ΦI dgI)
    (hL0 : D.lu 0 = [stgLkSqV mIn (R.pf.off 0 + 5) eI (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) ΛI])
    (hS1 : D.sls (Lb + 1) = stgSchedV P0out 2 (R.pf.off (Lb + 1) + 2) hostOut
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) FO)
    (hR1 : D.r0 (Lb + 1) = stgDefsV P0out 2 (R.pf.off (Lb + 1) + 2) (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      ΦO dgO)
    (hL1 : D.lu (Lb + 1) = [stgLkSqV 2 (R.pf.off (Lb + 1) + 2) eO (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      ΛO])
    (n : ℕ) (hn : Lb + 2 = n) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (s : ClsStmt Hdr) (segs : ClsReceipt)
    (hE : classifyVerifyE (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) (liftH G) s segs = .ok ())
    (hdoom : StgDoomAtV U key domain P0in (fun ch => (inc s.hdr).bp (incCtx (inc s.hdr).pub ch)) mIn (R.pf.off 0 + 5)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) hostIn (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) FI ΦI dgI
        eI ΛI G lg (R.tr G (s, segs))
      ∨ StgDoomAtV U key domain P0out (fun _ => (outc s.hdr s.verdict).bp) 2 (R.pf.off (Lb + 1) + 2) OutcV.bga hostOut
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) FO ΦO dgO eO ΛO G lg (R.tr G (s, segs))) :
    RcSome (rtKoW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD) n lg (R.tr G (s, segs)) := by
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  obtain ⟨⟨hdr, core, ch, rs, hrd⟩, ⟨hdr', core', ch', rs', hrd'⟩⟩ := stg_rds Lb preA preB start inc incG outc outcG
    Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv cx0 pin pout bp wXk gXk mXk hσ Iin Oout mIn hmIn G s
    segs hE
  rcases hdoom with h | h
  · exact stg_cover_rdVW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD n 0 (by omega) (by omega) P0in _ mIn _ _
      hostIn _ FI ΦI dgI eI ΛI G lg _ hdr core ch rs hrd (hPin s.hdr _) (Iin.hgt s.hdr) hS0 hR0 hL0 h
  · exact stg_cover_rdVW key domain hs Lq hL R.pf R.rd hL64 hv U hbij D hD n (Lb + 1) (by omega) (by omega) P0out _ 2 _
      _ hostOut _ FO ΦO dgO eO ΛO G lg _ hdr' core' ch' rs' hrd' (hPout s.hdr s.verdict) (Oout.hgt s.hdr s.verdict) hS1
      hR1 hL1 h

end StgHalDoomW

/-! ## 6. Wire semantics and slot-argument wiring for `ValidW` / `rxDblkG` -/

section WireKindsW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **No doomed `opA` entrant (W16R2) ⇒ none at part `i`'s three openings.** -/
theorem wr_ndAW (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf) (n : ℕ)
    (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hA : ¬ (rtKAW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) (i : ℕ) (hi : i < pf.parts.length)
    (hn : pf.parts.length ≤ n) :
    ∀ x ∈ rtOps pf D i, ¬ EntD (rtW pf.sqs) (x.1.opA U hbij x.2.1 lg) τ := by
  intro x hx he
  apply hA
  refine ⟨i, by omega, x.1.opA U hbij x.2.1 lg, ?_, he⟩
  simp only [rtKAW, rtKind2, dite_eq_left hi, RtKPart.ofOpAW, RtKPart.ofMap]
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

/-- **No doomed `M` entrant (W16R2) ⇒ none at part `i`'s `M`.** -/
theorem wr_ndMW (D : RtKData K Lq) (hD : D.ValidW (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf) (n : ℕ)
    (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hM : ¬ (rtKMW key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) (i : ℕ) (hi : i < pf.parts.length)
    (hn : pf.parts.length ≤ n) :
    ¬ EntD (rtW pf.sqs) ((D.msk i).sub U hbij (pf.off i + (pf.part i).pre) lg) τ := by
  intro he
  apply hM
  refine ⟨i, by omega, (D.msk i).sub U hbij (pf.off i + (pf.part i).pre) lg, ?_, he⟩
  simp only [rtKMW, rtKind2, dite_eq_left hi, RtKPart.ofMask, RtKPart.ofMap]
  exact List.mem_map.mpr ⟨(), by simp, rfl⟩

end WireKindsW

section WireHsemW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag)
  {Hdr : Type} {key : Option Dig} {domain : List UInt8} {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (hL64 : Lq < 2 ^ 64)
  (Lb : ℕ) (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
  (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
  (Pk : ℕ → Block.BlockParams) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
  (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
  (bndCheck : ClsStmt Hdr → ℕ → List Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- **The run-level `hsem` (W16R2, deterministic)** (`wr_hsem` at `ValidW` / `rtKAW` / `rtKMW`). -/
theorem wr_hsemW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (hv : R.pf.Valid) (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (rdx : List UInt8 → Option Dig) (ps : ℕ → RkPart K Lq) (Win : List (TItem × Dig) → IncV)
    (Wout : List (TItem × Dig) → OutcV) (lsc : ℕ → Block.ZClaim) (eL : ℕ)
    (hD : (ebData U tag Lq h64 key domain hs hL rdx R.pf ps (rxAcc Win Wout Pk R.pf Lb) lsc eL).ValidW
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) R.pf)
    (n : ℕ) (hn : R.pf.parts.length ≤ n) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig))
    (hAH : ∀ i, i < R.pf.parts.length →
      Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (ps i).gA (ps i).nA
          (fun hdr => (rxAcc Win Wout Pk R.pf Lb i hdr).claims.a) (R.pf.off i + (R.pf.part i).oA)
          (R.pf.off i + (R.pf.part i).oBA) (R.pf.off i + (R.pf.part i).oA + ((ps i).nA + (ps i).gA.rows)) lg G τ)
        ∧ Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (ps i).gH (ps i).nH
          (fun hdr => (rxAcc Win Wout Pk R.pf Lb i hdr).claims.h ++ [lsc i]) (R.pf.off i + (R.pf.part i).oH)
          (R.pf.off i + (R.pf.part i).oBH) (R.pf.off i + (R.pf.part i).oH + ((ps i).nH + (ps i).gH.rows)) lg G τ))
    (hX : ∀ i, 0 < i → i < R.pf.parts.length →
      Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (ps i).gX (ps i).nX
        (fun hdr => rkPend (rxAcc Win Wout Pk R.pf Lb) i hdr ++ (rxAcc Win Wout Pk R.pf Lb i hdr).claims.inp)
        (R.pf.off i + (R.pf.part i).oX) (R.pf.off i + (R.pf.part i).oBX)
        (R.pf.off i + (R.pf.part i).oX + ((ps i).nX + (ps i).gX.rows)) lg G τ))
    (hMW : ∀ i, i < R.pf.parts.length →
      Nonempty (RhMW tag Lq h64 key domain hs hL (rtW R.pf.sqs) (ps i).S (ps i).k (ps i).mpos
        (fun hdr => (rxAcc Win Wout Pk R.pf Lb i hdr).fs ++ (rxAcc Win Wout Pk R.pf Lb i hdr).hostFs)
        (R.pf.off i + (R.pf.part i).pre) lg G τ))
    (hA : ¬ (rtKAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij
      (ebData U tag Lq h64 key domain hs hL rdx R.pf ps (rxAcc Win Wout Pk R.pf Lb) lsc eL) hD).Dm n lg τ)
    (hM : ¬ (rtKMW key domain hs Lq hL R.pf R.rd hL64 hv U hbij
      (ebData U tag Lq h64 key domain hs hL rdx R.pf ps (rxAcc Win Wout Pk R.pf Lb) lsc eL) hD).Dm n lg τ) :
    ∀ k, k < Lb → ∀ (hdr : List Op) (core : Block.Core) (bga : Fp2 × Fp2 × Fp2) (rs : List Block.SlotRec)
      (acc : Block.Acc) (T : List Op),
      Block.SlotsAcc key domain (Pk k) (R.pf.off (k + 1) + 5) G (hdr, core) bga rs acc →
      τ = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Block.allOps (Pk k) (hdr, core) ++ T) →
      Block.ClaimsTrue U (wrCs U (ebData U tag Lq h64 key domain hs hL rdx R.pf ps (rxAcc Win Wout Pk R.pf Lb) lsc eL)
          R.pf (k + 1) lg τ) acc.claims
        ∧ Block.MTrue U (wrMs U tag Lq h64 key domain hs hL ps R.pf (k + 1) lg τ) (acc.fs ++ acc.hostFs) := by
  intro k hk hdr core bga rs acc T hsa htr
  have hL2 : R.pf.parts.length = Lb + 2 := RtRun.parts_length R
  have hi1 : k + 1 < R.pf.parts.length := by omega
  have hi2 : k + 1 + 1 < R.pf.parts.length := by omega
  have hσb := ra_blk_seg Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN bndCheck
    bndOpen R cx0 pin pout bp wXk gXk mXk hσ k hk
  have hpart : R.pf.part (k + 1) = rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m
      ((bp k).nH + (bp k).pH.rows) (bp k).pH.m (wXk k) (gXk k) (mXk k) := rx_part_of R (k + 1) _ hσb
  have hpre : (R.pf.part (k + 1)).pre = 15 + shapeLen (Pk k) 0 (Pk k).geom.slots := by
    rw [hpart]
    rfl
  have hacc := wr_acc_rd key domain (Pk k) (R.pf.off (k + 1) + 5) G (bp k).hgt (fun j hj => ((bp k).hgeomL j hj).1)
    hdr core bga rs acc T hsa τ htr
  have hrd : ∀ a, R.pf.off (k + 1) + (R.pf.part (k + 1)).pre ≤ a →
      rxAcc Win Wout Pk R.pf Lb (k + 1) (τ.take a) = acc := by
    intro a ha
    rw [rxAcc_blk _ _ _ _ _ k hk]
    show Block.tAccRd (Pk k) (R.pf.off (k + 1) + 5) ((τ.take a).take (R.pf.off (k + 1) + (R.pf.part (k + 1)).pre))
      = acc
    rw [rk_take_take_le τ _ a ha, hpre, show R.pf.off (k + 1) + (15 + shapeLen (Pk k) 0 (Pk k).geom.slots)
      = R.pf.off (k + 1) + 5 + (10 + shapeLen (Pk k) 0 (Pk k).geom.slots) by omega]
    exact hacc
  have hoff2 := R.pf.off_succ (k + 1) hi1
  have wA : R.pf.off (k + 1) + (R.pf.part (k + 1)).pre ≤ R.pf.off (k + 1) + (R.pf.part (k + 1)).oA := by
    simp only [RtPart.oA]
    omega
  have wH : R.pf.off (k + 1) + (R.pf.part (k + 1)).pre ≤ R.pf.off (k + 1) + (R.pf.part (k + 1)).oH := by
    simp only [RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have wX : R.pf.off (k + 1) + (R.pf.part (k + 1)).pre ≤ R.pf.off (k + 1) + (R.pf.part (k + 1)).oX := by
    simp only [RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have wX2 : R.pf.off (k + 1) + (R.pf.part (k + 1)).pre
      ≤ R.pf.off (k + 1 + 1) + (R.pf.part (k + 1 + 1)).oX := by
    rw [hoff2]
    simp only [RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  obtain ⟨⟨oA⟩, ⟨oH⟩⟩ := hAH (k + 1) hi1
  obtain ⟨oX⟩ := hX (k + 1) (by omega) hi1
  obtain ⟨oX2⟩ := hX (k + 1 + 1) (by omega) hi2
  obtain ⟨oM⟩ := hMW (k + 1) hi1
  have hlen : ∀ (a : ℕ), (τ.take a).length = a → a ≤ τ.length := by
    intro a h
    rw [List.length_take] at h
    omega
  have ndA := wr_ndAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD n lg τ hA (k + 1) hi1 hn
  have ndA2 := wr_ndAW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD n lg τ hA (k + 1 + 1) hi2 hn
  have ndM := wr_ndMW key domain hs Lq hL R.pf R.rd hL64 hv U hbij _ hD n lg τ hM (k + 1) hi1 hn
  have sA := wr_rkOpen_sem U hbij tag Lq h64 key domain hs hL (ps (k + 1)).gA (ps (k + 1)).nA
    (fun hdr => (rxAcc Win Wout Pk R.pf Lb (k + 1) hdr).claims.a) _ (rtW R.pf.sqs) _ lg τ
    (ndA _ List.mem_cons_self) (hlen _ oA.hpl) oA.hpre (by have h := oA.hcnt; rw [← oA.hrd] at h; exact h)
  have sH := wr_rkOpen_sem U hbij tag Lq h64 key domain hs hL (ps (k + 1)).gH (ps (k + 1)).nH
    (fun hdr => (rxAcc Win Wout Pk R.pf Lb (k + 1) hdr).claims.h ++ [lsc (k + 1)]) _ (rtW R.pf.sqs) _ lg τ
    (ndA _ (List.mem_cons_of_mem _ List.mem_cons_self)) (hlen _ oH.hpl) oH.hpre
    (by have h := oH.hcnt; rw [← oH.hrd] at h; exact h)
  have sX := wr_rkOpen_sem U hbij tag Lq h64 key domain hs hL (ps (k + 1)).gX (ps (k + 1)).nX
    (fun hdr => rkPend (rxAcc Win Wout Pk R.pf Lb) (k + 1) hdr ++ (rxAcc Win Wout Pk R.pf Lb (k + 1) hdr).claims.inp)
    _ (rtW R.pf.sqs) _ lg τ
    (ndA _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (hlen _ oX.hpl) oX.hpre
    (by have h := oX.hcnt; rw [← oX.hrd] at h; exact h)
  have sX2 := wr_rkOpen_sem U hbij tag Lq h64 key domain hs hL (ps (k + 1 + 1)).gX (ps (k + 1 + 1)).nX
    (fun hdr => rkPend (rxAcc Win Wout Pk R.pf Lb) (k + 1 + 1) hdr
      ++ (rxAcc Win Wout Pk R.pf Lb (k + 1 + 1) hdr).claims.inp)
    _ (rtW R.pf.sqs) _ lg τ
    (ndA2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (hlen _ oX2.hpl) oX2.hpre
    (by have h := oX2.hcnt; rw [← oX2.hrd] at h; exact h)
  have sM := wr_rkMask_sem U hbij tag Lq h64 key domain hs hL (ps (k + 1)).S (ps (k + 1)).k (ps (k + 1)).mpos
    (fun hdr => (rxAcc Win Wout Pk R.pf Lb (k + 1) hdr).fs ++ (rxAcc Win Wout Pk R.pf Lb (k + 1) hdr).hostFs)
    (rtW R.pf.sqs) _ lg τ ndM (hlen _ oM.hpl) oM.hpre
    (by have h := oM.hk; rw [← oM.hrd] at h; exact h)
  refine ⟨fun cm c hc => ?_, fun mf hmf => ?_⟩
  · cases cm with
    | a =>
      have hc' : c ∈ acc.claims.a := hc
      refine sA c ?_
      show c ∈ (rxAcc Win Wout Pk R.pf Lb (k + 1) (τ.take (R.pf.off (k + 1) + (R.pf.part (k + 1)).oA))).claims.a
      rw [hrd _ wA]
      exact hc'
    | h =>
      have hc' : c ∈ acc.claims.h := hc
      refine sH c ?_
      show c ∈ (rxAcc Win Wout Pk R.pf Lb (k + 1) (τ.take (R.pf.off (k + 1) + (R.pf.part (k + 1)).oH))).claims.h
        ++ [lsc (k + 1)]
      rw [hrd _ wH]
      exact List.mem_append_left _ hc'
    | inp =>
      have hc' : c ∈ acc.claims.inp := hc
      refine sX c ?_
      show c ∈ rkPend (rxAcc Win Wout Pk R.pf Lb) (k + 1) (τ.take (R.pf.off (k + 1) + (R.pf.part (k + 1)).oX))
        ++ (rxAcc Win Wout Pk R.pf Lb (k + 1) (τ.take (R.pf.off (k + 1) + (R.pf.part (k + 1)).oX))).claims.inp
      rw [hrd _ wX]
      exact List.mem_append_right _ hc'
    | out =>
      have hc' : c ∈ acc.claims.out := hc
      refine sX2 c ?_
      show c ∈ (rxAcc Win Wout Pk R.pf Lb (k + 1)
          (τ.take (R.pf.off (k + 1 + 1) + (R.pf.part (k + 1 + 1)).oX))).claims.out
        ++ (rxAcc Win Wout Pk R.pf Lb (k + 1 + 1)
          (τ.take (R.pf.off (k + 1 + 1) + (R.pf.part (k + 1 + 1)).oX))).claims.inp
      rw [hrd _ wX2]
      exact List.mem_append_left _ hc'
  · refine sM mf ?_
    show mf ∈ (rxAcc Win Wout Pk R.pf Lb (k + 1) (τ.take (R.pf.off (k + 1) + (R.pf.part (k + 1)).pre))).fs
      ++ (rxAcc Win Wout Pk R.pf Lb (k + 1) (τ.take (R.pf.off (k + 1) + (R.pf.part (k + 1)).pre))).hostFs
    rw [hrd _ le_rfl]
    exact hmf

end WireHsemW

section BndArgsW

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag)
  {Hdr : Type} {key : Option Dig} {domain : List UInt8} {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (Lb : ℕ) (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
  (inc : Hdr → IncV) (incG : Hdr → StageGeom) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
  (Pk : ℕ → Block.BlockParams) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
  (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
  (bndCheck : ClsStmt Hdr → ℕ → List Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- **`hsl_evB` on the classify run from the slot polynomials alone, at any block geometry `gB`** (`rxDblkG gB`). -/
theorem bnd_hsl_evB_of_argsG (gB : OGeo)
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (rdx : List UInt8 → Option Dig) (base : ℕ → RkPart K Lq) (din dout : RxMAH) (Sf kMf rAf rHf nAf nHf : ℕ → ℕ)
    (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim) (eL : ℕ)
    (Fsl : (k : ℕ) → Block.Cuts3 Lq → Block.RootsO → Block.HdrX Lq → (j : ℕ) → Block.Seen →
      (Fin ((Block.slotShape (Pk k) j).1 + (Block.slotShape (Pk k) j).2.1) → K) → K)
    (hargs : ∀ k, k < Lb → ∀ (c3 : Block.Cuts3 Lq) (rt : Block.RootsO) (hx : Block.HdrX Lq),
      Block.SlotEval U (Pk k)
        (csArgs U tag Lq h64
          ((ebData U tag Lq h64 key domain hs hL rdx R.pf
            (rxPs base Lb din (fun k => rxDblkG gB R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
            acc lsc eL).opA (k + 1))
          ((ebData U tag Lq h64 key domain hs hL rdx R.pf
            (rxPs base Lb din (fun k => rxDblkG gB R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
            acc lsc eL).opH (k + 1))
          ((ebData U tag Lq h64 key domain hs hL rdx R.pf
            (rxPs base Lb din (fun k => rxDblkG gB R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
            acc lsc eL).opX (k + 1))
          ((ebData U tag Lq h64 key domain hs hL rdx R.pf
            (rxPs base Lb din (fun k => rxDblkG gB R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
            acc lsc eL).opX (k + 1 + 1))
          c3 rt hx (R.pf.off k + 2) (R.pf.off (k + 1) + 2))
        (msArgs U tag Lq h64 (Sf k) c3 rt) (fun j sn pt => Fsl k c3 rt hx j sn pt))
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) :
    ∀ k, k < Lb → ∀ (hdr : List Op) (core : Block.Core) (bga : Fp2 × Fp2 × Fp2) (rs : List Block.SlotRec)
      (acc' : Block.Acc) (T' : List Op),
      Block.SlotsAcc key domain (Pk k) (R.pf.off (k + 1) + 5) G (hdr, core) bga rs acc' →
      τ = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Block.allOps (Pk k) (hdr, core) ++ T') →
      Block.SlotEval U (Pk k)
        (wrCsB U tag Lq h64 (ebData U tag Lq h64 key domain hs hL rdx R.pf
            (rxPs base Lb din (fun k => rxDblkG gB R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
            acc lsc eL) R.pf k lg τ
          (Block.hdrX (Block.absOfC (chainEncB key domain hs Lq hL)) lg (R.pf.off (k + 1) + 5) τ))
        (wrMs U tag Lq h64 key domain hs hL
          (rxPs base Lb din (fun k => rxDblkG gB R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
          R.pf (k + 1) lg τ)
        (fun j sn pt => Fsl k (Block.cuts3 (Block.absOfC (chainEncB key domain hs Lq hL)) lg (Block.rootsOf core))
          (Block.rootsOf core) (Block.hdrX (Block.absOfC (chainEncB key domain hs Lq hL)) lg (R.pf.off (k + 1) + 5) τ)
          j sn pt) := by
  intro k hk hdr core bga rs acc' T' hsa htr
  have hps : rxPs base Lb din (fun k => rxDblkG gB R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout (k + 1)
      = rxSet (base (k + 1)) (rxDblkG gB R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) :=
    rxPs_blk base Lb din _ dout k hk
  obtain ⟨pA, pH, pM⟩ := rx_dblkG_pos gB R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)
  have hσb := ra_blk_seg Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN bndCheck
    bndOpen R cx0 pin pout bp wXk gXk mXk hσ k hk
  have hpart : R.pf.part (k + 1) = rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m
      ((bp k).nH + (bp k).pH.rows) (bp k).pH.m (wXk k) (gXk k) (mXk k) := rx_part_of R (k + 1) _ hσb
  have hmp : R.pf.off (k + 1) + 5 + 3 < R.pf.off (k + 1) + (R.pf.part (k + 1)).pre := by
    rw [hpart]
    show R.pf.off (k + 1) + 5 + 3 < R.pf.off (k + 1) + (15 + shapeLen (Pk k) 0 (Pk k).geom.slots)
    omega
  have hrt : Block.rootsAt (R.pf.off (k + 1) + 5) τ = Block.rootsOf core := by
    have hl : hdr.length = R.pf.off (k + 1) + 5 := hsa.1
    have e : Block.allOps (Pk k) (hdr, core) ++ T'
        = hdr ++ Block.rootOps (Pk k) core ++ (Block.fullOps (Pk k) 0 core.slots ++ T') := by
      simp [Block.allOps, List.append_assoc]
    rw [htr, ← hl, e]
    exact Block.rootsAt_trace _ _ _ _ _ _
  have hS : (rxPs base Lb din (fun k => rxDblkG gB R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout
      (k + 1)).S = Sf k := by
    rw [hps]
    rfl
  exact bnd_slotEval_args U tag Lq h64 key domain hs hL rdx R.pf
    (rxPs base Lb din (fun k => rxDblkG gB R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout) acc lsc eL lg τ
    k core (Pk k) (Fsl k) (by rw [hps]; exact pA) (by rw [hps]; exact pH) (by rw [hps]; exact pM) hmp hrt
    (by rw [hS]; exact hargs k hk)

/-- **`hsl_evB` on the classify run from the slot polynomials alone, at `ogW16`** (`rxDblkG ogW16`). -/
theorem bnd_hsl_evB_of_argsW
    (R : RtRun (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG) key domain Lq)
    (cx0 : IncCtx) (pin pout : RtPart) (bp : ∀ k, RtBlk Lq (Pk k)) (wXk gXk mXk : ℕ → ℕ)
    (hσ : R.σs = rtParts (classifyRunV Lb preA preB start inc incG
      (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) outc outcG)
      (rtIncSeg inc incG cx0 pin)
      (fun k => rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
        (rtBlockPart (Pk k) (bp k).S ((bp k).nA + (bp k).pA.rows) (bp k).pA.m ((bp k).nH + (bp k).pH.rows) (bp k).pH.m
          (wXk k) (gXk k) (mXk k)))
      (rtOutcSeg outc outcG pout))
    (rdx : List UInt8 → Option Dig) (base : ℕ → RkPart K Lq) (din dout : RxMAH) (Sf kMf rAf rHf nAf nHf : ℕ → ℕ)
    (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim) (eL : ℕ)
    (Fsl : (k : ℕ) → Block.Cuts3 Lq → Block.RootsO → Block.HdrX Lq → (j : ℕ) → Block.Seen →
      (Fin ((Block.slotShape (Pk k) j).1 + (Block.slotShape (Pk k) j).2.1) → K) → K)
    (hargs : ∀ k, k < Lb → ∀ (c3 : Block.Cuts3 Lq) (rt : Block.RootsO) (hx : Block.HdrX Lq),
      Block.SlotEval U (Pk k)
        (csArgs U tag Lq h64
          ((ebData U tag Lq h64 key domain hs hL rdx R.pf
            (rxPs base Lb din (fun k => rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
            acc lsc eL).opA (k + 1))
          ((ebData U tag Lq h64 key domain hs hL rdx R.pf
            (rxPs base Lb din (fun k => rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
            acc lsc eL).opH (k + 1))
          ((ebData U tag Lq h64 key domain hs hL rdx R.pf
            (rxPs base Lb din (fun k => rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
            acc lsc eL).opX (k + 1))
          ((ebData U tag Lq h64 key domain hs hL rdx R.pf
            (rxPs base Lb din (fun k => rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
            acc lsc eL).opX (k + 1 + 1))
          c3 rt hx (R.pf.off k + 2) (R.pf.off (k + 1) + 2))
        (msArgs U tag Lq h64 (Sf k) c3 rt) (fun j sn pt => Fsl k c3 rt hx j sn pt))
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) :
    ∀ k, k < Lb → ∀ (hdr : List Op) (core : Block.Core) (bga : Fp2 × Fp2 × Fp2) (rs : List Block.SlotRec)
      (acc' : Block.Acc) (T' : List Op),
      Block.SlotsAcc key domain (Pk k) (R.pf.off (k + 1) + 5) G (hdr, core) bga rs acc' →
      τ = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Block.allOps (Pk k) (hdr, core) ++ T') →
      Block.SlotEval U (Pk k)
        (wrCsB U tag Lq h64 (ebData U tag Lq h64 key domain hs hL rdx R.pf
            (rxPs base Lb din (fun k => rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
            acc lsc eL) R.pf k lg τ
          (Block.hdrX (Block.absOfC (chainEncB key domain hs Lq hL)) lg (R.pf.off (k + 1) + 5) τ))
        (wrMs U tag Lq h64 key domain hs hL
          (rxPs base Lb din (fun k => rxDblkG ogW16 R.pf k (Sf k) (kMf k) (rAf k) (rHf k) (nAf k) (nHf k)) dout)
          R.pf (k + 1) lg τ)
        (fun j sn pt => Fsl k (Block.cuts3 (Block.absOfC (chainEncB key domain hs Lq hL)) lg (Block.rootsOf core))
          (Block.rootsOf core) (Block.hdrX (Block.absOfC (chainEncB key domain hs Lq hL)) lg (R.pf.off (k + 1) + 5) τ)
          j sn pt) :=
  bnd_hsl_evB_of_argsG U tag h64 hs hL Lb preA preB start inc incG outc outcG Pk sgeom check paths digest bRows bLogN
    bndCheck bndOpen ogW16 R cx0 pin pout bp wXk gXk mXk hσ rdx base din dout Sf kMf rAf rHf nAf nHf acc lsc eL Fsl
    hargs G lg τ

end BndArgsW

/-! ## 7. Generic block opening acceptance (no `OGeo.Ok`) -/

section BlkG

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag)
  {Hdr : Type} {V : RunV Hdr} {key : Option Dig} {domain : List UInt8} {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (Pk : ℕ → Block.BlockParams) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
  (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
  (bndCheck : ClsStmt Hdr → ℕ → List Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- **Block `A` opening acceptance at any geometry `g` (no `OGeo.Ok`), exposing the decoded segment and its root's
absorption position `off i + 5`.** -/
theorem rh_blk_opAG_seg (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (i k : ℕ)
    (bp : RtBlk Lq (Pk k)) (wX gX mX : ℕ)
    (hσi : R.σs[i]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
      (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX mX)))
    (hgeo : ∀ s, (sgeom s k).g = (Pk k).geom)
    (g : OGeo) (hQ0 : 0 < g.Q) (hm : (g.Q + 3) / 4 = g.mI) (hA : RkPcsAt U tag g bp.pA)
    (aPos : ℕ) (lg : List (QB Lq × Dig)) :
    ∃ sg : Block.Segment,
      (R.rd (s, segs)).2[i]? = some (rtBlockData (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg)
      ∧ Block.absAt ((R.tr G (s, segs)).take (R.pf.off i + (R.pf.part i).oA)) (R.pf.off i + 5)
          = some sg.core.aRoot.toList
      ∧ (RhXOk tag Lq h64 key domain hs hL (rkAt g bp.pA.rows aPos) lg G
          ((R.tr G (s, segs)).take (R.pf.off i + (R.pf.part i).oA)) sg.core.aOpen sg.core.aRoot →
        Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (rkAt g bp.pA.rows aPos) bp.nA
          (fun hdr => (rkAccBlk (Pk k) (R.pf.off i + 5)
            (R.pf.off i + (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX
              mX).pre) hdr).claims.a)
          (R.pf.off i + (R.pf.part i).oA) (R.pf.off i + (R.pf.part i).oBA)
          (R.pf.off i + (R.pf.part i).oA + (bp.nA + bp.pA.rows)) lg G (R.tr G (s, segs)))) := by
  set p := rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX mX with hpDef
  have hS : p.S = bp.S := rfl
  have hwA : p.wA = bp.nA + bp.pA.rows := rfl
  have hmA : p.mA = g.mI := hA.hm U tag hm
  have hrG : (rkAt g bp.pA.rows aPos).rows = bp.pA.rows := rfl
  obtain ⟨cr, sg, root, ic, oc, t₂, t', bga, rs, acc, tM, tA, tH, -, hcan, -, hshape, hrdi, hpi, hroot, hbs, -, hmv,
    hpa, -, -, -, -, hread⟩ :=
    rk_blk_run Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv G s segs hE i k p hσi bp hgeo
  obtain ⟨hgood, -⟩ := R.accept (liftH G) s segs hE
  have hpart : R.pf.part i = p := rh_part_eq R.pf i p hpi
  have hpd : RtPartOk Lq p (rtBlockData (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg) :=
    rk_forall₂_getElem? hgood.2.2.2 i p _ hpi hrdi
  have hplen : (rtBlockFrame k (digest s k) (sg.bRoot.getD zeroDig) (bRows (k + 1)) (bLogN (k + 1))
      ++ (Block.rootOps (Pk k) sg.core ++ Block.fullOps (Pk k) 0 sg.core.slots)).length = p.pre := hpd.1
  have hgA : sg.core.aOpen.groupVecs.length = p.gA := hpd.2.2.1
  have hgd : sg.bRoot.getD zeroDig = root := by rw [hroot]; rfl
  have hd1 : ∀ j, j < sg.core.slots.length → 1 ≤ (Block.slotShape (Pk k) j).2.2 :=
    fun j hj => (bp.hgeomL j (by rw [hshape.1] at hj; exact hj)).1
  have htM := blockSlots_tr (liftH G) (Pk k) sg.core _ bga rs acc tM hbs hd1
  rw [bp.hPm] at hmv
  have htA := (rt_mask_tr bp.tag bp.S (liftH G) _ _ _ tM tA hmv).1
  set u := opsStps (rtBlockFrame k (digest s k) (sg.bRoot.getD zeroDig) (bRows (k + 1)) (bLogN (k + 1))
      ++ (Block.rootOps (Pk k) sg.core ++ Block.fullOps (Pk k) 0 sg.core.slots)) ++ mStps p.S sg.core.maskOpen
    with huDef
  obtain ⟨tk, td, trem, tctr, tst⟩ := rtTr_part key domain Lq R.pf R.rd hv G (s, segs) hgood i p
    (rtBlockData (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg) hpi hrdi u
    (pcsStps p.wA p.mA sg.core.aOpen ++ (pcsStps p.wH p.mH sg.core.hOpen ++ pcsStps p.wX p.mX sg.inOpen))
    (by rw [huDef]; simp only [rtPartStps, rtBlockData, List.append_assoc])
  have hul : (stpsOps u).length = p.oA := by
    rw [huDef, stpsOps_append, List.length_append, stpsOps_opsStps, stpsOps_mStps_length, hplen]
    rfl
  have hlpre : (stpsOps (rtPre R.pf (R.rd (s, segs)) i)).length = R.pf.off i := (rtPre_facts Lq R.pf _ hgood i).2.1
  have hle : R.pf.off i + p.pre ≤ R.pf.off i + p.oA := by simp only [RtPart.oA]; omega
  have hp12 : 5 + 7 < p.pre := by
    rw [← hplen]
    simp only [List.length_append, Block.rootOps_length, rtBlockFrame, List.length_cons, List.length_nil]
    omega
  have habs : Block.absAt ((R.tr G (s, segs)).take (R.pf.off i + p.oA)) (R.pf.off i + 5)
      = some sg.core.aRoot.toList := by
    have tk' := tk
    rw [hul, stpsOps_append] at tk'
    refine rs_absAt_run (R.tr G (s, segs)) (liftH G) _ _ (stpsOps u) (R.pf.off i) _ _ 5 Block.labA _ tk' hlpre
      (by omega) (by omega) ?_
    have hlt : 5 < (rtBlockFrame k (digest s k) (sg.bRoot.getD zeroDig) (bRows (k + 1)) (bLogN (k + 1))
        ++ (Block.rootOps (Pk k) sg.core ++ Block.fullOps (Pk k) 0 sg.core.slots)).length := by omega
    rw [huDef, stpsOps_append, stpsOps_opsStps, List.getElem?_append_left hlt]
    exact (rx_blkPre_get (Pk k) k (digest s k) (sg.bRoot.getD zeroDig) (bRows (k + 1)) (bLogN (k + 1)) sg.core
      sg.core.slots).1
  have htA' : runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (stpsOps (rtPre R.pf (R.rd (s, segs)) i ++ u))
      = tA := by
    rw [htA, htM, huDef, hgd, hS]
    simp only [stpsOps_append, stpsOps_opsStps, runOps_append, List.append_assoc]
  have hlen := rh_take_len key domain Lq R.pf R.rd G (s, segs) hgood i u tk
  rw [hul] at td trem hlen
  rw [htA'] at td tctr
  rw [List.append_assoc, hmA, hwA] at td tst
  have hcnt := (bp.hcnt (liftH G) sg.core _ bga rs acc tM hbs hshape.1).1
  refine ⟨sg, hrdi, by rw [hpart]; exact habs, fun hx => ⟨?_⟩⟩
  rw [hpart] at hx ⊢
  have hok := bp.pA.hok () (liftH G) sg.core.aRoot acc.claims.a sg.core.aOpen tA tH hpa
  rw [hA.htag, hA.hpt, hA.hlc'] at hok
  exact
    { tA := tA
      tH := tH
      zo := sg.core.aOpen
      c := R.pf.sqAt i + stpsSq u
      rs := (pcsStps p.wH p.mH sg.core.hOpen ++ pcsStps p.wX p.mX sg.inOpen)
        ++ rtPartsStps (R.pf.parts.drop (i + 1)) ((R.rd (s, segs)).2.drop (i + 1))
      prm := bp.pA.prm
      ev := bp.pA.ev
      cl := acc.claims.a
      root := sg.core.aRoot
      hpl := hlen
      hdrop := td
      hpre := trem
      hctr := tctr
      hst := tst
      hvpos := rfl
      haB := by
        rw [hgA, hrG]
        simp only [RtPart.oBA]
        omega
      hlc := hA.hlc
      hqp := by rw [bp.pA.hqp, hA.hQ]; rfl
      hnQ := by rw [bp.pA.hnQ, hA.hQ]; rfl
      hnn := by rw [bp.pA.hnn, hA.hN]; rfl
      hpow := by rw [bp.pA.hnn]; exact bp.pA.hpow
      hQ0 := hQ0
      hm := hm
      hspec := hA.hspec
      hok := hok
      hcnt := hcnt
      hrd := by
        show (rkAccBlk (Pk k) (R.pf.off i + 5) (R.pf.off i + p.pre)
          ((R.tr G (s, segs)).take (R.pf.off i + p.oA))).claims.a = acc.claims.a
        rw [hread ((R.tr G (s, segs)).take (R.pf.off i + p.oA)) (rk_take_take_le _ _ _ hle)]
      hcan := hcan.2.2.1
      hcolX := hx }

/-- **`A`'s acceptance facts at a block part of an accepted run, at any code geometry `g` (no `OGeo.Ok`)**: exact
generic version of `RunHalBlk.rh_blk_opA`. -/
theorem rh_blk_opAG (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (i k : ℕ)
    (bp : RtBlk Lq (Pk k)) (wX gX mX : ℕ)
    (hσi : R.σs[i]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
      (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX mX)))
    (hgeo : ∀ s, (sgeom s k).g = (Pk k).geom)
    (g : OGeo) (hQ0 : 0 < g.Q) (hm : (g.Q + 3) / 4 = g.mI) (hA : RkPcsAt U tag g bp.pA)
    (aPos : ℕ) (lg : List (QB Lq × Dig)) :
    ∃ (zo : Block.OpeningZk) (root : Dig),
      RhXOk tag Lq h64 key domain hs hL (rkAt g bp.pA.rows aPos) lg G
        ((R.tr G (s, segs)).take (R.pf.off i + (R.pf.part i).oA)) zo root →
      Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (rkAt g bp.pA.rows aPos) bp.nA
        (fun hdr => (rkAccBlk (Pk k) (R.pf.off i + 5)
          (R.pf.off i + (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX
            mX).pre) hdr).claims.a)
        (R.pf.off i + (R.pf.part i).oA) (R.pf.off i + (R.pf.part i).oBA)
        (R.pf.off i + (R.pf.part i).oA + (bp.nA + bp.pA.rows)) lg G (R.tr G (s, segs))) := by
  obtain ⟨sg, -, -, himp⟩ := rh_blk_opAG_seg U tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck bndOpen
    R hv G s segs hE i k bp wX gX mX hσi hgeo g hQ0 hm hA aPos lg
  exact ⟨sg.core.aOpen, sg.core.aRoot, himp⟩

/-- **Block `H` opening acceptance at any geometry `g` (no `OGeo.Ok`), exposing the decoded segment and its root's
absorption position `off i + 12`.** -/
theorem rh_blk_opHG_seg (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (i k : ℕ)
    (bp : RtBlk Lq (Pk k)) (wX gX mX : ℕ)
    (hσi : R.σs[i]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
      (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX mX)))
    (hgeo : ∀ s, (sgeom s k).g = (Pk k).geom)
    (g : OGeo) (hQ0 : 0 < g.Q) (hm : (g.Q + 3) / 4 = g.mI) (hH : RkPcsAt U tag g bp.pH)
    (hPos : ℕ) (lg : List (QB Lq × Dig)) :
    ∃ sg : Block.Segment,
      (R.rd (s, segs)).2[i]? = some (rtBlockData (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg)
      ∧ Block.absAt ((R.tr G (s, segs)).take (R.pf.off i + (R.pf.part i).oH)) (R.pf.off i + (5 + 7))
          = some sg.core.hRoot.toList
      ∧ (RhXOk tag Lq h64 key domain hs hL (rkAt g bp.pH.rows hPos) lg G
          ((R.tr G (s, segs)).take (R.pf.off i + (R.pf.part i).oH)) sg.core.hOpen sg.core.hRoot →
        Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (rkAt g bp.pH.rows hPos) bp.nH
          (fun hdr => (rkAccBlk (Pk k) (R.pf.off i + 5)
            (R.pf.off i + (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX
              mX).pre) hdr).claims.h ++ [(Pk k).logupSumClaim])
          (R.pf.off i + (R.pf.part i).oH) (R.pf.off i + (R.pf.part i).oBH)
          (R.pf.off i + (R.pf.part i).oH + (bp.nH + bp.pH.rows)) lg G (R.tr G (s, segs)))) := by
  set p := rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX mX with hpDef
  have hS : p.S = bp.S := rfl
  have hwA : p.wA = bp.nA + bp.pA.rows := rfl
  have hmA' : p.mA = bp.pA.m := rfl
  have hwH : p.wH = bp.nH + bp.pH.rows := rfl
  have hmH : p.mH = g.mI := hH.hm U tag hm
  have hrG : (rkAt g bp.pH.rows hPos).rows = bp.pH.rows := rfl
  obtain ⟨cr, sg, root, ic, oc, t₂, t', bga, rs, acc, tM, tA, tH, -, hcan, -, hshape, hrdi, hpi, hroot, hbs, -, hmv,
    hpa, hph, -, -, -, hread⟩ :=
    rk_blk_run Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv G s segs hE i k p hσi bp hgeo
  obtain ⟨hgood, -⟩ := R.accept (liftH G) s segs hE
  have hpart : R.pf.part i = p := rh_part_eq R.pf i p hpi
  have hpd : RtPartOk Lq p (rtBlockData (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg) :=
    rk_forall₂_getElem? hgood.2.2.2 i p _ hpi hrdi
  have hplen : (rtBlockFrame k (digest s k) (sg.bRoot.getD zeroDig) (bRows (k + 1)) (bLogN (k + 1))
      ++ (Block.rootOps (Pk k) sg.core ++ Block.fullOps (Pk k) 0 sg.core.slots)).length = p.pre := hpd.1
  have hgA : sg.core.aOpen.groupVecs.length = p.gA := hpd.2.2.1
  have hgH : sg.core.hOpen.groupVecs.length = p.gH := hpd.2.2.2.1
  have hgd : sg.bRoot.getD zeroDig = root := by rw [hroot]; rfl
  have hd1 : ∀ j, j < sg.core.slots.length → 1 ≤ (Block.slotShape (Pk k) j).2.2 :=
    fun j hj => (bp.hgeomL j (by rw [hshape.1] at hj; exact hj)).1
  have htM := blockSlots_tr (liftH G) (Pk k) sg.core _ bga rs acc tM hbs hd1
  rw [bp.hPm] at hmv
  have htA := (rt_mask_tr bp.tag bp.S (liftH G) _ _ _ tM tA hmv).1
  obtain ⟨hcA, hcH, -, -⟩ := bp.hcnt (liftH G) sg.core _ bga rs acc tM hbs hshape.1
  have htH := (bp.pA.tr () (liftH G) sg.core.aRoot acc.claims.a sg.core.aOpen tA tH hpa bp.nA hcA).1
  set u := opsStps (rtBlockFrame k (digest s k) (sg.bRoot.getD zeroDig) (bRows (k + 1)) (bLogN (k + 1))
      ++ (Block.rootOps (Pk k) sg.core ++ Block.fullOps (Pk k) 0 sg.core.slots)) ++ mStps p.S sg.core.maskOpen
      ++ pcsStps p.wA p.mA sg.core.aOpen
    with huDef
  obtain ⟨tk, td, trem, tctr, tst⟩ := rtTr_part key domain Lq R.pf R.rd hv G (s, segs) hgood i p
    (rtBlockData (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg) hpi hrdi u
    (pcsStps p.wH p.mH sg.core.hOpen ++ pcsStps p.wX p.mX sg.inOpen)
    (by rw [huDef]; simp only [rtPartStps, rtBlockData, List.append_assoc])
  have hul : (stpsOps u).length = p.oH := by
    rw [huDef, stpsOps_append, stpsOps_append, List.length_append, List.length_append, stpsOps_opsStps,
      stpsOps_mStps_length, stpsOps_pcsStps_length, hplen, hgA]
    simp only [RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hlpre : (stpsOps (rtPre R.pf (R.rd (s, segs)) i)).length = R.pf.off i := (rtPre_facts Lq R.pf _ hgood i).2.1
  have hle : R.pf.off i + p.pre ≤ R.pf.off i + p.oH := by
    simp only [RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hp12 : 5 + 7 < p.pre := by
    rw [← hplen]
    simp only [List.length_append, Block.rootOps_length, rtBlockFrame, List.length_cons, List.length_nil]
    omega
  have habs : Block.absAt ((R.tr G (s, segs)).take (R.pf.off i + p.oH)) (R.pf.off i + (5 + 7))
      = some sg.core.hRoot.toList := by
    have tk' := tk
    rw [hul, stpsOps_append] at tk'
    refine rs_absAt_run (R.tr G (s, segs)) (liftH G) _ _ (stpsOps u) (R.pf.off i) _ _ _ Block.labH _ tk' hlpre
      (by omega) (by omega) ?_
    have hlt : 5 + 7 < (rtBlockFrame k (digest s k) (sg.bRoot.getD zeroDig) (bRows (k + 1)) (bLogN (k + 1))
        ++ (Block.rootOps (Pk k) sg.core ++ Block.fullOps (Pk k) 0 sg.core.slots)).length := by omega
    rw [huDef, stpsOps_append, stpsOps_append, stpsOps_opsStps, List.append_assoc, List.getElem?_append_left hlt]
    exact (rx_blkPre_get (Pk k) k (digest s k) (sg.bRoot.getD zeroDig) (bRows (k + 1)) (bLogN (k + 1)) sg.core
      sg.core.slots).2.2
  have htH' : runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (stpsOps (rtPre R.pf (R.rd (s, segs)) i ++ u))
      = tH := by
    rw [htH, htA, htM, huDef, hgd, hS, hwA, hmA']
    simp only [stpsOps_append, stpsOps_opsStps, runOps_append, List.append_assoc]
  have hlen := rh_take_len key domain Lq R.pf R.rd G (s, segs) hgood i u tk
  rw [hul] at td trem hlen
  rw [htH'] at td tctr
  rw [List.append_assoc, hmH, hwH] at td tst
  refine ⟨sg, hrdi, by rw [hpart]; exact habs, fun hx => ⟨?_⟩⟩
  rw [hpart] at hx ⊢
  have hok := bp.pH.hok () (liftH G) sg.core.hRoot (acc.claims.h ++ [(Pk k).logupSumClaim]) sg.core.hOpen tH t₂ hph
  rw [hH.htag, hH.hpt, hH.hlc'] at hok
  exact
    { tA := tH
      tH := t₂
      zo := sg.core.hOpen
      c := R.pf.sqAt i + stpsSq u
      rs := pcsStps p.wX p.mX sg.inOpen
        ++ rtPartsStps (R.pf.parts.drop (i + 1)) ((R.rd (s, segs)).2.drop (i + 1))
      prm := bp.pH.prm
      ev := bp.pH.ev
      cl := acc.claims.h ++ [(Pk k).logupSumClaim]
      root := sg.core.hRoot
      hpl := hlen
      hdrop := td
      hpre := trem
      hctr := tctr
      hst := tst
      hvpos := rfl
      haB := by
        rw [hgH, hrG]
        simp only [RtPart.oBH]
        omega
      hlc := hH.hlc
      hqp := by rw [bp.pH.hqp, hH.hQ]; rfl
      hnQ := by rw [bp.pH.hnQ, hH.hQ]; rfl
      hnn := by rw [bp.pH.hnn, hH.hN]; rfl
      hpow := by rw [bp.pH.hnn]; exact bp.pH.hpow
      hQ0 := hQ0
      hm := hm
      hspec := hH.hspec
      hok := hok
      hcnt := hcH
      hrd := by
        show (rkAccBlk (Pk k) (R.pf.off i + 5) (R.pf.off i + p.pre)
          ((R.tr G (s, segs)).take (R.pf.off i + p.oH))).claims.h ++ [(Pk k).logupSumClaim]
            = acc.claims.h ++ [(Pk k).logupSumClaim]
        rw [hread ((R.tr G (s, segs)).take (R.pf.off i + p.oH)) (rk_take_take_le _ _ _ hle)]
      hcan := hcan.2.2.2
      hcolX := hx }

/-- **`H`'s acceptance facts at a block part of an accepted run, at any code geometry `g` (no `OGeo.Ok`)**: exact
generic version of `RunHalBlk.rh_blk_opH`. -/
theorem rh_blk_opHG (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (i k : ℕ)
    (bp : RtBlk Lq (Pk k)) (wX gX mX : ℕ)
    (hσi : R.σs[i]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
      (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX mX)))
    (hgeo : ∀ s, (sgeom s k).g = (Pk k).geom)
    (g : OGeo) (hQ0 : 0 < g.Q) (hm : (g.Q + 3) / 4 = g.mI) (hH : RkPcsAt U tag g bp.pH)
    (hPos : ℕ) (lg : List (QB Lq × Dig)) :
    ∃ (zo : Block.OpeningZk) (root : Dig),
      RhXOk tag Lq h64 key domain hs hL (rkAt g bp.pH.rows hPos) lg G
        ((R.tr G (s, segs)).take (R.pf.off i + (R.pf.part i).oH)) zo root →
      Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW R.pf.sqs) (rkAt g bp.pH.rows hPos) bp.nH
        (fun hdr => (rkAccBlk (Pk k) (R.pf.off i + 5)
          (R.pf.off i + (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX
            mX).pre) hdr).claims.h ++ [(Pk k).logupSumClaim])
        (R.pf.off i + (R.pf.part i).oH) (R.pf.off i + (R.pf.part i).oBH)
        (R.pf.off i + (R.pf.part i).oH + (bp.nH + bp.pH.rows)) lg G (R.tr G (s, segs))) := by
  obtain ⟨sg, -, -, himp⟩ := rh_blk_opHG_seg U tag h64 hs hL Pk sgeom check paths digest bRows bLogN bndCheck bndOpen
    R hv G s segs hE i k bp wX gX mX hσi hgeo g hQ0 hm hH hPos lg
  exact ⟨sg.core.hOpen, sg.core.hRoot, himp⟩

end BlkG

section BlkMSeg

variable (tag : MTag) {Hdr : Type} {V : RunV Hdr} {key : Option Dig} {domain : List UInt8} {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (Pk : ℕ → Block.BlockParams) (sgeom : ClsStmt Hdr → ℕ → Block.SegGeom)
  (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
  (bndCheck : ClsStmt Hdr → ℕ → List Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- **Block `M` acceptance exposing the decoded segment, `MaskOk`, and root absorption position `off i + 8`.** -/
theorem rh_blk_M_seg (R : RtRun V key domain Lq) (hv : R.pf.Valid) (G : QB Lq → Dig) (s : ClsStmt Hdr)
    (segs : ClsReceipt) (hE : classifyVerifyE V (liftH G) s segs = .ok ()) (i k : ℕ)
    (bp : RtBlk Lq (Pk k)) (wX gX mX : ℕ)
    (hσi : R.σs[i]? = some (rtBlockSeg Pk sgeom check paths digest bRows bLogN bndCheck bndOpen k
      (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX mX)))
    (hgeo : ∀ s, (sgeom s k).g = (Pk k).geom) (htag : bp.tag = tag) (mpos : ℕ) (lg : List (QB Lq × Dig)) :
    ∃ (sg : Block.Segment) (tM tA : Tr) (fs : List Block.MaskFunctional),
      (R.rd (s, segs)).2[i]? = some (rtBlockData (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg)
      ∧ Block.absAt ((R.tr G (s, segs)).take (R.pf.off i + (R.pf.part i).pre)) (R.pf.off i + (5 + 3))
          = some sg.core.maskRoot.toList
      ∧ MaskOk (liftH G) tag (rootFp 9) (rootFp 12) sg.core.maskRoot bp.S (fs.map toMF) (toMO sg.core.maskOpen) tM tA
      ∧ (RhXMOk tag Lq h64 key domain hs hL bp.S mpos lg G
          ((R.tr G (s, segs)).take (R.pf.off i + (R.pf.part i).pre)) tM sg.core.maskOpen →
        Nonempty (RhMW tag Lq h64 key domain hs hL (rtW R.pf.sqs) bp.S (Pk k).nFunctionals mpos
          (fun hdr => (rkAccBlk (Pk k) (R.pf.off i + 5)
            (R.pf.off i + (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX
              mX).pre) hdr).fs
            ++ (rkAccBlk (Pk k) (R.pf.off i + 5)
            (R.pf.off i + (rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX
              mX).pre) hdr).hostFs)
          (R.pf.off i + (R.pf.part i).pre) lg G (R.tr G (s, segs)))) := by
  set p := rtBlockPart (Pk k) bp.S (bp.nA + bp.pA.rows) bp.pA.m (bp.nH + bp.pH.rows) bp.pH.m wX gX mX with hpDef
  have hS : p.S = bp.S := rfl
  obtain ⟨cr, sg, root, ic, oc, t₂, t', bga, rs, acc, tM, tA, tH, -, hcan, -, hshape, hrdi, hpi, hroot, hbs, hnf, hmv,
    -, -, -, -, -, hread⟩ :=
    rk_blk_run Pk sgeom check paths digest bRows bLogN bndCheck bndOpen R hv G s segs hE i k p hσi bp hgeo
  obtain ⟨hgood, -⟩ := R.accept (liftH G) s segs hE
  have hpart : R.pf.part i = p := rh_part_eq R.pf i p hpi
  have hpd : RtPartOk Lq p (rtBlockData (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg) :=
    rk_forall₂_getElem? hgood.2.2.2 i p _ hpi hrdi
  have hplen : (rtBlockFrame k (digest s k) (sg.bRoot.getD zeroDig) (bRows (k + 1)) (bLogN (k + 1))
      ++ (Block.rootOps (Pk k) sg.core ++ Block.fullOps (Pk k) 0 sg.core.slots)).length = p.pre := hpd.1
  have hgd : sg.bRoot.getD zeroDig = root := by rw [hroot]; rfl
  have hd1 : ∀ j, j < sg.core.slots.length → 1 ≤ (Block.slotShape (Pk k) j).2.2 :=
    fun j hj => (bp.hgeomL j (by rw [hshape.1] at hj; exact hj)).1
  have htM := blockSlots_tr (liftH G) (Pk k) sg.core _ bga rs acc tM hbs hd1
  rw [bp.hPm] at hmv
  have hok : MaskOk (liftH G) bp.tag (rootFp 9) (rootFp 12) sg.core.maskRoot bp.S
      ((acc.fs ++ acc.hostFs).map toMF) (toMO sg.core.maskOpen) tM tA := by
    rw [maskField, mapErr_ok, w16r2MCheck_ok_iff] at hmv
    exact hmv
  rw [htag] at hok
  set u := opsStps (rtBlockFrame k (digest s k) (sg.bRoot.getD zeroDig) (bRows (k + 1)) (bLogN (k + 1))
      ++ (Block.rootOps (Pk k) sg.core ++ Block.fullOps (Pk k) 0 sg.core.slots)) with huDef
  obtain ⟨tk, td, trem, tctr, tst⟩ := rtTr_part key domain Lq R.pf R.rd hv G (s, segs) hgood i p
    (rtBlockData (Pk k) k (digest s k) (bRows (k + 1)) (bLogN (k + 1)) sg) hpi hrdi u
    (mStps p.S sg.core.maskOpen ++ (pcsStps p.wA p.mA sg.core.aOpen ++ (pcsStps p.wH p.mH sg.core.hOpen
      ++ pcsStps p.wX p.mX sg.inOpen)))
    (by rw [huDef]; simp only [rtPartStps, rtBlockData])
  have hul : (stpsOps u).length = p.pre := by
    rw [huDef, stpsOps_opsStps, hplen]
  have hlpre : (stpsOps (rtPre R.pf (R.rd (s, segs)) i)).length = R.pf.off i := (rtPre_facts Lq R.pf _ hgood i).2.1
  have hp12 : 5 + 7 < p.pre := by
    rw [← hplen]
    simp only [List.length_append, Block.rootOps_length, rtBlockFrame, List.length_cons, List.length_nil]
    omega
  have habs : Block.absAt ((R.tr G (s, segs)).take (R.pf.off i + p.pre)) (R.pf.off i + (5 + 3))
      = some sg.core.maskRoot.toList := by
    have tk' := tk
    rw [hul, stpsOps_append] at tk'
    refine rs_absAt_run (R.tr G (s, segs)) (liftH G) _ _ (stpsOps u) (R.pf.off i) _ _ _ Block.labM _ tk' hlpre
      (by omega) (by omega) ?_
    rw [huDef, stpsOps_opsStps]
    exact (rx_blkPre_get (Pk k) k (digest s k) (sg.bRoot.getD zeroDig) (bRows (k + 1)) (bLogN (k + 1)) sg.core
      sg.core.slots).2.1
  have htM' : runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (stpsOps (rtPre R.pf (R.rd (s, segs)) i ++ u))
      = tM := by
    rw [htM, huDef, hgd]
    simp only [stpsOps_append, stpsOps_opsStps, runOps_append]
  have hlen := rh_take_len key domain Lq R.pf R.rd G (s, segs) hgood i u tk
  rw [hul] at td trem hlen
  rw [htM'] at td tctr
  rw [List.append_assoc, hS] at td tst
  refine ⟨sg, tM, tA, acc.fs ++ acc.hostFs, hrdi, by rw [hpart]; exact habs, hok, fun hx => ⟨?_⟩⟩
  rw [hpart] at hx ⊢
  exact
    { tM := tM
      tA := tA
      mo := sg.core.maskOpen
      c := R.pf.sqAt i + stpsSq u
      rs := (pcsStps p.wA p.mA sg.core.aOpen ++ (pcsStps p.wH p.mH sg.core.hOpen ++ pcsStps p.wX p.mX sg.inOpen))
        ++ rtPartsStps (R.pf.parts.drop (i + 1)) ((R.rd (s, segs)).2.drop (i + 1))
      root := sg.core.maskRoot
      fs := acc.fs ++ acc.hostFs
      hpl := hlen
      hdrop := td
      hpre := trem
      hctr := tctr
      hst := tst
      hcan := hcan.2.1
      hok := hok
      hk := hnf
      hrd := by
        show (rkAccBlk (Pk k) (R.pf.off i + 5) (R.pf.off i + p.pre) ((R.tr G (s, segs)).take (R.pf.off i + p.pre))).fs
          ++ (rkAccBlk (Pk k) (R.pf.off i + 5) (R.pf.off i + p.pre)
            ((R.tr G (s, segs)).take (R.pf.off i + p.pre))).hostFs = acc.fs ++ acc.hostFs
        rw [hread ((R.tr G (s, segs)).take (R.pf.off i + p.pre)) (rk_take_take_le _ _ _ le_rfl)]
      hcols := hx }

end BlkMSeg

end ZK60.ProtocolClassify
