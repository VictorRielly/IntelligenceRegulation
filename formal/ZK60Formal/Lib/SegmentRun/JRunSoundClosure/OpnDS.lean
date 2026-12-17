/-
Profile J v2 (D109), D105's own-query route (3), step (c), item 1 piece 2b (`OpnDS`): **the kinds data at S, its
validity, and `hal_opB` / `hal_M` at it** (the S twins of `RunEpBOpen.ebData`, `ebData_valid`, `eb_hal_opB`,
`eb_hal_M`, and of `StageOpen.ProfI.jsoDI` / `jso_DI_valid`).

v1's kinds data reads `A`'s and `H`'s matrices and `M`'s table through v1's two-query leaf, and part `0`'s closing
opening through the unchecked extractor `colXM`. At S every reader is the salted one:

* **`ebOpXS`**, **`ebDataS`**: `rkData`'s shape with `M` := `OpnAlS.rkMaskS` (`cxS` table), `A`, `H` :=
  `OpnAlS.rkOpenS` (`cxS` matrix), part `0`'s closing opening := `AliveSJ.ebOpenS` (the checked salted extractor under
  `rdx`), every other part's closing opening `rkOpenS`; `ebDataS_opX_zero`, `ebDataS_opX_succ`;
* `rkOpenS_valid`, `ebOpenS_valid`, **`ebDataS_valid`** (`RtKData.Valid` from the parts' numeric facts, as
  `rkData_valid`; the cut readings are `OpnAlS.rkOpenS_cut`, `OpnAlS.rkMaskS_cut`, `SaltEpxJ.exUxS_cut`);
* **`RhMWS`** (`RhMW` with S's own check `MaskOkL lrV2` and the salted table `OpnXS.RhXMOkS`), `rh_M_ofS`;
* `EsXW`, **`es_hal_opB`**, **`es_hal_M`**: `hal_opB` / `hal_M` at `ebDataS` from `RhOpWSc` (`A`, `H`, later closing
  openings), `AliveSJ.RhOpWS` (part `0`'s closing opening) and `RhMWS`;
* **`jsoDIS`** (IN-C's kinds data at S on the one-part profile `jsoPfI`, endpoint read under `abRdIn`),
  **`jso_DIS_valid`** (from S's IN-C contract `RtIncL lrV2` and the verifiers' geometry `RkPcsAtL lrV2`).

No premise carries a conclusion: the added premise `hr` (`32 + 8·rows ≤ Lq` for the endpoint's columns) is the salted
encoding's width condition, a fact about parameters (`6` rows: `80 ≤ Lq`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): part `0`'s closing opening at S is valid at the endpoint geometry
(`ogEp`, `6` rows) and an `A`/`H` opening at the stage geometry (`ogStage`); failure control: an opening of depth `17`
is not valid (`RtOpen.Valid.hh`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnAlS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpXCSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
import ZK60Formal.RunEpBOpen
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnDS

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.Exec.StageV ZK60.TokenRun ZK60.Assembly ZK60.StageX Code
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (cxS colsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnXS (RhXOkS RhXMOkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnAlS
open ZK60.Lib.SegmentRun.JRunSoundClosure.AliveSJ (ebOpenS RhOpWS eb_opB_ofS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (exUxS exUxS_cut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (MaskOkL RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpXCSJ (RkPcsAtL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI (jsoPfI jsoPsI jsoAccI jsoPfI_length)
open ZK60.Circuit (gP GF)

/-! ## 1. The kinds data at S -/

section Data

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **The closing openings at S**: part `0`'s is `ebOpenS rdx` (the checked salted extractor) at part `0`'s closing
geometry, its claims nothing pending, then `claims.inp`; every other part's is `rkOpenS` (the salted `cxS` matrix). -/
noncomputable def ebOpXS (rdx : List UInt8 → Option Dig) (pf : RtProf) (ps : ℕ → RkPart K Lq)
    (acc : ℕ → List (TItem × Dig) → Block.Acc) (hr : 32 + 8 * (ps 0).gX.rows ≤ Lq) : ℕ → RtOpen K Lq
  | 0 => ebOpenS U tag Lq h64 key domain hs hL rdx (ps 0).gX hr (ps 0).nX
      (fun hdr => rkPend acc 0 hdr ++ (acc 0 hdr).claims.inp)
      (pf.off 0 + (pf.part 0).oX + ((ps 0).nX + (ps 0).gX.rows))
  | i + 1 => rkOpenS U tag Lq h64 key domain hs hL (ps (i + 1)).gX (ps (i + 1)).nX
      (fun hdr => rkPend acc (i + 1) hdr ++ (acc (i + 1) hdr).claims.inp)
      (pf.off (i + 1) + (pf.part (i + 1)).oX + ((ps (i + 1)).nX + (ps (i + 1)).gX.rows))

/-- **THE RUN'S KINDS DATA AT S**: `rkData`'s readers with every matrix and table the salted one (`M`: `rkMaskS`; `A`,
`H`: `rkOpenS`; the closing openings: `ebOpXS`). -/
noncomputable def ebDataS (rdx : List UInt8 → Option Dig) (pf : RtProf) (ps : ℕ → RkPart K Lq)
    (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim) (eL : ℕ)
    (hr : 32 + 8 * (ps 0).gX.rows ≤ Lq) : RtKData K Lq where
  sls i := (ps i).sls
  msk i := rkMaskS U tag Lq h64 key domain hs hL (ps i).S (ps i).k (ps i).mpos
    (fun hdr => (acc i hdr).fs ++ (acc i hdr).hostFs)
  opA i := rkOpenS U tag Lq h64 key domain hs hL (ps i).gA (ps i).nA (fun hdr => (acc i hdr).claims.a)
    (pf.off i + (pf.part i).oA + ((ps i).nA + (ps i).gA.rows))
  opH i := rkOpenS U tag Lq h64 key domain hs hL (ps i).gH (ps i).nH (fun hdr => (acc i hdr).claims.h ++ [lsc i])
    (pf.off i + (pf.part i).oH + ((ps i).nH + (ps i).gH.rows))
  opX := ebOpXS U tag Lq h64 key domain hs hL rdx pf ps acc hr
  r0 i := (ps i).r0
  r1 i := (ps i).r1
  h0 i := (ps i).h0
  h1 i := (ps i).h1
  lu i := (ps i).lu
  eL := eL

variable (rdx : List UInt8 → Option Dig) (pf : RtProf) (ps : ℕ → RkPart K Lq)
  (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim) (eL : ℕ) (hr : 32 + 8 * (ps 0).gX.rows ≤ Lq)

/-- Part `0`'s closing opening at S is the checked salted extractor's. -/
theorem ebDataS_opX_zero : (ebDataS U tag Lq h64 key domain hs hL rdx pf ps acc lsc eL hr).opX 0
    = ebOpenS U tag Lq h64 key domain hs hL rdx (ps 0).gX hr (ps 0).nX
      (fun hdr => rkPend acc 0 hdr ++ (acc 0 hdr).claims.inp)
      (pf.off 0 + (pf.part 0).oX + ((ps 0).nX + (ps 0).gX.rows)) := rfl

/-- Every other part's closing opening at S reads the salted `cxS` matrix. -/
theorem ebDataS_opX_succ (i : ℕ) : (ebDataS U tag Lq h64 key domain hs hL rdx pf ps acc lsc eL hr).opX (i + 1)
    = rkOpenS U tag Lq h64 key domain hs hL (ps (i + 1)).gX (ps (i + 1)).nX
      (fun hdr => rkPend acc (i + 1) hdr ++ (acc (i + 1) hdr).claims.inp)
      (pf.off (i + 1) + (pf.part (i + 1)).oX + ((ps (i + 1)).nX + (ps (i + 1)).gX.rows)) := rfl

end Data

/-! ## 2. Its validity -/

section Valid

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **An `A`/`H` opening at S meets `RtOpen.Valid`** when its geometry meets the conditions and its batching run is
at most `2^61` wide. -/
theorem rkOpenS_valid (g : RkGeo) (hg : g.Ok) (nC : ℕ) (clr : List (TItem × Dig) → List Block.ZClaim) (vpos : ℕ)
    (hw : nC + g.rows ≤ 2 ^ 61) :
    (rkOpenS U tag Lq h64 key domain hs hL g nC clr vpos).Valid (Block.absOfC (chainEncB key domain hs Lq hL)) :=
  ⟨hg.hh, hg.hQ0, hg.he, hw, hg.hεB, rkOpenS_cut U tag Lq h64 key domain hs hL g nC clr vpos⟩

/-- **Part `0`'s closing opening at S meets `RtOpen.Valid`** (the checked salted extractor is a cut reader,
`SaltEpxJ.exUxS_cut`). -/
theorem ebOpenS_valid (rdx : List UInt8 → Option Dig) (g : RkGeo) (hr : 32 + 8 * g.rows ≤ Lq) (hg : g.Ok) (nC : ℕ)
    (clr : List (TItem × Dig) → List Block.ZClaim) (vpos : ℕ) (hw : nC + g.rows ≤ 2 ^ 61) :
    (ebOpenS U tag Lq h64 key domain hs hL rdx g hr nC clr vpos).Valid
      (Block.absOfC (chainEncB key domain hs Lq hL)) :=
  ⟨hg.hh, hg.hQ0, hg.he, hw, hg.hεB, exUxS_cut tag Lq h64 key domain hs hL rdx g.h g.ipos g.rows (2 ^ g.h) hr⟩

/-- **`hD` FOR THE KINDS DATA AT S** (`ebData_valid`'s twin): on a valid profile, with `K` of `p²` elements, every part
meeting its numeric facts and LogUp's escape count at most `2^26`, `ebDataS …` meets `RtKData.Valid`. -/
theorem ebDataS_valid (rdx : List UInt8 → Option Dig) (pf : RtProf) (hv : pf.Valid) (ps : ℕ → RkPart K Lq)
    (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim) (eL : ℕ)
    (hr : 32 + 8 * (ps 0).gX.rows ≤ Lq) (hK : Fintype.card K = gP ^ 2)
    (hp : ∀ i, i < pf.parts.length → (ps i).Ok (Block.absOfC (chainEncB key domain hs Lq hL)) pf eL i)
    (heL : eL ≤ 2 ^ 26) :
    (ebDataS U tag Lq h64 key domain hs hL rdx pf ps acc lsc eL hr).Valid
      (Block.absOfC (chainEncB key domain hs Lq hL)) pf where
  hK := hK
  slCut := fun i hi => (hp i hi).slCut
  slDeg := fun i hi => (hp i hi).slDeg
  slWin := fun i hi => (hp i hi).slWin
  mK := fun i hi => (hp i hi).mK
  mCut := fun i _ => rkMaskS_cut U tag Lq h64 key domain hs hL _ _ _ _
  mS := fun i hi => (hp i hi).mS
  opV := fun i hi => by
    have hw := rk_w_le pf hv i hi
    have hwA : (ps i).nA + (ps i).gA.rows ≤ 2 ^ 61 := by
      rw [(hp i hi).wA.1]
      exact hw.1
    have hwH : (ps i).nH + (ps i).gH.rows ≤ 2 ^ 61 := by
      rw [(hp i hi).wH.1]
      exact hw.2.1
    have hwX : (ps i).nX + (ps i).gX.rows ≤ 2 ^ 61 := by
      rw [(hp i hi).wX.1]
      exact hw.2.2
    refine ⟨rkOpenS_valid U tag Lq h64 key domain hs hL _ (hp i hi).gA _ _ _ hwA,
      rkOpenS_valid U tag Lq h64 key domain hs hL _ (hp i hi).gH _ _ _ hwH, ?_⟩
    rcases i with _ | i
    · exact ebOpenS_valid U tag Lq h64 key domain hs hL rdx _ hr (hp 0 hi).gX _ _ _ hwX
    · exact rkOpenS_valid U tag Lq h64 key domain hs hL _ (hp (i + 1) hi).gX _ _ _ hwX
  opW := fun i hi => by
    refine ⟨(hp i hi).wA, (hp i hi).wH, ?_⟩
    rcases i with _ | i
    · exact (hp 0 hi).wX
    · exact (hp (i + 1) hi).wX
  r0 := fun i hi => ⟨fun sx h => (hp i hi).r0.1 sx h, (hp i hi).r0.2⟩
  r1 := fun i hi => ⟨fun sx h => (hp i hi).r1.1 sx h, (hp i hi).r1.2⟩
  h0 := fun i hi => ⟨fun sx h => (hp i hi).h0.1 sx h, (hp i hi).h0.2⟩
  h1 := fun i hi => ⟨fun sx h => (hp i hi).h1.1 sx h, (hp i hi).h1.2⟩
  lu := fun i hi => ⟨fun sx h => (hp i hi).lu.1 sx h, (hp i hi).lu.2⟩
  heL := heL

end Valid

/-! ## 3. `M`'s acceptance facts at S -/

section MW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **`M`'s acceptance facts at S on the run's transcript** (`RhMW` with S's own check `MaskOkL lrV2` and the salted
table at every sampled index, `OpnXS.RhXMOkS`). -/
structure RhMWS (W : UInt64 → ℕ) (S k mpos : ℕ) (fsr : List (TItem × Dig) → List Block.MaskFunctional) (aM : ℕ)
    (P : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig)) where
  tM : Tr
  tA : Tr
  mo : Block.MaskOpening
  c : ℕ
  rs : List Stp
  root : Dig
  fs : List Block.MaskFunctional
  hpl : (τ.take aM).length = aM
  hdrop : τ.drop aM = opTrace (liftH G) tM (stpsOps (mStps S mo ++ rs))
  hpre : tRem W (τ.take aM) = some 0
  hctr : tM.counter = UInt64.ofNat c
  hst : StpOK W (UInt64.ofNat c) (mStps S mo ++ rs)
  hcan : Block.MaskCanon mo
  hok : MaskOkL lrV2 (liftH G) tag (rootFp 9) (rootFp 12) root S (fs.map toMF) (toMO mo) tM tA
  hk : fs.length = k
  hrd : fsr (τ.take aM) = fs
  hcols : RhXMOkS tag Lq h64 key domain hs hL S mpos P G (τ.take aM) tM mo

omit [DecidableEq K] in
include hU in
/-- `OpnAlS.rh_M_aliveS` from the witnesses. -/
theorem rh_M_ofS (W : UInt64 → ℕ) (S k mpos : ℕ) (fsr : List (TItem × Dig) → List Block.MaskFunctional) (aM : ℕ)
    (P : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig))
    (w : RhMWS tag Lq h64 key domain hs hL W S k mpos fsr aM P G τ) :
    subSt W ((rkMaskS U tag Lq h64 key domain hs hL S k mpos fsr).sub U hbij aM P) τ :=
  rh_M_aliveS U hU hbij tag Lq h64 key domain hs hL W S k mpos fsr aM P G τ w.tM w.tA w.mo w.c w.rs w.hpl w.hdrop
    w.hpre w.hctr w.hst w.root w.fs w.hcan w.hok w.hk w.hrd w.hcols

end MW

/-! ## 4. `hal_opB` and `hal_M` at the kinds data at S -/

section Hal

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ Lq)

/-- **Part `i`'s closing opening's acceptance facts at S**: `RhOpWS` (the checked salted extractor under `rdx`) at part
`0`, `RhOpWSc` (the salted `cxS` matrix) at the others. -/
def EsXW (rdx : List UInt8 → Option Dig) (ps : ℕ → RkPart K Lq) (acc : ℕ → List (TItem × Dig) → Block.Acc)
    (hr : 32 + 8 * (ps 0).gX.rows ≤ Lq) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig)) :
    ℕ → Prop
  | 0 => Nonempty (RhOpWS U tag Lq h64 key domain hs hL rdx (rtW pf.sqs) (ps 0).gX hr (ps 0).nX
      (fun hdr => rkPend acc 0 hdr ++ (acc 0 hdr).claims.inp) (pf.off 0 + (pf.part 0).oX)
      (pf.off 0 + (pf.part 0).oBX) (pf.off 0 + (pf.part 0).oX + ((ps 0).nX + (ps 0).gX.rows)) lg G τ)
  | i + 1 => Nonempty (RhOpWSc U tag Lq h64 key domain hs hL (rtW pf.sqs) (ps (i + 1)).gX (ps (i + 1)).nX
      (fun hdr => rkPend acc (i + 1) hdr ++ (acc (i + 1) hdr).claims.inp) (pf.off (i + 1) + (pf.part (i + 1)).oX)
      (pf.off (i + 1) + (pf.part (i + 1)).oBX)
      (pf.off (i + 1) + (pf.part (i + 1)).oX + ((ps (i + 1)).nX + (ps (i + 1)).gX.rows)) lg G τ)

include hU in
/-- **`hal_opB` AT THE KINDS DATA AT S** (`eb_hal_opB`'s twin): if in every part `A` and `H` meet `RhOpWSc` and the
closing opening meets `EsXW` at their windows on the run's transcript, every `opB` of every part is alive at the end. -/
theorem es_hal_opB (rdx : List UInt8 → Option Dig) (ps : ℕ → RkPart K Lq)
    (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim) (eL : ℕ)
    (hr : 32 + 8 * (ps 0).gX.rows ≤ Lq)
    (hD : (ebDataS U tag Lq h64 key domain hs hL rdx pf ps acc lsc eL hr).Valid
      (Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (n : ℕ) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length →
      Nonempty (RhOpWSc U tag Lq h64 key domain hs hL (rtW pf.sqs) (ps i).gA (ps i).nA
          (fun hdr => (acc i hdr).claims.a) (pf.off i + (pf.part i).oA) (pf.off i + (pf.part i).oBA)
          (pf.off i + (pf.part i).oA + ((ps i).nA + (ps i).gA.rows)) lg G τ)
        ∧ Nonempty (RhOpWSc U tag Lq h64 key domain hs hL (rtW pf.sqs) (ps i).gH (ps i).nH
          (fun hdr => (acc i hdr).claims.h ++ [lsc i]) (pf.off i + (pf.part i).oH) (pf.off i + (pf.part i).oBH)
          (pf.off i + (pf.part i).oH + ((ps i).nH + (ps i).gH.rows)) lg G τ)
        ∧ EsXW key domain hs Lq hL pf U tag h64 rdx ps acc hr lg G τ i) :
    (rtKB key domain hs Lq hL pf rd hL64 hv U hbij (ebDataS U tag Lq h64 key domain hs hL rdx pf ps acc lsc eL hr)
      hD).Al n lg τ := by
  refine rh_KB_al key domain hs Lq hL pf rd hL64 hv U hbij _ hD n lg τ (fun i hi x hx => ?_)
  obtain ⟨⟨wA⟩, ⟨wH⟩, hX⟩ := h i hi
  simp only [rtOps, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact rh_opB_ofSc U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ _ lg G τ wA
  · exact rh_opB_ofSc U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ _ lg G τ wH
  · rcases i with _ | i
    · obtain ⟨wX⟩ := hX
      exact eb_opB_ofS U hU hbij tag Lq h64 key domain hs hL rdx _ _ hr _ _ _ _ _ lg G τ wX
    · obtain ⟨wX⟩ := hX
      exact rh_opB_ofSc U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ _ lg G τ wX

include hU in
/-- **`hal_M` AT THE KINDS DATA AT S** (`eb_hal_M`'s twin, with `RhMWS`). -/
theorem es_hal_M (rdx : List UInt8 → Option Dig) (ps : ℕ → RkPart K Lq)
    (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim) (eL : ℕ)
    (hr : 32 + 8 * (ps 0).gX.rows ≤ Lq)
    (hD : (ebDataS U tag Lq h64 key domain hs hL rdx pf ps acc lsc eL hr).Valid
      (Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (n : ℕ) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length →
      Nonempty (RhMWS tag Lq h64 key domain hs hL (rtW pf.sqs) (ps i).S (ps i).k (ps i).mpos
        (fun hdr => (acc i hdr).fs ++ (acc i hdr).hostFs) (pf.off i + (pf.part i).pre) lg G τ)) :
    (rtKM key domain hs Lq hL pf rd hL64 hv U hbij (ebDataS U tag Lq h64 key domain hs hL rdx pf ps acc lsc eL hr)
      hD).Al n lg τ := by
  refine rh_KM_al key domain hs Lq hL pf rd hL64 hv U hbij _ hD n lg τ (fun i hi => ?_)
  obtain ⟨w⟩ := h i hi
  exact rh_M_ofS U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ lg G τ w

end Hal

/-! ## 5. IN-C's kinds data at S -/

section Inc

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **IN-C'S KINDS DATA AT S**: `ebDataS` at the one-part profile `jsoPfI`, IN-C's part data `jsoPsI`, IN-C's
accumulator reader `jsoAccI` and IN-C's LogUp sum claim, the endpoint read under `abRdIn` (`jsoDI`'s twin). -/
noncomputable def jsoDIS (Vi : IncV) (hl hq : ℕ) (p : RtPart) (m kM rA rH rX nA nH nX : ℕ)
    (hr : 32 + 8 * rX ≤ Lq) : RtKData K Lq :=
  ebDataS U tag Lq h64 key domain hs hL abRdIn (jsoPfI hl hq p)
    (fun _ => jsoPsI Lq hl m p.S kM rA rH rX nA nH nX) (jsoAccI Vi hl p) (fun _ => Vi.lay.logupSumClaim) 0 hr

end Inc

section IncValid

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (tag : MTag) (Lq : ℕ)
  (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ Lq)

/-- **IN-C'S KINDS DATA AT S IS VALID** (`jso_DI_valid`'s twin): on a valid profile, `K` of `p²` elements, `M`'s counts
within `2^20`, S's IN-C contract `I : RtIncL lrV2` with its openings at the stage geometry (`A`, `H`) and the endpoint
geometry (`RkPcsAtL lrV2`). -/
theorem jso_DIS_valid (Vi : IncV) (Gs : StageGeom) (hl hq : ℕ) (p : RtPart) (m kM : ℕ)
    (I : RtIncL lrV2 Lq (fun _ : Unit => Vi) (fun _ => Gs) p) (hIA : RkPcsAtL U tag lrV2 ogStage I.pA)
    (hIH : RkPcsAtL U tag lrV2 ogStage I.pH) (hIX : RkPcsAtL U tag lrV2 ogEp I.pX)
    (hr : 32 + 8 * I.pX.rows ≤ Lq) (hv : (jsoPfI hl hq p).Valid)
    (hK : Fintype.card K = gP ^ 2) (hk : 0 < kM ∧ kM ≤ 2 ^ 20 ∧ 2 * p.S + 2 ≤ 2 ^ 20) :
    (jsoDIS U tag Lq h64 key domain hs hL Vi hl hq p m kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH I.nIn hr).Valid
      (Block.absOfC (chainEncB key domain hs Lq hL)) (jsoPfI hl hq p) := by
  refine ebDataS_valid U tag Lq h64 key domain hs hL abRdIn _ hv _ _ _ 0 hr hK (fun i hi => ?_) (by norm_num)
  have hi0 : i = 0 := by
    rw [jsoPfI_length] at hi
    omega
  subst hi0
  have hmA : p.mA = ogStage.mI := by rw [← I.hmA]; exact hIA.hm U tag ogStage_ok.hm
  have hmH : p.mH = ogStage.mI := by rw [← I.hmH]; exact hIH.hm U tag ogStage_ok.hm
  have hmX : p.mX = ogEp.mI := by rw [← I.hmX]; exact hIX.hm U tag ogEp_ok.hm
  exact
    { slCut := fun _ h => by simp [jsoPsI] at h
      slDeg := fun _ h => by simp [jsoPsI] at h
      slWin := fun k sl h => by simp [jsoPsI] at h
      mK := hk
      mS := rfl
      gA := rkAt_ok ogStage ogStage_ok _ _
      gH := rkAt_ok ogStage ogStage_ok _ _
      gX := rkAt_ok ogEp ogEp_ok _ _
      wA := ⟨I.hwA, hmA.symm⟩
      wH := ⟨I.hwH, hmH.symm⟩
      wX := ⟨I.hwX, hmX.symm⟩
      r0 := ⟨fun _ h => by simp [jsoPsI] at h, List.Pairwise.nil⟩
      r1 := ⟨fun _ h => by simp [jsoPsI] at h, List.Pairwise.nil⟩
      h0 := ⟨fun _ h => by simp [jsoPsI] at h, List.Pairwise.nil⟩
      h1 := ⟨fun _ h => by simp [jsoPsI] at h, List.Pairwise.nil⟩
      lu := ⟨fun _ h => by simp [jsoPsI] at h, List.Pairwise.nil⟩ }

end IncValid

/-! ## Non-vacuity -/

/-- A geometry of depth `17` (beyond `RtOpen.Valid`'s `h ≤ 16`): the failure control. -/
def fxG17 : RkGeo := ⟨17, 1, 1, 0, 1, 1, by norm_num, 0⟩

/-- **The failure control**: an `A`/`H` opening at S of depth `17` is not valid. -/
theorem fx_rkOpenS_g17_not (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq) :
    ¬ (rkOpenS (K := GF) 1 tag Lq h64 key domain hs hL fxG17 0 (fun _ => []) 0).Valid
      (Block.absOfC (chainEncB key domain hs Lq hL)) := by
  intro h
  have h1 := h.hh
  have e : (rkOpenS (K := GF) 1 tag Lq h64 key domain hs hL fxG17 0 (fun _ => []) 0).h = 17 := rfl
  rw [e] at h1
  omega

/-- Premises: `Lq ≥ 2^20`; honest: part `0`'s closing opening at S is valid at the endpoint geometry with `6` rows,
an `A`/`H` opening at S at the stage geometry; failure control: depth `17` is not valid. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := 2 ^ 20 ≤ L
  honestAccepts L := (∀ (h64 : 64 ≤ L) (hr : 32 + 8 * (rkAt ogEp 6 1).rows ≤ L) (domain : List UInt8)
      (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L),
      (ebOpenS (K := GF) 1 MTag.legacy L h64 none domain hs hL abRdIn (rkAt ogEp 6 1) hr 1 (fun _ => []) 0).Valid
        (Block.absOfC (chainEncB none domain hs L hL))
      ∧ (rkOpenS (K := GF) 1 MTag.legacy L h64 none domain hs hL (rkAt ogStage 6 2) 3 (fun _ => []) 0).Valid
        (Block.absOfC (chainEncB none domain hs L hL))
      ∧ ¬ (rkOpenS (K := GF) 1 MTag.legacy L h64 none domain hs hL fxG17 0 (fun _ => []) 0).Valid
        (Block.absOfC (chainEncB none domain hs L hL)))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), (le_rfl : 2 ^ 20 ≤ 2 ^ 20), fun h64 hr domain hs hL =>
    ⟨ebOpenS_valid (K := GF) 1 MTag.legacy (2 ^ 20) h64 none domain hs hL abRdIn _ hr (rkAt_ok ogEp ogEp_ok 6 1) 1 _ 0
        (by show 1 + 6 ≤ 2 ^ 61; norm_num),
      rkOpenS_valid (K := GF) 1 MTag.legacy (2 ^ 20) h64 none domain hs hL _ (rkAt_ok ogStage ogStage_ok 6 2) 3 _ 0
        (by show 3 + 6 ≤ 2 ^ 61; norm_num),
      fx_rkOpenS_g17_not MTag.legacy (2 ^ 20) h64 none domain hs hL⟩⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnDS
