/-
Profile J v2 (D109), D105's own-query route (3), step (c), OUT-C's opening (C) pieces (b)-(d) (`OpnClOS`): **at S,
OUT-C's kinds data, the cover of stage OUT-C's openings over the two-opening kinds, and OUT-C's opening facts at the
salted extractor in the good case** (the S twins of `StageOpen.ProfO.jsoDO` / `jso_DO_valid` and of
`StageOpen.ClmO`; IN-C's are `OpnDS.jsoDIS`, `OpnCvS`, `OpnClS`).

* **`jsoDOS`** (OUT-C's kinds data at S: `OpnDS.ebDataS` at the one-part profile `jsoPfI`, OUT-C's part data
  `ProfO.jsoPsO`, the slot reader `rkAccOutc W` at a header-read verifier reader `W` (statement-free kinds at S, where
  the verifier reads the prover's verdict) and a LogUp sum claim `lsc`; the closing window is read by no kind, its
  reader is the constant `none`), **`jso_DOS_valid`** (from S's contracts `OutShS.JsoPcsAR lrV2` / `JsoPcsHR lrV2` at the stage
  geometry, `RkPcsAtL lrV2`);
* **`es_hal_opB2`** (`Kinds2.jso_hal_opB2` at `ebDataS` from `A`'s and `H`'s `RhOpWSc`);
* **`jso_coverOS`**: on the profile's transcript, either a kind (`Kinds2.jsoKB2`, `rtKM`, `Kinds2.jsoKA2` at `jsoDOS`)
  has a doomed entrant and is alive at the end, or neither `rtKM` nor `jsoKA2` has one;
* **`jso_clmO_AHS`**, **`jso_clmO_MS`**, **`jso_clmOS`**: in the last case `SWOutF.JcsOpenOutOkG` at `cxS` holds on
  the full transcript of the operations (header `hl + 2`, the stage code geometry, `rA = pA.rows`, `rH = pH.rows`).

Added hypotheses: those of `OpnAlOS`, `hr` (`32 + 8·rA ≤ Lq`, the salted width at the unread closing window: a fact
about parameters), `hpre`, `hgt` (as `ClmO`), and the reader's instance facts `hW` (the reader returns `Vo` at the single
phase's end of the profile's transcript), `hlsc`, `hrA`, `hrH` (`OpnOutBS` meets them from the header's verdict byte,
`SWOutSdS.vd_clsHdr`, and the layout's verdict-free rows). None carries a conclusion. The extraction facts enter in the form
`OpnXS.xokS_AH` / `xokS_M` deliver them.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the conclusion `JcsOpenOutOkG` at `cxS` holds off the readings (the empty
transcript, `OpnOS.jcsOpenOutOkG_nil`); failure control: the per-window `A` fact is refutable (`OpenEv.jcsoe_C_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnAlOS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnClS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnOS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmO
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnClOS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (OutcV IncV StageSeg)
open ZK60.J.Run (jIncPart)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfO (jsoPsO jsoAccO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds2
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AlvI (jso_rdI_good)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmI (jso_take_full jso_posI)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpXCSJ (RkPcsAtL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (cxS uxG stgCsvG stgMsvG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutF (JcsOpenOutOkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnXS (RhXOkS RhXMOkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnAlS (RhOpWSc rkOpenS uxS rh_opB_ofSc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnDS (ebDataS ebDataS_valid es_hal_M RhMWS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnClS (ssh_AHAtG ssh_MAtG wr_rkOpenS_sem wr_rkMaskS_sem)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnAlOS (jso_outc_opAS jso_outc_opHS jso_outc_MS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (JsoPcsAR JsoPcsHR jsoPOR)
open ZK60.Circuit (gP GF)

/-! ## 1. OUT-C's kinds data at S -/

section Data

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **OUT-C'S KINDS DATA AT S** (`ProfO.jsoDO`'s twin): `OpnDS.ebDataS` at the one-part profile, OUT-C's part data,
accumulator reader and LogUp sum claim; the closing window (read by no two-opening kind) under the constant reader. -/
noncomputable def jsoDOS (W : List (TItem × Dig) → OutcV) (lsc : Block.ZClaim) (hl hq : ℕ) (p : RtPart)
    (kM rA rH nA nH : ℕ) (hr : 32 + 8 * rA ≤ Lq) : RtKData K Lq :=
  ebDataS U tag Lq h64 key domain hs hL (fun _ => none) (jsoPfI hl hq p)
    (fun _ => jsoPsO Lq hl p.S kM rA rH nA nH) (fun _ => rkAccOutc W (hl + 2) (hl + (jIncPart p).pre))
    (fun _ => lsc) 0 hr

end Data

section Valid

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (tag : MTag) (Lq : ℕ)
  (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ Lq)

/-- **OUT-C'S KINDS DATA AT S IS VALID** (`ProfO.jso_DO_valid`'s twin): on a valid profile, `K` of `p²` elements, `M`'s
counts within `2^20`, and S's `A` / `H` contracts at the stage geometry (`RkPcsAtL lrV2`). -/
theorem jso_DOS_valid (Vo : OutcV) (W : List (TItem × Dig) → OutcV) (lsc : Block.ZClaim) (S nA nH gA gH : ℕ) (pA : JsoPcsAR lrV2 Vo) (pH : JsoPcsHR lrV2 Vo)
    (hIA : RkPcsAtL U tag lrV2 ogStage pA) (hIH : RkPcsAtL U tag lrV2 ogStage pH) (hl hq kM : ℕ)
    (hr : 32 + 8 * pA.rows ≤ Lq) (hv : (jsoPfI hl hq (jsoPOR lrV2 Vo S nA nH gA gH pA pH)).Valid)
    (hK : Fintype.card K = gP ^ 2) (hk : 0 < kM ∧ kM ≤ 2 ^ 20 ∧ 2 * S + 2 ≤ 2 ^ 20) :
    (jsoDOS U tag Lq h64 key domain hs hL W lsc hl hq (jsoPOR lrV2 Vo S nA nH gA gH pA pH) kM pA.rows pH.rows nA nH
      hr).Valid (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (jsoPfI hl hq (jsoPOR lrV2 Vo S nA nH gA gH pA pH)) := by
  refine ebDataS_valid U tag Lq h64 key domain hs hL (fun _ => none) _ hv _ _ _ 0 hr hK (fun i hi => ?_) (by norm_num)
  have hi0 : i = 0 := by
    rw [jsoPfI_length] at hi
    omega
  subst hi0
  have hmA : pA.m = ogStage.mI := hIA.hm U tag ogStage_ok.hm
  have hmH : pH.m = ogStage.mI := hIH.hm U tag ogStage_ok.hm
  exact
    { slCut := fun _ h => by simp [jsoPsO] at h
      slDeg := fun _ h => by simp [jsoPsO] at h
      slWin := fun k sl h => by simp [jsoPsO] at h
      mK := hk
      mS := rfl
      gA := rkAt_ok ogStage ogStage_ok _ _
      gH := rkAt_ok ogStage ogStage_ok _ _
      gX := rkAt_ok ogStage ogStage_ok _ _
      wA := ⟨rfl, hmA.symm⟩
      wH := ⟨rfl, hmH.symm⟩
      wX := ⟨rfl, hmA.symm⟩
      r0 := ⟨fun _ h => by simp [jsoPsO] at h, List.Pairwise.nil⟩
      r1 := ⟨fun _ h => by simp [jsoPsO] at h, List.Pairwise.nil⟩
      h0 := ⟨fun _ h => by simp [jsoPsO] at h, List.Pairwise.nil⟩
      h1 := ⟨fun _ h => by simp [jsoPsO] at h, List.Pairwise.nil⟩
      lu := ⟨fun _ h => by simp [jsoPsO] at h, List.Pairwise.nil⟩ }

end Valid

/-! ## 2. `hal_opB` of the two-opening kinds at `ebDataS` -/

section Hal

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ Lq)

include hU in
/-- **`hal_opB` FOR THE TWO-OPENING KINDS AT THE KINDS DATA AT S** (`Kinds2.jso_hal_opB2`'s twin): if in every part
`A` and `H` meet `RhOpWSc` at their windows on the run's transcript, every `opB` of `jsoKB2` is alive at the end. -/
theorem es_hal_opB2 (rdx : List UInt8 → Option Dig) (ps : ℕ → RkPart K Lq)
    (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim) (eL : ℕ)
    (hr : 32 + 8 * (ps 0).gX.rows ≤ Lq)
    (hD : (ebDataS U tag Lq h64 key domain hs hL rdx pf ps acc lsc eL hr).Valid
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (n : ℕ) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length →
      Nonempty (RhOpWSc U tag Lq h64 key domain hs hL (rtW pf.sqs) (ps i).gA (ps i).nA
          (fun hdr => (acc i hdr).claims.a) (pf.off i + (pf.part i).oA) (pf.off i + (pf.part i).oBA)
          (pf.off i + (pf.part i).oA + ((ps i).nA + (ps i).gA.rows)) lg G τ)
        ∧ Nonempty (RhOpWSc U tag Lq h64 key domain hs hL (rtW pf.sqs) (ps i).gH (ps i).nH
          (fun hdr => (acc i hdr).claims.h ++ [lsc i]) (pf.off i + (pf.part i).oH) (pf.off i + (pf.part i).oBH)
          (pf.off i + (pf.part i).oH + ((ps i).nH + (ps i).gH.rows)) lg G τ)) :
    (jsoKB2 key domain hs Lq hL pf rd hL64 hv U hbij (ebDataS U tag Lq h64 key domain hs hL rdx pf ps acc lsc eL hr)
      hD).Al n lg τ := by
  refine jso_KB2_al key domain hs Lq hL pf rd hL64 hv U hbij _ hD n lg τ (fun i hi x hx => ?_)
  obtain ⟨⟨wA⟩, ⟨wH⟩⟩ := h i hi
  rw [jsoOps2_eq] at hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact rh_opB_ofSc U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ _ lg G τ wA
  · exact rh_opB_ofSc U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ _ lg G τ wH

end Hal

/-! ## 3. The reader read at the transcript's header -/

section Rd

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) {Lq : ℕ} (h64 : 64 ≤ Lq) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **`RhOpWSc` moves between claim readers that agree at the opening's window.** -/
def rhOpWSc_congr (Wt : UInt64 → ℕ) (g : RkGeo) (nC : ℕ) (clr clr' : List (TItem × Dig) → List Block.ZClaim)
    (aO aB vpos : ℕ) (P : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig))
    (h : clr (τ.take aO) = clr' (τ.take aO))
    (w : RhOpWSc U tag Lq h64 key domain hs hL Wt g nC clr aO aB vpos P G τ) :
    RhOpWSc U tag Lq h64 key domain hs hL Wt g nC clr' aO aB vpos P G τ :=
  { w with hrd := h.symm.trans w.hrd }

/-- **`RhMWS` moves between functional readers that agree at `M`'s window.** -/
def rhMWS_congr (Wt : UInt64 → ℕ) (S k mpos : ℕ) (fsr fsr' : List (TItem × Dig) → List Block.MaskFunctional)
    (aM : ℕ) (P : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig))
    (h : fsr (τ.take aM) = fsr' (τ.take aM)) (w : RhMWS tag Lq h64 key domain hs hL Wt S k mpos fsr aM P G τ) :
    RhMWS tag Lq h64 key domain hs hL Wt S k mpos fsr' aM P G τ :=
  { w with hrd := h.symm.trans w.hrd }

end Rd

/-- **A header-read verifier reader is the constant one** once it reads `Vo` at the single phase's end. -/
theorem rdW_eq (W : List (TItem × Dig) → OutcV) (Vo : OutcV) (hl : ℕ) (p : RtPart) (τ : List (TItem × Dig)) (a : ℕ)
    (ha : hl + (jIncPart p).pre ≤ a) (hW : W (τ.take (hl + (jIncPart p).pre)) = Vo) :
    rkAccOutc W (hl + 2) (hl + (jIncPart p).pre) (τ.take a) = jsoAccO Vo hl p 0 (τ.take a) := by
  show rsAccS (W ((τ.take a).take (hl + (jIncPart p).pre))).bp 2 OutcV.bga (hl + 2)
      ((τ.take a).take (hl + (jIncPart p).pre))
    = rsAccS Vo.bp 2 OutcV.bga (hl + 2) ((τ.take a).take (hl + (jIncPart p).pre))
  rw [List.take_take, min_eq_left ha, hW]

/-! ## 4. The cover and the good case at S -/

section Clm

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag) {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hL64 : Lq < 2 ^ 64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (Vo : OutcV) (p : RtPart) (nA nH : ℕ) (pA : JsoPcsAR lrV2 Vo) (pH : JsoPcsHR lrV2 Vo) (kM : ℕ) (hl hq : ℕ)
  (rA rH : ℕ) (hr : 32 + 8 * rA ≤ Lq) (W : List (TItem × Dig) → OutcV) (lsc : Block.ZClaim)
  (hv : (jsoPfI hl hq p).Valid)
  (hD : (jsoDOS U tag Lq h64 key domain hs hL W lsc hl hq p kM rA rH nA nH hr).Valid
    (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (jsoPfI hl hq p))
  {α : Type} (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (seg : StageSeg) (rest : List Op)
  (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) (rtOutcData Vo seg)) ++ rest)
  (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [rtOutcData Vo seg]))
  (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (ic : List Block.ZClaim) (t' : Tr)
  (hacc : ZK60.J.Run.jOutcVerify (liftH G) Vo seg
    (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok ((ios, ic), t'))
  (hsh : StageFS.SlotsShape Vo.bp.geom seg.core) (hcan : Block.CoreCanon seg.core) (lg : List (QB Lq × Dig))
  (hwA : p.wA = nA + pA.rows) (hmA' : p.mA = pA.m) (hwH : p.wH = nH + pH.rows) (hmH' : p.mH = pH.m)
  (hcnt : ∀ (H : HIn → Dig) (core : Block.Core) (t : Tr) (ch : List Fp2) (recs : List Block.SlotRec)
    (acc : Block.Acc) (t4 : Tr), StageFS.stageSlots H Vo.bp 2 OutcV.bga core t = .ok (ch, recs, acc, t4) →
      core.slots.length = Vo.bp.geom.slots.length →
        acc.claims.a.length = nA ∧ (acc.claims.h ++ [Vo.lay.logupSumClaim]).length = nH)
  (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
  (hPm : Vo.maskVerify = maskFieldR lrV2 tag p.S) (hkM : Vo.lay.nFunctionals = kM)
  (hIA : RkPcsAtL U tag lrV2 ogStage pA) (hIH : RkPcsAtL U tag lrV2 ogStage pH)
  (hW : W ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take (hl + (jIncPart p).pre)) = Vo)
  (hlsc : lsc = Vo.lay.logupSumClaim) (hrA : pA.rows = rA) (hrH : pH.rows = rH)

include hU hops hg hacc hsh hcan hwA hmA' hwH hmH' hcnt hgeomO hPm hkM hIA hIH hW hlsc hrA hrH in
/-- **THE COVER OF STAGE OUT-C'S OPENINGS**: on the profile's transcript, with J's OUT-C accepting and the extraction
facts, either some kind (`jsoKB2`, `rtKM`, `jsoKA2`) has a doomed entrant and is alive at the end, or neither `rtKM` nor
`jsoKA2` has a doomed entrant. -/
theorem jso_coverOS (hpre : (jIncPart p).pre = 11 + shapeLen Vo.bp 0 Vo.bp.geom.slots)
    (hxA : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + 2) = some seg.core.aRoot.toList →
      RhXOkS tag Lq h64 key domain hs hL (rkAt ogStage pA.rows (hl + 2)) lg G hd seg.core.aOpen seg.core.aRoot)
    (hxH : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + (2 + (4 + 2))) = some seg.core.hRoot.toList →
      RhXOkS tag Lq h64 key domain hs hL (rkAt ogStage pH.rows (hl + (2 + (4 + 2)))) lg G hd seg.core.hOpen
        seg.core.hRoot)
    (hxM : ∀ (hd : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional),
      MaskOkL lrV2 (liftH G) tag (rootFp 9) (rootFp 12) seg.core.maskRoot p.S fs (toMO seg.core.maskOpen) tM tA →
      Block.absAt hd (hl + (2 + 3)) = some seg.core.maskRoot.toList →
      RhXMOkS tag Lq h64 key domain hs hL p.S (hl + (2 + 3)) lg G hd tM seg.core.maskOpen) :
    let D := jsoDOS U tag Lq h64 key domain hs hL W lsc hl hq p kM rA rH nA nH hr
    let τ := rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o
    let n := (jsoPfI hl hq p).parts.length
    ((jsoKB2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
        ∧ (jsoKB2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Al n lg τ)
      ∨ ((rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
        ∧ (rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Al n lg τ)
      ∨ ((jsoKA2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
        ∧ (jsoKA2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Al n lg τ)
      ∨ (¬ (rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
        ∧ ¬ (jsoKA2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ) := by
  intro D τ n
  subst hlsc hrA hrH
  have hp14 : 12 + 2 ≤ p.pre := by
    have e : (jIncPart p).pre = p.pre - 3 := rfl
    omega
  obtain ⟨hpe, -, -, -, -, hlA, hlH, -⟩ := jso_posI hl hq p 2 hp14
  by_cases hB : (jsoKB2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
  · refine Or.inl ⟨hB, ?_⟩
    refine es_hal_opB2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij hU tag h64
      (fun _ => none) (fun _ => jsoPsO Lq hl p.S kM pA.rows pH.rows nA nH)
      (fun _ => rkAccOutc W (hl + 2) (hl + (jIncPart p).pre)) (fun _ => Vo.lay.logupSumClaim) 0 hr hD n lg
      G _ ?_
    intro i hi
    have hi0 : i = 0 := by
      rw [jsoPfI_length] at hi
      omega
    subst hi0
    obtain ⟨habsA, hA⟩ := jso_outc_opAS U tag h64 key domain hs hL Vo p nA nH pA hIA hwA hmA' hcnt hgeomO tag hPm hl hq
      hv ops G o hdr0 seg rest hops hg ios ic t' hacc hsh hcan lg
    obtain ⟨habsH, hH⟩ := jso_outc_opHS U tag h64 key domain hs hL Vo p nA nH pA pH hIH hwA hmA' hwH hmH' hcnt hgeomO
      tag hPm hl hq hv ops G o hdr0 seg rest hops hg ios ic t' hacc hsh hcan lg
    obtain ⟨wA⟩ := hA (hxA _ habsA)
    obtain ⟨wH⟩ := hH (hxH _ habsH)
    refine ⟨⟨rhOpWSc_congr U tag h64 key domain hs hL _ _ _ _ _ _ _ _ _ G _ ?_ wA⟩,
      ⟨rhOpWSc_congr U tag h64 key domain hs hL _ _ _ _ _ _ _ _ _ G _ ?_ wH⟩⟩
    · show (jsoAccO Vo hl p 0 _).claims.a = (rkAccOutc W (hl + 2) (hl + (jIncPart p).pre) _).claims.a
      rw [rdW_eq W Vo hl p _ _ hlA hW]
    · show (jsoAccO Vo hl p 0 _).claims.h ++ [Vo.lay.logupSumClaim]
        = (rkAccOutc W (hl + 2) (hl + (jIncPart p).pre) _).claims.h ++ [Vo.lay.logupSumClaim]
      rw [rdW_eq W Vo hl p _ _ hlH hW]
  by_cases hM : (rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
  · refine Or.inr (Or.inl ⟨hM, ?_⟩)
    refine es_hal_M key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij hU tag h64
      (fun _ => none) (fun _ => jsoPsO Lq hl p.S kM pA.rows pH.rows nA nH)
      (fun _ => rkAccOutc W (hl + 2) (hl + (jIncPart p).pre)) (fun _ => Vo.lay.logupSumClaim) 0 hr hD n lg
      G _ ?_
    intro i hi
    have hi0 : i = 0 := by
      rw [jsoPfI_length] at hi
      omega
    subst hi0
    obtain ⟨tM, tA, fs, habsM, hok, hM'⟩ := jso_outc_MS tag h64 key domain hs hL Vo p hgeomO hPm kM hkM hl hq hv ops G o
      hdr0 seg rest hops hg ios ic t' hacc hsh hcan lg
    obtain ⟨wM⟩ := hM' (hxM _ tM tA _ hok habsM)
    refine ⟨rhMWS_congr tag h64 key domain hs hL _ _ _ _ _ _ _ _ G _ ?_ wM⟩
    show (jsoAccO Vo hl p 0 _).fs ++ (jsoAccO Vo hl p 0 _).hostFs
      = (rkAccOutc W (hl + 2) (hl + (jIncPart p).pre) _).fs ++ (rkAccOutc W (hl + 2) (hl + (jIncPart p).pre) _).hostFs
    rw [rdW_eq W Vo hl p _ _ (le_of_eq hpe.symm) hW]
  by_cases hA : (jsoKA2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
  · exact Or.inr (Or.inr (Or.inl ⟨hA, jso_hal_opA2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64
      hv U hbij D hD n le_rfl lg G o (jso_rdI_good Lq hl hq p ops o hdr0 _ rest hops hg) hB⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hM, hA⟩))

include hops hg hacc hsh hcan hwA hmA' hwH hmH' hcnt hgeomO hPm hIA hIH hW hlsc hrA hrH in
/-- **STAGE OUT-C'S `A`/`H` CLAIMS AND ITS LOGUP SUM CLAIM, IN THE GOOD CASE**: with no doomed `jsoKA2` entrant on the
profile's transcript and the `A`, `H` extraction facts, every reading's `A` / `H` claims are true of the decoded
extracted matrices at the stage's roots (`StgClaimsAH`), and the `H` opening's LogUp sum claim is true at the reading's
view, on the full transcript of the operations. -/
theorem jso_clmO_AHS (hpre : (jIncPart p).pre = 11 + shapeLen Vo.bp 0 Vo.bp.geom.slots)
    (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hxA : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + 2) = some seg.core.aRoot.toList →
      RhXOkS tag Lq h64 key domain hs hL (rkAt ogStage pA.rows (hl + 2)) lg G hd seg.core.aOpen seg.core.aRoot)
    (hxH : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + (2 + (4 + 2))) = some seg.core.hRoot.toList →
      RhXOkS tag Lq h64 key domain hs hL (rkAt ogStage pH.rows (hl + (2 + (4 + 2)))) lg G hd seg.core.hOpen
        seg.core.hRoot)
    (n : ℕ) (hn : (jsoPfI hl hq p).parts.length ≤ n)
    (hA : ¬ (jsoKA2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDOS U tag Lq h64 key domain hs hL W lsc hl hq p kM rA rH nA nH hr) hD).Dm n lg
        (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o)) :
    StgClaimsAH U key domain (fun _ => Vo.bp) 2 (hl + 2) OutcV.bga (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (stgCsvG U (cxS tag Lq h64) ogStage.lc ogStage.h ogStage.Q ogStage.e pA.rows pH.rows (hl + 2) (hl + 2 + 4 + 2)
          (fun _ _ _ => 0)) G lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o))
      ∧ ∀ hdr core ch rs, StgRd key domain Lq (fun _ => Vo.bp) 2 (hl + 2) OutcV.bga G
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o)) hdr core ch rs →
        stgCsvG U (cxS tag Lq h64) ogStage.lc ogStage.h ogStage.Q ogStage.e pA.rows pH.rows (hl + 2) (hl + 2 + 4 + 2)
            (fun _ _ _ => 0) (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
              (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o))) .h Vo.lay.logupSumClaim
          = Vo.lay.logupSumClaim.value.toK U := by
  subst hlsc hrA hrH
  set τP := rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o with hτP
  set τ := opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o) with hτ
  have hlen : ∀ (a : ℕ), (τP.take a).length = a → a ≤ τP.length := by
    intro a h
    rw [List.length_take] at h
    omega
  have htk : ∀ a, a ≤ τP.length → τ.take a = τP.take a :=
    fun a ha => jso_take_full key domain Lq hl hq p ops G o hdr0 _ rest hops hg a ha
  have hp14 : 12 + 2 ≤ p.pre := by
    have e : (jIncPart p).pre = p.pre - 3 := rfl
    omega
  obtain ⟨-, hpA, hpH, -, -, hlA, hlH, -⟩ := jso_posI hl hq p 2 hp14
  obtain ⟨habsA, hA'⟩ := jso_outc_opAS U tag h64 key domain hs hL Vo p nA nH pA hIA hwA hmA' hcnt hgeomO tag hPm hl hq
    hv ops G o hdr0 seg rest hops hg ios ic t' hacc hsh hcan lg
  obtain ⟨oA⟩ := hA' (hxA _ habsA)
  obtain ⟨habsH, hH'⟩ := jso_outc_opHS U tag h64 key domain hs hL Vo p nA nH pA pH hIH hwA hmA' hwH hmH' hcnt hgeomO
    tag hPm hl hq hv ops G o hdr0 seg rest hops hg ios ic t' hacc hsh hcan lg
  obtain ⟨oH⟩ := hH' (hxH _ habsH)
  have ndA := jso_ndA2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij _ hD n lg τP hA 0
    (by rw [jsoPfI_length]; omega) hn
  have sA := wr_rkOpenS_sem U hbij tag Lq h64 key domain hs hL (rkAt ogStage pA.rows (hl + 2)) nA
    (fun hdr => (rkAccOutc W (hl + 2) (hl + (jIncPart p).pre) hdr).claims.a) _ (rtW (jsoPfI hl hq p).sqs) _ lg τP
    (ndA _ List.mem_cons_self) (hlen _ oA.hpl) oA.hpre
    (by rw [rdW_eq W Vo hl p τP _ hlA hW]; have h := oA.hcnt; rw [← oA.hrd] at h; exact h)
  rw [rdW_eq W Vo hl p τP _ hlA hW] at sA
  have sH := wr_rkOpenS_sem U hbij tag Lq h64 key domain hs hL (rkAt ogStage pH.rows (hl + (2 + (4 + 2)))) nH
    (fun hdr => (rkAccOutc W (hl + 2) (hl + (jIncPart p).pre) hdr).claims.h ++ [Vo.lay.logupSumClaim]) _
    (rtW (jsoPfI hl hq p).sqs) _ lg τP
    (ndA _ (List.mem_cons_of_mem _ List.mem_cons_self)) (hlen _ oH.hpl) oH.hpre
    (by rw [rdW_eq W Vo hl p τP _ hlH hW]; have h := oH.hcnt; rw [← oH.hrd] at h; exact h)
  rw [rdW_eq W Vo hl p τP _ hlH hW] at sH
  have leA := hlen _ oA.hpl
  have leH := hlen _ oH.hpl
  have eH : hl + 2 + 4 + 2 = hl + (2 + (4 + 2)) := by omega
  -- the reader link at both windows
  have hlk : ∀ a, hl + (jIncPart p).pre ≤ a → ∀ hdr core ch rs,
      StgRd key domain Lq (fun _ => Vo.bp) 2 (hl + 2) OutcV.bga G τ hdr core ch rs →
      ∀ acc t', StageFS.stageSlots (liftH G) Vo.bp 2 OutcV.bga core
          (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr) = .ok (ch, rs, acc, t') →
        jsoAccO Vo hl p 0 (τ.take a) = acc := by
    intro a ha hdr core ch rs hrd acc t2 hacc2
    have e1 : jsoAccO Vo hl p 0 (τ.take a) = rsAccS Vo.bp 2 OutcV.bga (hl + 2) (τ.take (hl + (jIncPart p).pre)) := by
      show rsAccS Vo.bp 2 OutcV.bga (hl + 2) ((τ.take a).take (hl + (jIncPart p).pre)) = _
      rw [List.take_take, min_eq_left ha]
    rw [e1]
    exact ssh_outc_link key domain Vo.bp (hl + 2) (hl + (jIncPart p).pre) G τ hdr core ch rs hrd hgt hgeomO
      (by rw [hpre]; omega) acc t2 hacc2
  refine ⟨?_, ?_⟩
  · refine ssh_AHAtG U (cxS tag Lq h64) key domain (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (fun _ => Vo.bp) 2 (hl + 2) OutcV.bga ogStage.lc ogStage.h ogStage.Q
      ogStage.e pA.rows pH.rows
      ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oA) ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oH)
      (fun _ _ _ => 0) (jsoAccO Vo hl p 0) G lg τ (fun _ => hgt) hpA hpH ?_ ?_ ?_
    · rw [htk _ leA]
      intro z hz
      have hv := sA z hz
      simp only [wrOSem, rkOpenS, uxS] at hv
      exact hv
    · rw [htk _ leH, eH]
      intro z hz
      have hv := sH z (List.mem_append_left _ hz)
      simp only [wrOSem, rkOpenS, uxS] at hv
      exact hv
    · intro hdr core ch rs hrd acc t2 hacc2
      rw [hlk _ hlA hdr core ch rs hrd acc t2 hacc2, hlk _ hlH hdr core ch rs hrd acc t2 hacc2]
      exact ⟨rfl, rfl⟩
  · intro hdr core ch rs _
    show claimSem U pH.rows ogStage.lc ogStage.Q (decodeRows (encGL (K := K) ogStage.lc ogStage.h ogStage.Q) ogStage.e
      (uxG (K := K) (cxS tag Lq h64) ogStage.h pH.rows
        (Block.cutO (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (Block.absAt τ (hl + 2 + 4 + 2)) lg)
        (Block.absAt τ (hl + 2 + 4 + 2)))) Vo.lay.logupSumClaim = _
    rw [← ssh_absAt_take τ _ _ hpH, htk _ leH, eH]
    have hv := sH Vo.lay.logupSumClaim (List.mem_append_right _ List.mem_cons_self)
    simp only [wrOSem, rkOpenS, uxS] at hv
    exact hv

include hU hops hg hacc hsh hcan hgeomO hPm hkM hW hlsc hrA hrH in
/-- **STAGE OUT-C'S `M` FUNCTIONALS, IN THE GOOD CASE**: with no doomed `rtKM` entrant on the profile's transcript and
`M`'s extraction fact, every reading's functionals and host functionals are true of the extracted mask table at the
stage's `M` root (`StgMAt`), on the full transcript of the operations. -/
theorem jso_clmO_MS (hpre : (jIncPart p).pre = 11 + shapeLen Vo.bp 0 Vo.bp.geom.slots)
    (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hxM : ∀ (hd : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional),
      MaskOkL lrV2 (liftH G) tag (rootFp 9) (rootFp 12) seg.core.maskRoot p.S fs (toMO seg.core.maskOpen) tM tA →
      Block.absAt hd (hl + (2 + 3)) = some seg.core.maskRoot.toList →
      RhXMOkS tag Lq h64 key domain hs hL p.S (hl + (2 + 3)) lg G hd tM seg.core.maskOpen)
    (n : ℕ) (hn : (jsoPfI hl hq p).parts.length ≤ n)
    (hM : ¬ (rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDOS U tag Lq h64 key domain hs hL W lsc hl hq p kM rA rH nA nH hr) hD).Dm n lg
        (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o)) :
    StgMAt U key domain (fun _ => Vo.bp) 2 (hl + 2) OutcV.bga (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
      (stgMsvG U (cxS tag Lq h64) p.S (hl + 2 + 3)) G lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o)) := by
  subst hlsc hrA hrH
  set τP := rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o with hτP
  set τ := opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o) with hτ
  have hlen : ∀ (a : ℕ), (τP.take a).length = a → a ≤ τP.length := by
    intro a h
    rw [List.length_take] at h
    omega
  have hp14 : 12 + 2 ≤ p.pre := by
    have e : (jIncPart p).pre = p.pre - 3 := rfl
    omega
  obtain ⟨hpe, -, -, hpM, -, -, -, -⟩ := jso_posI hl hq p 2 hp14
  obtain ⟨tM, tA, fs, habsM, hok, hM'⟩ := jso_outc_MS tag h64 key domain hs hL Vo p hgeomO hPm kM hkM hl hq hv ops G o
    hdr0 seg rest hops hg ios ic t' hacc hsh hcan lg
  obtain ⟨oM⟩ := hM' (hxM _ tM tA _ hok habsM)
  have ndM := wr_ndM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij _ hD n lg τP hM 0
    (by rw [jsoPfI_length]; omega) hn
  have sM := wr_rkMaskS_sem U hbij tag Lq h64 key domain hs hL p.S kM (hl + (2 + 3))
    (fun hdr => (rkAccOutc W (hl + 2) (hl + (jIncPart p).pre) hdr).fs
      ++ (rkAccOutc W (hl + 2) (hl + (jIncPart p).pre) hdr).hostFs) (rtW (jsoPfI hl hq p).sqs) _ lg τP ndM
    (hlen _ oM.hpl) oM.hpre
    (by rw [rdW_eq W Vo hl p τP _ (le_of_eq hpe.symm) hW]; have h := oM.hk; rw [← oM.hrd] at h; exact h)
  rw [rdW_eq W Vo hl p τP _ (le_of_eq hpe.symm) hW] at sM
  have leM := hlen _ oM.hpl
  refine ssh_MAtG U (cxS tag Lq h64) key domain (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (fun _ => Vo.bp) 2 (hl + 2) OutcV.bga p.S (hl + (2 + 3))
    ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre) (jsoAccO Vo hl p 0) G lg τ (fun _ => hgt) (by omega)
    hpM ?_ ?_
  · rw [jso_take_full key domain Lq hl hq p ops G o hdr0 _ rest hops hg _ leM]
    exact sM
  · intro hdr core ch rs hrd acc t2 hacc2
    have e1 : jsoAccO Vo hl p 0 (τ.take ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre))
        = rsAccS Vo.bp 2 OutcV.bga (hl + 2) (τ.take (hl + (jIncPart p).pre)) := by
      show rsAccS Vo.bp 2 OutcV.bga (hl + 2) ((τ.take ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre)).take
        (hl + (jIncPart p).pre)) = _
      rw [List.take_take, hpe, min_self]
    rw [e1, ssh_outc_link key domain Vo.bp (hl + 2) (hl + (jIncPart p).pre) G τ hdr core ch rs hrd hgt hgeomO
      (by rw [hpre]; omega) acc t2 hacc2]
    exact ⟨rfl, rfl⟩

include hU hops hg hacc hsh hcan hwA hmA' hwH hmH' hcnt hgeomO hPm hkM hIA hIH hW hlsc hrA hrH in
/-- **STAGE OUT-C'S OPENING FACTS, IN THE GOOD CASE**: with no doomed `rtKM` and no doomed `jsoKA2` entrant on the
profile's transcript and the three extraction facts, `JcsOpenOutOk` holds on the full transcript of the operations, at
header length `hl + 2`, the stage code geometry, `rA = pA.rows`, `rH = pH.rows`, `S = p.S`. -/
theorem jso_clmOS (hpre : (jIncPart p).pre = 11 + shapeLen Vo.bp 0 Vo.bp.geom.slots)
    (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hxA : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + 2) = some seg.core.aRoot.toList →
      RhXOkS tag Lq h64 key domain hs hL (rkAt ogStage pA.rows (hl + 2)) lg G hd seg.core.aOpen seg.core.aRoot)
    (hxH : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + (2 + (4 + 2))) = some seg.core.hRoot.toList →
      RhXOkS tag Lq h64 key domain hs hL (rkAt ogStage pH.rows (hl + (2 + (4 + 2)))) lg G hd seg.core.hOpen
        seg.core.hRoot)
    (hxM : ∀ (hd : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional),
      MaskOkL lrV2 (liftH G) tag (rootFp 9) (rootFp 12) seg.core.maskRoot p.S fs (toMO seg.core.maskOpen) tM tA →
      Block.absAt hd (hl + (2 + 3)) = some seg.core.maskRoot.toList →
      RhXMOkS tag Lq h64 key domain hs hL p.S (hl + (2 + 3)) lg G hd tM seg.core.maskOpen)
    (hM : ¬ (rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDOS U tag Lq h64 key domain hs hL W lsc hl hq p kM rA rH nA nH hr) hD).Dm (jsoPfI hl hq p).parts.length lg
        (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o))
    (hA : ¬ (jsoKA2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDOS U tag Lq h64 key domain hs hL W lsc hl hq p kM rA rH nA nH hr) hD).Dm (jsoPfI hl hq p).parts.length lg
        (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o)) :
    JcsOpenOutOkG U (cxS tag Lq h64) key domain hs hL Vo (hl + 2) ogStage.lc ogStage.h ogStage.Q ogStage.e pA.rows pH.rows p.S
      G lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o)) := by
  obtain ⟨hAH, hlsO⟩ := jso_clmO_AHS U hbij tag h64 hL64 key domain hs hL Vo p nA nH pA pH kM hl hq rA rH hr W lsc hv hD ops G o hdr0
    seg rest hops hg ios ic t' hacc hsh hcan lg hwA hmA' hwH hmH' hcnt hgeomO hPm hIA hIH hW hlsc hrA hrH hpre hgt hxA hxH _ le_rfl hA
  exact ⟨hAH, jso_clmO_MS U hU hbij tag h64 hL64 key domain hs hL Vo p nA nH pA pH kM hl hq rA rH hr W lsc hv hD ops G o hdr0 seg rest
    hops hg ios ic t' hacc hsh hcan lg hgeomO hPm hkM hW hlsc hrA hrH hpre hgt hxM _ le_rfl hM, hlsO⟩

end Clm

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity: the conclusion `JcsOpenOutOkG` at S's salted extractor holds off the readings (the
empty transcript, `OpnOS.jcsOpenOutOkG_nil`); failure control: its per-window `A` fact is refutable
(`OpenEv.jcsoe_C_fail`: an `A` claim with value `0` against a semantics constantly `1`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ Block.ClaimsTrue (0 : GF) (fun _ _ => 1) { a := [⟨[], Fp2.zero⟩] }
  honestAccepts _ := ∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 64) (Vo : OutcV) (G : QB 64 → Dig),
    JcsOpenOutOkG (0 : GF) (cxS MTag.legacy 64 le_rfl) none domain hs hL Vo 0 0 0 0 0 0 0 0 G [] []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv.jcsoe_C_fail, fun domain hs hL Vo G =>
    ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOS.jcsOpenOutOkG_nil (0 : GF) _ none domain hs hL Vo 0 0 0 0 0 0 0 0 G []⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnClOS
