/-
Profile J v2 (D109), D105's own-query route (3), step (c), item 1 piece 2d (`OpnCvS`): **at S, stage IN-C's three
opening kinds are alive at the end, and the cover** (the S twins of `StageOpen.AlvI.jso_alI_B`, `jso_alI_M`,
`jso_alI_A`, `jso_coverI`).

On IN-C's one-part profile (`ProfI.jsoPfI`, reader `ProfI.jsoRdI`) at S's kinds data `OpnDS.jsoDIS` (every matrix and
table salted), from S's IN-C verifier accepting (`OpnIcS`, `OpXCSJ.jfx_inc_opXCS`) and the salted extraction facts
(`OpnXS`):

* **`jso_alI_BS`**: `opB`'s kind (`rtKB`) is alive at the end (`OpnDS.es_hal_opB` from `OpnIcS.jso_inc_opAS`,
  `jso_inc_opHS` and `OpXCSJ.jfx_inc_opXCS`);
* **`jso_alI_MS`**: `M`'s kind (`rtKM`) is alive at the end (`OpnDS.es_hal_M` from `OpnIcS.jso_inc_MS`);
* **`jso_alI_AS`**: `opA`'s kind (`rtKA`) is alive at the end when `opB`'s has no doomed entrant (`rh_hal_opA`);
* **`jso_coverIS`**: the cover: `opB` doomed and alive, or `M` doomed and alive, or `opA` doomed and alive, or NEITHER
  `M` NOR `opA` has a doomed entrant.

The extraction facts enter as CONDITIONAL premises in exactly the form `OpnXS.xokS_AH`, `xokS_M` deliver them outside
the IN-C twin's salted extraction events (any header absorbing the root at the geometry's position; for `M`, any
`MaskOkL lrV2`), and the endpoint's at the profile's header (`OpnXS.xokS_X`, given the endpoint root read at the
header's position `1`). Other premises: S's IN-C contract `RtIncL lrV2`, its geometry `RkPcsAtL lrV2`, `hcan`, `hcanX`,
`hsh`, `htag`, `hkM`, `hr` (the salted encoding's width for the endpoint's columns), and the kinds data's validity `hD`
(`OpnDS.jso_DIS_valid`). None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the reader's goodness `AlvI.jso_rdI_good` concludes at the all-zero part
with an empty header and the empty data's operations (`ProfI.jso_rdok_fix`); failure control: `RtGood` fails on a
header of the wrong length.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnIcS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.AlvI
import ZK60Formal.RunHalOpA
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnCvS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV StageGeom IncCtx incHeadDraws StageSeg)
open ZK60.J.Run (jIncPart jIncData JIncShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AlvI (jso_rdI_good)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpXCSJ (RkPcsAtL jfx_inc_opXCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AliveSJ (RhXOkCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnXS (RhXOkS RhXMOkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnDS (jsoDIS es_hal_opB es_hal_M)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnIcS (jso_inc_opAS jso_inc_opHS jso_inc_MS)
open ZK60.Circuit (gP GF)
open scoped ENNReal

section Alive

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag) {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hL64 : Lq < 2 ^ 64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I : RtIncL lrV2 Lq (fun _ : Unit => Vi) (fun _ => Gs) p)
  (hr : 32 + 8 * I.pX.rows ≤ Lq) (kM : ℕ)
  (cx0 : IncCtx) (epRoot : Dig) (hl hq : ℕ) (hv : (jsoPfI hl hq p).Valid)
  (hD : (jsoDIS U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA
    I.nH I.nIn hr).Valid (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (jsoPfI hl hq p))
  {α : Type} (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (seg : StageSeg) (rest : List Op)
  (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg)) ++ rest)
  (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [jIncData Vi cx0 seg]))
  (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (oc : List Block.ZClaim) (t' : Tr)
  (hacc : ZK60.J.Run.jIncVerify (liftH G) Vi epRoot seg
    (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok ((ios, oc), t'))
  (hsh : JIncShaped Vi p seg) (hcan : Block.CoreCanon seg.core) (lg : List (QB Lq × Dig))

include hU hops hg hacc hsh hcan in
/-- **AT S, STAGE IN-C'S `opB` KIND IS ALIVE AT THE END** on the profile's transcript (`AlvI.jso_alI_B` at S's kinds
data `OpnDS.jsoDIS`): from S's IN-C accepting, given the salted extraction facts of `A` and `H` (`OpnXS.RhXOkS`, at any
header absorbing the root at the geometry's position) and of the input endpoint (`AliveSJ.RhXOkCS`, at the profile's
header up to the endpoint's window). -/
theorem jso_alI_BS (hIA : RkPcsAtL U tag lrV2 ogStage I.pA) (hIH : RkPcsAtL U tag lrV2 ogStage I.pH)
    (hIX : RkPcsAtL U tag lrV2 ogEp I.pX) (hcanX : ∀ z ∈ seg.closes, Block.HidingCanon z)
    (hxA : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + 2) = some seg.core.aRoot.toList →
      RhXOkS tag Lq h64 key domain hs hL (rkAt ogStage I.pA.rows (hl + 2)) lg G hd seg.core.aOpen seg.core.aRoot)
    (hxH : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + (2 + (4 + incHeadDraws Vi.pub))) = some seg.core.hRoot.toList →
      RhXOkS tag Lq h64 key domain hs hL (rkAt ogStage I.pH.rows (hl + (2 + (4 + incHeadDraws Vi.pub)))) lg G hd
        seg.core.hOpen seg.core.hRoot)
    (hxX : RhXOkCS tag Lq h64 key domain hs hL abRdIn (rkAt ogEp I.pX.rows 1) hr lg G
      ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)) (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0) epRoot)
    (n : ℕ) :
    (rtKB key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDIS U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn hr) hD).Al n lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o) := by
  refine es_hal_opB key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij hU tag h64 abRdIn
    (fun _ => jsoPsI Lq hl (incHeadDraws Vi.pub) p.S kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH I.nIn)
    (jsoAccI Vi hl p) (fun _ => Vi.lay.logupSumClaim) 0 hr hD n lg G _ ?_
  intro i hi
  have hi0 : i = 0 := by
    rw [jsoPfI_length] at hi
    omega
  subst hi0
  obtain ⟨habsA, hA⟩ := jso_inc_opAS U tag h64 key domain hs hL Vi Gs p I hIA cx0 epRoot hl hq hv ops G o hdr0 seg rest
    hops hg ios oc t' hacc hsh hcan lg
  obtain ⟨habsH, hH⟩ := jso_inc_opHS U tag h64 key domain hs hL Vi Gs p I hIH cx0 epRoot hl hq hv ops G o hdr0 seg rest
    hops hg ios oc t' hacc hsh hcan lg
  exact ⟨hA (hxA _ habsA), hH (hxH _ habsH),
    jfx_inc_opXCS U tag h64 key domain hs hL Vi Gs p I hIX I.pX.rows rfl hr cx0 epRoot hl hq hv ops G o hdr0 seg rest hops hg ios oc t'
      hacc hsh hcan hcanX lg hxX⟩

include hU hops hg hacc hsh hcan in
/-- **AT S, STAGE IN-C'S `M` KIND IS ALIVE AT THE END** (`AlvI.jso_alI_M` at `OpnDS.jsoDIS`), given `M`'s salted
extraction fact (`OpnXS.RhXMOkS`, at any `MaskOkL lrV2` and any header absorbing `M`'s root at its position). -/
theorem jso_alI_MS (htag : I.tag = tag) (hkM : Vi.lay.nFunctionals = kM)
    (hxM : ∀ (hd : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional),
      MaskOkL lrV2 (liftH G) tag (rootFp 9) (rootFp 12) seg.core.maskRoot p.S fs (toMO seg.core.maskOpen) tM tA →
      Block.absAt hd (hl + (2 + 3)) = some seg.core.maskRoot.toList →
      RhXMOkS tag Lq h64 key domain hs hL p.S (hl + (2 + 3)) lg G hd tM seg.core.maskOpen)
    (n : ℕ) :
    (rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDIS U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn hr) hD).Al n lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o) := by
  refine es_hal_M key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij hU tag h64 abRdIn
    (fun _ => jsoPsI Lq hl (incHeadDraws Vi.pub) p.S kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH I.nIn)
    (jsoAccI Vi hl p) (fun _ => Vi.lay.logupSumClaim) 0 hr hD n lg G _ ?_
  intro i hi
  have hi0 : i = 0 := by
    rw [jsoPfI_length] at hi
    omega
  subst hi0
  obtain ⟨tM, tA, fs, habsM, hok, hM⟩ := jso_inc_MS tag h64 key domain hs hL Vi Gs p I htag kM hkM cx0 epRoot hl hq hv ops
    G o hdr0 seg rest hops hg ios oc t' hacc hsh hcan lg
  exact hM (hxM _ tM tA _ hok habsM)

include hops hg in
/-- **AT S, STAGE IN-C'S `opA` KIND IS ALIVE AT THE END** when `opB`'s kind has no doomed entrant (`rh_hal_opA` at
`OpnDS.jsoDIS`). -/
theorem jso_alI_AS (n : ℕ) (hn : (jsoPfI hl hq p).parts.length ≤ n)
    (hB : ¬ (rtKB key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDIS U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn hr) hD).Dm n lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o)) :
    (rtKA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDIS U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn hr) hD).Al n lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o) :=
  rh_hal_opA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij _ hD n hn lg G o
    (jso_rdI_good Lq hl hq p ops o hdr0 _ rest hops hg) hB

include hU hops hg hacc hsh hcan in
/-- **THE COVER OF STAGE IN-C'S OPENINGS AT S** (`AlvI.jso_coverI` at S's kinds data): on the profile's transcript,
with S's IN-C accepting and the salted extraction facts, either some kind (`opB`, `M`, `opA`) has a doomed entrant and
is alive at the end, or neither `M` nor `opA` has a doomed entrant. -/
theorem jso_coverIS (hIA : RkPcsAtL U tag lrV2 ogStage I.pA) (hIH : RkPcsAtL U tag lrV2 ogStage I.pH)
    (hIX : RkPcsAtL U tag lrV2 ogEp I.pX) (hcanX : ∀ z ∈ seg.closes, Block.HidingCanon z) (htag : I.tag = tag)
    (hkM : Vi.lay.nFunctionals = kM)
    (hxA : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + 2) = some seg.core.aRoot.toList →
      RhXOkS tag Lq h64 key domain hs hL (rkAt ogStage I.pA.rows (hl + 2)) lg G hd seg.core.aOpen seg.core.aRoot)
    (hxH : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + (2 + (4 + incHeadDraws Vi.pub))) = some seg.core.hRoot.toList →
      RhXOkS tag Lq h64 key domain hs hL (rkAt ogStage I.pH.rows (hl + (2 + (4 + incHeadDraws Vi.pub)))) lg G hd
        seg.core.hOpen seg.core.hRoot)
    (hxX : RhXOkCS tag Lq h64 key domain hs hL abRdIn (rkAt ogEp I.pX.rows 1) hr lg G
      ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)) (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0) epRoot)
    (hxM : ∀ (hd : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional),
      MaskOkL lrV2 (liftH G) tag (rootFp 9) (rootFp 12) seg.core.maskRoot p.S fs (toMO seg.core.maskOpen) tM tA →
      Block.absAt hd (hl + (2 + 3)) = some seg.core.maskRoot.toList →
      RhXMOkS tag Lq h64 key domain hs hL p.S (hl + (2 + 3)) lg G hd tM seg.core.maskOpen) :
    let D := jsoDIS U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA
      I.nH I.nIn hr
    let τ := rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o
    let n := (jsoPfI hl hq p).parts.length
    ((rtKB key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
        ∧ (rtKB key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Al n lg τ)
      ∨ ((rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
        ∧ (rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Al n lg τ)
      ∨ ((rtKA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
        ∧ (rtKA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Al n lg τ)
      ∨ (¬ (rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
        ∧ ¬ (rtKA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ) := by
  intro D τ n
  by_cases hB : (rtKB key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
  · exact Or.inl ⟨hB, jso_alI_BS U hU hbij tag h64 hL64 key domain hs hL Vi Gs p I hr kM cx0 epRoot hl hq hv hD ops G o hdr0
      seg rest hops hg ios oc t' hacc hsh hcan lg hIA hIH hIX hcanX hxA hxH hxX n⟩
  by_cases hM : (rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
  · exact Or.inr (Or.inl ⟨hM, jso_alI_MS U hU hbij tag h64 hL64 key domain hs hL Vi Gs p I hr kM cx0 epRoot hl hq hv hD ops
      G o hdr0 seg rest hops hg ios oc t' hacc hsh hcan lg htag hkM hxM n⟩)
  by_cases hA : (rtKA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
  · exact Or.inr (Or.inr (Or.inl ⟨hA, jso_alI_AS U hbij tag h64 hL64 key domain hs hL Vi Gs p I hr kM cx0 hl hq hv hD ops G
      o hdr0 seg rest hops hg lg n le_rfl hB⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hM, hA⟩))

end Alive

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity: at every `Lq ≥ 64`, the reader's datum on the empty data's operations at the all-zero
part with an empty header is good (`AlvI.jso_rdI_good` from `ProfI.jso_rdok_fix`); failure control: a header of length
`1` is not good at a profile whose header has length `0`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises Lq := 64 ≤ Lq
  honestAccepts Lq := RtGood Lq (jsoPfI 0 0 jsoP0)
      (jsoRdI Lq 0 0 jsoP0 (fun _ : Unit => stpsOps (rtPartStps (jIncPart jsoP0) RtData.nil)) ())
    ∧ ¬ RtGood Lq (jsoPfI 0 0 jsoP0) ([Op.squeeze], [RtData.nil])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(64 : ℕ), le_rfl,
    jso_rdI_good 64 0 0 jsoP0 (fun _ : Unit => stpsOps (rtPartStps (jIncPart jsoP0) RtData.nil)) () [] RtData.nil []
      (by simp) (jso_rdok_fix 64 le_rfl).1,
    fun h => by
      have h1 : ([Op.squeeze] : List Op).length = 0 := h.1
      simp at h1⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnCvS
