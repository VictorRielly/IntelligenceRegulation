/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece 4c: **stage IN-C's three opening kinds alive at the
end, and the cover.**

On IN-C's one-part profile (`ProfI.jsoPfI`, reader `ProfI.jsoRdI`, kinds data `ProfI.jsoDI` = W16R2's repair-B
`ebData`), from J's IN-C verifier accepting (`AliveI`) and the extraction facts (`XI`):

* `jso_rdI_good`: on an output whose operations run the profile (`hops`, `hg`), the reader's datum is good (`RtGood`);
* **`jso_alI_B`**: `opB`'s kind (`rtKB`) is alive at the end (`eb_hal_opB` from `AliveI.jso_inc_opA`, `jso_inc_opH`,
  `jso_inc_opX`);
* **`jso_alI_M`**: `M`'s kind (`rtKM`) is alive at the end (`eb_hal_M` from `AliveI.jso_inc_M`);
* **`jso_alI_A`**: `opA`'s kind (`rtKA`) is alive at the end when `opB`'s has no doomed entrant (`rh_hal_opA`);
* **`jso_coverI`**: the cover: `opB` doomed and alive, or `M` doomed and alive, or `opA` doomed and alive, or NEITHER
  `M` NOR `opA` has a doomed entrant (the good case of step 5: `wr_ndA`, `wr_ndM`).

The extraction facts enter as CONDITIONAL premises in exactly the form `XI.jso_xokI_A`, `jso_xokI_H`, `jso_xmokI` deliver
them outside the twin's stage event (any header absorbing the root at the geometry's position; for `M`, any `MaskOk`),
and the endpoint's at the profile's header (`XI.jso_xokEI`, given the endpoint root read at the header's position `1`).
Other premises are piece 4's (`RtInc`, `RkPcsAt`, `hcan`, `hcanX`, `hsh`, `htag`, `hkM`) and the kinds data's validity
`hD` (`ProfI.jso_DI_valid`). No new premise.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the reader's goodness `jso_rdI_good` concludes at the all-zero part with
an empty header and the empty data's operations (`ProfI.jso_rdok_fix`), so the profile's transcript is the trace of real
operations there. No probability bound is proved here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.AliveI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.XI
import ZK60Formal.RunHalOpA
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AlvI

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV StageGeom IncCtx incHeadDraws StageSeg)
open ZK60.J.Run (jIncPart jIncData JIncShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AliveI
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The reader's datum is good -/

/-- **On an output whose operations run the profile, the reader's datum is good** (`RtGood` of `jsoRdI`). -/
theorem jso_rdI_good (Lq hl hq : ℕ) (p : RtPart) {α : Type} (ops : α → List Op) (o : α) (hdr0 : List Op) (d : RtData)
    (rest : List Op) (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) d) ++ rest)
    (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [d])) :
    RtGood Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops o) := by
  have hl0 : hdr0.length = hl := hg.1
  have hpd : RtPartOk Lq (jIncPart p) d := by
    have h2 := hg.2.2.2
    cases h2 with
    | cons h _ => exact h
  have hpl := jso_part_len Lq p d hpd
  have htk : (ops o).take hl = hdr0 := by
    rw [hops, List.append_assoc, List.take_left' hl0]
  have hdr : ((ops o).drop hl).take (jIncPart p).len = stpsOps (rtPartStps (jIncPart p) d) := by
    rw [hops, List.append_assoc, List.drop_left' hl0, List.take_left' hpl]
  have hex : ∃ d', JsoRdOk Lq hl hq p (ops o) d' := ⟨d, by rw [htk]; exact hg, hdr⟩
  have hrd : jsoRdI Lq hl hq p ops o = ((ops o).take hl, [Classical.choose hex]) := by
    unfold jsoRdI
    split
    · rfl
    · rename_i hn
      exact absurd hex hn
  rw [hrd]
  exact (Classical.choose_spec hex).1

/-! ## 2. The kinds alive at the end -/

section Alive

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag) {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hL64 : Lq < 2 ^ 64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I : RtInc Lq (fun _ : Unit => Vi) (fun _ => Gs) p) (kM : ℕ)
  (cx0 : IncCtx) (epRoot : Dig) (hl hq : ℕ) (hv : (jsoPfI hl hq p).Valid)
  (hD : (jsoDI U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA
    I.nH I.nIn).Valid (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (jsoPfI hl hq p))
  {α : Type} (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (seg : StageSeg) (rest : List Op)
  (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg)) ++ rest)
  (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [jIncData Vi cx0 seg]))
  (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (oc : List Block.ZClaim) (t' : Tr)
  (hacc : ZK60.J.Run.jIncVerify (liftH G) Vi epRoot seg
    (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok ((ios, oc), t'))
  (hsh : JIncShaped Vi p seg) (hcan : Block.CoreCanon seg.core) (lg : List (QB Lq × Dig))

include hU hops hg hacc hsh hcan in
/-- **STAGE IN-C'S `opB` KIND IS ALIVE AT THE END** on the profile's transcript: from J's IN-C accepting, given the
extraction facts of `A` and `H` (at any header absorbing the root at the geometry's position) and of the input endpoint
(at the profile's header up to the endpoint's window). -/
theorem jso_alI_B (hIA : RkPcsAt U tag ogStage I.pA) (hIH : RkPcsAt U tag ogStage I.pH)
    (hIX : RkPcsAt U tag ogEp I.pX) (hcanX : ∀ z ∈ seg.closes, Block.HidingCanon z)
    (hxA : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + 2) = some seg.core.aRoot.toList →
      RhXOk tag Lq h64 key domain hs hL (rkAt ogStage I.pA.rows (hl + 2)) lg G hd seg.core.aOpen seg.core.aRoot)
    (hxH : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + (2 + (4 + incHeadDraws Vi.pub))) = some seg.core.hRoot.toList →
      RhXOk tag Lq h64 key domain hs hL (rkAt ogStage I.pH.rows (hl + (2 + (4 + incHeadDraws Vi.pub)))) lg G hd
        seg.core.hOpen seg.core.hRoot)
    (hxX : RhXOkM tag Lq h64 key domain hs hL abRdIn (rkAt ogEp I.pX.rows 1) lg G
      ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)) (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0) epRoot)
    (n : ℕ) :
    (rtKB key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDI U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn) hD).Al n lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o) := by
  refine eb_hal_opB key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij hU tag h64 abRdIn
    (fun _ => jsoPsI Lq hl (incHeadDraws Vi.pub) p.S kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH I.nIn)
    (jsoAccI Vi hl p) (fun _ => Vi.lay.logupSumClaim) 0 hD n lg G _ ?_
  intro i hi
  have hi0 : i = 0 := by
    rw [jsoPfI_length] at hi
    omega
  subst hi0
  obtain ⟨habsA, hA⟩ := jso_inc_opA U tag h64 key domain hs hL Vi Gs p I hIA cx0 epRoot hl hq hv ops G o hdr0 seg rest
    hops hg ios oc t' hacc hsh hcan lg
  obtain ⟨habsH, hH⟩ := jso_inc_opH U tag h64 key domain hs hL Vi Gs p I hIH cx0 epRoot hl hq hv ops G o hdr0 seg rest
    hops hg ios oc t' hacc hsh hcan lg
  exact ⟨hA (hxA _ habsA), hH (hxH _ habsH),
    jso_inc_opX U tag h64 key domain hs hL Vi Gs p I hIX cx0 epRoot hl hq hv ops G o hdr0 seg rest hops hg ios oc t'
      hacc hsh hcan hcanX lg hxX⟩

include hU hops hg hacc hsh hcan in
/-- **STAGE IN-C'S `M` KIND IS ALIVE AT THE END** on the profile's transcript: from J's IN-C accepting, given `M`'s
extraction fact (at any `MaskOk` and any header absorbing `M`'s root at its position). -/
theorem jso_alI_M (htag : I.tag = tag) (hkM : Vi.lay.nFunctionals = kM)
    (hxM : ∀ (hd : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional),
      MaskOk (liftH G) tag (rootFp 9) (rootFp 12) seg.core.maskRoot p.S fs (toMO seg.core.maskOpen) tM tA →
      Block.absAt hd (hl + (2 + 3)) = some seg.core.maskRoot.toList →
      RhXMOk tag Lq h64 key domain hs hL p.S (hl + (2 + 3)) lg G hd tM seg.core.maskOpen)
    (n : ℕ) :
    (rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDI U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn) hD).Al n lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o) := by
  refine eb_hal_M key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij hU tag h64 abRdIn
    (fun _ => jsoPsI Lq hl (incHeadDraws Vi.pub) p.S kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH I.nIn)
    (jsoAccI Vi hl p) (fun _ => Vi.lay.logupSumClaim) 0 hD n lg G _ ?_
  intro i hi
  have hi0 : i = 0 := by
    rw [jsoPfI_length] at hi
    omega
  subst hi0
  obtain ⟨tM, tA, fs, habsM, hok, hM⟩ := jso_inc_M tag h64 key domain hs hL Vi Gs p I htag kM hkM cx0 epRoot hl hq hv ops
    G o hdr0 seg rest hops hg ios oc t' hacc hsh hcan lg
  exact hM (hxM _ tM tA _ hok habsM)

include hops hg in
/-- **STAGE IN-C'S `opA` KIND IS ALIVE AT THE END** when `opB`'s kind has no doomed entrant (`rh_hal_opA`; the
windows are step ends on the profile's transcript of the good reader). -/
theorem jso_alI_A (n : ℕ) (hn : (jsoPfI hl hq p).parts.length ≤ n)
    (hB : ¬ (rtKB key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDI U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn) hD).Dm n lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o)) :
    (rtKA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDI U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn) hD).Al n lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o) :=
  rh_hal_opA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij _ hD n hn lg G o
    (jso_rdI_good Lq hl hq p ops o hdr0 _ rest hops hg) hB

include hU hops hg hacc hsh hcan in
/-- **THE COVER OF STAGE IN-C'S OPENINGS**: on the profile's transcript, with J's IN-C accepting and the extraction
facts, either some kind (`opB`, `M`, `opA`) has a doomed entrant and is alive at the end, or neither `M` nor `opA` has a
doomed entrant. -/
theorem jso_coverI (hIA : RkPcsAt U tag ogStage I.pA) (hIH : RkPcsAt U tag ogStage I.pH)
    (hIX : RkPcsAt U tag ogEp I.pX) (hcanX : ∀ z ∈ seg.closes, Block.HidingCanon z) (htag : I.tag = tag)
    (hkM : Vi.lay.nFunctionals = kM)
    (hxA : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + 2) = some seg.core.aRoot.toList →
      RhXOk tag Lq h64 key domain hs hL (rkAt ogStage I.pA.rows (hl + 2)) lg G hd seg.core.aOpen seg.core.aRoot)
    (hxH : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + (2 + (4 + incHeadDraws Vi.pub))) = some seg.core.hRoot.toList →
      RhXOk tag Lq h64 key domain hs hL (rkAt ogStage I.pH.rows (hl + (2 + (4 + incHeadDraws Vi.pub)))) lg G hd
        seg.core.hOpen seg.core.hRoot)
    (hxX : RhXOkM tag Lq h64 key domain hs hL abRdIn (rkAt ogEp I.pX.rows 1) lg G
      ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)) (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0) epRoot)
    (hxM : ∀ (hd : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional),
      MaskOk (liftH G) tag (rootFp 9) (rootFp 12) seg.core.maskRoot p.S fs (toMO seg.core.maskOpen) tM tA →
      Block.absAt hd (hl + (2 + 3)) = some seg.core.maskRoot.toList →
      RhXMOk tag Lq h64 key domain hs hL p.S (hl + (2 + 3)) lg G hd tM seg.core.maskOpen) :
    let D := jsoDI U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA
      I.nH I.nIn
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
  · exact Or.inl ⟨hB, jso_alI_B U hU hbij tag h64 hL64 key domain hs hL Vi Gs p I kM cx0 epRoot hl hq hv hD ops G o hdr0
      seg rest hops hg ios oc t' hacc hsh hcan lg hIA hIH hIX hcanX hxA hxH hxX n⟩
  by_cases hM : (rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
  · exact Or.inr (Or.inl ⟨hM, jso_alI_M U hU hbij tag h64 hL64 key domain hs hL Vi Gs p I kM cx0 epRoot hl hq hv hD ops
      G o hdr0 seg rest hops hg ios oc t' hacc hsh hcan lg htag hkM hxM n⟩)
  by_cases hA : (rtKA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij D hD).Dm n lg τ
  · exact Or.inr (Or.inr (Or.inl ⟨hA, jso_alI_A U hbij tag h64 hL64 key domain hs hL Vi Gs p I kM cx0 hl hq hv hD ops G
      o hdr0 seg rest hops hg lg n le_rfl hB⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hM, hA⟩))

end Alive

/-! ## 3. Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): at every `Lq ≥ 64`, the reader's datum on the empty data's
operations at the all-zero part with an empty header is good (`jso_rdI_good` from `ProfI.jso_rdok_fix`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises Lq := 64 ≤ Lq
  honestAccepts Lq := RtGood Lq (jsoPfI 0 0 jsoP0)
    (jsoRdI Lq 0 0 jsoP0 (fun _ : Unit => stpsOps (rtPartStps (jIncPart jsoP0) RtData.nil)) ())

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(64 : ℕ), le_rfl, jso_rdI_good 64 0 0 jsoP0 (fun _ : Unit => stpsOps (rtPartStps (jIncPart jsoP0) RtData.nil)) ()
    [] RtData.nil [] (by simp) (jso_rdok_fix 64 le_rfl).1⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AlvI
