/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece 6 (work-order step 5): **stage IN-C's claims are
true of the extracted matrices in the good case: `JcsOpenInOk` at the stage prover's transcript.**

On an output whose operations are the header `hdr0`, IN-C's part on the true segment's data, then anything (`hops`,
`hg`), with J's IN-C verifier accepting on the header's transcript (`hacc`), the extraction facts in the form
`XI.jso_xokI_A` / `jso_xokI_H` / `jso_xmokI` / `jso_xokEI` deliver them, and NO doomed entrant of the kinds `M`
(`rtKM`) and `opA` (`rtKA`) on the one-part profile's transcript (`ProfI.jsoPfI`, reader `ProfI.jsoRdI`, kinds data
`ProfI.jsoDI`), the stage verifier's own opening facts hold at the FULL stage transcript `opTrace … (ops o)` (the
profile's transcript followed by the rest, `ProfI.jso_opTrace_I`), at the stage lane's readings with header length
`hl + 2` (the header and J's two-absorb frame) and `m = 15` head draws:

* `jso_take_full`: below the profile's transcript's length, the full transcript is the profile's;
* **`jso_clmI_AH`**: `StgClaimsAH` (every `A` / `H` claim of every reading true of the decoded extracted matrix at the
  stage's `A` / `H` root) AND the `H` opening's LogUp sum claim (`Vi.lay.logupSumClaim`, the last entry of `H`'s claim
  list) true at the reading's view (W16R2's `ssh_run_AHI` / `ssh_AHAtI` / `ssh_run_lscI` on one stage: `wr_ndA`,
  `wr_rkOpen_sem`, `ssh_AHAt`, the reader link `ssh_inc_link_ah`);
* **`jso_clmI_M`**: `StgMAt` (`wr_ndM`, `wr_rkMask_sem`, `ssh_MAt`, `ssh_inc_link`);
* `jsoCsvE`: the endpoint claims' semantics `endpointClaim` on `.inp`, the claim's own value on `.out`;
* **`jso_clmI_Ep`**: `StgClaimsEpS` at `endpointClaim` (the input endpoint's opening, repair B: `ssh_ebOpen_sem`,
  `wrOSem_ebEp`, `epUxV_view`, `ebUxW_hdr`; W16R2's `ssh_trIIO_run` `.inp` half, then `ssh_iosOfIOC`);
* **`jso_clmI`**: `JcsOpenInOk` (`Stages/OpenEv.lean`) at `hdrLen = hl + 2`, the stage code geometry `ogStage`
  (`lc`, `h`, `Q`, `e`), `rA = I.pA.rows`, `rH = I.pH.rows`, `S = p.S`.

Added hypotheses (none carries a conclusion; all are parameter facts): `hm : incHeadDraws Vi.pub = 15` (J's IN-C head,
the stage lane's same premise in `RunPv` / `RunEp`), `hRr : I.pX.rows = 6` (the endpoint opening's row count, the
six rows `endpointClaim` decodes). The others are piece 4's and 4c's (`RtInc`, `RkPcsAt`, `hcan`, `hcanX`, `hsh`,
`htag`, `hkM`, `hD`) and the no-doom facts the cover (`AlvI.jso_coverI`) leaves in its last case.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jsoCsvE` reads `.out` claims as their values (so the `.out` half of the
tie is met for every view), and the conclusion `JcsOpenInOk` is inhabited off the readings and refutable per window
(`OpenEv.jcsoe_ok_nil`, `OpenEv.jcsoe_C_fail`). No probability bound is proved here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.AlvI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv
import ZK60Formal.RunStgShieldInAHRun
import ZK60Formal.RunStgShieldTrue
import ZK60Formal.RunStgShieldIOTie
import ZK60Formal.RunStgShieldTrIIO
import ZK60Formal.RunStgShieldIncSem
import ZK60Formal.RunWireSem
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmI

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV StageGeom IncCtx incHeadDraws StageSeg incCtx incElog)
open ZK60.J.Run (jIncPart jIncData JIncShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AliveI
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenOk JcsOpenInOk StgClaimsEpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The full stage transcript below the profile's -/

/-- **Below the profile's transcript's length, the stage's full transcript is the profile's.** -/
theorem jso_take_full (key : Option Dig) (domain : List UInt8) (Lq hl hq : ℕ) (p : RtPart) {α : Type}
    (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (d : RtData) (rest : List Op)
    (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) d) ++ rest)
    (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [d])) (a : ℕ)
    (ha : a ≤ (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).length) :
    (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o)).take a
      = (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take a := by
  rw [jso_opTrace_I Lq hl hq p key domain ops G o hdr0 d rest hops hg]
  exact List.take_append_of_le_length ha

/-- **The windows of IN-C's part** (`p.pre = 12 + m + shapeLen`, so the single phase ends after `hl + (5 + 3)`). -/
theorem jso_posI (hl hq : ℕ) (p : RtPart) (m : ℕ) (hp : 12 + m ≤ p.pre) :
    (jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre = hl + (jIncPart p).pre
      ∧ hl + 2 < (jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oA
      ∧ hl + 2 + 4 + m < (jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oH
      ∧ hl + (2 + 3) < (jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre
      ∧ 1 < (jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX
      ∧ hl + (jIncPart p).pre ≤ (jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oA
      ∧ hl + (jIncPart p).pre ≤ (jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oH
      ∧ hl + (jIncPart p).pre ≤ (jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX := by
  rw [jsoPfI_off0, jsoPfI_part0]
  obtain ⟨k, hk⟩ : ∃ k, p.pre = 12 + m + k := ⟨p.pre - (12 + m), by omega⟩
  have e : (jIncPart p).pre = 9 + m + k := by
    show p.pre - 3 = _
    omega
  generalize jIncPart p = q at e ⊢
  simp only [RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | omega

/-! ## 2. The claims in the good case -/

section Clm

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

include hops hg hacc hsh hcan in
/-- **STAGE IN-C'S `A`/`H` CLAIMS AND ITS LOGUP SUM CLAIM, IN THE GOOD CASE**: with no doomed `opA` entrant on the
profile's transcript and the `A`, `H` extraction facts, every reading's `A` / `H` claims are true of the decoded
extracted matrices at the stage's roots (`StgClaimsAH`), and the `H` opening's LogUp sum claim is true at the reading's
view, on the full stage transcript. -/
theorem jso_clmI_AH (hm : incHeadDraws Vi.pub = 15) (hIA : RkPcsAt U tag ogStage I.pA)
    (hIH : RkPcsAt U tag ogStage I.pH)
    (hxA : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + 2) = some seg.core.aRoot.toList →
      RhXOk tag Lq h64 key domain hs hL (rkAt ogStage I.pA.rows (hl + 2)) lg G hd seg.core.aOpen seg.core.aRoot)
    (hxH : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + (2 + (4 + incHeadDraws Vi.pub))) = some seg.core.hRoot.toList →
      RhXOk tag Lq h64 key domain hs hL (rkAt ogStage I.pH.rows (hl + (2 + (4 + incHeadDraws Vi.pub)))) lg G hd
        seg.core.hOpen seg.core.hRoot)
    (n : ℕ) (hn : (jsoPfI hl hq p).parts.length ≤ n)
    (hA : ¬ (rtKA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDI U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn) hD).Dm n lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o)) :
    StgClaimsAH U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e I.pA.rows I.pH.rows (hl + 2) (hl + 2 + 4 + 15)
          (fun _ _ _ => 0)) G lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o))
      ∧ ∀ hdr core ch rs, StgRd key domain Lq (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2)
          (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o)) hdr
          core ch rs →
        stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e I.pA.rows I.pH.rows (hl + 2) (hl + 2 + 4 + 15)
            (fun _ _ _ => 0) (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
              (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o))) .h Vi.lay.logupSumClaim
          = Vi.lay.logupSumClaim.value.toK U := by
  set τP := rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o with hτP
  set τ := opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o) with hτ
  have hlen : ∀ (a : ℕ), (τP.take a).length = a → a ≤ τP.length := by
    intro a h
    rw [List.length_take] at h
    omega
  have htk : ∀ a, a ≤ τP.length → τ.take a = τP.take a :=
    fun a ha => jso_take_full key domain Lq hl hq p ops G o hdr0 _ rest hops hg a ha
  have hpre0 := I.hpre () cx0
  obtain ⟨-, hpA, hpH, -, -, hlA, hlH, -⟩ := jso_posI hl hq p (incHeadDraws Vi.pub) (by omega)
  rw [hm] at hpH
  obtain ⟨habsA, hA'⟩ := jso_inc_opA U tag h64 key domain hs hL Vi Gs p I hIA cx0 epRoot hl hq hv ops G o hdr0 seg rest
    hops hg ios oc t' hacc hsh hcan lg
  obtain ⟨oA⟩ := hA' (hxA _ habsA)
  obtain ⟨habsH, hH'⟩ := jso_inc_opH U tag h64 key domain hs hL Vi Gs p I hIH cx0 epRoot hl hq hv ops G o hdr0 seg rest
    hops hg ios oc t' hacc hsh hcan lg
  obtain ⟨oH⟩ := hH' (hxH _ habsH)
  have ndA := wr_ndA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij _ hD n lg τP hA 0
    (by rw [jsoPfI_length]; omega) hn
  have sA := wr_rkOpen_sem U hbij tag Lq h64 key domain hs hL (rkAt ogStage I.pA.rows (hl + 2)) I.nA
    (fun hdr => (jsoAccI Vi hl p 0 hdr).claims.a) _ (rtW (jsoPfI hl hq p).sqs) _ lg τP
    (ndA _ List.mem_cons_self) (hlen _ oA.hpl) oA.hpre (by have h := oA.hcnt; rw [← oA.hrd] at h; exact h)
  have sH := wr_rkOpen_sem U hbij tag Lq h64 key domain hs hL
    (rkAt ogStage I.pH.rows (hl + (2 + (4 + incHeadDraws Vi.pub)))) I.nH
    (fun hdr => (jsoAccI Vi hl p 0 hdr).claims.h ++ [Vi.lay.logupSumClaim]) _ (rtW (jsoPfI hl hq p).sqs) _ lg τP
    (ndA _ (List.mem_cons_of_mem _ List.mem_cons_self)) (hlen _ oH.hpl) oH.hpre
    (by have h := oH.hcnt; rw [← oH.hrd] at h; exact h)
  have leA := hlen _ oA.hpl
  have leH := hlen _ oH.hpl
  have eH : hl + 2 + 4 + 15 = hl + (2 + (4 + incHeadDraws Vi.pub)) := by omega
  -- the reader link at both windows
  have hlk : ∀ a, hl + (jIncPart p).pre ≤ a → ∀ hdr core ch rs,
      StgRd key domain Lq (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ
        hdr core ch rs →
      ∀ acc t', StageFS.stageSlots (liftH G) (Vi.bp (incCtx Vi.pub ch)) 15 (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
          core (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr) = .ok (ch, rs, acc, t') →
        (jsoAccI Vi hl p 0 (τ.take a)).claims.a = acc.claims.a
          ∧ (jsoAccI Vi hl p 0 (τ.take a)).claims.h = acc.claims.h := by
    intro a ha hdr core ch rs hrd acc t2 hacc2
    have e1 : jsoAccI Vi hl p 0 (τ.take a) = rsAccInc Vi (hl + 2) (τ.take (hl + (jIncPart p).pre)) := by
      show rsAccInc Vi (hl + 2) ((τ.take a).take (hl + (jIncPart p).pre)) = _
      rw [List.take_take, min_eq_left ha]
    rw [e1]
    exact ssh_inc_link_ah key domain Vi 15 (hl + 2) (hl + (jIncPart p).pre) hm G τ hdr core ch rs hrd (I.hgt ())
      (fun cx k hk => (I.hgeomL () cx k hk).1)
      (fun cx => by have h := I.hpre () cx; show hl + (p.pre - 3) = _; omega) acc t2 hacc2
  refine ⟨?_, ?_⟩
  · refine ssh_AHAt U tag h64 key domain hs hL (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) ogStage.lc ogStage.h ogStage.Q ogStage.e I.pA.rows I.pH.rows
      ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oA) ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oH)
      (fun _ _ _ => 0) (jsoAccI Vi hl p 0) G lg τ (fun _ => I.hgt ()) hpA hpH ?_ ?_ ?_
    · rw [htk _ leA]
      intro z hz
      have hv := sA z hz
      simp only [wrOSem, rkOpen, UxW_eq_cut] at hv
      exact hv
    · rw [htk _ leH, eH]
      intro z hz
      have hv := sH z (List.mem_append_left _ hz)
      simp only [wrOSem, rkOpen, UxW_eq_cut] at hv
      exact hv
    · intro hdr core ch rs hrd acc t2 hacc2
      exact ⟨(hlk _ hlA hdr core ch rs hrd acc t2 hacc2).1, (hlk _ hlH hdr core ch rs hrd acc t2 hacc2).2⟩
  · intro hdr core ch rs _
    show claimSem U I.pH.rows ogStage.lc ogStage.Q (decodeRows (encGL (K := K) ogStage.lc ogStage.h ogStage.Q) ogStage.e
      (UxC tag Lq h64 ogStage.h I.pH.rows
        (Block.cutO (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (Block.absAt τ (hl + 2 + 4 + 15)) lg)
        (Block.absAt τ (hl + 2 + 4 + 15)))) Vi.lay.logupSumClaim = _
    rw [← ssh_absAt_take τ _ _ hpH, htk _ leH, eH]
    have hv := sH Vi.lay.logupSumClaim (List.mem_append_right _ List.mem_cons_self)
    simp only [wrOSem, rkOpen, UxW_eq_cut] at hv
    exact hv

include hops hg hacc hsh hcan in
/-- **STAGE IN-C'S `M` FUNCTIONALS, IN THE GOOD CASE**: with no doomed `M` entrant on the profile's transcript and `M`'s
extraction fact, every reading's functionals and host functionals are true of the extracted mask table at the stage's
`M` root (`StgMAt`), on the full stage transcript. -/
theorem jso_clmI_M (hm : incHeadDraws Vi.pub = 15) (htag : I.tag = tag) (hkM : Vi.lay.nFunctionals = kM)
    (hxM : ∀ (hd : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional),
      MaskOk (liftH G) tag (rootFp 9) (rootFp 12) seg.core.maskRoot p.S fs (toMO seg.core.maskOpen) tM tA →
      Block.absAt hd (hl + (2 + 3)) = some seg.core.maskRoot.toList →
      RhXMOk tag Lq h64 key domain hs hL p.S (hl + (2 + 3)) lg G hd tM seg.core.maskOpen)
    (n : ℕ) (hn : (jsoPfI hl hq p).parts.length ≤ n)
    (hM : ¬ (rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDI U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn) hD).Dm n lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o)) :
    StgMAt U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (stgMsv U tag h64 p.S (hl + 2 + 3)) G lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o)) := by
  set τP := rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o with hτP
  set τ := opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o) with hτ
  have hlen : ∀ (a : ℕ), (τP.take a).length = a → a ≤ τP.length := by
    intro a h
    rw [List.length_take] at h
    omega
  have hpre0 := I.hpre () cx0
  obtain ⟨hpe, -, -, hpM, -, -, -, -⟩ := jso_posI hl hq p (incHeadDraws Vi.pub) (by omega)
  obtain ⟨tM, tA, fs, habsM, hok, hM'⟩ := jso_inc_M tag h64 key domain hs hL Vi Gs p I htag kM hkM cx0 epRoot hl hq hv
    ops G o hdr0 seg rest hops hg ios oc t' hacc hsh hcan lg
  obtain ⟨oM⟩ := hM' (hxM _ tM tA _ hok habsM)
  have ndM := wr_ndM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij _ hD n lg τP hM 0
    (by rw [jsoPfI_length]; omega) hn
  have sM := wr_rkMask_sem U hbij tag Lq h64 key domain hs hL p.S kM (hl + (2 + 3))
    (fun hdr => (jsoAccI Vi hl p 0 hdr).fs ++ (jsoAccI Vi hl p 0 hdr).hostFs) (rtW (jsoPfI hl hq p).sqs) _ lg τP ndM
    (hlen _ oM.hpl) oM.hpre (by have h := oM.hk; rw [← oM.hrd] at h; exact h)
  have leM := hlen _ oM.hpl
  refine ssh_MAt U tag h64 key domain hs hL (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2)
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) p.S (hl + (2 + 3))
    ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre) (jsoAccI Vi hl p 0) G lg τ (fun _ => I.hgt ()) (by omega)
    hpM ?_ ?_
  · rw [jso_take_full key domain Lq hl hq p ops G o hdr0 _ rest hops hg _ leM]
    exact sM
  · intro hdr core ch rs hrd acc t2 hacc2
    have e1 : jsoAccI Vi hl p 0 (τ.take ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre))
        = rsAccInc Vi (hl + 2) (τ.take (hl + (jIncPart p).pre)) := by
      show rsAccInc Vi (hl + 2) ((τ.take ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre)).take
        (hl + (jIncPart p).pre)) = _
      rw [List.take_take, hpe, min_self]
    rw [e1]
    exact ssh_inc_link key domain Vi 15 (hl + 2) (hl + (jIncPart p).pre) hm G τ hdr core ch rs hrd (I.hgt ())
      (fun cx k hk => (I.hgeomL () cx k hk).1)
      (fun cx => by have h := I.hpre () cx; show hl + (p.pre - 3) = _; omega) acc t2 hacc2

/-- **The endpoint claims' semantics with the `.out` half met**: `endpointClaim` on `.inp` (and `.a`, `.h`), the claim's
own value on `.out` (the tie `ssh_iosOfIOC` also asks the `.out` half, which `StgClaimsEpS` does not). -/
noncomputable def jsoCsvE : StgVw Lq → Block.Cm → Block.ZClaim → K
  | _, .out, z => z.value.toK U
  | v, _, z => endpointClaim tag Lq h64 key domain hs hL U v z

include hops hg hacc hsh hcan in
/-- **STAGE IN-C'S INPUT-ENDPOINT CLAIMS, IN THE GOOD CASE**: with no doomed `opA` entrant on the profile's transcript
and the endpoint's extraction fact, every reading's slot `.inp` claims (built at the code's width) are true of the
decoded endpoint matrix at the input root (`StgClaimsEpS` at `endpointClaim`), on the full stage transcript. -/
theorem jso_clmI_Ep (hm : incHeadDraws Vi.pub = 15) (hRr : I.pX.rows = 6) (hIX : RkPcsAt U tag ogEp I.pX)
    (hcanX : ∀ z ∈ seg.closes, Block.HidingCanon z)
    (hxX : RhXOkM tag Lq h64 key domain hs hL abRdIn (rkAt ogEp I.pX.rows 1) lg G
      ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)) (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0) epRoot)
    (n : ℕ) (hn : (jsoPfI hl hq p).parts.length ≤ n)
    (hA : ¬ (rtKA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDI U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn) hD).Dm n lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o)) :
    StgClaimsEpS U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (fun _ k => incElog Vi.pub Vi.geo.bLogN k)
      (fun v _ z => endpointClaim tag Lq h64 key domain hs hL U v z) G lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o)) := by
  set τP := rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o with hτP
  set τ := opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o) with hτ
  have hlen : ∀ (a : ℕ), (τP.take a).length = a → a ≤ τP.length := by
    intro a h
    rw [List.length_take] at h
    omega
  have hpre0 := I.hpre () cx0
  obtain ⟨-, -, -, -, hpX, -, -, hlX⟩ := jso_posI hl hq p (incHeadDraws Vi.pub) (by omega)
  obtain ⟨oX⟩ := jso_inc_opX U tag h64 key domain hs hL Vi Gs p I hIX cx0 epRoot hl hq hv ops G o hdr0 seg rest hops hg
    ios oc t' hacc hsh hcan hcanX lg hxX
  have ndA := wr_ndA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij _ hD n lg τP hA 0
    (by rw [jsoPfI_length]; omega) hn
  have s0 := ssh_ebOpen_sem U hbij tag Lq h64 key domain hs hL abRdIn (rkAt ogEp I.pX.rows 1) I.nIn
    (fun hdr => rkPend (jsoAccI Vi hl p) 0 hdr ++ (jsoAccI Vi hl p 0 hdr).claims.inp) _ (rtW (jsoPfI hl hq p).sqs) _ lg
    τP (ndA _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (hlen _ oX.hpl) oX.hpre
    (by have h := oX.hcnt; rw [← oX.hrd] at h; exact h)
  have leX := hlen _ oX.hpl
  have hg0 : rkAt ogEp I.pX.rows 1 = rkAt ogEp 6 1 := by rw [hRr]
  have hIOC : StgClaimsIOC U key domain Vi 15 (hl + 2) (hl + (jIncPart p).pre)
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (jsoCsvE U tag h64 key domain hs hL) G lg τ := by
    intro hdr core ch rs hrd k q hkq
    refine ⟨fun z hz => ?_, fun z _ => rfl⟩
    have hz0 : z ∈ rkPend (jsoAccI Vi hl p) 0 (τP.take ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX))
        ++ (jsoAccI Vi hl p 0 (τP.take ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX))).claims.inp := by
      show z ∈ [] ++ (rsAccInc Vi (hl + 2) ((τP.take ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)).take
        (hl + (jIncPart p).pre))).claims.inp
      rw [List.take_take, min_eq_left hlX, ← jso_take_full key domain Lq hl hq p ops G o hdr0 _ rest hops hg _
        (le_trans hlX leX)]
      exact List.mem_append_right _ hz
    have hv := s0 z hz0
    rw [wrOSem_ebEp tag Lq h64 key domain hs hL U _ 6 hg0] at hv
    have habs0 := ssh_rd_absAt key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs hrd (I.hgt ()) k q hkq 1 (by omega)
    rw [← ssh_absAt_take τ _ 1 hpX, jso_take_full key domain Lq hl hq p ops G o hdr0 _ rest hops hg _ leX] at habs0
    show claimSem U 6 8 256 (ZK60.ProtocolClassify.epUxV (K := K) tag Lq h64 key domain hs hL 6
      (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg _)) z = _
    rw [epUxV_view, ebUxW_hdr tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) _ _ _ habs0]
    exact hv
  have hios := ssh_iosOfIOC U key domain Vi 15 (hl + 2) (hl + (jIncPart p).pre) hm
    (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (fun _ k => incElog Vi.pub Vi.geo.bLogN k) (fun _ _ => rfl)
    (jsoCsvE U tag h64 key domain hs hL) G lg τ (I.hgt ()) (fun cx k hk => (I.hgeomL () cx k hk).1)
    (fun cx => by have h := I.hpre () cx; show hl + (p.pre - 3) = _; omega) hIOC
  intro hdr core ch rs hrd k q hkq r df hr hdf q' hq' hio
  have h := hios hdr core ch rs hrd k q hkq r df hr hdf q' hq' (Or.inl hio)
  obtain ⟨c, z⟩ := q'
  cases hio
  exact h

include hU hops hg hacc hsh hcan in
/-- **STAGE IN-C'S OPENING FACTS IN THE GOOD CASE** (`JcsOpenInOk`, `Stages/OpenEv.lean`): with no doomed `M` and no
doomed `opA` entrant on the profile's transcript and the four extraction facts, IN-C's `A` / `H` claims, `M`
functionals, LogUp sum claim and input-endpoint claims are true of the extracted data on the full stage transcript, at
header length `hl + 2`, the stage code geometry, `rA = I.pA.rows`, `rH = I.pH.rows`, `S = p.S`. -/
theorem jso_clmI (hm : incHeadDraws Vi.pub = 15) (hRr : I.pX.rows = 6) (hIA : RkPcsAt U tag ogStage I.pA)
    (hIH : RkPcsAt U tag ogStage I.pH) (hIX : RkPcsAt U tag ogEp I.pX)
    (hcanX : ∀ z ∈ seg.closes, Block.HidingCanon z) (htag : I.tag = tag) (hkM : Vi.lay.nFunctionals = kM)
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
      RhXMOk tag Lq h64 key domain hs hL p.S (hl + (2 + 3)) lg G hd tM seg.core.maskOpen)
    (hM : ¬ (rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDI U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn) hD).Dm (jsoPfI hl hq p).parts.length lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o))
    (hA : ¬ (rtKA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDI U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn) hD).Dm (jsoPfI hl hq p).parts.length lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o)) :
    JcsOpenInOk U tag h64 key domain hs hL Vi (hl + 2) ogStage.lc ogStage.h ogStage.Q ogStage.e I.pA.rows I.pH.rows p.S
      G lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o)) := by
  obtain ⟨hAH, hlsc⟩ := jso_clmI_AH U hbij tag h64 hL64 key domain hs hL Vi Gs p I kM cx0 epRoot hl hq hv hD ops G o
    hdr0 seg rest hops hg ios oc t' hacc hsh hcan lg hm hIA hIH hxA hxH _ le_rfl hA
  exact ⟨⟨hAH, jso_clmI_M U hbij tag h64 hL64 key domain hs hL Vi Gs p I kM cx0 epRoot hl hq hv hD ops G o hdr0 seg rest
      hops hg ios oc t' hacc hsh hcan lg hm htag hkM hxM _ le_rfl hM, hlsc⟩,
    jso_clmI_Ep U hbij tag h64 hL64 key domain hs hL Vi Gs p I kM cx0 epRoot hl hq hv hD ops G o hdr0 seg rest hops hg
      ios oc t' hacc hsh hcan lg hm hRr hIX hcanX hxX _ le_rfl hA⟩

end Clm

/-! ## 3. Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `jsoCsvE` reads every `.out` claim as its value, at every view; the
conclusion `JcsOpenInOk` holds off the readings (the empty transcript, `OpenEv.jcsoe_ok_nil`) and its per-window `A`
fact is refutable (`OpenEv.jcsoe_C_fail`: an `A` claim with value `0` against a semantics constantly `1`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ Block.ClaimsTrue (0 : GF) (fun _ _ => 1) { a := [⟨[], Fp2.zero⟩] }
  honestAccepts _ := ∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 64) (Vi : IncV) (_Vo : ZK60.Exec.StageV.OutcV) (G : QB 64 → Dig) (v : StgVw 64)
    (z : Block.ZClaim),
    jsoCsvE (0 : GF) MTag.legacy le_rfl none domain hs hL v .out z = z.value.toK (0 : GF)
      ∧ JcsOpenInOk (0 : GF) MTag.legacy le_rfl none domain hs hL Vi 0 0 0 0 0 0 0 0 G [] []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv.jcsoe_C_fail, fun domain hs hL Vi Vo G _ _ =>
    ⟨rfl, (ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv.jcsoe_ok_nil (0 : GF) MTag.legacy le_rfl none domain hs
      hL Vi Vo 0 0 0 0 0 0 0 0 G []).1⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmI
