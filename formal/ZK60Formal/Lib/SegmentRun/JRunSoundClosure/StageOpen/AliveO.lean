/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece O3b (OUT-C, work-order step O3): **stage OUT-C's `A`,
`H` and `M` checks meet W16R2's acceptance facts (`RhOpW`, `RhMW`) on the one-part profile's transcript, from J's own
OUT-C verifier.**

`AliveI`'s IN-C lemmas, on OUT-C: W16R2's `rs_outc_opAG` / `rs_outc_opHG` / `rs_outc_M` (RunStageRdHal.lean) take their
acceptance from W16R2's run verifier; here it is J's `jOutcVerify` (`jOutcVerify_ok`: W16R2's OUT-C slot phase, `M`
check and `A`/`H` openings with the same claims), on an output whose operations are a header `hdr0`, OUT-C's part steps
`rtPartStps (jIncPart p) (rtOutcData Vo seg)`, then anything (`RtGood` of the header and that datum, `ProfI`'s profile).

* **`jso_outc_opA`**, **`jso_outc_opH`**: `A`'s (`H`'s) root is absorbed at the profile's position `hl + 2`
  (`hl + (2 + (4 + 2))`), and `A`'s (`H`'s, with OUT-C's LogUp sum claim) `RhOpW` holds as soon as the opened columns are
  the extracted ones there (`RhXOk`), the claims read by OUT-C's accumulator reader `ProfO.jsoAccO`;
* **`jso_outc_M`**: `M`'s root at `hl + (2 + 3)`, its `MaskOk`, and `RhMW` given its sampled columns' extraction.

Added hypotheses (none carries a conclusion): `hcan` (OUT-C's decoded core is canonical: the stage lane's `hcanT`, from
`jcspo_canon_out`), `hsh` (the slot shape: the stage lane's `hshT`), `hgeomO` (every slot's degree at least `1`, as the
stage lane's `jcsc_outc_bound`), `hcnt` (OUT-C's claim counts, W16R2's `RtOutc.hcnt` on `A` and `H`), `hPm`, `htag`,
`hkM` (`M` only: the field check at `S`, its Merkle tag, `M`'s functional count, as `rs_outc_M`), the part's widths
`hwA`, `hmA`, `hwH`, `hmH` (met by `ProfO.jsoPO` by definition).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the shared transcript premise (`RtGood`) is inhabited
(`ProfI.jso_rdok_fix` at `Lq = 64`), and OUT-C's single phase absorbs the three roots at the stated positions for every
verifier and core (`RunStageRdHal.rs_outcPre_get`). No probability bound is proved here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.AliveI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfO
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AliveO

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (OutcV IncV StageSeg)
open ZK60.J.Run (jIncPart)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AliveI (jso_rtTr_const jso_stpsOps_pre0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfO
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_outFrame_ops)
open ZK60.Circuit (gP GF)

/-- OUT-C's slot phase, at the header's transcript, from the verifier's frame. -/
theorem jso_outc_slots (H : HIn → Dig) (Vo : OutcV) (seg : StageSeg) (t0 : Tr) (hdr0 : List Op)
    (ch : List Fp2) (recs : List Block.SlotRec) (acc : Block.Acc) (t4 : Tr)
    (h : StageFS.stageSlots H Vo.bp 2 OutcV.bga seg.core (Vo.frame H (runOps H t0 hdr0)) = .ok (ch, recs, acc, t4)) :
    StageFS.stageSlots H Vo.bp 2 OutcV.bga seg.core (runOps H t0 (hdr0 ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest))
      = .ok (ch, recs, acc, t4) := by
  rw [runOps_append, ← jcsr_outFrame_ops]
  exact h

/-- The single phase's end: OUT-C's part data's `pre` after the header. -/
theorem jso_outc_pre4 (H : HIn → Dig) (Vo : OutcV) (seg : StageSeg) (t0 : Tr) (hdr0 : List Op) (t4 : Tr)
    (ht4 : t4 = runOps H (runOps H t0 (hdr0 ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest))
      (StageFS.stageRootOps Vo.bp seg.core 2 ++ Block.fullOps Vo.bp 0 seg.core.slots)) :
    t4 = runOps H (runOps H t0 hdr0) (rtOutcData Vo seg).pre := by
  rw [ht4]
  show _ = runOps H (runOps H t0 hdr0) (rtOutcFrame Vo.stageIndex Vo.pub.wDigest
    ++ (StageFS.stageRootOps Vo.bp seg.core 2 ++ Block.fullOps Vo.bp 0 seg.core.slots))
  simp only [runOps_append]

section Open

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) {Lq : ℕ} (h64 : 64 ≤ Lq) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **STAGE OUT-C'S `A` MEETS `RhOpW` ON THE PROFILE'S TRANSCRIPT, GIVEN ITS EXTRACTION.** -/
theorem jso_outc_opA (Vo : OutcV) (p : RtPart) (nA nH : ℕ) (pA : JsoPcsA Vo) (hIA : RkPcsAt U tag ogStage pA)
    (hwA : p.wA = nA + pA.rows) (hmA' : p.mA = pA.m)
    (hcnt : ∀ (H : HIn → Dig) (core : Block.Core) (t : Tr) (ch : List Fp2) (recs : List Block.SlotRec)
      (acc : Block.Acc) (t4 : Tr), StageFS.stageSlots H Vo.bp 2 OutcV.bga core t = .ok (ch, recs, acc, t4) →
        core.slots.length = Vo.bp.geom.slots.length →
          acc.claims.a.length = nA ∧ (acc.claims.h ++ [Vo.lay.logupSumClaim]).length = nH)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (tagM : MTag) (hPm : Vo.maskVerify = maskField tagM p.S) (hl hq : ℕ) (hv : (jsoPfI hl hq p).Valid)
    {α : Type} (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (seg : StageSeg) (rest : List Op)
    (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) (rtOutcData Vo seg)) ++ rest)
    (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [rtOutcData Vo seg]))
    (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (ic : List Block.ZClaim) (t' : Tr)
    (hacc : ZK60.J.Run.jOutcVerify (liftH G) Vo seg
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok ((ios, ic), t'))
    (hsh : StageFS.SlotsShape Vo.bp.geom seg.core) (hcan : Block.CoreCanon seg.core) (lg : List (QB Lq × Dig)) :
    Block.absAt ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oA)) (hl + 2) = some seg.core.aRoot.toList
      ∧ (RhXOk tag Lq h64 key domain hs hL (rkAt ogStage pA.rows (hl + 2)) lg G
          ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
            ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oA)) seg.core.aOpen seg.core.aRoot →
        Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW (jsoPfI hl hq p).sqs) (rkAt ogStage pA.rows (hl + 2))
          nA (fun hdr => (jsoAccO Vo hl p 0 hdr).claims.a)
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oA)
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBA)
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oA + (nA + pA.rows)) lg G
          (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o))) := by
  set d := rtOutcData Vo seg with hdDef
  set t0 := Tr.newKeyed (liftH G) domain key with ht0
  rw [jso_rtTr_const key domain Lq hl hq p ops G o hdr0 d rest hops hg, jsoPfI_off0]
  obtain ⟨-, -, ch, recs, accJ, accW, t4, t5, t6, hst, -, -, -, -, -, -, -, h5, -, -, h6, -, -, -⟩ :=
    ZK60.J.Run.jOutcVerify_ok (liftH G) Vo seg _ ios ic t' hacc
  have hs := jso_outc_slots (liftH G) Vo seg t0 hdr0 ch recs accW t4 hst
  have hd1 : ∀ i, i < seg.core.slots.length → 1 ≤ (Block.slotShape Vo.bp i).2.2 :=
    fun i hi => hgeomO i (lt_of_lt_of_eq hi hsh.1)
  have hpre4 := jso_outc_pre4 (liftH G) Vo seg t0 hdr0 t4
    (rt_outcSlots_tr (liftH G) Vo seg.core _ ch recs accW t4 hs hd1)
  rw [hPm] at h5
  have ht5 := (rt_mask_tr tagM p.S (liftH G) _ _ _ t4 t5 h5).1
  have hpd : RtPartOk Lq (jIncPart p) d := by
    have h2 := hg.2.2.2
    cases h2 with
    | cons h _ => exact h
  have hl0 : hdr0.length = hl := hg.1
  have hmA : p.mA = ogStage.mI := by rw [hmA']; exact hIA.hm U tag ogStage_ok.hm
  set u := opsStps d.pre ++ mStps p.S seg.core.maskOpen with huDef
  obtain ⟨tk, td, trem, tctr, tst⟩ := rtTr_part key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) hv G o hg
    0 (jIncPart p) d rfl rfl u
    (pcsStps p.wA p.mA seg.core.aOpen ++ (pcsStps p.wH p.mH seg.core.hOpen
      ++ pcsStps p.wX p.mX (seg.closes.headD IncV.ozk0)))
    (by rw [huDef]; simp only [rtPartStps, jIncPart, hdDef, rtOutcData, List.append_assoc])
  have hul : (stpsOps u).length = (jIncPart p).oA := by
    rw [huDef, stpsOps_append, List.length_append, stpsOps_opsStps, stpsOps_mStps_length, hpd.1]
    rfl
  have hlen := rh_take_len key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o hg 0 u tk
  have ht5' : runOps (liftH G) t0 (stpsOps (rtPre (jsoPfI hl hq p) (hdr0, [d]) 0 ++ u)) = t5 := by
    rw [jso_stpsOps_pre0, ht5, hpre4, huDef]
    simp only [stpsOps_append, stpsOps_opsStps, runOps_append, hdDef]
  rw [jsoPfI_off0, hul] at tk td trem hlen
  rw [ht5'] at td tctr
  rw [jso_stpsOps_pre0] at tk
  rw [List.append_assoc, hmA, hwA] at td tst
  -- the reader returns the slot phase's accumulator
  have hpreq : d.pre = rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++ (StageFS.stageRootOps Vo.bp seg.core 2
      ++ Block.fullOps Vo.bp 0 seg.core.slots) := rfl
  have hread := rs_accS_trace (liftH G) Vo.bp 2 OutcV.bga seg.core (hdr0 ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest)
    t0 ch recs accW t4 hcan.1 hsh.1 hgeomO hs
  have hl2 : (hdr0 ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest).length = hl + 2 := by
    rw [List.length_append, hl0]
    rfl
  rw [hl2] at hread
  have htkp : ((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
      (hl + (jIncPart p).oA)).take (hl + (jIncPart p).pre)
      = opTrace (liftH G) t0 ((hdr0 ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest)
        ++ StageFS.stageRootOps Vo.bp seg.core 2 ++ Block.fullOps Vo.bp 0 seg.core.slots) := by
    rw [tk, huDef, stpsOps_append, stpsOps_opsStps, ← List.append_assoc, Block.opTrace_append,
      List.take_left' (by rw [Block.opTrace_length, List.length_append, hl0, hpd.1])]
    rw [hpreq, ht0]
    simp only [List.append_assoc]
  have hp8 : 2 + (4 + 2) < d.pre.length := rs_outcPre_len Vo seg
  -- the root's position
  have habs : Block.absAt ((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
      (hl + (jIncPart p).oA)) (hl + 2) = some seg.core.aRoot.toList := by
    have hp1 := hpd.1
    refine rs_absAt_run _ (liftH G) t0 hdr0 (stpsOps u) hl _ _ 2 Block.labA _ tk hl0 (by simp only [RtPart.oA]; omega)
      (by simp only [RtPart.oA]; omega) ?_
    have hlt : 2 < d.pre.length := by omega
    rw [huDef, stpsOps_append, stpsOps_opsStps, List.getElem?_append_left hlt, hpreq]
    exact (rs_outcPre_get Vo seg.core).1
  refine ⟨habs, fun hx => ⟨?_⟩⟩
  have hok := pA.hok () (liftH G) seg.core.aRoot accW.claims.a seg.core.aOpen t5 t6 h6
  rw [hIA.htag, hIA.hpt, hIA.hlc'] at hok
  have hcA := (hcnt (liftH G) seg.core _ ch recs accW t4 hst hsh.1).1
  have hgA : seg.core.aOpen.groupVecs.length = (jIncPart p).gA := hpd.2.2.1
  exact
    { tA := t5
      tH := t6
      zo := seg.core.aOpen
      c := (jsoPfI hl hq p).sqAt 0 + stpsSq u
      rs := (pcsStps p.wH p.mH seg.core.hOpen ++ pcsStps p.wX p.mX (seg.closes.headD IncV.ozk0))
        ++ rtPartsStps ((jsoPfI hl hq p).parts.drop (0 + 1)) (([d] : List RtData).drop (0 + 1))
      prm := pA.prm
      ev := pA.ev
      cl := accW.claims.a
      root := seg.core.aRoot
      hpl := hlen
      hdrop := td
      hpre := trem
      hctr := tctr
      hst := tst
      hvpos := rfl
      haB := by
        show hl + (jIncPart p).oBA = hl + (jIncPart p).oA + (nA + pA.rows + seg.core.aOpen.groupVecs.length)
        rw [hgA]
        simp only [RtPart.oBA, jIncPart]
        omega
      hlc := hIA.hlc
      hqp := by rw [pA.hqp, hIA.hQ]; rfl
      hnQ := by rw [pA.hnQ, hIA.hQ]; rfl
      hnn := by rw [pA.hnn, hIA.hN]; rfl
      hpow := by rw [pA.hnn]; exact pA.hpow
      hQ0 := ogStage_ok.hQ0
      hm := ogStage_ok.hm
      hspec := hIA.hspec
      hok := hok
      hcnt := hcA
      hrd := by
        show (rsAccS Vo.bp 2 OutcV.bga (hl + 2) (((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G
          o).take (hl + (jIncPart p).oA)).take (hl + (jIncPart p).pre))).claims.a = accW.claims.a
        rw [htkp, hread]
      hcan := hcan.2.2.1
      hcolX := hx }

/-- **STAGE OUT-C'S `H` MEETS `RhOpW` ON THE PROFILE'S TRANSCRIPT, GIVEN ITS EXTRACTION** (`jso_outc_opA`'s twin):
`H`'s root at `hl + (2 + (4 + 2))`, its claims those `jsoAccO` reads followed by OUT-C's LogUp sum claim. -/
theorem jso_outc_opH (Vo : OutcV) (p : RtPart) (nA nH : ℕ) (pA : JsoPcsA Vo) (pH : JsoPcsH Vo)
    (hIH : RkPcsAt U tag ogStage pH) (hwA : p.wA = nA + pA.rows) (hmA' : p.mA = pA.m) (hwH : p.wH = nH + pH.rows)
    (hmH' : p.mH = pH.m)
    (hcnt : ∀ (H : HIn → Dig) (core : Block.Core) (t : Tr) (ch : List Fp2) (recs : List Block.SlotRec)
      (acc : Block.Acc) (t4 : Tr), StageFS.stageSlots H Vo.bp 2 OutcV.bga core t = .ok (ch, recs, acc, t4) →
        core.slots.length = Vo.bp.geom.slots.length →
          acc.claims.a.length = nA ∧ (acc.claims.h ++ [Vo.lay.logupSumClaim]).length = nH)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (tagM : MTag) (hPm : Vo.maskVerify = maskField tagM p.S) (hl hq : ℕ) (hv : (jsoPfI hl hq p).Valid)
    {α : Type} (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (seg : StageSeg) (rest : List Op)
    (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) (rtOutcData Vo seg)) ++ rest)
    (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [rtOutcData Vo seg]))
    (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (ic : List Block.ZClaim) (t' : Tr)
    (hacc : ZK60.J.Run.jOutcVerify (liftH G) Vo seg
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok ((ios, ic), t'))
    (hsh : StageFS.SlotsShape Vo.bp.geom seg.core) (hcan : Block.CoreCanon seg.core) (lg : List (QB Lq × Dig)) :
    Block.absAt ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oH)) (hl + (2 + (4 + 2))) = some seg.core.hRoot.toList
      ∧ (RhXOk tag Lq h64 key domain hs hL (rkAt ogStage pH.rows (hl + (2 + (4 + 2)))) lg G
          ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
            ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oH)) seg.core.hOpen seg.core.hRoot →
        Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW (jsoPfI hl hq p).sqs)
          (rkAt ogStage pH.rows (hl + (2 + (4 + 2))))
          nH (fun hdr => (jsoAccO Vo hl p 0 hdr).claims.h ++ [Vo.lay.logupSumClaim])
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oH)
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBH)
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oH + (nH + pH.rows)) lg G
          (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o))) := by
  set d := rtOutcData Vo seg with hdDef
  set t0 := Tr.newKeyed (liftH G) domain key with ht0
  rw [jso_rtTr_const key domain Lq hl hq p ops G o hdr0 d rest hops hg, jsoPfI_off0]
  obtain ⟨-, -, ch, recs, accJ, accW, t4, t5, t6, hst, -, -, -, -, -, -, -, h5, -, -, h6, -, h7, -⟩ :=
    ZK60.J.Run.jOutcVerify_ok (liftH G) Vo seg _ ios ic t' hacc
  have hs := jso_outc_slots (liftH G) Vo seg t0 hdr0 ch recs accW t4 hst
  have hd1 : ∀ i, i < seg.core.slots.length → 1 ≤ (Block.slotShape Vo.bp i).2.2 :=
    fun i hi => hgeomO i (lt_of_lt_of_eq hi hsh.1)
  have hpre4 := jso_outc_pre4 (liftH G) Vo seg t0 hdr0 t4
    (rt_outcSlots_tr (liftH G) Vo seg.core _ ch recs accW t4 hs hd1)
  rw [hPm] at h5
  have ht5 := (rt_mask_tr tagM p.S (liftH G) _ _ _ t4 t5 h5).1
  have hpd : RtPartOk Lq (jIncPart p) d := by
    have h2 := hg.2.2.2
    cases h2 with
    | cons h _ => exact h
  have hl0 : hdr0.length = hl := hg.1
  obtain ⟨hcA, hcH⟩ := hcnt (liftH G) seg.core _ ch recs accW t4 hst hsh.1
  have ht6 := (pA.tr () (liftH G) seg.core.aRoot accW.claims.a seg.core.aOpen t5 t6 h6 nA hcA).1
  have hgA : seg.core.aOpen.groupVecs.length = (jIncPart p).gA := hpd.2.2.1
  have hmH : p.mH = ogStage.mI := by rw [hmH']; exact hIH.hm U tag ogStage_ok.hm
  set u := opsStps d.pre ++ mStps p.S seg.core.maskOpen ++ pcsStps p.wA p.mA seg.core.aOpen with huDef
  obtain ⟨tk, td, trem, tctr, tst⟩ := rtTr_part key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) hv G o hg
    0 (jIncPart p) d rfl rfl u
    (pcsStps p.wH p.mH seg.core.hOpen ++ pcsStps p.wX p.mX (seg.closes.headD IncV.ozk0))
    (by rw [huDef]; simp only [rtPartStps, jIncPart, hdDef, rtOutcData, List.append_assoc])
  have hul : (stpsOps u).length = (jIncPart p).oH := by
    rw [huDef, stpsOps_append, stpsOps_append, List.length_append, List.length_append, stpsOps_opsStps,
      stpsOps_mStps_length, stpsOps_pcsStps_length, hpd.1, hgA]
    simp only [RtPart.oH, RtPart.oBA, RtPart.oA, jIncPart]
    omega
  have hlen := rh_take_len key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o hg 0 u tk
  have ht6' : runOps (liftH G) t0 (stpsOps (rtPre (jsoPfI hl hq p) (hdr0, [d]) 0 ++ u)) = t6 := by
    rw [jso_stpsOps_pre0, ht6, ht5, hpre4, huDef, hwA, hmA']
    simp only [stpsOps_append, stpsOps_opsStps, runOps_append, hdDef]
  rw [jsoPfI_off0, hul] at tk td trem hlen
  rw [ht6'] at td tctr
  rw [jso_stpsOps_pre0] at tk
  rw [List.append_assoc, hmH, hwH] at td tst
  -- the reader returns the slot phase's accumulator
  have hpreq : d.pre = rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++ (StageFS.stageRootOps Vo.bp seg.core 2
      ++ Block.fullOps Vo.bp 0 seg.core.slots) := rfl
  have hread := rs_accS_trace (liftH G) Vo.bp 2 OutcV.bga seg.core (hdr0 ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest)
    t0 ch recs accW t4 hcan.1 hsh.1 hgeomO hs
  have hl2 : (hdr0 ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest).length = hl + 2 := by
    rw [List.length_append, hl0]
    rfl
  rw [hl2] at hread
  have htkp : ((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
      (hl + (jIncPart p).oH)).take (hl + (jIncPart p).pre)
      = opTrace (liftH G) t0 ((hdr0 ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest)
        ++ StageFS.stageRootOps Vo.bp seg.core 2 ++ Block.fullOps Vo.bp 0 seg.core.slots) := by
    rw [tk, huDef, stpsOps_append, stpsOps_append, stpsOps_opsStps, List.append_assoc, ← List.append_assoc hdr0,
      Block.opTrace_append,
      List.take_left' (by rw [Block.opTrace_length, List.length_append, hl0, hpd.1])]
    rw [hpreq, ht0]
    simp only [List.append_assoc]
  have hp8 : 2 + (4 + 2) < d.pre.length := rs_outcPre_len Vo seg
  -- the root's position
  have habs : Block.absAt ((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
      (hl + (jIncPart p).oH)) (hl + (2 + (4 + 2))) = some seg.core.hRoot.toList := by
    have hp1 := hpd.1
    refine rs_absAt_run _ (liftH G) t0 hdr0 (stpsOps u) hl _ _ (2 + (4 + 2)) Block.labH _ tk hl0
      (by simp only [RtPart.oH, RtPart.oBA, RtPart.oA]; omega) (by simp only [RtPart.oH, RtPart.oBA, RtPart.oA]; omega)
      ?_
    rw [huDef, stpsOps_append, stpsOps_append, stpsOps_opsStps, List.getElem?_append_left
      (by rw [List.length_append]; omega), List.getElem?_append_left hp8, hpreq]
    exact (rs_outcPre_get Vo seg.core).2.2
  refine ⟨habs, fun hx => ⟨?_⟩⟩
  have hok := pH.hok () (liftH G) seg.core.hRoot (accW.claims.h ++ [Vo.lay.logupSumClaim]) seg.core.hOpen t6 t' h7
  rw [hIH.htag, hIH.hpt, hIH.hlc'] at hok
  have hgH : seg.core.hOpen.groupVecs.length = (jIncPart p).gH := hpd.2.2.2.1
  exact
    { tA := t6
      tH := t'
      zo := seg.core.hOpen
      c := (jsoPfI hl hq p).sqAt 0 + stpsSq u
      rs := pcsStps p.wX p.mX (seg.closes.headD IncV.ozk0)
        ++ rtPartsStps ((jsoPfI hl hq p).parts.drop (0 + 1)) (([d] : List RtData).drop (0 + 1))
      prm := pH.prm
      ev := pH.ev
      cl := accW.claims.h ++ [Vo.lay.logupSumClaim]
      root := seg.core.hRoot
      hpl := hlen
      hdrop := td
      hpre := trem
      hctr := tctr
      hst := tst
      hvpos := rfl
      haB := by
        show hl + (jIncPart p).oBH = hl + (jIncPart p).oH + (nH + pH.rows + seg.core.hOpen.groupVecs.length)
        rw [hgH]
        simp only [RtPart.oBH, jIncPart]
        omega
      hlc := hIH.hlc
      hqp := by rw [pH.hqp, hIH.hQ]; rfl
      hnQ := by rw [pH.hnQ, hIH.hQ]; rfl
      hnn := by rw [pH.hnn, hIH.hN]; rfl
      hpow := by rw [pH.hnn]; exact pH.hpow
      hQ0 := ogStage_ok.hQ0
      hm := ogStage_ok.hm
      hspec := hIH.hspec
      hok := hok
      hcnt := hcH
      hrd := by
        show (rsAccS Vo.bp 2 OutcV.bga (hl + 2) (((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G
          o).take (hl + (jIncPart p).oH)).take (hl + (jIncPart p).pre))).claims.h ++ [Vo.lay.logupSumClaim]
            = accW.claims.h ++ [Vo.lay.logupSumClaim]
        rw [htkp, hread]
      hcan := hcan.2.2.2
      hcolX := hx }

/-- **STAGE OUT-C'S `M` MEETS `RhMW` ON THE PROFILE'S TRANSCRIPT, GIVEN ITS EXTRACTION** (W16R2's `rs_outc_M` on J):
`M`'s root at `hl + (2 + 3)`, its `MaskOk`, and `RhMW` (the functionals `jsoAccO` reads, `kM` of them) as soon as the
sampled columns are the extracted ones there. -/
theorem jso_outc_M (Vo : OutcV) (p : RtPart)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (hPm : Vo.maskVerify = maskField tag p.S) (kM : ℕ) (hkM : Vo.lay.nFunctionals = kM) (hl hq : ℕ)
    (hv : (jsoPfI hl hq p).Valid)
    {α : Type} (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (seg : StageSeg) (rest : List Op)
    (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) (rtOutcData Vo seg)) ++ rest)
    (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [rtOutcData Vo seg]))
    (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (ic : List Block.ZClaim) (t' : Tr)
    (hacc : ZK60.J.Run.jOutcVerify (liftH G) Vo seg
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok ((ios, ic), t'))
    (hsh : StageFS.SlotsShape Vo.bp.geom seg.core) (hcan : Block.CoreCanon seg.core) (lg : List (QB Lq × Dig)) :
    ∃ (tM tA : Tr) (fs : List Block.MaskFunctional),
      Block.absAt ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre)) (hl + (2 + 3)) = some seg.core.maskRoot.toList
      ∧ MaskOk (liftH G) tag (rootFp 9) (rootFp 12) seg.core.maskRoot p.S (fs.map toMF) (toMO seg.core.maskOpen) tM tA
      ∧ (RhXMOk tag Lq h64 key domain hs hL p.S (hl + (2 + 3)) lg G
          ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
            ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre)) tM seg.core.maskOpen →
        Nonempty (RhMW tag Lq h64 key domain hs hL (rtW (jsoPfI hl hq p).sqs) p.S kM (hl + (2 + 3))
          (fun hdr => (jsoAccO Vo hl p 0 hdr).fs ++ (jsoAccO Vo hl p 0 hdr).hostFs)
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre) lg G
          (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o))) := by
  set d := rtOutcData Vo seg with hdDef
  set t0 := Tr.newKeyed (liftH G) domain key with ht0
  rw [jso_rtTr_const key domain Lq hl hq p ops G o hdr0 d rest hops hg, jsoPfI_off0]
  obtain ⟨-, -, ch, recs, accJ, accW, t4, t5, t6, hst, -, -, -, -, -, -, hnf, h5, -, -, -, -, -, -⟩ :=
    ZK60.J.Run.jOutcVerify_ok (liftH G) Vo seg _ ios ic t' hacc
  have hs := jso_outc_slots (liftH G) Vo seg t0 hdr0 ch recs accW t4 hst
  have hd1 : ∀ i, i < seg.core.slots.length → 1 ≤ (Block.slotShape Vo.bp i).2.2 :=
    fun i hi => hgeomO i (lt_of_lt_of_eq hi hsh.1)
  have hpre4 := jso_outc_pre4 (liftH G) Vo seg t0 hdr0 t4
    (rt_outcSlots_tr (liftH G) Vo seg.core _ ch recs accW t4 hs hd1)
  rw [hPm] at h5
  have hok : MaskOk (liftH G) tag (rootFp 9) (rootFp 12) seg.core.maskRoot p.S
      ((accW.fs ++ accW.hostFs).map toMF) (toMO seg.core.maskOpen) t4 t5 := by
    rw [maskField, mapErr_ok, w16r2MCheck_ok_iff] at h5
    exact h5
  have hpd : RtPartOk Lq (jIncPart p) d := by
    have h2 := hg.2.2.2
    cases h2 with
    | cons h _ => exact h
  have hl0 : hdr0.length = hl := hg.1
  set u := opsStps d.pre with huDef
  obtain ⟨tk, td, trem, tctr, tst⟩ := rtTr_part key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) hv G o hg
    0 (jIncPart p) d rfl rfl u
    (mStps p.S seg.core.maskOpen ++ (pcsStps p.wA p.mA seg.core.aOpen ++ (pcsStps p.wH p.mH seg.core.hOpen
      ++ pcsStps p.wX p.mX (seg.closes.headD IncV.ozk0))))
    (by rw [huDef]; simp only [rtPartStps, jIncPart, hdDef, rtOutcData])
  have hul : (stpsOps u).length = (jIncPart p).pre := by
    rw [huDef, stpsOps_opsStps, hpd.1]
  have hlen := rh_take_len key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o hg 0 u tk
  have ht4' : runOps (liftH G) t0 (stpsOps (rtPre (jsoPfI hl hq p) (hdr0, [d]) 0 ++ u)) = t4 := by
    rw [jso_stpsOps_pre0, hpre4, huDef, stpsOps_opsStps, runOps_append]
  rw [jsoPfI_off0, hul] at tk td trem hlen
  rw [ht4'] at td tctr
  rw [jso_stpsOps_pre0] at tk
  rw [List.append_assoc] at td tst
  have hpreq : d.pre = rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++ (StageFS.stageRootOps Vo.bp seg.core 2
      ++ Block.fullOps Vo.bp 0 seg.core.slots) := rfl
  have hread := rs_accS_trace (liftH G) Vo.bp 2 OutcV.bga seg.core (hdr0 ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest)
    t0 ch recs accW t4 hcan.1 hsh.1 hgeomO hs
  have hl2 : (hdr0 ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest).length = hl + 2 := by
    rw [List.length_append, hl0]
    rfl
  rw [hl2] at hread
  have htkp : ((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
      (hl + (jIncPart p).pre)).take (hl + (jIncPart p).pre)
      = opTrace (liftH G) t0 ((hdr0 ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest)
        ++ StageFS.stageRootOps Vo.bp seg.core 2 ++ Block.fullOps Vo.bp 0 seg.core.slots) := by
    rw [List.take_take, Nat.min_self, tk, huDef, stpsOps_opsStps, hpreq, ht0]
    simp only [List.append_assoc]
  have hp8 : 2 + (4 + 2) < d.pre.length := rs_outcPre_len Vo seg
  have habs : Block.absAt ((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
      (hl + (jIncPart p).pre)) (hl + (2 + 3)) = some seg.core.maskRoot.toList := by
    have hp1 := hpd.1
    refine rs_absAt_run _ (liftH G) t0 hdr0 (stpsOps u) hl _ _ (2 + 3) Block.labM _ tk hl0 (by omega) (by omega) ?_
    rw [huDef, stpsOps_opsStps, hpreq]
    exact (rs_outcPre_get Vo seg.core).2.1
  refine ⟨t4, t5, accW.fs ++ accW.hostFs, habs, hok, fun hx => ⟨?_⟩⟩
  exact
    { tM := t4
      tA := t5
      mo := seg.core.maskOpen
      c := (jsoPfI hl hq p).sqAt 0 + stpsSq u
      rs := (pcsStps p.wA p.mA seg.core.aOpen ++ (pcsStps p.wH p.mH seg.core.hOpen
          ++ pcsStps p.wX p.mX (seg.closes.headD IncV.ozk0)))
        ++ rtPartsStps ((jsoPfI hl hq p).parts.drop (0 + 1)) (([d] : List RtData).drop (0 + 1))
      root := seg.core.maskRoot
      fs := accW.fs ++ accW.hostFs
      hpl := hlen
      hdrop := td
      hpre := trem
      hctr := tctr
      hst := tst
      hcan := hcan.2.1
      hok := hok
      hk := hnf.trans hkM
      hrd := by
        show (rsAccS Vo.bp 2 OutcV.bga (hl + 2) (((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G
            o).take (hl + (jIncPart p).pre)).take (hl + (jIncPart p).pre))).fs
          ++ (rsAccS Vo.bp 2 OutcV.bga (hl + 2) (((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G
            o).take (hl + (jIncPart p).pre)).take (hl + (jIncPart p).pre))).hostFs = accW.fs ++ accW.hostFs
        rw [htkp, hread]
      hcols := hx }

end Open

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): the lemmas' shared transcript premise is inhabited
(`ProfI.jso_rdok_fix` at `Lq = 64`), and OUT-C's single phase absorbs `A`'s root at `2` for every verifier and core
(`rs_outcPre_get`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises Lq := 64 ≤ Lq
  honestAccepts Lq := JsoRdOk Lq 0 0 jsoP0 (stpsOps (rtPartStps (jIncPart jsoP0) RtData.nil)) RtData.nil
    ∧ ∀ (Vo : OutcV) (core : Block.Core), (rtOutcFrame Vo.stageIndex Vo.pub.wDigest
        ++ (StageFS.stageRootOps Vo.bp core 2 ++ Block.fullOps Vo.bp 0 core.slots))[2]?
      = some (Op.absorb Block.labA core.aRoot.toList)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(64 : ℕ), (le_rfl : 64 ≤ 64), jso_rdok_fix 64 le_rfl, fun Vo core => (rs_outcPre_get Vo core).1⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AliveO
