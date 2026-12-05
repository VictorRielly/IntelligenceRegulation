/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece 4: **stage IN-C's `A`, `H`, `M` and input-endpoint
checks meet W16R2's acceptance facts (`RhOpW`, `RhMW`, `RhOpWM`) on the one-part profile's transcript, from J's own
IN-C verifier.**

W16R2 proves its stages' acceptance facts (`rs_inc_opAG`, `rs_inc_opHG`, RunStageRdHal.lean) from its run verifier's
acceptance (`RtRun.accept`). On J, IN-C is checked by `jIncVerify` (JRunStage.lean), whose acceptance gives W16R2's
slot phase, `M` check and openings with the same claims (`jIncVerify_ok`); the transcript is the one-part profile's
(`ProfI.jsoPfI`, `ProfI.jsoRdI`) on an output whose operations are the header's, then IN-C's part, then anything.

* `jso_stpsOps_pre0`, **`jso_incPre_get`**: J's IN-C single phase (J's two-absorb frame, the head, the slots) absorbs
  `A`'s root at `2`, `M`'s at `2 + 3`, `H`'s at `2 + (4 + m)`;
* `jso_rtTr_const`: the profile's transcript at the chosen-datum reader `jsoRdI` is its transcript at the constant
  reader of the true datum (so W16R2's generic `rtTr_part` applies with the TRUE segment's data);
* **`jso_inc_opA`**, **`jso_inc_opH`**: on such an output with J's IN-C accepting on the header's transcript (and the
  decoder's shape `JIncShaped`, the core canonical), the root of `A` (`H`) is absorbed at the profile's position
  `hl + 2` (`hl + (2 + (4 + m))`), and `A`'s (`H`'s, with the LogUp sum claim) `RhOpW` holds as soon as the opened
  columns are the extracted ones there (`RhXOk`), with the claims read by IN-C's accumulator reader `jsoAccI`;
* **`jso_inc_M`**: `M`'s root at `hl + (2 + 3)`, its `MaskOk`, and `RhMW` given its sampled columns' extraction
  (`RhXMOk`), the functionals those `jsoAccI` reads;
* **`jso_inc_opX`**: the input endpoint's opening (geometry `ogEp`, root read at the header's position `1` under
  `abRdIn`, W16R2's repair B) meets `RhOpWM` given its extraction at J's endpoint root (`RhXOkM`).

Added hypotheses (none carries a conclusion): `hcan` (IN-C's decoded core is canonical: the stage lane discharges it at
J's decoder, `RunRd.jcsr_canon_in`), `hcanX` (the endpoint opening's vectors canonical, `jso_inc_opX` only), `hsh` (the
decoder's shape, `JInSeg`'s guarantee), `htag`, `hkM` (`jso_inc_M`: the contract's Merkle tag and `M`'s functional
count, as W16R2's `rs_inc_M`). All others are W16R2's IN-C contract `RtInc` and the verifiers' geometry `RkPcsAt`,
as in `rs_inc_opAG`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the lemmas' shared transcript premise (`RtGood` of the header and the
part datum) is inhabited (`ProfI.jso_rdok_fix` at `Lq = 64`), and J's IN-C single phase absorbs the three roots at the
stated positions for every verifier, core and head size (`jso_incPre_get`). No probability bound is proved here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
import ZK60Formal.RunStageRdHal
import ZK60Formal.RunEpBInc
import ZK60Formal.RunOpenGeoStageX
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AliveI

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV StageGeom IncCtx incHeadDraws StageSeg)
open ZK60.J.Run (jIncPart jIncData jIncFrameOps jIncFrame_ops JIncShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. Where J's IN-C single phase absorbs its roots -/

/-- **J's IN-C single phase absorbs `A`'s root at `2`, `M`'s at `2 + 3`, `H`'s at `2 + (4 + m)`.** -/
theorem jso_incPre_get (V : IncV) (P : Block.BlockParams) (core : Block.Core) (m : ℕ) (rest : List Op) :
    (jIncFrameOps V ++ (StageFS.stageRootOps P core m ++ rest))[2]? = some (Op.absorb Block.labA core.aRoot.toList)
      ∧ (jIncFrameOps V ++ (StageFS.stageRootOps P core m ++ rest))[2 + 3]?
        = some (Op.absorb Block.labM core.maskRoot.toList)
      ∧ (jIncFrameOps V ++ (StageFS.stageRootOps P core m ++ rest))[2 + (4 + m)]?
        = some (Op.absorb Block.labH core.hRoot.toList) := by
  have h2 : (jIncFrameOps V).length = 2 := rfl
  obtain ⟨g0, g3, gH⟩ := rs_stageRoot_get P core m rest
  refine ⟨?_, ?_, ?_⟩
  · rw [rs_get_app0 _ _ 2 h2]
    exact g0
  · rw [rs_get_app _ _ 2 3 h2]
    exact g3
  · rw [rs_get_app _ _ 2 _ h2]
    exact gH

/-- The profile's steps before its part are the header's operations. -/
theorem jso_stpsOps_pre0 (hl hq : ℕ) (p : RtPart) (hdr0 : List Op) (d : RtData) (u : List Stp) :
    stpsOps (rtPre (jsoPfI hl hq p) (hdr0, [d]) 0 ++ u) = hdr0 ++ stpsOps u := by
  simp [rtPre, rtPartsStps, stpsOps_append, stpsOps_opsStps]

/-- **The profile's transcript at the chosen-datum reader is the one at the constant reader of the true datum.** -/
theorem jso_rtTr_const (key : Option Dig) (domain : List UInt8) (Lq hl hq : ℕ) (p : RtPart) {α : Type}
    (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (d : RtData) (rest : List Op)
    (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) d) ++ rest)
    (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [d])) :
    rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o
      = rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o := by
  rw [jso_rtTr_I Lq hl hq p key domain ops G o hdr0 d rest hops hg]
  have e : rtS Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) o = rtStps (jsoPfI hl hq p) (hdr0, [d]) :=
    rtS_good Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) o hg
  unfold rtTr
  rw [e, jso_rtStps_ops]

/-! ## 2. `A` and `H` -/

section Open

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) {Lq : ℕ} (h64 : 64 ≤ Lq) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **STAGE IN-C'S `A` MEETS `RhOpW` ON THE PROFILE'S TRANSCRIPT, GIVEN ITS EXTRACTION.** On an output whose operations
are the header `hdr0`, IN-C's part on the true segment's data, then anything (`RtGood` of the header and that datum),
with J's IN-C accepting on the header's transcript, `A`'s root is absorbed at `hl + 2`, and `A` (geometry `ogStage`,
its claims read by `jsoAccI`) meets `RhOpW` as soon as its opened columns are the extracted ones there. -/
theorem jso_inc_opA (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I : RtInc Lq (fun _ : Unit => Vi) (fun _ => Gs) p)
    (hIA : RkPcsAt U tag ogStage I.pA) (cx0 : IncCtx) (epRoot : Dig) (hl hq : ℕ) (hv : (jsoPfI hl hq p).Valid)
    {α : Type} (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (seg : StageSeg) (rest : List Op)
    (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg)) ++ rest)
    (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [jIncData Vi cx0 seg]))
    (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (oc : List Block.ZClaim) (t' : Tr)
    (hacc : ZK60.J.Run.jIncVerify (liftH G) Vi epRoot seg
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok ((ios, oc), t'))
    (hsh : JIncShaped Vi p seg) (hcan : Block.CoreCanon seg.core) (lg : List (QB Lq × Dig)) :
    Block.absAt ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oA)) (hl + 2) = some seg.core.aRoot.toList
      ∧ (RhXOk tag Lq h64 key domain hs hL (rkAt ogStage I.pA.rows (hl + 2)) lg G
          ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
            ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oA)) seg.core.aOpen seg.core.aRoot →
        Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW (jsoPfI hl hq p).sqs) (rkAt ogStage I.pA.rows (hl + 2))
          I.nA (fun hdr => (jsoAccI Vi hl p 0 hdr).claims.a)
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oA)
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBA)
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oA + (I.nA + I.pA.rows)) lg G
          (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o))) := by
  set d := jIncData Vi cx0 seg with hdDef
  set t0 := Tr.newKeyed (liftH G) domain key with ht0
  rw [jso_rtTr_const key domain Lq hl hq p ops G o hdr0 d rest hops hg, jsoPfI_off0]
  obtain ⟨-, -, recs, accJ, accW, t4, t5, t6, t7, hW, -, -, -, -, -, -, -, h5, -, h6, -, h7, -, h8, -⟩ :=
    ZK60.J.Run.jIncVerify_ok (liftH G) Vi epRoot seg _ ios oc t' hacc
  have hs : Vi.slots (liftH G) seg.core (ZK60.J.Run.jIncFrame (liftH G) Vi (runOps (liftH G) t0 hdr0))
      = .ok (recs, accW, t4) := hW
  have hd1 : ∀ cx i, i < seg.core.slots.length → 1 ≤ (Block.slotShape (Vi.bp cx) i).2.2 :=
    fun cx i hi => (I.hgeomL () cx i (lt_of_lt_of_eq hi hsh.1.1)).1
  have hd : ∀ cx k, k < Vi.geom.slots.length → 1 ≤ (Block.slotShape (Vi.bp cx) k).2.2 :=
    fun cx k hk => (I.hgeomL () cx k hk).1
  have ht4 := rt_incSlots_tr (liftH G) Vi seg.core _ recs accW t4 hs hd1 cx0
  have hpre4 : t4 = runOps (liftH G) (runOps (liftH G) t0 hdr0) d.pre := by
    rw [ht4, jIncFrame_ops, ← runOps_append]
    rfl
  rw [I.hPm ()] at h5
  have ht5 := (rt_mask_tr I.tag p.S (liftH G) _ _ _ t4 t5 h5).1
  have hpd : RtPartOk Lq (jIncPart p) d := by
    have h2 := hg.2.2.2
    cases h2 with
    | cons h _ => exact h
  have hl0 : hdr0.length = hl := hg.1
  have hmA : p.mA = ogStage.mI := by rw [← I.hmA]; exact hIA.hm U tag ogStage_ok.hm
  have hwA : p.wA = I.nA + I.pA.rows := I.hwA.symm
  set u := opsStps d.pre ++ mStps p.S seg.core.maskOpen with huDef
  obtain ⟨tk, td, trem, tctr, tst⟩ := rtTr_part key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) hv G o hg
    0 (jIncPart p) d rfl rfl u
    (pcsStps p.wA p.mA seg.core.aOpen ++ (pcsStps p.wH p.mH seg.core.hOpen
      ++ pcsStps p.wX p.mX (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0)))
    (by rw [huDef]; simp only [rtPartStps, jIncPart, hdDef, jIncData, List.append_assoc])
  have hul : (stpsOps u).length = (jIncPart p).oA := by
    rw [huDef, stpsOps_append, List.length_append, stpsOps_opsStps, stpsOps_mStps_length, hpd.1]
    rfl
  have hlen := rh_take_len key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o hg 0 u tk
  have ht5' : runOps (liftH G) t0 (stpsOps (rtPre (jsoPfI hl hq p) (hdr0, [d]) 0 ++ u)) = t5 := by
    rw [jso_stpsOps_pre0, ht5, hpre4, huDef]
    simp only [stpsOps_append, stpsOps_opsStps, runOps_append]
  rw [jsoPfI_off0, hul] at tk td trem hlen
  rw [ht5'] at td tctr
  rw [jso_stpsOps_pre0] at tk
  rw [List.append_assoc, hmA, hwA] at td tst
  -- the reader returns the slot phase's accumulator
  have hpreq : d.pre = jIncFrameOps Vi ++ (StageFS.stageRootOps (Vi.bp cx0) seg.core (incHeadDraws Vi.pub)
      ++ Block.fullOps (Vi.bp cx0) 0 seg.core.slots) := rfl
  have hs' : Vi.slots (liftH G) seg.core (runOps (liftH G) t0 (hdr0 ++ jIncFrameOps Vi)) = .ok (recs, accW, t4) := by
    rw [runOps_append, ← jIncFrame_ops]
    exact hs
  have hread := rs_accInc_trace (liftH G) Vi seg.core (hdr0 ++ jIncFrameOps Vi) t0 recs accW t4 cx0 hcan.1 hsh.1.1 hd
    hs'
  have hl2 : (hdr0 ++ jIncFrameOps Vi).length = hl + 2 := by
    rw [List.length_append, hl0]
    rfl
  rw [hl2] at hread
  have hle : hl + (jIncPart p).pre ≤ hl + (jIncPart p).oA := by simp only [RtPart.oA]; omega
  have htkp : ((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
      (hl + (jIncPart p).oA)).take (hl + (jIncPart p).pre)
      = opTrace (liftH G) t0 ((hdr0 ++ jIncFrameOps Vi) ++ StageFS.stageRootOps (Vi.bp cx0) seg.core
        (incHeadDraws Vi.pub) ++ Block.fullOps (Vi.bp cx0) 0 seg.core.slots) := by
    rw [tk, huDef, stpsOps_append, stpsOps_opsStps, ← List.append_assoc, Block.opTrace_append,
      List.take_left' (by rw [Block.opTrace_length, List.length_append, hl0, hpd.1])]
    rw [hpreq, ht0]
    simp only [List.append_assoc]
  -- the root's position
  have habs : Block.absAt ((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
      (hl + (jIncPart p).oA)) (hl + 2) = some seg.core.aRoot.toList := by
    refine rs_absAt_run _ (liftH G) t0 hdr0 (stpsOps u) hl _ _ 2 Block.labA _ tk hl0 (by simp only [RtPart.oA]; omega)
      (by simp only [RtPart.oA]; omega) ?_
    have hlt : 2 < d.pre.length := by
      rw [hpreq, List.length_append, List.length_append, StageFS.stageRootOps_length]
      have h2 : (jIncFrameOps Vi).length = 2 := rfl
      omega
    rw [huDef, stpsOps_append, stpsOps_opsStps, List.getElem?_append_left hlt, hpreq]
    exact (jso_incPre_get Vi (Vi.bp cx0) seg.core (incHeadDraws Vi.pub) _).1
  refine ⟨habs, fun hx => ⟨?_⟩⟩
  have hok := I.pA.hok () (liftH G) seg.core.aRoot accW.claims.a seg.core.aOpen t5 t6 h6
  rw [hIA.htag, hIA.hpt, hIA.hlc'] at hok
  have hcnt := (I.hcnt () (liftH G) seg.core _ recs accW t4 hs hsh.1.1).1
  have hgA : seg.core.aOpen.groupVecs.length = (jIncPart p).gA := hpd.2.2.1
  exact
    { tA := t5
      tH := t6
      zo := seg.core.aOpen
      c := (jsoPfI hl hq p).sqAt 0 + stpsSq u
      rs := (pcsStps p.wH p.mH seg.core.hOpen ++ pcsStps p.wX p.mX (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0))
        ++ rtPartsStps ((jsoPfI hl hq p).parts.drop (0 + 1)) (([d] : List RtData).drop (0 + 1))
      prm := I.pA.prm
      ev := I.pA.ev
      cl := accW.claims.a
      root := seg.core.aRoot
      hpl := hlen
      hdrop := td
      hpre := trem
      hctr := tctr
      hst := tst
      hvpos := rfl
      haB := by
        show hl + (jIncPart p).oBA = hl + (jIncPart p).oA + (I.nA + I.pA.rows + seg.core.aOpen.groupVecs.length)
        rw [hgA]
        have := I.hwA
        simp only [RtPart.oBA, jIncPart]
        omega
      hlc := hIA.hlc
      hqp := by rw [I.pA.hqp, hIA.hQ]; rfl
      hnQ := by rw [I.pA.hnQ, hIA.hQ]; rfl
      hnn := by rw [I.pA.hnn, hIA.hN]; rfl
      hpow := by rw [I.pA.hnn]; exact I.pA.hpow
      hQ0 := ogStage_ok.hQ0
      hm := ogStage_ok.hm
      hspec := hIA.hspec
      hok := hok
      hcnt := hcnt
      hrd := by
        show (rsAccInc Vi (hl + 2) (((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
          (hl + (jIncPart p).oA)).take (hl + (jIncPart p).pre))).claims.a = accW.claims.a
        rw [htkp, hread]
      hcan := hcan.2.2.1
      hcolX := hx }

/-- **STAGE IN-C'S `H` MEETS `RhOpW` ON THE PROFILE'S TRANSCRIPT, GIVEN ITS EXTRACTION** (`jso_inc_opA`'s twin): `H`'s
root is absorbed at `hl + (2 + (4 + m))`, `m` the head's challenges, and `H` (geometry `ogStage`, its claims those
`jsoAccI` reads followed by IN-C's LogUp sum claim, as the verifier passes them) meets `RhOpW` as soon as its opened
columns are the extracted ones there. -/
theorem jso_inc_opH (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I : RtInc Lq (fun _ : Unit => Vi) (fun _ => Gs) p)
    (hIH : RkPcsAt U tag ogStage I.pH) (cx0 : IncCtx) (epRoot : Dig) (hl hq : ℕ) (hv : (jsoPfI hl hq p).Valid)
    {α : Type} (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (seg : StageSeg) (rest : List Op)
    (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg)) ++ rest)
    (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [jIncData Vi cx0 seg]))
    (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (oc : List Block.ZClaim) (t' : Tr)
    (hacc : ZK60.J.Run.jIncVerify (liftH G) Vi epRoot seg
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok ((ios, oc), t'))
    (hsh : JIncShaped Vi p seg) (hcan : Block.CoreCanon seg.core) (lg : List (QB Lq × Dig)) :
    Block.absAt ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oH)) (hl + (2 + (4 + incHeadDraws Vi.pub))) = some seg.core.hRoot.toList
      ∧ (RhXOk tag Lq h64 key domain hs hL (rkAt ogStage I.pH.rows (hl + (2 + (4 + incHeadDraws Vi.pub)))) lg G
          ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
            ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oH)) seg.core.hOpen seg.core.hRoot →
        Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW (jsoPfI hl hq p).sqs)
          (rkAt ogStage I.pH.rows (hl + (2 + (4 + incHeadDraws Vi.pub))))
          I.nH (fun hdr => (jsoAccI Vi hl p 0 hdr).claims.h ++ [Vi.lay.logupSumClaim])
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oH)
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBH)
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oH + (I.nH + I.pH.rows)) lg G
          (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o))) := by
  set d := jIncData Vi cx0 seg with hdDef
  set t0 := Tr.newKeyed (liftH G) domain key with ht0
  rw [jso_rtTr_const key domain Lq hl hq p ops G o hdr0 d rest hops hg, jsoPfI_off0]
  obtain ⟨-, -, recs, accJ, accW, t4, t5, t6, t7, hW, -, -, -, -, -, -, -, h5, -, h6, -, h7, -, h8, -⟩ :=
    ZK60.J.Run.jIncVerify_ok (liftH G) Vi epRoot seg _ ios oc t' hacc
  have hs : Vi.slots (liftH G) seg.core (ZK60.J.Run.jIncFrame (liftH G) Vi (runOps (liftH G) t0 hdr0))
      = .ok (recs, accW, t4) := hW
  have hd1 : ∀ cx i, i < seg.core.slots.length → 1 ≤ (Block.slotShape (Vi.bp cx) i).2.2 :=
    fun cx i hi => (I.hgeomL () cx i (lt_of_lt_of_eq hi hsh.1.1)).1
  have hd : ∀ cx k, k < Vi.geom.slots.length → 1 ≤ (Block.slotShape (Vi.bp cx) k).2.2 :=
    fun cx k hk => (I.hgeomL () cx k hk).1
  have ht4 := rt_incSlots_tr (liftH G) Vi seg.core _ recs accW t4 hs hd1 cx0
  have hpre4 : t4 = runOps (liftH G) (runOps (liftH G) t0 hdr0) d.pre := by
    rw [ht4, jIncFrame_ops, ← runOps_append]
    rfl
  rw [I.hPm ()] at h5
  have ht5 := (rt_mask_tr I.tag p.S (liftH G) _ _ _ t4 t5 h5).1
  have hpd : RtPartOk Lq (jIncPart p) d := by
    have h2 := hg.2.2.2
    cases h2 with
    | cons h _ => exact h
  have hl0 : hdr0.length = hl := hg.1
  obtain ⟨hcA, hcH, -, -⟩ := I.hcnt () (liftH G) seg.core _ recs accW t4 hs hsh.1.1
  have ht6 := (I.pA.tr () (liftH G) seg.core.aRoot accW.claims.a seg.core.aOpen t5 t6 h6 I.nA hcA).1
  have hgA : seg.core.aOpen.groupVecs.length = (jIncPart p).gA := hpd.2.2.1
  have hmH : p.mH = ogStage.mI := by rw [← I.hmH]; exact hIH.hm U tag ogStage_ok.hm
  have hwA : p.wA = I.nA + I.pA.rows := I.hwA.symm
  have hmA : p.mA = I.pA.m := I.hmA.symm
  have hwH : p.wH = I.nH + I.pH.rows := I.hwH.symm
  set u := opsStps d.pre ++ mStps p.S seg.core.maskOpen ++ pcsStps p.wA p.mA seg.core.aOpen with huDef
  obtain ⟨tk, td, trem, tctr, tst⟩ := rtTr_part key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) hv G o hg
    0 (jIncPart p) d rfl rfl u
    (pcsStps p.wH p.mH seg.core.hOpen ++ pcsStps p.wX p.mX (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0))
    (by rw [huDef]; simp only [rtPartStps, jIncPart, hdDef, jIncData, List.append_assoc])
  have hul : (stpsOps u).length = (jIncPart p).oH := by
    rw [huDef, stpsOps_append, stpsOps_append, List.length_append, List.length_append, stpsOps_opsStps,
      stpsOps_mStps_length, stpsOps_pcsStps_length, hpd.1, hgA]
    simp only [RtPart.oH, RtPart.oBA, RtPart.oA, jIncPart]
    omega
  have hlen := rh_take_len key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o hg 0 u tk
  have ht6' : runOps (liftH G) t0 (stpsOps (rtPre (jsoPfI hl hq p) (hdr0, [d]) 0 ++ u)) = t6 := by
    rw [jso_stpsOps_pre0, ht6, ht5, hpre4, huDef, hwA, hmA]
    simp only [stpsOps_append, stpsOps_opsStps, runOps_append]
  rw [jsoPfI_off0, hul] at tk td trem hlen
  rw [ht6'] at td tctr
  rw [jso_stpsOps_pre0] at tk
  rw [List.append_assoc, hmH, hwH] at td tst
  -- the reader returns the slot phase's accumulator
  have hpreq : d.pre = jIncFrameOps Vi ++ (StageFS.stageRootOps (Vi.bp cx0) seg.core (incHeadDraws Vi.pub)
      ++ Block.fullOps (Vi.bp cx0) 0 seg.core.slots) := rfl
  have hs' : Vi.slots (liftH G) seg.core (runOps (liftH G) t0 (hdr0 ++ jIncFrameOps Vi)) = .ok (recs, accW, t4) := by
    rw [runOps_append, ← jIncFrame_ops]
    exact hs
  have hread := rs_accInc_trace (liftH G) Vi seg.core (hdr0 ++ jIncFrameOps Vi) t0 recs accW t4 cx0 hcan.1 hsh.1.1 hd
    hs'
  have hl2 : (hdr0 ++ jIncFrameOps Vi).length = hl + 2 := by
    rw [List.length_append, hl0]
    rfl
  rw [hl2] at hread
  have hle : hl + (jIncPart p).pre ≤ hl + (jIncPart p).oH := by
    simp only [RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have htkp : ((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
      (hl + (jIncPart p).oH)).take (hl + (jIncPart p).pre)
      = opTrace (liftH G) t0 ((hdr0 ++ jIncFrameOps Vi) ++ StageFS.stageRootOps (Vi.bp cx0) seg.core
        (incHeadDraws Vi.pub) ++ Block.fullOps (Vi.bp cx0) 0 seg.core.slots) := by
    rw [tk, huDef, stpsOps_append, stpsOps_append, stpsOps_opsStps, List.append_assoc, ← List.append_assoc hdr0,
      Block.opTrace_append,
      List.take_left' (by rw [Block.opTrace_length, List.length_append, hl0, hpd.1])]
    rw [hpreq, ht0]
    simp only [List.append_assoc]
  -- the root's position
  have habs : Block.absAt ((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
      (hl + (jIncPart p).oH)) (hl + (2 + (4 + incHeadDraws Vi.pub))) = some seg.core.hRoot.toList := by
    have hp5 : 2 + (4 + incHeadDraws Vi.pub) < (jIncPart p).pre := by
      rw [← hpd.1, hpreq, List.length_append, List.length_append, StageFS.stageRootOps_length]
      have h2 : (jIncFrameOps Vi).length = 2 := rfl
      omega
    refine rs_absAt_run _ (liftH G) t0 hdr0 (stpsOps u) hl _ _ (2 + (4 + incHeadDraws Vi.pub)) Block.labH _ tk hl0
      (by simp only [RtPart.oH, RtPart.oBA, RtPart.oA]; omega) (by simp only [RtPart.oH, RtPart.oBA, RtPart.oA]; omega)
      ?_
    have hlt : 2 + (4 + incHeadDraws Vi.pub) < d.pre.length := by
      rw [hpreq, List.length_append, List.length_append, StageFS.stageRootOps_length]
      have h2 : (jIncFrameOps Vi).length = 2 := rfl
      omega
    rw [huDef, stpsOps_append, stpsOps_append, stpsOps_opsStps, List.getElem?_append_left
      (by rw [List.length_append]; omega), List.getElem?_append_left hlt, hpreq]
    exact (jso_incPre_get Vi (Vi.bp cx0) seg.core (incHeadDraws Vi.pub) _).2.2
  refine ⟨habs, fun hx => ⟨?_⟩⟩
  have hok := I.pH.hok () (liftH G) seg.core.hRoot (accW.claims.h ++ [Vi.lay.logupSumClaim]) seg.core.hOpen t6 t7 h7
  rw [hIH.htag, hIH.hpt, hIH.hlc'] at hok
  have hgH : seg.core.hOpen.groupVecs.length = (jIncPart p).gH := hpd.2.2.2.1
  exact
    { tA := t6
      tH := t7
      zo := seg.core.hOpen
      c := (jsoPfI hl hq p).sqAt 0 + stpsSq u
      rs := pcsStps p.wX p.mX (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0)
        ++ rtPartsStps ((jsoPfI hl hq p).parts.drop (0 + 1)) (([d] : List RtData).drop (0 + 1))
      prm := I.pH.prm
      ev := I.pH.ev
      cl := accW.claims.h ++ [Vi.lay.logupSumClaim]
      root := seg.core.hRoot
      hpl := hlen
      hdrop := td
      hpre := trem
      hctr := tctr
      hst := tst
      hvpos := rfl
      haB := by
        show hl + (jIncPart p).oBH = hl + (jIncPart p).oH + (I.nH + I.pH.rows + seg.core.hOpen.groupVecs.length)
        rw [hgH]
        have := I.hwH
        simp only [RtPart.oBH, jIncPart]
        omega
      hlc := hIH.hlc
      hqp := by rw [I.pH.hqp, hIH.hQ]; rfl
      hnQ := by rw [I.pH.hnQ, hIH.hQ]; rfl
      hnn := by rw [I.pH.hnn, hIH.hN]; rfl
      hpow := by rw [I.pH.hnn]; exact I.pH.hpow
      hQ0 := ogStage_ok.hQ0
      hm := ogStage_ok.hm
      hspec := hIH.hspec
      hok := hok
      hcnt := hcH
      hrd := by
        show (rsAccInc Vi (hl + 2) (((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
          (hl + (jIncPart p).oH)).take (hl + (jIncPart p).pre))).claims.h ++ [Vi.lay.logupSumClaim]
            = accW.claims.h ++ [Vi.lay.logupSumClaim]
        rw [htkp, hread]
      hcan := hcan.2.2.2
      hcolX := hx }

/-- **STAGE IN-C'S `M` MEETS `RhMW` ON THE PROFILE'S TRANSCRIPT, GIVEN ITS EXTRACTION** (W16R2's `rs_inc_M` on J):
`M`'s root is absorbed at `hl + (2 + 3)`, its check holds (`MaskOk`) on the transcript after the single phase, and
`M` (the functionals `jsoAccI` reads, `kM` of them) meets `RhMW` as soon as the sampled columns are the extracted
ones there. -/
theorem jso_inc_M (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I : RtInc Lq (fun _ : Unit => Vi) (fun _ => Gs) p)
    (htag : I.tag = tag) (kM : ℕ) (hkM : Vi.lay.nFunctionals = kM) (cx0 : IncCtx) (epRoot : Dig) (hl hq : ℕ)
    (hv : (jsoPfI hl hq p).Valid)
    {α : Type} (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (seg : StageSeg) (rest : List Op)
    (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg)) ++ rest)
    (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [jIncData Vi cx0 seg]))
    (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (oc : List Block.ZClaim) (t' : Tr)
    (hacc : ZK60.J.Run.jIncVerify (liftH G) Vi epRoot seg
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok ((ios, oc), t'))
    (hsh : JIncShaped Vi p seg) (hcan : Block.CoreCanon seg.core) (lg : List (QB Lq × Dig)) :
    ∃ (tM tA : Tr) (fs : List Block.MaskFunctional),
      Block.absAt ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre)) (hl + (2 + 3)) = some seg.core.maskRoot.toList
      ∧ MaskOk (liftH G) tag (rootFp 9) (rootFp 12) seg.core.maskRoot p.S (fs.map toMF) (toMO seg.core.maskOpen) tM tA
      ∧ (RhXMOk tag Lq h64 key domain hs hL p.S (hl + (2 + 3)) lg G
          ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
            ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre)) tM seg.core.maskOpen →
        Nonempty (RhMW tag Lq h64 key domain hs hL (rtW (jsoPfI hl hq p).sqs) p.S kM (hl + (2 + 3))
          (fun hdr => (jsoAccI Vi hl p 0 hdr).fs ++ (jsoAccI Vi hl p 0 hdr).hostFs)
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre) lg G
          (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o))) := by
  set d := jIncData Vi cx0 seg with hdDef
  set t0 := Tr.newKeyed (liftH G) domain key with ht0
  rw [jso_rtTr_const key domain Lq hl hq p ops G o hdr0 d rest hops hg, jsoPfI_off0]
  obtain ⟨-, -, recs, accJ, accW, t4, t5, t6, t7, hW, -, -, -, -, -, -, hnf, h5, -, h6, -, h7, -, h8, -⟩ :=
    ZK60.J.Run.jIncVerify_ok (liftH G) Vi epRoot seg _ ios oc t' hacc
  have hs : Vi.slots (liftH G) seg.core (ZK60.J.Run.jIncFrame (liftH G) Vi (runOps (liftH G) t0 hdr0))
      = .ok (recs, accW, t4) := hW
  have hd1 : ∀ cx i, i < seg.core.slots.length → 1 ≤ (Block.slotShape (Vi.bp cx) i).2.2 :=
    fun cx i hi => (I.hgeomL () cx i (lt_of_lt_of_eq hi hsh.1.1)).1
  have hd : ∀ cx k, k < Vi.geom.slots.length → 1 ≤ (Block.slotShape (Vi.bp cx) k).2.2 :=
    fun cx k hk => (I.hgeomL () cx k hk).1
  have ht4 := rt_incSlots_tr (liftH G) Vi seg.core _ recs accW t4 hs hd1 cx0
  have hpre4 : t4 = runOps (liftH G) (runOps (liftH G) t0 hdr0) d.pre := by
    rw [ht4, jIncFrame_ops, ← runOps_append]
    rfl
  rw [I.hPm ()] at h5
  have hok : MaskOk (liftH G) I.tag (rootFp 9) (rootFp 12) seg.core.maskRoot p.S
      ((accW.fs ++ accW.hostFs).map toMF) (toMO seg.core.maskOpen) t4 t5 := by
    rw [maskField, mapErr_ok, w16r2MCheck_ok_iff] at h5
    exact h5
  rw [htag] at hok
  have hpd : RtPartOk Lq (jIncPart p) d := by
    have h2 := hg.2.2.2
    cases h2 with
    | cons h _ => exact h
  have hl0 : hdr0.length = hl := hg.1
  set u := opsStps d.pre with huDef
  obtain ⟨tk, td, trem, tctr, tst⟩ := rtTr_part key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) hv G o hg
    0 (jIncPart p) d rfl rfl u
    (mStps p.S seg.core.maskOpen ++ (pcsStps p.wA p.mA seg.core.aOpen ++ (pcsStps p.wH p.mH seg.core.hOpen
      ++ pcsStps p.wX p.mX (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0))))
    (by rw [huDef]; simp only [rtPartStps, jIncPart, hdDef, jIncData])
  have hul : (stpsOps u).length = (jIncPart p).pre := by
    rw [huDef, stpsOps_opsStps, hpd.1]
  have hlen := rh_take_len key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o hg 0 u tk
  have ht4' : runOps (liftH G) t0 (stpsOps (rtPre (jsoPfI hl hq p) (hdr0, [d]) 0 ++ u)) = t4 := by
    rw [jso_stpsOps_pre0, hpre4, huDef, stpsOps_opsStps, runOps_append]
  rw [jsoPfI_off0, hul] at tk td trem hlen
  rw [ht4'] at td tctr
  rw [jso_stpsOps_pre0] at tk
  rw [List.append_assoc] at td tst
  have hpreq : d.pre = jIncFrameOps Vi ++ (StageFS.stageRootOps (Vi.bp cx0) seg.core (incHeadDraws Vi.pub)
      ++ Block.fullOps (Vi.bp cx0) 0 seg.core.slots) := rfl
  have hs' : Vi.slots (liftH G) seg.core (runOps (liftH G) t0 (hdr0 ++ jIncFrameOps Vi)) = .ok (recs, accW, t4) := by
    rw [runOps_append, ← jIncFrame_ops]
    exact hs
  have hread := rs_accInc_trace (liftH G) Vi seg.core (hdr0 ++ jIncFrameOps Vi) t0 recs accW t4 cx0 hcan.1 hsh.1.1 hd
    hs'
  have hl2 : (hdr0 ++ jIncFrameOps Vi).length = hl + 2 := by
    rw [List.length_append, hl0]
    rfl
  rw [hl2] at hread
  have htkp : ((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
      (hl + (jIncPart p).pre)).take (hl + (jIncPart p).pre)
      = opTrace (liftH G) t0 ((hdr0 ++ jIncFrameOps Vi) ++ StageFS.stageRootOps (Vi.bp cx0) seg.core
        (incHeadDraws Vi.pub) ++ Block.fullOps (Vi.bp cx0) 0 seg.core.slots) := by
    rw [List.take_take, Nat.min_self, tk, huDef, stpsOps_opsStps, hpreq, ht0]
    simp only [List.append_assoc]
  have habs : Block.absAt ((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
      (hl + (jIncPart p).pre)) (hl + (2 + 3)) = some seg.core.maskRoot.toList := by
    have hp5 : 2 + 3 < (jIncPart p).pre := by
      rw [← hpd.1, hpreq, List.length_append, List.length_append, StageFS.stageRootOps_length]
      have h2 : (jIncFrameOps Vi).length = 2 := rfl
      omega
    refine rs_absAt_run _ (liftH G) t0 hdr0 (stpsOps u) hl _ _ (2 + 3) Block.labM _ tk hl0 (by omega) (by omega) ?_
    rw [huDef, stpsOps_opsStps, hpreq]
    exact (jso_incPre_get Vi (Vi.bp cx0) seg.core (incHeadDraws Vi.pub) _).2.1
  refine ⟨t4, t5, accW.fs ++ accW.hostFs, habs, hok, fun hx => ⟨?_⟩⟩
  exact
    { tM := t4
      tA := t5
      mo := seg.core.maskOpen
      c := (jsoPfI hl hq p).sqAt 0 + stpsSq u
      rs := (pcsStps p.wA p.mA seg.core.aOpen ++ (pcsStps p.wH p.mH seg.core.hOpen
          ++ pcsStps p.wX p.mX (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0)))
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
        show (rsAccInc Vi (hl + 2) (((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
            (hl + (jIncPart p).pre)).take (hl + (jIncPart p).pre))).fs
          ++ (rsAccInc Vi (hl + 2) (((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
            (hl + (jIncPart p).pre)).take (hl + (jIncPart p).pre))).hostFs = accW.fs ++ accW.hostFs
        rw [htkp, hread]
      hcols := hx }

/-- **STAGE IN-C'S CLOSING OPENING (THE INPUT ENDPOINT) MEETS `RhOpWM abRdIn` ON THE PROFILE'S TRANSCRIPT, GIVEN ITS
EXTRACTION** (W16R2's `eb_inc_opXG` on J): at the endpoint geometry `ogEp` with its root read at the header's position
`1` under `abRdIn`, the endpoint opening (its claims the `B_in` claims `jsoAccI` reads, nothing pending before IN-C)
meets `RhOpWM` as soon as its opened columns are the ones extracted there for J's endpoint root `epRoot`. -/
theorem jso_inc_opX (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I : RtInc Lq (fun _ : Unit => Vi) (fun _ => Gs) p)
    (hIX : RkPcsAt U tag ogEp I.pX) (cx0 : IncCtx) (epRoot : Dig) (hl hq : ℕ) (hv : (jsoPfI hl hq p).Valid)
    {α : Type} (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (seg : StageSeg) (rest : List Op)
    (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg)) ++ rest)
    (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [jIncData Vi cx0 seg]))
    (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (oc : List Block.ZClaim) (t' : Tr)
    (hacc : ZK60.J.Run.jIncVerify (liftH G) Vi epRoot seg
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok ((ios, oc), t'))
    (hsh : JIncShaped Vi p seg) (hcan : Block.CoreCanon seg.core) (hcanX : ∀ z ∈ seg.closes, Block.HidingCanon z)
    (lg : List (QB Lq × Dig)) :
    RhXOkM tag Lq h64 key domain hs hL abRdIn (rkAt ogEp I.pX.rows 1) lg G
        ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)) (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0)
        epRoot →
      Nonempty (RhOpWM U tag Lq h64 key domain hs hL abRdIn (rtW (jsoPfI hl hq p).sqs) (rkAt ogEp I.pX.rows 1)
        I.nIn (fun hdr => [] ++ (jsoAccI Vi hl p 0 hdr).claims.inp)
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBX)
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX + (I.nIn + I.pX.rows)) lg G
        (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o)) := by
  set d := jIncData Vi cx0 seg with hdDef
  set t0 := Tr.newKeyed (liftH G) domain key with ht0
  rw [jso_rtTr_const key domain Lq hl hq p ops G o hdr0 d rest hops hg, jsoPfI_off0]
  obtain ⟨-, -, recs, accJ, accW, t4, t5, t6, t7, hW, -, -, -, -, -, -, -, h5, -, h6, -, h7, -, h8, -⟩ :=
    ZK60.J.Run.jIncVerify_ok (liftH G) Vi epRoot seg _ ios oc t' hacc
  have hs : Vi.slots (liftH G) seg.core (ZK60.J.Run.jIncFrame (liftH G) Vi (runOps (liftH G) t0 hdr0))
      = .ok (recs, accW, t4) := hW
  have hd1 : ∀ cx i, i < seg.core.slots.length → 1 ≤ (Block.slotShape (Vi.bp cx) i).2.2 :=
    fun cx i hi => (I.hgeomL () cx i (lt_of_lt_of_eq hi hsh.1.1)).1
  have hd : ∀ cx k, k < Vi.geom.slots.length → 1 ≤ (Block.slotShape (Vi.bp cx) k).2.2 :=
    fun cx k hk => (I.hgeomL () cx k hk).1
  have ht4 := rt_incSlots_tr (liftH G) Vi seg.core _ recs accW t4 hs hd1 cx0
  have hpre4 : t4 = runOps (liftH G) (runOps (liftH G) t0 hdr0) d.pre := by
    rw [ht4, jIncFrame_ops, ← runOps_append]
    rfl
  rw [I.hPm ()] at h5
  have ht5 := (rt_mask_tr I.tag p.S (liftH G) _ _ _ t4 t5 h5).1
  have hpd : RtPartOk Lq (jIncPart p) d := by
    have h2 := hg.2.2.2
    cases h2 with
    | cons h _ => exact h
  have hl0 : hdr0.length = hl := hg.1
  obtain ⟨hcA, hcH, hcI, -⟩ := I.hcnt () (liftH G) seg.core _ recs accW t4 hs hsh.1.1
  have ht6 := (I.pA.tr () (liftH G) seg.core.aRoot accW.claims.a seg.core.aOpen t5 t6 h6 I.nA hcA).1
  have ht7 := (I.pH.tr () (liftH G) seg.core.hRoot (accW.claims.h ++ [Vi.lay.logupSumClaim])
    seg.core.hOpen t6 t7 h7 I.nH hcH).1
  have hgA : seg.core.aOpen.groupVecs.length = (jIncPart p).gA := hpd.2.2.1
  have hgH : seg.core.hOpen.groupVecs.length = (jIncPart p).gH := hpd.2.2.2.1
  have hgX : (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0).groupVecs.length = (jIncPart p).gX := hpd.2.2.2.2.1
  have hmX : p.mX = ogEp.mI := by rw [← I.hmX]; exact hIX.hm U tag ogEp_ok.hm
  have hwA : p.wA = I.nA + I.pA.rows := I.hwA.symm
  have hmA : p.mA = I.pA.m := I.hmA.symm
  have hwH : p.wH = I.nH + I.pH.rows := I.hwH.symm
  have hmH : p.mH = I.pH.m := I.hmH.symm
  have hwX : p.wX = I.nIn + I.pX.rows := I.hwX.symm
  set u := opsStps d.pre ++ mStps p.S seg.core.maskOpen ++ pcsStps p.wA p.mA seg.core.aOpen
    ++ pcsStps p.wH p.mH seg.core.hOpen with huDef
  obtain ⟨tk, td, trem, tctr, tst⟩ := rtTr_part key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) hv G o hg
    0 (jIncPart p) d rfl rfl u (pcsStps p.wX p.mX (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0))
    (by rw [huDef]; simp only [rtPartStps, jIncPart, hdDef, jIncData, List.append_assoc])
  have hul : (stpsOps u).length = (jIncPart p).oX := by
    rw [huDef, stpsOps_append, stpsOps_append, stpsOps_append, List.length_append, List.length_append,
      List.length_append, stpsOps_opsStps, stpsOps_mStps_length, stpsOps_pcsStps_length, stpsOps_pcsStps_length,
      hpd.1, hgA, hgH]
    simp only [RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA, jIncPart]
    omega
  have hle : hl + (jIncPart p).pre ≤ hl + (jIncPart p).oX := by
    simp only [RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    omega
  have hlen := rh_take_len key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o hg 0 u tk
  have ht7' : runOps (liftH G) t0 (stpsOps (rtPre (jsoPfI hl hq p) (hdr0, [d]) 0 ++ u)) = t7 := by
    rw [jso_stpsOps_pre0, ht7, ht6, ht5, hpre4, huDef, hwA, hmA, hwH, hmH]
    simp only [stpsOps_append, stpsOps_opsStps, runOps_append]
  rw [jsoPfI_off0, hul] at tk td trem hlen
  rw [ht7'] at td tctr
  rw [jso_stpsOps_pre0] at tk
  rw [hmX, hwX] at td tst
  have hpreq : d.pre = jIncFrameOps Vi ++ (StageFS.stageRootOps (Vi.bp cx0) seg.core (incHeadDraws Vi.pub)
      ++ Block.fullOps (Vi.bp cx0) 0 seg.core.slots) := rfl
  have hs' : Vi.slots (liftH G) seg.core (runOps (liftH G) t0 (hdr0 ++ jIncFrameOps Vi)) = .ok (recs, accW, t4) := by
    rw [runOps_append, ← jIncFrame_ops]
    exact hs
  have hread := rs_accInc_trace (liftH G) Vi seg.core (hdr0 ++ jIncFrameOps Vi) t0 recs accW t4 cx0 hcan.1 hsh.1.1 hd
    hs'
  have hl2 : (hdr0 ++ jIncFrameOps Vi).length = hl + 2 := by
    rw [List.length_append, hl0]
    rfl
  rw [hl2] at hread
  have htkp : ((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
      (hl + (jIncPart p).oX)).take (hl + (jIncPart p).pre)
      = opTrace (liftH G) t0 ((hdr0 ++ jIncFrameOps Vi) ++ StageFS.stageRootOps (Vi.bp cx0) seg.core
        (incHeadDraws Vi.pub) ++ Block.fullOps (Vi.bp cx0) 0 seg.core.slots) := by
    rw [tk, huDef, stpsOps_append, stpsOps_append, stpsOps_append, stpsOps_opsStps, List.append_assoc,
      List.append_assoc, ← List.append_assoc hdr0, Block.opTrace_append,
      List.take_left' (by rw [Block.opTrace_length, List.length_append, hl0, hpd.1])]
    rw [hpreq, ht0]
    simp only [List.append_assoc]
  intro hx
  have hok := I.pX.hok () (liftH G) epRoot accW.claims.inp (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0) t7 t' h8
  rw [hIX.htag, hIX.hpt, hIX.hlc'] at hok
  exact ⟨
    { tA := t7
      tH := t'
      zo := seg.closes.headD ZK60.Exec.StageV.IncV.ozk0
      c := (jsoPfI hl hq p).sqAt 0 + stpsSq u
      rs := rtPartsStps ((jsoPfI hl hq p).parts.drop (0 + 1)) (([d] : List RtData).drop (0 + 1))
      prm := I.pX.prm
      ev := I.pX.ev
      cl := accW.claims.inp
      root := epRoot
      hpl := hlen
      hdrop := td
      hpre := trem
      hctr := tctr
      hst := tst
      hvpos := rfl
      haB := by
        show hl + (jIncPart p).oBX = hl + (jIncPart p).oX
          + (I.nIn + I.pX.rows + (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0).groupVecs.length)
        rw [hgX]
        have := I.hwX
        simp only [RtPart.oBX, jIncPart]
        omega
      hlc := hIX.hlc
      hqp := by rw [I.pX.hqp, hIX.hQ]; rfl
      hnQ := by rw [I.pX.hnQ, hIX.hQ]; rfl
      hnn := by rw [I.pX.hnn, hIX.hN]; rfl
      hpow := by rw [I.pX.hnn]; exact I.pX.hpow
      hQ0 := ogEp_ok.hQ0
      hm := ogEp_ok.hm
      hspec := hIX.hspec
      hok := hok
      hcnt := hcI
      hrd := by
        show [] ++ (rsAccInc Vi (hl + 2) (((rtTr key domain Lq (jsoPfI hl hq p) (fun _ : α => (hdr0, [d])) G o).take
          (hl + (jIncPart p).oX)).take (hl + (jIncPart p).pre))).claims.inp = accW.claims.inp
        rw [htkp, hread, List.nil_append]
      hcan := og_closes_canon seg hcanX
      hcolX := hx }⟩

end Open

/-! ## 3. Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): the lemmas' shared transcript premise (`RtGood` of the header and
the part datum, through `JsoRdOk`) is inhabited at `Lq = 64` (`ProfI.jso_rdok_fix`), and J's IN-C single phase absorbs
the three roots at the stated positions for every verifier, parameters, core, head size and slots
(`jso_incPre_get`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises Lq := JsoRdOk Lq 0 0 jsoP0 (stpsOps (rtPartStps (jIncPart jsoP0) RtData.nil)) RtData.nil
  honestAccepts _ := ∀ (V : IncV) (P : Block.BlockParams) (core : Block.Core) (m : ℕ) (rest : List Op),
    (jIncFrameOps V ++ (StageFS.stageRootOps P core m ++ rest))[2]? = some (Op.absorb Block.labA core.aRoot.toList)
      ∧ (jIncFrameOps V ++ (StageFS.stageRootOps P core m ++ rest))[2 + 3]?
        = some (Op.absorb Block.labM core.maskRoot.toList)
      ∧ (jIncFrameOps V ++ (StageFS.stageRootOps P core m ++ rest))[2 + (4 + m)]?
        = some (Op.absorb Block.labH core.hRoot.toList)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(64 : ℕ), jso_rdok_fix 64 le_rfl, fun V P core m rest => jso_incPre_get V P core m rest⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AliveI
