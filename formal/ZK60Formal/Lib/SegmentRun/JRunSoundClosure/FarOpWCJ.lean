/-
Profile J (`w16b6j-dev-v1`), the extraction term's far case: **stage IN-C's input endpoint opening meets `RhOpWC` (the
acceptance facts with the CHECKED extraction) on the one-part profile's transcript.**

`StageOpen.AliveI.jso_inc_opX` gives `Nonempty (RhOpWM …)`: the witness is hidden, so a fact about its opening and
root cannot be attached. W16R2 exposes the witness (`RunEpXInc.ex_inc_opXG`); this is the same at J:

* **`jfx_inc_opXC`**: under `jso_inc_opX`'s hypotheses, `RhXOkM` and `RhXOkC` of the endpoint opening
  (`seg.closes.headD IncV.ozk0`) at J's endpoint root `epRoot` give `RhOpWC` (witness: the opening and root
  `jso_inc_opX` builds). Its proof is `jso_inc_opX`'s, with the checked fact attached to the built witness.

No new premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the shared transcript premise is inhabited
(`ProfI.jso_rdok_fix` at `Lq = 64`) and the added hypothesis `RhXOkC` is satisfiable (`jfx_xokC_nil`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.AliveI
import ZK60Formal.RunEpXOpW
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FarOpWCJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV StageGeom IncCtx incHeadDraws StageSeg)
open ZK60.J.Run (jIncPart jIncData jIncFrameOps jIncFrame_ops JIncShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AliveI
open ZK60.Circuit (gP GF)
open scoped ENNReal

section Open

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) {Lq : ℕ} (h64 : 64 ≤ Lq) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **STAGE IN-C'S INPUT ENDPOINT OPENING MEETS `RhOpWC abRdIn`** (W16R2's `ex_inc_opXG` on J; `jso_inc_opX` with the
witness exposed): under `jso_inc_opX`'s hypotheses, the opening's extraction at `epRoot` by both extractors gives
`RhOpWC` on the profile's transcript. -/
theorem jfx_inc_opXC (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I : RtInc Lq (fun _ : Unit => Vi) (fun _ => Gs) p)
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
      RhXOkC tag Lq h64 key domain hs hL abRdIn (rkAt ogEp I.pX.rows 1) lg G
        ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)) (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0)
        epRoot →
      RhOpWC U tag Lq h64 key domain hs hL abRdIn (rtW (jsoPfI hl hq p).sqs) (rkAt ogEp I.pX.rows 1)
        I.nIn (fun hdr => [] ++ (jsoAccI Vi hl p 0 hdr).claims.inp)
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBX)
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX + (I.nIn + I.pX.rows)) lg G
        (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o) := by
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
  intro hx hxc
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
      hcolX := hx }, hxc⟩

end Open

/-! ## Non-vacuity -/

/-- **The added hypothesis `RhXOkC` is satisfiable**: at an opening with no columns it holds for every reader, geometry,
log, oracle, header and root. -/
theorem jfx_xokC_nil (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 64) (g : RkGeo) (P : List (QB 64 × Dig)) (G : QB 64 → Dig)
    (hdr : List (TItem × Dig)) (root : Dig) :
    RhXOkC MTag.legacy 64 le_rfl none domain hs hL abRdIn g P G hdr ⟨[], [], []⟩ root := by
  intro _ k _ hkl
  exact absurd hkl (Nat.not_lt_zero k)

/-- The component's non-vacuity (gate convention): the shared transcript premise (`RtGood` through `JsoRdOk`) is
inhabited at `Lq = 64` (`ProfI.jso_rdok_fix`), and the added hypothesis `RhXOkC` is satisfiable (`jfx_xokC_nil`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises Lq := JsoRdOk Lq 0 0 jsoP0 (stpsOps (rtPartStps (jIncPart jsoP0) RtData.nil)) RtData.nil
  honestAccepts _ := ∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 64) (g : RkGeo) (P : List (QB 64 × Dig)) (G : QB 64 → Dig)
    (hdr : List (TItem × Dig)) (root : Dig),
    RhXOkC MTag.legacy 64 le_rfl none domain hs hL abRdIn g P G hdr ⟨[], [], []⟩ root

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(64 : ℕ), jso_rdok_fix 64 le_rfl, jfx_xokC_nil⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.FarOpWCJ
