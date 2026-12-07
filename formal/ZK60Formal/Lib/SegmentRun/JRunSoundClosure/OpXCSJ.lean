/-
Profile J v2 (D109) at the salted leaf: **IN-C's acceptance gives the endpoint opening's facts, and the far case's
cover, at S** (`FarOpWCJ.jfx_inc_opXC` and `FarCovJ.jfx_far_cover` at S).

* `RkPcsAtL` (`RkPcsAt` at `RtPcsL lr`), `RkPcsAtL.hm`; **`rcIncAtR_pX_ep`**, **`shdP_IinR_pX`**: S's input endpoint
  verifier has the endpoint geometry `ogEp` (the numbers are v1's: only the leaf changed);
* **`jfx_inc_opXCS`**: if S's IN-C (`jIncVerify` at an `RtIncL lrV2` contract) accepts the segment on the header's
  transcript and the endpoint opening's sampled columns are the checked salted extractor's (`RhXOkCS`), the opening
  meets `RhOpWS` on the profile's transcript;
* `jfxKAS`, `jfxKBS` (the two `FirstKind`s of the endpoint column test, reading `exUxS`, `exXxS`), **`jfxKAS_u126`**,
  **`jfxKBS_u126`**: the same bounds as v1, `(q + 1)·(2^16 + 2^17)/2^126` and `(q + 1)·(1 + 2^17)/2^126` (the
  probability layer reads the extractor only through the cut lemmas `exUxS_cut`, `exXxS_cut`);
* **`jfx_far_coverS`**: under IN-C's acceptance at S, the header's input root at position `1` and `RhXOkCS`, the
  checked salted extractor's matrix at the statement NOT `768`-close inside its opened columns (`¬ CloseInJS`'s body)
  makes `jfxKAS` or `jfxKBS` fire.

So the far case at S costs exactly v1's per-query terms; the extraction-failure event moves to `RhXOkCS`'s failure.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the two kinds' evaluated bounds at `q = 2^64` are below `1`; failure
fixture: the cover's closeness premise is refutable (no matrix is close inside the empty column set at radius `0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AliveSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarCovJ
import ZK60Formal.RunOpenGeoStage
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpXCSJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify Code
open ZK60.Exec.StageV (IncV StageGeom IncCtx incHeadDraws StageSeg IncPub IncGeo)
open ZK60.J.Run (jIncPart jIncData jIncFrameOps jIncFrame_ops JIncShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AliveI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AlvI (jso_rdI_good)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.AliveSJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarCovJ (jfxT)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The endpoint verifier's geometry at a leaf rule -/

section Facts

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag)

/-- **An opening verifier's numbers at a code geometry `g`, at a leaf rule** (`RkPcsAt` at `RtPcsL lr`): `g.Q` queries and pads, codewords of `2^g.h`, `log_cols g.lc`, the coset points `7·G_{2^g.h}`, a column
evaluator meeting `ColEncSpec` at the width's row form `RWL g.lc`, the run's Merkle tag. -/
structure RkPcsAtL (lr : LeafRule) {ι : Type}
    {V : ι → (HIn → Dig) → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr} (g : OGeo)
    (pc : RtPcsL lr V) : Prop where
  hQ : pc.Q = g.Q
  hN : pc.N = 2 ^ g.h
  hlc : pc.prm.logCols = g.lc
  hlc' : pc.lc = g.lc
  hpt : pc.pt = cosetPt (rootFp g.h)
  hspec : ColEncSpec U (RWL (K := K) g.lc) g.Q (cosetPt (rootFp g.h)) pc.ev
  htag : pc.tag = tag

theorem RkPcsAtL.hm {lr : LeafRule} {ι : Type}
    {V : ι → (HIn → Dig) → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr} {g : OGeo}
    {pc : RtPcsL lr V} (h : RkPcsAtL U tag lr g pc) (hm : (g.Q + 3) / 4 = g.mI) : pc.m = g.mI := by
  rw [← pc.hm, h.hQ, hm]

/-- **S's input endpoint verifier has the endpoint geometry** (`rcIncAt_pX_ep` at `rcIncAtR lf`: the fields are v1's). -/
theorem rcIncAtR_pX_ep {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (lf : LeafRule) (pub : IncPub) (geo : IncGeo)
    (blk ed : Block.Dim) (lr q total : ℕ) (hq : 0 < q) (heq : 0 < 256) (h15 : 2 ^ pub.lt + q ≤ 2 ^ 15)
    (he15 : 2 ^ pub.epLogN + 256 ≤ 2 ^ 15) (hep : pub.epLogN = 8) :
    RkPcsAtL U tag lf ogEp
      (rcIncAtR (Hdr := Hdr) lf Lq hL20 tag pub geo blk ed lr 3 q 256 total hq heq h15 he15).pX := by
  have h := rcIncAt_pX_ep (Hdr := Hdr) U tag Lq hL20 pub geo blk ed lr q total hq heq h15 he15 hep
  exact ⟨h.hQ, h.hN, h.hlc, h.hlc', h.hpt, h.hspec, h.htag⟩

/-- **At S's IN-C contract** (`shdP_IinR`). -/
theorem shdP_IinR_pX {Hdr : Type} (lf : LeafRule) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (embDigest : Dig)
    (embFold : List Fp2 → List Fp2) (bInRow : ℕ) :
    RkPcsAtL U tag lf ogEp (shdP_IinR (Hdr := Hdr) lf Lq hL20 tag Rp embDigest embFold bInRow).pX :=
  rcIncAtR_pX_ep (Hdr := Hdr) U tag Lq hL20 lf (shdP_incPub Rp embDigest embFold) (shdP_incGeo bInRow) shdP_stgDim
    shdP_epDim 2 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
    (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num) rfl

end Facts

/-! ## 2. IN-C's acceptance at S gives `RhOpWS` -/

section Open

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) {Lq : ℕ} (h64 : 64 ≤ Lq) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **AT S, STAGE IN-C'S INPUT ENDPOINT OPENING MEETS `RhOpWS`** (`jfx_inc_opXC` at an `RtIncL lrV2` contract): under
`jso_inc_opX`'s hypotheses, if the opening's sampled columns that verify under the v2 leaf are the checked salted
extractor's at `epRoot` (`RhXOkCS`), the opening meets `RhOpWS` on the profile's transcript. -/
theorem jfx_inc_opXCS (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I : RtIncL lrV2 Lq (fun _ : Unit => Vi) (fun _ => Gs) p)
    (hIX : RkPcsAtL U tag lrV2 ogEp I.pX) (Rr : ℕ) (hRr : I.pX.rows = Rr)
    (hr : 32 + 8 * Rr ≤ Lq) (cx0 : IncCtx) (epRoot : Dig) (hl hq : ℕ) (hv : (jsoPfI hl hq p).Valid)
    {α : Type} (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (seg : StageSeg) (rest : List Op)
    (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg)) ++ rest)
    (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [jIncData Vi cx0 seg]))
    (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (oc : List Block.ZClaim) (t' : Tr)
    (hacc : ZK60.J.Run.jIncVerify (liftH G) Vi epRoot seg
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok ((ios, oc), t'))
    (hsh : JIncShaped Vi p seg) (hcan : Block.CoreCanon seg.core) (hcanX : ∀ z ∈ seg.closes, Block.HidingCanon z)
    (lg : List (QB Lq × Dig)) :
    RhXOkCS tag Lq h64 key domain hs hL abRdIn (rkAt ogEp Rr 1) hr lg G
        ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)) (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0)
        epRoot →
      Nonempty (RhOpWS U tag Lq h64 key domain hs hL abRdIn (rtW (jsoPfI hl hq p).sqs) (rkAt ogEp Rr 1) hr
        I.nIn (fun hdr => [] ++ (jsoAccI Vi hl p 0 hdr).claims.inp)
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBX)
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX + (I.nIn + I.pX.rows)) lg G
        (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o)) := by
  subst hRr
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
  have ht5 := (rt_mask_trR lrV2 I.tag p.S (liftH G) _ _ _ t4 t5 h5).1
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
      hcolX := hx (og_closes_canon seg hcanX) }⟩

end Open

/-! ## 3. The endpoint column test's kinds at S -/

section Kinds

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (hL64 : Lq < 2 ^ 64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq) (hr : 32 + 8 * 6 ≤ Lq)
  (hl hq : ℕ) (p : RtPart) (hv : (jsoPfI hl hq p).Valid) {α : Type} (ops : α → List Op) (nC : ℕ)

/-- **The test's first-half kind** (`xRunA` on the profile's chain, checked extractor at header position `1`). -/
noncomputable def jfxKAS : FirstKind Lq α :=
  xRunA (rtRC2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv) (jfxT U hbij hl hq p nC)
    (fun P hdr => exUxS (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 hr (N := 2 ^ 11) P hdr)
    (fun P hdr => exXxS tag Lq h64 key domain hs hL abRdIn 11 1 6 hr (N := 2 ^ 11) P hdr)
    (rtRCx_hw key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv _
      (rt_hwin_hdr (jsoPfI hl hq p)).1)
    (exUxS_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) hr)
    (exXxS_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) hr)

/-- **The test's second-half kind** (`xRunB`). -/
noncomputable def jfxKBS : FirstKind Lq α :=
  xRunB (rtRC2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv) (jfxT U hbij hl hq p nC)
    (fun P hdr => exUxS (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 hr (N := 2 ^ 11) P hdr)
    (fun P hdr => exXxS tag Lq h64 key domain hs hL abRdIn 11 1 6 hr (N := 2 ^ 11) P hdr)
    (rtRCx_hw key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv _
      (rt_hwin_hdr (jsoPfI hl hq p)).2)
    (exUxS_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) hr)
    (exXxS_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) hr)

/-- **The first-half kind is rare**: `≤ (q + 1)·(2^16 + 2^17)/2^126`. -/
theorem jfxKAS_u126 (hK : Fintype.card K = gP ^ 2) (hnC : nC + 6 ≤ 2 ^ 61) (q : ℕ) (hq102 : q + 1 ≤ 2 ^ 102)
    (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH ((jfxKAS U hbij tag Lq h64 hL64 key domain hs hL hr hl hq p hv ops nC).Ev A) ≤ u126 q (2 ^ 16 + 2 ^ 17) := by
  have hnums := ebT_nums U hbij 6 nC ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)
    ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBX) (eb_ab_le (jsoPfI hl hq p) 0)
  have hw0 : (jfxT U hbij hl hq p nC).w0 ≤ 2 ^ 61 := hnC
  have hlin := (xRunA_lin (rtRC2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)
    (jfxT U hbij hl hq p nC)
    (fun P hdr => exUxS (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 hr (N := 2 ^ 11) P hdr)
    (fun P hdr => exXxS tag Lq h64 key domain hs hL abRdIn 11 1 6 hr (N := 2 ^ 11) P hdr)
    (rtRCx_hw key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv _
      (rt_hwin_hdr (jsoPfI hl hq p)).1)
    (exUxS_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) hr)
    (exXxS_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) hr)
    q 110 (by norm_num)
    ((jfxT U hbij hl hq p nC).εA_ep110 gP (by show gP ≤ 2 ^ 64; unfold gP; norm_num)
      (by show 2 ^ 64 - 2 ^ 32 ≤ gP; unfold gP; norm_num) hK hw0 hnums.2.2.2.1)).trans_eq
    (by norm_num : u126 q (1 * 2 ^ (126 - 110)) = u126 q (2 ^ 16))
  exact (FirstKind.prob_le _ q A hA).trans
    (FirstKind.bnd_le_u126 _ q (2 ^ 16) hq102
      (le_of_eq (rtRC2_ℓ key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)) hlin)

/-- **The second-half kind is rare**: `≤ (q + 1)·(1 + 2^17)/2^126`. -/
theorem jfxKBS_u126 (q : ℕ) (hq102 : q + 1 ≤ 2 ^ 102) (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH ((jfxKBS U hbij tag Lq h64 hL64 key domain hs hL hr hl hq p hv ops nC).Ev A) ≤ u126 q (1 + 2 ^ 17) := by
  have hnums := ebT_nums U hbij 6 nC ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)
    ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBX) (eb_ab_le (jsoPfI hl hq p) 0)
  have hlin := (xRunB_lin (rtRC2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)
    (jfxT U hbij hl hq p nC)
    (fun P hdr => exUxS (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 hr (N := 2 ^ 11) P hdr)
    (fun P hdr => exXxS tag Lq h64 key domain hs hL abRdIn 11 1 6 hr (N := 2 ^ 11) P hdr)
    (rtRCx_hw key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv _
      (rt_hwin_hdr (jsoPfI hl hq p)).2)
    (exUxS_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) hr)
    (exXxS_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) hr)
    q 126 (by norm_num)
    ((jfxT U hbij hl hq p nC).εB_ep hnums.1 hnums.2.1 hnums.2.2.1).2).trans_eq
    (by norm_num : u126 q (1 * 2 ^ (126 - 126)) = u126 q 1)
  exact (FirstKind.prob_le _ q A hA).trans
    (FirstKind.bnd_le_u126 _ q 1 hq102
      (le_of_eq (rtRC2_ℓ key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)) hlin)

end Kinds

/-! ## 4. The far case's cover at S -/

section Cover

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (hL64 : Lq < 2 ^ 64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

include hU in
/-- **THE FAR CASE'S COVER AT S**: at a stage prover `A` whose operations are a header, S's IN-C part on an accepted
segment's data, then anything, with the header showing the statement's input root at position `1` and the endpoint
opening's sampled columns the checked salted extractor's at that root on `A`'s log (`RhXOkCS`), the checked salted
extractor's matrix at the statement NOT `768`-close inside its opened columns makes `jfxKAS` or `jfxKBS` fire. -/
theorem jfx_far_coverS {Hdr : Type} (Vi : IncV) (Gs : StageGeom) (p : RtPart)
    (I : RtIncL lrV2 Lq (fun _ : Unit => Vi) (fun _ => Gs) p) (hIX : RkPcsAtL U tag lrV2 ogEp I.pX) (hRr : I.pX.rows = 6)
    (hr6 : 32 + 8 * 6 ≤ Lq)
    (cx0 : IncCtx) (s : ClsStmt Hdr) (hl hq : ℕ) (hv : (jsoPfI hl hq p).Valid) {α : Type} (ops : α → List Op)
    (A : OC (QB Lq) Dig α) (G : QB Lq → Dig) (hdr0 : List Op) (seg : StageSeg) (rest : List Op)
    (hops : ops (A.run G) = hdr0 ++ stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg)) ++ rest)
    (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [jIncData Vi cx0 seg]))
    (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (oc : List Block.ZClaim) (t' : Tr)
    (hacc : ZK60.J.Run.jIncVerify (liftH G) Vi s.inRoot seg
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok ((ios, oc), t'))
    (hsh : JIncShaped Vi p seg) (hcan : Block.CoreCanon seg.core) (hcanX : ∀ z ∈ seg.closes, Block.HidingCanon z)
    (hRd : (Block.absAt ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G (A.run G)).take
      ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)) 1).bind abRdIn = some s.inRoot)
    (hxC : RhXOkCS tag Lq h64 key domain hs hL abRdIn (rkAt ogEp 6 1) hr6 (A.runLog G).2 G
        ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G (A.run G)).take
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)) (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0)
        s.inRoot)
    (hnc : ¬ CloseIn (LinearMap.range (encLin (Q := 256) epPts epForm)) 768
      (exX (epxOpsS tag Lq h64 key domain hs hL abRdIn 11 6 hr6 (N := 2 ^ 11) (A.runLog G).2 s))
      (exU (epxOpsS tag Lq h64 key domain hs hL abRdIn 11 6 hr6 (N := 2 ^ 11) (A.runLog G).2 s))) :
    (jfxKAS U hbij tag Lq h64 hL64 key domain hs hL hr6 hl hq p hv ops I.nIn).Ev A G
      ∨ (jfxKBS U hbij tag Lq h64 hL64 key domain hs hL hr6 hl hq p hv ops I.nIn).Ev A G := by
  have hgood : RtGood Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops (A.run G)) :=
    jso_rdI_good Lq hl hq p ops (A.run G) hdr0 (jIncData Vi cx0 seg) rest hops hg
  obtain ⟨hA1, hB0, hB1⟩ := rtTr_winX key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hv G (A.run G) hgood 0
    (by rw [jsoPfI_length]; omega)
  obtain ⟨hwc⟩ := jfx_inc_opXCS U tag h64 key domain hs hL Vi Gs p I hIX 6 hRr hr6 cx0 s.inRoot hl hq hv ops G (A.run G) hdr0
    seg rest hops hg ios oc t' hacc hsh hcan hcanX (A.runLog G).2 hxC
  have hBal := ex_xB_aliveS U hU hbij tag Lq h64 key domain hs hL abRdIn (rtW (jsoPfI hl hq p).sqs) 6 I.nIn 1 hr6 _
    ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX) ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBX)
    _ (A.runLog G).2 G (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G (A.run G)) hwc
    (eb_ab_le (jsoPfI hl hq p) 0)
  have hH_eq : epxHS tag Lq h64 key domain hs hL abRdIn 11 1 6 hr6 (N := 2 ^ 11) (A.runLog G).2
        ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G (A.run G)).take
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX))
      = epxOpsS tag Lq h64 key domain hs hL abRdIn 11 6 hr6 (N := 2 ^ 11) (A.runLog G).2 s :=
    epxHS_at_root tag Lq h64 key domain hs hL abRdIn 11 1 6 hr6 (A.runLog G).2 _ s.inRoot hRd
  have hXr : exXxS tag Lq h64 key domain hs hL abRdIn 11 1 6 hr6 (N := 2 ^ 11) (A.runLog G).2
        ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G (A.run G)).take
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX))
      = exX (epxOpsS tag Lq h64 key domain hs hL abRdIn 11 6 hr6 (N := 2 ^ 11) (A.runLog G).2 s) := by
    unfold exXxS
    rw [hH_eq]
  have hUr : exUxS (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 hr6 (N := 2 ^ 11) (A.runLog G).2
        ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G (A.run G)).take
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX))
      = fun i j => algebraMap GF K
          (exU (epxOpsS tag Lq h64 key domain hs hL abRdIn 11 6 hr6 (N := 2 ^ 11) (A.runLog G).2 s) i j) := by
    unfold exUxS
    rw [hH_eq]
  have hev := xlink_of_read epPts epForm (rowFormK8 K) (rowFormK8_ext_ep K) (jfxT U hbij hl hq p I.nIn) eb_enc_ep 768
    rfl (rtRC2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv).W
    (fun P hdr => exUxS (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 hr6 (N := 2 ^ 11) P hdr)
    (fun P hdr => exXxS tag Lq h64 key domain hs hL abRdIn 11 1 6 hr6 (N := 2 ^ 11) P hdr)
    (A.runLog G).2 (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G (A.run G))
    (epxOpsS tag Lq h64 key domain hs hL abRdIn 11 6 hr6 (N := 2 ^ 11) (A.runLog G).2 s) hXr hUr hA1 hB0 hB1 hBal hnc
  exact xRun_cover (rtRC2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)
    (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops))
    (rtRC2_chain key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv) (jfxT U hbij hl hq p I.nIn)
    (fun P hdr => exUxS (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 hr6 (N := 2 ^ 11) P hdr)
    (fun P hdr => exXxS tag Lq h64 key domain hs hL abRdIn 11 1 6 hr6 (N := 2 ^ 11) P hdr)
    (rtRCx_hw key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv _
      (rt_hwin_hdr (jsoPfI hl hq p)).1)
    (rtRCx_hw key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv _
      (rt_hwin_hdr (jsoPfI hl hq p)).2)
    (exUxS_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) hr6)
    (exXxS_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) hr6)
    A G hev

end Cover

/-! ## Non-vacuity -/

/-- The two kinds' bounds evaluated at `q = 2^64` are below `1`; failure fixture: the cover's closeness premise is
refutable (no matrix over one column is close inside the empty column set at radius `0`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 1 → Fin 1 → ℚ
  premises f := ¬ CloseIn (⊤ : Submodule ℚ (Fin 1 → ℚ)) 0 (∅ : Finset (Fin 1)) f
  honestAccepts _ := u126 (2 ^ 64) (2 ^ 16 + 2 ^ 17) < 1 ∧ u126 (2 ^ 64) (1 + 2 ^ 17) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
  · rintro ⟨S, hS, hcard, -⟩
    have h0 : S = ∅ := Finset.subset_empty.mp hS
    rw [h0] at hcard
    simp at hcard
  · exact ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds.jso_u126_lt_one _ (by norm_num)
  · exact ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds.jso_u126_lt_one _ (by norm_num)

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpXCSJ
