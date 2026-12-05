/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, remaining-work item 1 (profile J, `w16b6j-dev-v1`): **IN-C's endpoint
term `hIn` bounded at the four-cut chain**, with IN-C's opening facts a NAMED per-stage probability premise
(`OpenEv.JcsOpenBndIn … εInOpen`, ruling 2026-12-05T04:26:30Z). The twin of `ComposeO`.

The event is `hIn`'s at the four-cut chain without its census conjunct (a larger event), with the input commitment's
closeness `CloseIn` at the common log as a conjunct (ruling (c); the endpoint variant takes it as a named premise for
every oracle): J's run accepts, `CloseIn` at `jcLg4`, the stages' IO half on J's view holds at the common log
(`JStageIOV` at `Lg := jcLg4`, `ev := jcsEv`, any endpoint functional `epX`), and IN-C's relation is refused at J's
matrix `jcX4` (token words decoded at `jcLg4`). Its probability is at most
`εInOpen + slot bound (RunSl) + define-draw bound + LogUp bound (RunFSJ)`, at IN-C's prover, block `0`'s
`A0 := jcProver Adv (jcRep … 0)` (operations `o.1.1`, header length `|hdr| + 4`), any query budget `q` at least `A0`'s
and any operation count `ℓ` at least `A0`'s.

The event inclusion, pointwise in the oracle (IN-C's transcript `τ` of `A0`, its log `(A0.runLog G).2`):
* IN-C's opening facts fail → `jcsOpenEvIn` (the named premise; `CloseIn` moved to the prover's log by
  `RunPv.jcsp_close_ext`);
* else `StgTrueAtC` (`PerInC.jcspi_inc_trueAtC`: the census's `B_in` half from `JStageIOV`, moved from `jcLg4` to the
  prover's log, `jcsci_hout`; the trace reading and its slot loop at the census's records, `jcsci_inc_rdW`) and
  `StgTermAtV` (`jcspi_inc_termAt`); a slot failing at its start → the slot event; else `StgSlotStartAt` and
  `StgDefAtV` (`jcspi_inc_defAt`);
* IN-C's doom at `jcsfF0` (`RunPv.jcsp_inc_doom_pv`, `RunDoom.jcsf_doom2`): a doomed define draw at some reading → the
  define-draw event; otherwise every define state is alive at every reading, so SIC_QZC's and SIC_TZC's conclusions hold
  there (`jcsci_inc_qtAt`: `InCSat.jcsi_inc_qt` with `hz1`/`hz2` from `PerInC.jcspi_inc_zero`), and with the two sum
  facts (`jcsci_inc_sum`: `IncSum` from the `H` opening's LogUp sum claim, `JcsOpenOk`'s `lsc` conjunct, by
  `shd_incSum_of_lsc`; the zero-sum row from slot `3`'s define polynomial by `ssh_defAll` and `jcsci_zs_of_phi`),
  `StgLkAtV` (`PerInC.jcspi_inc_lkAt`) → the LogUp event.

**Is J's `Vi` W16R2's `shdP_incV`?** No: J's IN-C verifier is a parameter of the run (`jRtInst`'s `Vi : IncV`, with
`RtInc` and numeric instance facts), so W16R2's `shd_zs_of_phi` (stated at `shdP_incV`) does not apply directly. It is
ported generically here (`jcsci_zs_of_phi`: any `Vi` with `Vi.geo.bLogN = 14` and `Vi.pub.lt = 12`, the same proof).

Declarations: `jcsci_zs_of_phi`, `jcsci_inc_rdW`, `jcsci_hout`, `jcsci_vwLoc_FstIC`, `jcsci_inc_sum`,
`jcsci_inc_qtAt`, **`jcsci_inc_bound`**, `jcsci_lead_lt_one`. New instance facts against `RunPv.jcsp_inc_bound`:
`Vi.pub.lt = 12` (`hlt12`), `3 < P0.geom.slots.length` (`h3`, replaces `hsl`), the slot sizes `hN`/`hN64`, slot degrees
`< p` and `≤ dmax` (`hdeg`), the slot widths within `L` (`hgeomLI`). Named premises: `hopen`, `hcanT`, `hn0`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the slot event's and the LogUp event's doom conjuncts have members at
concrete instances (`RunSl.jcsf_sl_doom_fix`, `RunFS.jcsf_lk_doom_fix`), and the three leading terms of the bound at
`q + ℓ + 1 = 2^64`, `dmax = 2^10`, define-draw numerator `2^64·2^10`, LogUp numerator `2^64·2^19 + 15·2^19` sum below
`1` (`jcsci_lead_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.PerInC
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS
import ZK60Formal.RunStgShieldIncZS
import ZK60Formal.Lib.NonVacuity
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeI

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End (jcX4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim endpointClaim_spec endpointClaim_loc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_ΛI jcsiLay jcsi_inc_qt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InC (jcsi_ioDeg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_preOps0 jcsr_bind_fit jcsr_hX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv (jcsPvLog jcsp_jcXr jcsp_log jcsp_fit0 jcsp_close_ext
  jcsp_inc_doom_pv jcsp_stage_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSJ (jcsf_inc_defs_bound jcsf_inc_lk_bound)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunDoom (jcsfF0 jcsf_doom2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl (jcsf_sl_bound jcsf_slotStart_of)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerInC (jcspi_inc_trueAtC jcspi_inc_defAt jcspi_inc_termAt
  jcspi_inc_zero jcspi_inc_lkAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenInOk jcsOpenEvIn JcsOpenBndIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeO (jcsc_prH_four)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4 (JcBlkRepH jcRep_runH)
open Code
open scoped ENNReal

/-! ## 1. SIC_ZS's zero sum at any IN-C verifier of the registered numbers -/

section ZS

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) {Lq : ℕ} (h64 : 64 ≤ Lq)

/-- **SIC_ZS: SLOT `3`'S DEFINE POLYNOMIAL `0` IS `Σ u = 0`, AT ANY IN-C VERIFIER** with `bLogN = 14` and `lt = 12`
(W16R2's `shd_zs_of_phi`, stated there at `shdP_incV`; the same proof at a generic `Vi`). -/
theorem jcsci_zs_of_phi (hU : U ^ 2 = algebraMap GF K 7) (P0 : Block.BlockParams) (Vi : IncV) (cx : IncCtx)
    (hP : StgSame P0 (Vi.bp cx)) (hGb : Vi.geo.bLogN = 14) (hlt12 : Vi.pub.lt = 12)
    (hlcl : (Vi.bp cx).logCols ≤ ogStage.lc) (hlc : 0 < (Vi.bp cx).logCols)
    (elog : ℕ → ℕ) (rA rH iA iH : ℕ) (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (v : StgVw Lq)
    (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2)) (hhd : hd.length = 3) (w : List Fp2)
    (hΦ : stgΦBC U hbij P0 (Vi.bp cx) elog
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO v) bga hd 3 w = 0) :
    ∑ j, (shdIncHd U tag h64 Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH v).2.2 j = 0 := by
  have hsh : Block.slotShape (Vi.bp cx) 3 = (12, 1, 2) := by
    show (Vi.pub.lt, 1, 2) = (12, 1, 2)
    rw [hlt12]
  have hN : stgN P0 3 = 12 + 1 := by
    unfold stgN; rw [stg_slotShape hP, hsh]
  have hlt : (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0 = 12 := by
    show Vi.pub.lt = 12
    exact hlt12
  have hdef := incDefZS_ok Vi.pub Vi.geo
  have hdef' : (Vi.bp cx).define 3 ⟨bga.1, bga.2.1, bga.2.2, hd⟩ w
      = .ok ⟨[.pub (List.replicate (2 ^ (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0) Fp2.one),
        .priv ⟨.h, [(((incLay Vi.pub Vi.geo.bLogN).hOff incH_U).1, Fp2.one),
          (((incLay Vi.pub Vi.geo.bLogN).hOff incH_U).2, Block.fp2U)],
          (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0, rhoC 0 ((incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0),
          (incLay Vi.pub Vi.geo.bLogN).hMaskBase + 2 * ((incLay Vi.pub Vi.geo.bLogN).prefixH 3 + 0), 0⟩],
        (fun v => (vg v 0).mul (vg v 1)), []⟩ := hdef
  have hIOd : StgCsIODeg U hbij (elog 3) (fun _ => False) csIO := by
    intro _ _ _ _ _ _ _ _ _ hp
    exact hp.elim
  have hev := stgΦBC_sa_evalT U hbij hU tag h64 P0 (Vi.bp cx) elog hP ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
    iA iH (fun _ => False) csIO v hlcl bga hd 3 12 1 2 hIOd hhd rfl hsh w _ _ hdef'
    (fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact tabPrivOK_pub _ _
      · exact tabPrivOK_h_rho _ _ _ _ _)
    (fun t ht pt s he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> cases he)
    (fun f => f 0 * f 1)
    (fun vals _ => by
      show ((vg vals 0).mul (vg vals 1)).toK U = _
      rw [Fp2.toK_mul U hU, vg_toK_map, vg_toK_map])
    (fun g hg => IndDegLE.mul (hg 0) (hg 1))
  have hfit : tabsFit 12 [.pub (List.replicate (2 ^ (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0) Fp2.one),
      .priv ⟨.h, [(((incLay Vi.pub Vi.geo.bLogN).hOff incH_U).1, Fp2.one),
        (((incLay Vi.pub Vi.geo.bLogN).hOff incH_U).2, Block.fp2U)],
        (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0, rhoC 0 ((incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0),
        (incLay Vi.pub Vi.geo.bLogN).hMaskBase + 2 * ((incLay Vi.pub Vi.geo.bLogN).prefixH 3 + 0), 0⟩] := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · show (List.replicate (2 ^ (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0) Fp2.one).length = 2 ^ 12
      rw [List.length_replicate, hlt]
    · trivial
  rw [ite_eq_left hfit] at hev
  rw [hev] at hΦ
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at hΦ
  have hNlt : 12 < stgN P0 3 := by rw [hN]; omega
  rw [cube_sel_split 12 hN _ (fun w hw => by
    have hz : stgTabK U hbij (StageV.atLog (Vi.bp cx) (elog 3))
        (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO v) 12 1
        (fun i => (bit (w i) : K))
        (.pub (List.replicate (2 ^ (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0) Fp2.one)) = 0 := by
      unfold stgTabK stgTabW
      dsimp only
      rw [ite_eq_left (by rw [List.length_replicate, hlt]), selK_ext1 12 hN w hw, zero_mul]
    rw [hz, zero_mul])] at hΦ
  rw [← hΦ]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hrep : (List.replicate (2 ^ (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0) Fp2.one).getD (msbIndex 12 b)
      Fp2.zero = Fp2.one := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, hlt]
    simp only [show msbIndex 12 b < 2 ^ 12 from msbIndex_lt 12 b, ↓reduceIte, Option.getD_some]
  rw [stgTabK_pub_cptS U hbij _ _ 12 b hN _ (by rw [List.length_replicate, hlt]), hrep, Fp2.toK_one, one_mul]
  symm
  refine (stgTabK_priv_cptS U hbij hU _ _ rH ogStage.lc ogStage.Q
    (stgIOX tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rH iH v) (by decide) 12 b hN _ (by intro _; rfl)
    (by exact List.cons_ne_nil _ _)
    (by show 0 < (incLay Vi.pub Vi.geo.bLogN).hLog.getD incH_U 0; rw [hlt]; omega) (by simp [rhoC]) (by exact hlc)
    (by intro c hc w' hw; simp [rhoC] at hc; obtain ⟨_, _, rfl⟩ := hc; cases hw)).trans ?_
  rw [privZ_eq_planeZ U _ _ _ _ 12 b hNlt _
    [(((incLay Vi.pub 14).hOff incH_U).1, Fp2.one), (((incLay Vi.pub 14).hOff incH_U).2, Block.fp2U)] .h
    (by rw [hGb]) hlt rfl]
  rfl

end ZS

/-! ## 2. The trace reading at the census's records, and the census's `B_in` half on the prover's log -/

section Rd

variable {L : ℕ} {SrcC FP Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}

/-- **IN-C'S READING ON J'S RUN AT A GIVEN SLOT LOOP** (`RunRd.jcsr_inc_rd` with the witnesses explicit): if IN-C's slot
loop at J's frame accepts with records `recs` (the census's form, `JStageIOV`), the transcript of J's operations up to
IN-C's end followed by any tail within `L` bytes is a reading of IN-C at the head's challenges and those records, and the
loop holds at the reading's header. -/
theorem jcsci_inc_rdW (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G)
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (recs : List Block.SlotRec) (accW : Block.Acc) (t4 : Tr)
    (hW : stSlotsLoop (liftH G) (Vi.bp (incCtx Vi.pub (Vi.headCh (liftH G) T.inSeg.1.core
        (jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0))).1)) (incElog Vi.pub Vi.geo.bLogN)
        Fp2.zero Fp2.zero Fp2.zero [] 0 T.inSeg.1.core.slots {} (Vi.slotT (liftH G) T.inSeg.1.core
        (jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0))) = .ok (recs, accW, t4)) :
    StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) (incHeadDraws Vi.pub) (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T 0 ++ rest))
        (Rt.bindPre T ++ jIncFrameOps Vi) T.inSeg.1.core
        (Vi.headCh (liftH G) T.inSeg.1.core (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
          (Rt.bindPre T ++ jIncFrameOps Vi))).1 recs
      ∧ stSlotsLoop (liftH G) (Vi.bp (incCtx Vi.pub (Vi.headCh (liftH G) T.inSeg.1.core
          (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T ++ jIncFrameOps Vi))).1))
          (incElog Vi.pub Vi.geo.bLogN) Fp2.zero Fp2.zero Fp2.zero [] 0 T.inSeg.1.core.slots {}
          (Vi.slotT (liftH G) T.inSeg.1.core
            (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T ++ jIncFrameOps Vi)))
        = .ok (recs, accW, t4) := by
  have hfr : jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0)
      = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T ++ jIncFrameOps Vi) := by
    rw [jIncFrame_ops, jInHead_ops Rt T, runOps_append]
  rw [hfr] at hW
  refine ⟨?_, hW⟩
  have hs : Vi.slots (liftH G) T.inSeg.1.core
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T ++ jIncFrameOps Vi))
      = .ok (recs, accW, t4) := hW
  obtain ⟨acc', hst⟩ := ZK60.ProtocolClassify.stg_inc_stageSlots (liftH G) Vi T.inSeg.1.core _ recs accW t4 hs
  obtain ⟨-, -, hfitI⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
  obtain ⟨M, hM⟩ : ∃ M, Rt.inOps T.inSeg = jIncFrameOps Vi ++ (StageFS.stageRootOps (Vi.bp cx0) T.inSeg.1.core
      (incHeadDraws Vi.pub) ++ Block.fullOps (Vi.bp cx0) 0 T.inSeg.1.core.slots) ++ M :=
    ⟨_, by rw [hin, ZK60.ProtocolClassify.rtPartStps_ops]; rfl⟩
  refine ⟨?_, ?_, hcan, ⟨T.inSeg.2.1.1, T.inSeg.2.1.2.1⟩, ⟨acc', t4, hst⟩, M ++ rest, ?_, ?_⟩
  · simp [JRt.bindPre, jBindOps, jIncFrameOps]
  · intro op hop
    simp only [JRt.bindPre, List.mem_append] at hop
    rcases hop with (h | h) | h
    · exact Rt.hhdrFit op h
    · exact jcsr_bind_fit _ _ hL20 op h
    · exact jIncFrameOps_fit Vi L hL20 op h
  · intro op hop
    rcases List.mem_append.mp hop with h | h
    · exact hfitI op (by rw [hM]; exact List.mem_append_right _ h)
    · exact hrest op h
  · rw [jcsr_preOps0, hM, ZK60.ProtocolClassify.stg_incBp_root Vi cx0 (incCtx Vi.pub (Vi.headCh (liftH G)
      T.inSeg.1.core (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T ++ jIncFrameOps Vi))).1),
      ZK60.ProtocolClassify.stg_incBp_full Vi cx0 (incCtx Vi.pub (Vi.headCh (liftH G)
      T.inSeg.1.core (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T ++ jIncFrameOps Vi))).1)]
    simp only [List.append_assoc]

end Rd

section Hout

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **The census's `B_in` half moves from the common log to IN-C's prover's log**: on a trace, if every `B_in` claim of
an accumulator is true under `jCsIOI` (any endpoint functional) at every view of `bindPre ++ rest` over `jcLg4`, it is
true under `jCsIOI` (any endpoint functional) at every view of IN-C's header `bindPre ++ jIncFrameOps` followed by any
`rest` over any prover log extending `jcLg4` (`jCsIOI .out` reads J's matrix at J's root only: `jcsr_hX`, `jcsp_jcXr`). -/
theorem jcsci_hout (U : K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (h99 : 99 ≤ L) (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0) (hpos : ∀ G, (R G).pos = pos0)
    (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig)) (hdi : ∀ G, (R G).decodeIn = decIn0)
    (Adv : OC (QB L) Dig (List (List UInt8))) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l (jcSegs Adv) G)
    {β : Type} (AO : OC (QB L) Dig β) (Rx : List (QB L × Dig))
    (hRx : (AO.runLog G).2 = jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G ++ Rx) (accW : Block.Acc)
    (epX epX' : StgVw L → Block.ZClaim → K)
    (hout : ∀ (rest : List Op) (c : Block.ZClaim), c ∈ accW.claims.out →
      jCsIOI U jcsEv xJ Rt.rootPos epX (stgVw (Block.absOfC (chainEncB key domain hs L hL))
        (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T ++ rest))) .out c = c.value.toK U) :
    ∀ (rest : List Op) (c : Block.ZClaim), c ∈ accW.claims.out →
      jCsIOI U jcsEv xJ Rt.rootPos epX' (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (AO.runLog G).2
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) ((Rt.bindPre T ++ jIncFrameOps Vi) ++ rest))) .out c
        = c.value.toK U := by
  intro rest c hc
  have e1 := hout (jIncFrameOps Vi ++ rest) c hc
  have e2 := jcsr_hX Rt T xJ (Block.absOfC (chainEncB key domain hs L hL))
    (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) (jIncFrameOps Vi ++ rest)
  have e3 := jcsr_hX Rt T xJ (Block.absOfC (chainEncB key domain hs L hL)) (jcsPvLog AO) (jIncFrameOps Vi ++ rest)
  have e4 := jcsp_jcXr xJ hs hL h99 Rt stmtD0 st0 pos0 hst hpos decIn0 hdi Adv G T (jcsPvLog AO) Rx hRx
  rw [List.append_assoc]
  show ioSem U jcsEv (jXv xJ Rt.rootPos (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (jcsPvLog AO G)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T ++ (jIncFrameOps Vi ++ rest))))) 0 c
    = c.value.toK U
  rw [e3, e4]
  have e1' : ioSem U jcsEv (jXv xJ Rt.rootPos (stgVw (Block.absOfC (chainEncB key domain hs L hL))
      (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T ++ (jIncFrameOps Vi ++ rest))))) 0 c
      = c.value.toK U := e1
  rw [e2] at e1'
  exact e1'

end Hout

/-! ## 3. IN-C's slot polynomial's locality, the sum facts and SIC_QZC/SIC_TZC at every reading -/

section Facts

variable {K : Type} [Field K] [DecidableEq K] [Algebra GF K] {L : ℕ}

/-- **IN-C's real slot polynomial reads the view below `hdrLen + 22`** (at the constant family `vdWin Vi`). -/
theorem jcsci_vwLoc_FstIC (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag)
    (h64 : 64 ≤ L) (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen lc h Q e rA rH S : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 15)) csIO) (k : ℕ)
    (sn : StageFS.SeenS) :
    VwLoc (hdrLen + (7 + 15))
      (fun v => stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 hdrLen 15 lc h Q e rA rH S csIO v k sn) := by
  intro v v' h1 h2
  have hc := vwLoc_stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) _ (by omega) (by omega) csIO hIOl
    v v' h1 h2
  have hR := vwLoc_stgRv U tag h64 S (hdrLen + 3) _ (by omega) v v' h1 h2
  show stgFRC U hbij P0 (fun _ ch => Vi.bp (incCtx Vi.pub ch)) (fun _ k => incElog Vi.pub Vi.geo.bLogN k)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO)
      (stgRv U tag h64 S (hdrLen + 3)) v k sn
    = stgFRC U hbij P0 (fun _ ch => Vi.bp (incCtx Vi.pub ch)) (fun _ k => incElog Vi.pub Vi.geo.bLogN k)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO)
      (stgRv U tag h64 S (hdrLen + 3)) v' k sn
  unfold stgFRC
  beta_reduce
  rw [hc, hR]

/-- **IN-C'S TWO SUM FACTS AT EVERY READING** (`ShdIncSumAt`) from its opening facts (`JcsOpenOk`'s `lsc` conjunct:
the `H` opening's value-`0` LogUp sum claim gives `IncSum`, `shd_incSum_of_lsc`), the slot start and `StgTrueAtC` (slot
`3`'s define polynomial vanishes, `ssh_defAll`, which is the zero-sum row, `jcsci_zs_of_phi`). -/
theorem jcsci_inc_sum (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (tag : MTag) (h64 : 64 ≤ L) (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen rA rH S : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 15)) csIO)
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hd : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (h3 : 3 < P0.geom.slots.length)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hGb : Vi.geo.bLogN = 14) (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (hlt12 : Vi.pub.lt = 12)
    (hlcl : ∀ cx, (Vi.bp cx).logCols ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hok : JcsOpenInOk U tag h64 key domain hs hL Vi hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S G Lg τ)
    (hslot : StgSlotStartAt U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) stgHostIn (Block.absOfC (chainEncB key domain hs L hL))
      (stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S csIO) G Lg τ)
    (htrue : StgTrueAtC U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Block.absOfC (chainEncB key domain hs L hL))
      (fun v ch => ((vdWin Vi) (v.2.take n0)).bp (incCtx ((vdWin Vi) (v.2.take n0)).pub ch))
      (fun v k => incElog ((vdWin Vi) (v.2.take n0)).pub ((vdWin Vi) (v.2.take n0)).geo.bLogN k)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH hdrLen (hdrLen + 4 + 15) csIO)
      (stgMsv U tag h64 S (hdrLen + 3)) G Lg τ) :
    ∀ hdr core ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs →
      ShdIncSumAt U tag h64 Vi.pub rH (hdrLen + 4 + 15)
        (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ) := by
  intro hdr core ch rs hrd
  refine ⟨?_, ?_⟩
  · have e := hok.1.2.2 hdr core ch rs hrd
    have hlay : Vi.lay = incLay Vi.pub 14 := by
      show incLay Vi.pub Vi.geo.bLogN = incLay Vi.pub 14
      rw [hGb]
    rw [hlay] at e
    have hz : ((incLay Vi.pub 14).logupSumClaim.value).toK U = 0 := Fp2.toK_zero U
    rw [hz] at e
    exact shd_incSum_of_lsc U tag h64 hU Vi.pub hti hvoc hlt12 rH (hdrLen + 4 + 15) _ e
  · have hall := ssh_defAll U hbij hU key domain P0 _ 15 hdrLen _ stgHostIn _ _ _ _ (stgRv U tag h64 S (hdrLen + 3))
      (stgMsv U tag h64 S (hdrLen + 3)) 512 G Lg τ hP hgt hd
      (fun ch => stg_hhIn (fun _ : Unit => Vi) () (incCtx Vi.pub ch)) (fun _ _ _ => rfl)
      (fun k hk => ⟨(hN k hk).1, hN64 k hk, (hN k hk).2⟩) (stgMsv_mlin U tag h64 S (hdrLen + 3))
      (hdrLen + (7 + 15)) le_rfl (vwLoc_vdWin Vi n0 _) (fun _ _ _ _ => rfl)
      (vwLoc_stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH hdrLen (hdrLen + 4 + 15) _ (by omega)
        (by omega) csIO hIOl)
      (vwLoc_stgRv U tag h64 S (hdrLen + 3) _ (by omega)) (vwLoc_stgMsv U tag h64 S (hdrLen + 3) _ (by omega))
      hslot htrue (Or.inl (fun _ => rfl))
    obtain ⟨r, hr, -, hΦ⟩ := hall hdr core ch rs hrd 3 h3
    have hrl : 3 < rs.length := (List.getElem?_eq_some_iff.mp hr).1
    exact jcsci_zs_of_phi U hbij tag h64 hU P0 Vi (incCtx Vi.pub ch) (hP ch) hGb hlt12 (hlcl _) (hlc _) _ rA rH hdrLen
      (hdrLen + 4 + 15) csIO _ _ ((rs.take 3).map Block.SlotRec.draws)
      (by rw [List.length_map, List.length_take]; omega) r.draws hΦ

/-- **SIC_QZC'S AND SIC_TZC'S CONCLUSIONS AT EVERY READING FROM ALIVE DEFINE STATES** (`InCSat.jcsi_inc_qt` with
`hz1`/`hz2` from `PerInC.jcspi_inc_zero` at slots `1`, `2`; W16R2's `shd_inc_qt_runW` with its R0 entrant replaced by
per-reading alive define states). -/
theorem jcsci_inc_qtAt (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (tag : MTag) (h64 : 64 ≤ L) (P : InPublic shieldS0) (P0 : Block.BlockParams) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (n0 hdrLen rH : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ)
    (hIOl : VwLoc (hdrLen + (7 + 15)) (jCsIOI U jcsEv xJ pos (endpointClaim tag L h64 key domain hs hL U)))
    (hn0 : n0 ≤ hdrLen + (7 + 15))
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hsl : 3 ≤ P0.geom.slots.length) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = P.ns) (hVV : P.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin P.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = P.V) (hV : P.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos P t = 1))
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hal : ∀ hdr core ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs →
      ∀ k ∈ stgDrawing P0, (stgDefSqV P0 15 hdrLen (Block.absOfC (chainEncB key domain hs L hL))
        (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
          (jCsIOI U jcsEv xJ pos (endpointClaim tag L h64 key domain hs hL U))) sshDgI k).St Lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
            ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))) []) :
    ∀ hdr core ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs →
      ch.length = 15
      ∧ QzcHolds (incQ (jcsiLay U tag h64 P Vi.pub Epad hdrLen xJ pos
            (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ) hvP hV htok hcq) (incChalOf U ch)
          (shdIncHd U tag h64 Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH (hdrLen + 4 + 15)
            (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ)))
        (incChalOf U ch).1.2 (incChalOf U ch).1.1.1
        ((jcsiLay U tag h64 P Vi.pub Epad hdrLen xJ pos
          (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ) hvP hV htok hcq).g (incChalOf U ch))
        (jcsiLay U tag h64 P Vi.pub Epad hdrLen xJ pos
          (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ) hvP hV htok hcq).bos
      ∧ TzcHolds (incT (jcsiLay U tag h64 P Vi.pub Epad hdrLen xJ pos
            (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ) hvP hV htok hcq) (incChalOf U ch)
          (shdIncHd U tag h64 Vi.pub ogStage.lc ogStage.h ogStage.Q ogStage.e rH (hdrLen + 4 + 15)
            (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ)))
        (incChalOf U ch).1.2 := by
  intro hdr core ch rs hrd
  obtain ⟨hch, hl⟩ := stg_rd_chal key domain _ 15 hdrLen _ G τ hdr core ch rs hrd
  have hmem : ∀ k, k < 3 → 0 < P0.draws k → k ∈ stgDrawing P0 := fun k hk hdk =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hdk⟩
  have hslen : core.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.slots.length := hrd.2.2.2.1.1
  obtain ⟨acc, t', hacc⟩ := hrd.2.2.2.2.1
  have hrsl : rs.length = core.slots.length :=
    (ssh_rd_facts key domain _ 15 hdrLen _ G τ hdr core ch rs hrd (hgt ch) (hgeom ch) acc t' hacc).1
  have hcore3 : 3 ≤ rs.length := by rw [hrsl, hslen, ← (hP ch).2]; exact hsl
  have hz1 := jcspi_inc_zero U hbij tag h64 key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vi n0 hdrLen
    ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH (jCsIOI U jcsEv xJ pos (endpointClaim tag L h64 key domain hs hL U))
    hIOl hn0 G Lg τ hP hgt hgeom hdr core ch rs hrd 1 (hmem 1 (by norm_num) hd1)
    (hal hdr core ch rs hrd 1 (hmem 1 (by norm_num) hd1))
  have hz2 := jcspi_inc_zero U hbij tag h64 key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vi n0 hdrLen
    ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH (jCsIOI U jcsEv xJ pos (endpointClaim tag L h64 key domain hs hL U))
    hIOl hn0 G Lg τ hP hgt hgeom hdr core ch rs hrd 2 (hmem 2 (by norm_num) hd2)
    (hal hdr core ch rs hrd 2 (hmem 2 (by norm_num) hd2))
  exact ⟨hl, jcsi_inc_qt U hbij tag h64 hU P P0 Vi Epad hdrLen 41 rH (hdrLen + 4 + 15) rfl xJ pos
    (endpointClaim tag L h64 key domain hs hL U) 6 _ (endpointClaim_spec tag L h64 key domain hs hL U)
    (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ) ch hl hch (hP ch) hti hvoc htB hbIn hGb hlt hlc hbos
    hkap hns hVV hEmb hvP hV htok hcq ((rs.take 1).map Block.SlotRec.draws) ((rs.take 2).map Block.SlotRec.draws)
    (by rw [List.length_map, List.length_take]; omega) (by rw [List.length_map, List.length_take]; omega)
    (fun y => hz1 y) (fun y => hz2 y)⟩

end Facts

/-! ## 4. The composed bound -/

section Run

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

local notation "CinJp" tag => epTokenCommit (St := ClsStmt Hdr) 6 1 shdP_epPos_injective shdP_epPlace
    (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
    EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag

/-- **IN-C'S ENDPOINT TERM AT THE FOUR-CUT CHAIN, WITH THE OPENING FACTS A NAMED PREMISE** (D102 step 7, J7 stages,
remaining-work item 1, the twin of `ComposeO.jcsc_outc_bound`). On J's run with segments `jcSegs Adv`, at IN-C's prover
`A0 := jcProver Adv (jcRep … 0)` (block `0`'s; operations `o.1.1`, header length `|hdr| + 4`), for every query budget
`q` at least `A0`'s and every operation count `ℓ` at least `A0`'s:
`Pr[run accepts ∧ CloseIn at jcLg4 ∧ JStageIOV at jcLg4 ∧ jcsInRel refused at jcX4] ≤ εInOpen + slot bound
+ define-draw bound + LogUp bound`, where `εInOpen` bounds IN-C's opening event (`JcsOpenBndIn`, named), the slot bound
is `jcsf_sl_bound`'s at IN-C's real slot polynomial `stgFstIC`, and the define-draw and LogUp bounds are `RunFSJ`'s.
Named premises beyond the instance facts: `hopen` (ruling 04:26:30Z), `hcanT` (`RunRd.jcsr_canon_in`), `hn0`. -/
theorem jcsci_inc_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPV : Rp.inp.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin Rp.inp.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (Rp.inp.emb j i : GF))
    (n0 rA rH S : ℕ) (hrA : rA = 41)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (epX : StgVw L → Block.ZClaim → K)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hm : incHeadDraws Vi.pub = 15)
    (hPin : ∀ cx, StgSame P0 (Vi.bp cx))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hgeomLI : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      56 + 16 * ((Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2 + 1) ≤ L
        ∧ 55 + 16 * Block.slotTerms (Vi.bp (incCtx Vi.pub ch)) k ≤ L)
    (h3 : 3 < P0.geom.slots.length) (hd0 : 0 < P0.draws 0) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (dmax : ℕ) (hdeg : ∀ k, k < P0.geom.slots.length → (Block.slotShape P0 k).2.2 < gP
      ∧ (Block.slotShape P0 k).2.2 ≤ dmax)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlt12 : Vi.pub.lt = 12)
    (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = Rp.inp.ns) (hVV : Rp.inp.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin Rp.inp.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = Rp.inp.V) (hV : Rp.inp.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos Rp.inp t = 1))
    (hbosP : Vi.pub.bos = Rp.inp.bos) (hTP : ∀ t : shieldS0.Tok, Vi.pub.isTemplate t.val = Rp.inp.isT t)
    (hkP : ∀ t : shieldS0.Tok, Vi.pub.kappa t.val = Rp.inp.kap t)
    (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hn0 : n0 ≤ Rt.hdr.length + 4 + 20) (emax : ℕ) (he : ∀ k ∈ stgDrawing P0, sshDgI k ≤ emax)
    -- the replay of the run (`jcRep_run`, `jcRep_bounded`)
    (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig)
    (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (qb : ℕ → ℕ)
    (hblkB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (o0 : JOut)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (hcanT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), Block.CoreCanon T.inSeg.1.core)
    -- the query budget and operation count (at least IN-C's prover's)
    (q ℓ : ℕ) (hq : qa + (1 + (Rt.hdr.length + (2 + Rt.inLen))) ≤ q)
    (hℓ : Rt.hdr.length + (2 + Rt.inLen) + 2 ≤ ℓ)
    -- IN-C's opening facts: the named per-stage premise (ruling 2026-12-05T04:26:30Z)
    (εInOpen : ℝ≥0∞)
    (hopen : JcsOpenBndIn U tag h64 key domain hs hL s Vi (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q
      ogStage.e rA rH S E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l (jcSegs Adv)
      (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0))
      (fun o : JOut => o.1.1) εInOpen) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J)
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
        (jcSegs Adv) G
      ∧ (let C := shdP_cin Hdr tag
         let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11)
           (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) s
         CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops))
      ∧ JStageIOV U jcsEv xJ (Block.absOfC (chainEncB key domain hs L hL))
          (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) epX Vi p epRoot Vo JT J tags cfg (fH (liftH G)) l
          (jcSegs Adv) Rt G
      ∧ ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0
        (fun G t => ((CinJp tag).decodeIn
          (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot
            (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) j.val) 768).1
          ((CinJp tag).place (shdP_epPos t).1) (shdP_epPos t).2)
        (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G)
      ≤ (εInOpen
          + ((((q + ℓ + 1) * dmax : ℕ) : ℝ≥0∞) / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig))
        + (((((q * emax
              + sqND (stgDefsV P0 15 (Rt.hdr.length + 4) (Block.absOfC (chainEncB key domain hs L hL))
                (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA
                  rH (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))) sshDgI)) : ℕ)
                : ℝ≥0∞)
              / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig)
          + ((((q * shdP_eI + 15 * shdP_eI) : ℕ) : ℝ≥0∞) / Fintype.card K
              * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig)) := by
  subst hrA
  have hq0 : qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range 0, qb j))) ≤ q := by
    rw [Finset.sum_range_zero, Nat.add_zero]
    exact hq
  have h99 : 99 ≤ L := le_trans (by norm_num) hL20
  have h143 : 143 ≤ L := le_trans (by norm_num) hL20
  have hL81 : 81 ≤ L := le_trans (by norm_num) hL20
  have hsl : 3 ≤ P0.geom.slots.length := h3.le
  have hA : (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
      o0 0)).Bounded q :=
    (jcProver_bounded hAdv (fun s => jcRep_bounded domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0
      decIn0 decF blkOC o0 qb hblkB 0 s)).mono hq0
  have hIOl : VwLoc (Rt.hdr.length + 4 + (7 + 15)) (jCsIOI U jcsEv xJ Rt.rootPos
      (endpointClaim tag L h64 key domain hs hL U)) :=
    vwLoc_jCsIOI U jcsEv xJ Rt.rootPos _ (by show Rt.hdr.length + 1 < _; omega) _
      (endpointClaim_loc tag L h64 key domain hs hL U (by omega))
  have hIOl20 : VwLoc (Rt.hdr.length + 4 + 20) (jCsIOI U jcsEv xJ Rt.rootPos
      (endpointClaim tag L h64 key domain hs hL U)) :=
    vwLoc_jCsIOI U jcsEv xJ Rt.rootPos _ (by show Rt.hdr.length + 1 < _; omega) _
      (endpointClaim_loc tag L h64 key domain hs hL U (by omega))
  have hIO0 : StgCsIODeg U hbij Vi.pub.epLogN (IncPrivIO0 Vi.pub)
      (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)) :=
    jcsi_ioDeg U hbij hU xJ Rt.rootPos Vi.pub.epLogN _ 6 8 256 _ (endpointClaim_spec tag L h64 key domain hs hL U)
      (IncPrivIO0 Vi.pub) (fun p hp _ => le_trans (min_le_left _ _) (le_of_eq (hp.2.trans hlw8)))
  have hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub)
      (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)) :=
    jcsi_ioDeg U hbij hU xJ Rt.rootPos Vi.geo.bLogN _ 6 8 256 _ (endpointClaim_spec tag L h64 key domain hs hL U)
      (IncPrivIO1 Vi.pub) (fun p hp hcm => absurd (hp.1.symm.trans hcm) (by decide))
  have h1 := jcsf_sl_bound U hU hK2 key domain hs hL hL64 hL81 P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15
    (Rt.hdr.length + 4) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) stgHostIn
    (stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S
      (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))) dmax hdeg
    (Rt.hdr.length + 4 + (7 + 15)) (fun k _ => by unfold stgDefPos; omega)
    (fun k sn => jcsci_vwLoc_FstIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q
      ogStage.e 41 rH S _ hIOl k sn)
    (fun _ => hPin _) hgt (fun ch k hk => ⟨hgeom ch k hk, (hgeomLI ch k hk).1, (hgeomLI ch k hk).2⟩)
    (fun ch => stg_hhIn (fun _ : Unit => Vi) () (incCtx Vi.pub ch)) (fun o : JOut => o.1.1) ℓ q _ hA
  have h2 := jcsf_inc_defs_bound U hU hK2 hbij key domain hs hL hL64 tag h64 P0 Vi n0 (Rt.hdr.length + 4) ogStage.lc
    ogStage.h ogStage.Q ogStage.e 41 rH _ hIOl20 hn0 hPin hlt hIO0 hIO1 emax he hgt hgeom
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (fun o : JOut => o.1.1) ℓ q _ hA
  have h3' := jcsf_inc_lk_bound U hU hK2 key domain hs hL hL64 tag h64 Rp.inp Vi.pub Epad xJ Rt.rootPos
    (Rt.hdr.length + 4) (by show Rt.hdr.length + 1 < _; omega) hV (fun ch => Vi.bp (incCtx Vi.pub ch))
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (fun o : JOut => o.1.1) ℓ q _ hA
  refine jcsc_prH_four ?_ hopen h1 h2 h3'
  intro G hG
  obtain ⟨hacc, hcl, hio, hnot⟩ := hG
  obtain ⟨Rx, hRx⟩ := jcsp_log (key := key) (domain := domain) Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0
    decIn0 decF blkOC o0 0 Adv G
  by_cases hok : JcsOpenInOk U tag h64 key domain hs hL Vi (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q
      ogStage.e 41 rH S G
      ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
        o0 0)).runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
          o0 0)).run G).1.1)
  swap
  · refine Or.inl (Or.inl ⟨hacc, ?_, hok⟩)
    have hcl' := jcsp_close_ext key domain hs hL tag h64 h143 hw s Rt.hdr hhdr stmtD0 st0 pos0 decIn0 Adv G Rx hcl
    rw [hRx]
    exact hcl'
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  have hops : ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
      o0 0)).run G).1.1
      = Rt.preOps mS T 0 ++ jStageOps 0 (Rt.bdig G 0) := by
    rw [jcProver_run]
    exact congrArg (fun o => o.1.1) (jcRep_runH Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC
      hblk o0 G T 0 (by decide))
  obtain ⟨hfit, hlen⟩ := jcsp_fit0 hL20 Rt mS T
  obtain ⟨⟨ch, rs, hrd⟩, hdoom⟩ := jcsp_inc_doom_pv key domain hs hL hL20 U hbij hU tag h64 Rp hPV P0 Vi p cx0
    epRoot Vo Epad hE n0 41 rH rfl xJ Rt hw s hhdr hin hm (fun ch => hPin _) hgt hgeom hsl hd0 hd1 hd2 hti hvoc htB
    hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP hep hpow hlw8 (fun _ => [])
    (jcsfF0 U P0 (fun _ => [])) shdP_eI mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0
    Adv T (hcanT G T) hcl hnot
  have hfit' : ∀ op ∈ (fun o : JOut => o.1.1) ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0
      bdig0 st0 pos0 decIn0 decF blkOC o0 0)).run G), op.len ≤ L := by
    intro op hop
    have hop' : op ∈ Rt.preOps mS T 0 ++ jStageOps 0 (Rt.bdig G 0) := by
      rw [← hops]; exact hop
    exact hfit op hop'
  have hlen' : ((fun o : JOut => o.1.1) ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0
      pos0 decIn0 decF blkOC o0 0)).run G)).length ≤ ℓ :=
    le_trans (le_of_eq ((congrArg List.length hops).trans hlen)) hℓ
  -- the census's `B_in` half, and the trace reading at its records
  obtain ⟨accW, ⟨recsW, t4W, hW⟩, houtW⟩ := (hio T).1
  obtain ⟨h0, hloop⟩ := jcsci_inc_rdW hL20 Vi p cx0 epRoot Vo Rt hin mS T (hcanT G T) (jStageOps 0 (Rt.bdig G 0))
    (jcsp_stage_fit hL20 0 _) recsW accW t4W hW
  rw [← hops, hm] at h0
  have hout := jcsci_hout U xJ key domain hs hL h99 Vi p epRoot Vo Rt stmtD0 st0 pos0 hst hpos decIn0 hdi Adv T
    (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)) Rx hRx
    accW epX (endpointClaim tag L h64 key domain hs hL U) houtW
  have htrue := jcspi_inc_trueAtC U tag h64 key domain hs hL Vi n0 (Rt.hdr.length + 4) ogStage.lc ogStage.h
    ogStage.Q ogStage.e 41 rH S (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))
    (fun _ _ => rfl) G _ _ hgt hok _ _ _ _ h0 accW t4W hloop hout
  have hterm := jcspi_inc_termAt U hbij hU tag h64 key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vi n0
    (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S _ G _ _ (fun _ => hPin _) hgeom hN
    (fun v cm z a => by cases cm <;> rfl) htrue
  -- the slot event, or every slot starts alive
  by_cases hslot : StgSlotStartAt U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) stgHostIn (Block.absOfC (chainEncB key domain hs L hL))
      (stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
        S (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))) G
      ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
        o0 0)).runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
          o0 0)).run G).1.1)
  swap
  · refine Or.inl (Or.inr ⟨hfit', hlen', ?_, hterm⟩)
    by_contra hne
    exact hslot (jcsf_slotStart_of U key domain P0 _ 15 _ _ _ _ _ G _ _ hne)
  have hDV := jcspi_inc_defAt U hbij hU tag h64 key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vi n0
    (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S _ G _ _ (fun _ => hPin _) hgt hgeom hN hN64
    hIOl hslot htrue
  -- the doom: a doomed define draw, or a doomed LogUp run
  rcases jcsf_doom2 U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (fun _ => []) _ _ sshDgI shdP_eI _ G _ _ hdoom _ _ ch rs hrd
    with hd | hd
  · exact Or.inr (Or.inl ⟨hfit', hlen', _, _, ch, rs, hrd, hd, hDV⟩)
  by_cases hal : ∀ hdr core ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
          o0 0)).run G).1.1) hdr core ch rs →
      ∀ k ∈ stgDrawing P0, (stgDefSqV P0 15 (Rt.hdr.length + 4) (Block.absOfC (chainEncB key domain hs L hL))
        (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
          (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))) sshDgI k).St
        ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC
          o0 0)).runLog G).2
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
            ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))) []
  swap
  · refine Or.inr (Or.inl ⟨hfit', hlen', ?_⟩)
    by_contra hne
    apply hal
    intro hdr core ch rs hr k hk
    by_contra hn
    exact hne ⟨hdr, core, ch, rs, hr, ⟨k, hk, hn⟩, hDV⟩
  have hLV := jcspi_inc_lkAt U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) rH (Rt.hdr.length + 4 + 4 + 15) xJ
    Rt.rootPos (by show Rt.hdr.length + 1 < _; omega) hvP hV htok hcq key domain (fun ch => Vi.bp (incCtx Vi.pub ch))
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Block.absOfC (chainEncB key domain hs L hL)) G _ _
    (jcsci_inc_qtAt U hbij hU key domain hs hL tag h64 Rp.inp P0 Vi Epad n0 (Rt.hdr.length + 4) rH xJ Rt.rootPos
      hIOl (by omega) (fun _ => hPin _) hgt hgeom hsl hd1 hd2 hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb
      hvP hV htok hcq G _ _ hal)
    (jcsci_inc_sum U hbij hU key domain hs hL tag h64 P0 Vi n0 (Rt.hdr.length + 4) 41 rH S _ hIOl (fun _ => hPin _)
      hgt hgeom h3 hN hN64 hGb hti hvoc hlt12 (fun _ => hlt) hlc G _ _ hok hslot htrue)
  exact Or.inr (Or.inr ⟨hfit', hlen', _, _, ch, rs, hrd, hd, hLV⟩)

end Run

/-! ## 5. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl (jcsf_sl_doom_fix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS (jcsf_lk_doom_fix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsiFixI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcsoRp)

/-- **The bound's three leading terms evaluate below `1`** at `q + ℓ + 1 = 2^64` (slot term, `dmax = 2^10`), a
define-draw numerator `2^64·2^10` and the LogUp numerator `2^64·shdP_eI + 15·shdP_eI`, over a degree-`2` extension. -/
theorem jcsci_lead_lt_one {K : Type} [Field K] [Fintype K] [Algebra GF K] (hK2 : Module.finrank GF K = 2) :
    (((2 ^ 64 * 2 ^ 10 + 2 ^ 64 * 2 ^ 10 + (2 ^ 64 * shdP_eI + 15 * shdP_eI) : ℕ) : ℕ) : ℝ≥0∞)
      / Fintype.card K < 1 := by
  have hcard : Fintype.card K = Fintype.card GF ^ 2 := by
    rw [← hK2]
    exact Module.card_eq_pow_finrank
  have hgP : Fintype.card GF = gP := ZMod.card gP
  have hK : 2 ^ 64 * 2 ^ 10 + 2 ^ 64 * 2 ^ 10 + (2 ^ 64 * shdP_eI + 15 * shdP_eI) < Fintype.card K := by
    rw [hcard, hgP]
    unfold gP shdP_eI
    norm_num
  have hK0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.div_lt_iff (Or.inl hK0) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast hK

/-- The component's non-vacuity (gate convention): the doom conjuncts of the slot event and of the LogUp event of
`jcsci_inc_bound` have members at concrete instances (a slot over `GF` whose sumcheck state fails before its first
round, `jcsf_sl_doom_fix`; IN-C's LogUp state `stgLkSqV 15 0 (2^19) … (jcsi_ΛI …)` at S3b's fixture, doomed at every
log and header, `jcsf_lk_doom_fix`), and the bound's three leading terms evaluate below `1` (`jcsci_lead_lt_one`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (QB 64 × Dig) × List (TItem × Dig)
  premises x := ¬ (stgLkSqV 15 0 (2 ^ 19) (fun _ => none)
      (jcsi_ΛI (K := GF) 0 MTag.legacy le_rfl (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0)).St
      x.1 x.2 []
    ∧ ¬ (slotSub (0 : GF) ⟨0, 1, 1, fun _ => (fun _ => (1 : GF), Fp2.zero)⟩ 0).St x.2 []
  honestAccepts _ := ∀ (K : Type) [Field K] [Fintype K] [Algebra GF K], Module.finrank GF K = 2 →
    (((2 ^ 64 * 2 ^ 10 + 2 ^ 64 * 2 ^ 10 + (2 ^ 64 * shdP_eI + 15 * shdP_eI) : ℕ) : ℕ) : ℝ≥0∞)
      / Fintype.card K < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([], []), ⟨jcsf_lk_doom_fix 15 0 (2 ^ 19) [] [], jcsf_sl_doom_fix []⟩,
    fun K _ _ _ hK2 => jcsci_lead_lt_one (K := K) hK2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeI
