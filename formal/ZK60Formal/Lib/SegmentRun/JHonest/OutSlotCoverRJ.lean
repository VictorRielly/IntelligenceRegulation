/-
Order b4 of the J8 lane record: **the slot-level OUT-C cover at any leaf rule.**

Twins (suffix `R`) of v1's slot-level OUT-C facts (`InstalledCover28OutC.out_loopErr_checks`,
`out_loopErr_none_cover`, `OutCoverG1C.out_loopErr_some_coverG`, `out_loopErr_coverG`), at the corrected plan's
canonical state `traceStateAtRC lr`, its algorithms `cfgAlgsRC lr`, its OUT-C record `outInstanceVR lr` and the
`OutSitesRJ` extractors:
* `outcDefine_refuses_sitesR`, `slotShape_e_bound_outCR`, `outcNz_ltR`, `outc_sel_claims_okR`: v1's
  `InstalledCover28Base` / `SlotClaimsHonest` facts moved through the FINDING 13 transport (`OutSwapRJ.outBpR_swap`:
  the rule-`lr` block parameters are v1's with the three opening-check fields swapped; each field these facts read is
  unchanged by the swap);
* `out_loopErr_checksR` (the slot's schedule / hosted-sum / terminal checks never refuse an accepted `define`),
  `out_loopErr_none_coverR`, `out_loopErr_some_coverR` and **`out_loopErr_coverR`** (a refused rule-`lr` OUT-C slot
  loop off the `α` guard fires a site of `OutSitesRJ.outCSiteExtractorR lr`; premises `StateReady`,
  `traceStateAtRC lr`, the OUT-C sample clause `OutDetSJ.HonestOutDetR lr`, which holds at S by
  `OutDetSJ.honestOutDetR_S`).
No concrete defeq check ever meets the two records.

Site family, counts and `kPer` bounds are v1's; the completeness constant is unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule and instance each rule-`lr` OUT-C slot's extension round
count is at most `18` (the kind-3 index stride); failure control: slot `8` is past OUT-C's slots (`jOutcSel 8 = none`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OutCoverHelpRJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutDetSJ
import ZK60Formal.Lib.SegmentRun.JHonest.InSlotCoverRJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutCoverG1C

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.OutSlotCoverRJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JHonest.WriterShape
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace
open ZK60.Lib.SegmentRun.JHonest.CommitTotal
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.OwnedSlotRefusal
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.ReleaseRefusal
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC outInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.OutSitesRJ
open ZK60.Lib.SegmentRun.JHonest.OutCoverHelpRJ
open ZK60.Lib.SegmentRun.JHonest.SlotSwapRJ
open ZK60.Lib.SegmentRun.JHonest.InSwapRJ (swapV_define swapV_draws)
open ZK60.Lib.SegmentRun.JHonest.InSlotCoverRJ (swapV_slotShape)
open ZK60.Lib.SegmentRun.JHonest.OutSwapRJ
open ZK60.Lib.SegmentRun.JHonest.OutDetSJ (HonestOutDetR OutBodyQ)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private outV_atLog_eq from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28OutC

variable (lr : LeafRule)

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-! ## 1. v1's slot facts at the rule-`lr` record -/

/-- Any function of the rule-`lr` OUT-C slot record is the same function of v1's record with the three opening-check
fields swapped. -/
theorem outAtLogR_swap (P : NativeWiring.ShieldInstance) {α : Type} (F : BlockParams → α) :
    F (StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN) =
      F (swapV (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN) (outInstanceVR lr P).maskVerify
        (OutcV.checkOpening (outInstanceVR lr P)) (outInstanceVR lr P).pcsVerify) := by
  rw [outBpR_swap, atLog_swap]
  rfl

theorem outcDefine_refuses_sitesR (P : NativeWiring.ShieldInstance)
    (i : ℕ) (hi : i < 8) (hist : Hist) (dr : List Fp2)
    (hlen : dr.length = (outInstanceVR lr P).bp.draws i) (hcan : ∀ a ∈ dr, a.Canon) (e : String)
    (herr : (outInstanceVR lr P).bp.define i hist dr = .error e) :
    ∃ (idx : Fin (cursorSiteCounts .outC ⟨4, by decide⟩)),
      ∃ hnz : idx.val < outcNzList.length,
        outcNzList[idx.val].1 = i ∧ (dr.getD outcNzList[idx.val].2 Fp2.zero).isZero = true := by
  rw [outBpR_swap, swapV_define] at herr
  rw [outBpR_swap, swapV_draws] at hlen
  exact outcDefine_refuses_sites P i hi hist dr hlen hcan e herr

theorem slotShape_e_bound_outCR (P : NativeWiring.ShieldInstance) (i : ℕ) (hi : i < 8) :
    (slotShape (StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN) i).2.1 ≤ 18 := by
  rw [outQR_slotShape, outQR_endpointLogN]
  exact slotShape_e_bound_outC P i hi

theorem outcNz_ltR (P : NativeWiring.ShieldInstance) (i : ℕ) :
    ∀ p ∈ outcNzList, p.1 = i → p.2 < (outInstanceVR lr P).bp.draws i := by
  intro p hp hp1
  rw [outBpR_swap, swapV_draws]
  exact outcNz_lt P i p hp hp1

theorem outc_sel_claims_okR (P : NativeWiring.ShieldInstance) (e i : ℕ) (lane : Lane)
    (hsel : jOutcSel i = some lane) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdf : (StageV.atLog (outInstanceVR lr P).bp e).define i hist dr = .ok df)
    (Q : BlockParams) (rho es terms : List Fp2) (cl : Claims4) :
    ∃ cl' rs', jSlotClaims Q (some lane) rho es terms df.tabs 0 cl [] = .ok (cl', rs') := by
  rw [outQR_define] at hdf
  exact SlotClaimsHonest.outc_sel_claims_ok P e i lane hsel hist dr df hdf Q rho es terms cl

/-! ## 2. The slot checks never refuse an accepted `define` -/

theorem out_loopErr_checksR (P : NativeWiring.ShieldInstance)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (i : ℕ) (hi : i < 8) (cur : OwnedSchedule.SlotCursor)
    (hcs : cur.acc.cs.length = i)
    (hsc : cur.acc.scalars.length = i)
    (df : SlotDef)
    (hdf : (StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN).define i
        (histOf
          (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.2
          cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog (outInstanceVR lr P).bp
          (outInstanceVR lr P).bp.endpointLogN).draws i)).1 = .ok df) :
    let vo := outInstanceVR lr P
    let head := jOutcSlotHead P.H vo ((cfgAlgsRC lr P).outRoots s) st.transcript
    let bga := OutcV.bga head.draws
    let Q := StageV.atLog vo.bp vo.bp.endpointLogN
    let sd := match jOutcSel i with
      | none => (cfgAlgsRC lr P).outSlot s i Fp2.zero
      | some lane => OwnedSlot.ownSlotData _ ((cfgAlgsRC lr P).outSlot s i) lane
          (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
          { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
            c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 }
    slotDefChecks Q i cur.acc df = .ok () ∧
      (∃ val, hostedSum cur.acc.scalars (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).scalar df.hosted = .ok val) ∧
      ∃ vs, tabVals (oneMinusProd (List.drop (slotShape Q i).1
        (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)))
        (List.take (slotShape Q i).1
          (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df))
        (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).terms df.tabs 0 = .ok vs := by
  intro vo head bga Q sd
  have hrhoLen : ∀ sd0, (List.take (slotShape Q i).1
      (slotRho P.H Q sd0 i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)).length =
      (slotShape Q i).1 := by
    intro sd0
    rw [List.length_take, Nat.min_eq_left]
    unfold slotRho slotSP; rw [scChal_length, scProve_rounds_length, slotN]; omega
  have hatLog := outV_atLog_eq P
  have hDefEq : Q.define = (shdVo P.stageTag P.statement P.weightsDigest P.outRow P.verdict).bp.define := by
    change (StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN).define = _
    rw [outAtLogR_swap lr P (fun X => X.define), swapV_define, congrArg (fun X => X.define) hatLog]
  have hDrEq : Q.draws i = (shdVo P.stageTag P.statement P.weightsDigest P.outRow P.verdict).bp.draws i := by
    change (StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN).draws i = _
    rw [outAtLogR_swap lr P (fun X => X.draws i), swapV_draws, congrArg (fun X => X.draws i) hatLog]
  have hShapeEq : slotShape Q i =
      slotShape (shdVo P.stageTag P.statement P.weightsDigest P.outRow P.verdict).bp i := by
    change slotShape (StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN) i = _
    rw [outAtLogR_swap lr P (fun X => slotShape X i), swapV_slotShape, congrArg (fun X => slotShape X i) hatLog]
  have hChkEq : slotDefChecks Q i cur.acc df =
      slotDefChecks (shdVo P.stageTag P.statement P.weightsDigest P.outRow P.verdict).bp i cur.acc df := by
    change slotDefChecks (StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN) i cur.acc df = _
    rw [outAtLogR_swap lr P (fun X => slotDefChecks X i cur.acc df), slotDefChecks_swap, hatLog]
  have hlenDr : (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1.length =
      (shdVo P.stageTag P.statement P.weightsDigest P.outRow P.verdict).bp.draws i := by
    rw [chalVec_length, hDrEq]
  have hok := shdP_outc_slotChecks_ok P.stageTag P.statement P.weightsDigest P.outRow P.verdict i hi
    (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc hcs hsc
    (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1 hlenDr (chalVec_canon _ _ _) df
    (by
      have hdf' := hdf
      dsimp only [Q] at hdf'
      rw [hDefEq] at hdf'
      exact hdf')
    (oneMinusProd (List.drop (slotShape Q i).1
      (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)))
    (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).scalar
    (List.take (slotShape Q i).1
      (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df))
    (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).terms
    (by rw [← hShapeEq]; exact hrhoLen sd)
  exact ⟨by rw [hChkEq]; exact hok.1, hok.2.1, hok.2.2.1⟩

/-! ## 3. A refused unselected slot -/

theorem out_loopErr_none_coverR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAtRC lr P s t0 .outC = some st)
    (i : ℕ) (hi : i < 8) (cur : OwnedSchedule.SlotCursor)
    (hCurSlot : outSlotCurR lr P s t0 i = some cur)
    (hsel : jOutcSel i = none)
    (hChecks : ∀ df, (StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN).define i
        (histOf
          (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.2
          cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog (outInstanceVR lr P).bp
          (outInstanceVR lr P).bp.endpointLogN).draws i)).1 = .ok df →
      let vo := outInstanceVR lr P
      let head := jOutcSlotHead P.H vo ((cfgAlgsRC lr P).outRoots s) st.transcript
      let bga := OutcV.bga head.draws
      let Q := StageV.atLog vo.bp vo.bp.endpointLogN
      slotDefChecks Q i cur.acc df = .ok () ∧
        (∃ val, hostedSum cur.acc.scalars (slotSP P.H Q ((cfgAlgsRC lr P).outSlot s i Fp2.zero) i
          (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).scalar df.hosted = .ok val) ∧
        ∃ vs, tabVals (oneMinusProd (List.drop (slotShape Q i).1
          (slotRho P.H Q ((cfgAlgsRC lr P).outSlot s i Fp2.zero) i
            (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)))
          (List.take (slotShape Q i).1
            (slotRho P.H Q ((cfgAlgsRC lr P).outSlot s i Fp2.zero) i
              (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df))
          (slotSP P.H Q ((cfgAlgsRC lr P).outSlot s i Fp2.zero) i
            (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).terms df.tabs 0 = .ok vs)
    (hadvErr : OwnedSchedule.advance P.H (outInstanceVR lr P).bp (fun _ => (outInstanceVR lr P).bp.endpointLogN)
        jOutcSel ((cfgAlgsRC lr P).outSlot s) s.prepared .outC
        (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.2
        i cur = .error ()) :
    ∃ kind idx, extractorFires P (outCSiteExtractorR lr P t0 kind idx) s := by
  set vo := outInstanceVR lr P
  set head := jOutcSlotHead P.H vo ((cfgAlgsRC lr P).outRoots s) st.transcript
  set bga := OutcV.bga head.draws
  set Q := StageV.atLog vo.bp vo.bp.endpointLogN
  unfold OwnedSchedule.advance at hadvErr
  rw [hsel] at hadvErr
  dsimp only at hadvErr
  cases hj : jStSlotProve P.H Q ((cfgAlgsRC lr P).outSlot s i Fp2.zero) none i
      (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr with
  | ok _ => rw [hj] at hadvErr; cases hadvErr
  | error _ =>
    have hspErr := jStSlotProve_none_refuses P.H Q ((cfgAlgsRC lr P).outSlot s i Fp2.zero) i
      (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr hj
    rcases slotProve_cover_sites P.H Q ((cfgAlgsRC lr P).outSlot s i Fp2.zero) i
        (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr hChecks hspErr with
        ⟨e, hdefErr⟩ | hc0 | ⟨df, hdefOk, j, hjLt, tr', htr', hbad⟩
    · obtain ⟨idx, hnz, hpi, hpz⟩ := outcDefine_refuses_sitesR lr P i hi
        (histOf bga.1 bga.2.1 bga.2.2 cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
      refine ⟨⟨4, by decide⟩, idx, ?_⟩
      dsimp only [outCSiteExtractorR]; rw [dite_eq_left hnz]
      apply extractorFires_unitZero
      · simp only [Option.bind_eq_bind, Option.bind_some]
        show (do let c ← outSlotCurR lr P s t0 outcNzList[idx.val].1; some (drawTrAt P.H c.tr outcNzList[idx.val].2)) = _
        rw [hpi, hCurSlot]; rfl
      · have hlt : outcNzList[idx.val].2 < Q.draws i :=
          outcNz_ltR lr P i outcNzList[idx.val] (List.getElem_mem hnz) hpi
        rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt]
        exact hpz
    · refine ⟨⟨2, by decide⟩, ⟨i, hi⟩, ?_⟩
      dsimp only [outCSiteExtractorR]
      apply extractorFires_unitZero
      · simp only [htrace, Option.bind_some, hCurSlot]; rfl
      · exact hc0
    · have hje : j < 18 := lt_of_lt_of_le hjLt (slotShape_e_bound_outCR lr P i hi)
      refine ⟨⟨3, by decide⟩, ⟨i * 18 + j, by simp only [cursorSiteCounts]; omega⟩, ?_⟩
      dsimp only [outCSiteExtractorR]
      apply extractorFires_unitDeg
      · have hdiv : (i * 18 + j) / 18 = i := by omega
        have hmod : (i * 18 + j) % 18 = j := by omega
        simp only [hdiv, hmod, dite_eq_left hi, htrace, Option.bind_some, hCurSlot]
        change (match vo.bp.define i _ _ with | .error _ => none | .ok df' => _) = some tr'
        rw [outV_atLog_defineR lr P] at hdefOk
        rw [hdefOk]; dsimp only; rw [hsel]; exact htr'
      · exact hbad

/-! ## 4. A refused selected slot, and the slot loop -/

theorem out_loopErr_some_coverR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAtRC lr P s t0 .outC = some st)
    (i : ℕ) (hi : i < 8) (cur : OwnedSchedule.SlotCursor) (lane : Lane)
    (hCurSlot : outSlotCurR lr P s t0 i = some cur)
    (hag' : cur.pairs.agrees s.prepared)
    (hsel : jOutcSel i = some lane)
    (hRt : jStRoute P.H (StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN) (jOutcSel i) i
        (histOf
          (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.2 cur.recs)
        cur.tr = .ok ())
    (hSelDet : ∀ (lane : Lane), jOutcSel i = some lane →
      (∃ tk, cur.pairs.take .outC lane = some tk) ∧
      (∀ r, let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
        jStSlotProve P.H (StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN)
          (OwnedSlot.ownSlotData _ ((cfgAlgsRC lr P).outSlot s i) lane (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
            { c0 := ab.1, c1 := ab.2 })
          (some lane) i
          (histOf
            (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).1
            (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.1
            (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.2 cur.recs)
          cur.acc cur.tr = .ok r →
        (∃ sel, OwnedSlot.checkSelected (StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN)
          (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
          lane i
          (histOf
            (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).1
            (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.1
            (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.2 cur.recs)
          r = .ok sel) ∧
        (∃ cen', pushAll cur.census .outC r.2.2.2.1 = some cen')))
    (hChecks : ∀ df, (StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN).define i
        (histOf
          (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.2 cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN).draws i)).1 = .ok df →
      let vo := outInstanceVR lr P
      let head := jOutcSlotHead P.H vo ((cfgAlgsRC lr P).outRoots s) st.transcript
      let bga := OutcV.bga head.draws
      let Q := StageV.atLog vo.bp vo.bp.endpointLogN
      let sd := OwnedSlot.ownSlotData _ ((cfgAlgsRC lr P).outSlot s i) lane
          (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
          { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
            c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 }
      slotDefChecks Q i cur.acc df = .ok () ∧
        (∃ val, hostedSum cur.acc.scalars (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).scalar df.hosted = .ok val) ∧
        ∃ vs, tabVals (oneMinusProd (List.drop (slotShape Q i).1
          (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)))
          (List.take (slotShape Q i).1
            (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df))
          (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).terms df.tabs 0 = .ok vs)
    (hadvErr : OwnedSchedule.advance P.H (outInstanceVR lr P).bp (fun _ => (outInstanceVR lr P).bp.endpointLogN)
        jOutcSel ((cfgAlgsRC lr P).outSlot s) s.prepared .outC
        (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.2
        i cur = .error ()) :
    ∃ kind idx, extractorFires P (outCSiteExtractorR lr P t0 kind idx) s := by
  set vo := outInstanceVR lr P
  set head := jOutcSlotHead P.H vo ((cfgAlgsRC lr P).outRoots s) st.transcript
  set bga := OutcV.bga head.draws
  set Q := StageV.atLog vo.bp vo.bp.endpointLogN
  unfold OwnedSchedule.advance at hadvErr
  rw [hsel] at hadvErr
  dsimp only at hadvErr
  cases hpr : OwnedSlot.proveFromPrepared P.H Q ((cfgAlgsRC lr P).outSlot s i) s.prepared .outC lane i
      (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr cur.pairs cur.census with
  | ok _ => rw [hpr] at hadvErr; cases hadvErr
  | error _ =>
    obtain ⟨⟨tk, htk⟩, hSlotDet⟩ := hSelDet lane hsel
    obtain ⟨hsite, hlt⟩ := livePairs_take_spec htk
    have hlt' : cur.pairs.next < s.prepared.pairs.length := by rw [s.prepared.pairCount]; exact hlt
    have hab : s.prepared.pairs[cur.pairs.next]'hlt' = s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero) :=
      (List.getD_eq_getElem s.prepared.pairs (Fp.zero, Fp.zero) hlt').symm
    rcases proveFromPrepared_refuses P.H Q ((cfgAlgsRC lr P).outSlot s i) s.prepared .outC lane i
        (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr cur.pairs cur.census hag' hsite hlt hpr with
        hJsErr | ⟨r, hJsOk, hChk⟩
    · rw [hab] at hJsErr
      rcases jStSlotProve_refuses P.H Q
          (OwnedSlot.ownSlotData _ ((cfgAlgsRC lr P).outSlot s i) lane (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
            { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
              c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 })
          (some lane) i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr hJsErr with
          ⟨e, hRtErr⟩ | hspErr | ⟨sp, r', acc', t', df, hspOk, ⟨e, hdefErr⟩ | ⟨hdfOk, e, hclErr⟩⟩
      · rw [hsel] at hRt; rw [hRt] at hRtErr; cases hRtErr
      · rcases slotProve_cover_sites P.H Q _ i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr
            hChecks hspErr with ⟨e, hdefErr⟩ | hc0 | ⟨df, hdefOk, j, hjLt, tr', htr', hbad⟩
        · obtain ⟨idx, hnz, hpi, hpz⟩ := outcDefine_refuses_sitesR lr P i hi
            (histOf bga.1 bga.2.1 bga.2.2 cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
          refine ⟨⟨4, by decide⟩, idx, ?_⟩
          dsimp only [outCSiteExtractorR]; rw [dite_eq_left hnz]
          apply extractorFires_unitZero
          · simp only [Option.bind_eq_bind, Option.bind_some]
            show (do let c ← outSlotCurR lr P s t0 outcNzList[idx.val].1; some (drawTrAt P.H c.tr outcNzList[idx.val].2)) = _
            rw [hpi, hCurSlot]; rfl
          · have hlt2 : outcNzList[idx.val].2 < Q.draws i :=
              outcNz_ltR lr P i outcNzList[idx.val] (List.getElem_mem hnz) hpi
            rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt2]
            exact hpz
        · refine ⟨⟨2, by decide⟩, ⟨i, hi⟩, ?_⟩
          dsimp only [outCSiteExtractorR]
          apply extractorFires_unitZero
          · simp only [htrace, Option.bind_some, hCurSlot]; rfl
          · exact hc0
        · have hje : j < 18 := lt_of_lt_of_le hjLt (slotShape_e_bound_outCR lr P i hi)
          refine ⟨⟨3, by decide⟩, ⟨i * 18 + j, by simp only [cursorSiteCounts]; omega⟩, ?_⟩
          dsimp only [outCSiteExtractorR]
          apply extractorFires_unitDeg
          · have hdiv : (i * 18 + j) / 18 = i := by omega
            have hmod : (i * 18 + j) % 18 = j := by omega
            simp only [hdiv, hmod, dite_eq_left hi, htrace, Option.bind_some, hCurSlot]
            change (match vo.bp.define i _ _ with | .error _ => none | .ok df' => _) = some tr'
            rw [outV_atLog_defineR lr P] at hdefOk
            rw [hdefOk]; dsimp only; rw [hsel]; exact htr'
          · exact hbad
      · have hdr : r'.draws = (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1 := by
          unfold HonestClassify.slotProve at hspOk
          rw [outV_atLog_defineR lr P] at hspOk
          rw [outV_atLog_drawsR lr P] at hspOk ⊢
          cases h0 : vo.bp.define i (histOf bga.1 bga.2.1 bga.2.2 cur.recs)
              (Tr.challengeFp2Vec P.H cur.tr (vo.bp.draws i)).1 with
          | error _ => rw [h0] at hspOk; cases hspOk
          | ok df0 =>
            rw [h0] at hspOk; dsimp only at hspOk
            split_ifs at hspOk
            all_goals try cases hspOk
            cases h1 : slotDefChecks vo.bp i cur.acc df0 with
              | error _ => rw [h1] at hspOk; cases hspOk
              | ok _ =>
                rw [h1] at hspOk; dsimp only at hspOk
                cases h2 : hostedSum cur.acc.scalars _ df0.hosted with
                | error _ => rw [h2] at hspOk; cases hspOk
                | ok _ =>
                  rw [h2] at hspOk; dsimp only at hspOk
                  cases h3 : tabVals _ _ _ df0.tabs 0 with
                  | error _ => rw [h3] at hspOk; cases hspOk
                  | ok _ =>
                    rw [h3] at hspOk; dsimp only at hspOk
                    rw [← (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hspOk)).2).1]
        rw [hdr] at hdefErr
        obtain ⟨idx, hnz, hpi, hpz⟩ := outcDefine_refuses_sitesR lr P i hi
          (histOf bga.1 bga.2.1 bga.2.2 cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
        refine ⟨⟨4, by decide⟩, idx, ?_⟩
        dsimp only [outCSiteExtractorR]; rw [dite_eq_left hnz]
        apply extractorFires_unitZero
        · simp only [Option.bind_eq_bind, Option.bind_some]
          show (do let c ← outSlotCurR lr P s t0 outcNzList[idx.val].1; some (drawTrAt P.H c.tr outcNzList[idx.val].2)) = _
          rw [hpi, hCurSlot]; rfl
        · have hlt2 : outcNzList[idx.val].2 < Q.draws i :=
            outcNz_ltR lr P i outcNzList[idx.val] (List.getElem_mem hnz) hpi
          rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt2]
          exact hpz
      · obtain ⟨cl', rs', hclOk⟩ := outc_sel_claims_okR lr P vo.bp.endpointLogN i lane hsel
          (histOf bga.1 bga.2.1 bga.2.2 cur.recs) r'.draws df hdfOk Q r'.rho r'.es r'.terms cur.acc.claims
        rw [hclOk] at hclErr; cases hclErr
    · rw [hab] at hJsOk hChk
      obtain ⟨⟨sel, hselOk⟩, ⟨cen', hPushOk⟩⟩ := hSlotDet r hJsOk
      rcases hChk with hChkErr | ⟨sel', _, hPushNone⟩
      · rw [hselOk] at hChkErr; cases hChkErr
      · rw [hPushOk] at hPushNone; cases hPushNone

theorem out_loopErr_coverR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : StateReady s.prepared s.unusedJoint t0 .outC st)
    (htrace : traceStateAtRC lr P s t0 .outC = some st)
    (hDetR : HonestOutDetR lr P t0 s)
    (hgood : outcAlphaBad (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws = false)
    (hloopErr : OwnedSchedule.proveLoop P.H (outInstanceVR lr P).bp (fun _ => (outInstanceVR lr P).bp.endpointLogN)
        jOutcSel ((cfgAlgsRC lr P).outSlot s) s.prepared .outC
        (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.2
        8 0 (OwnedSchedule.slotStart (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript)
          st.owner.pairs st.joint.census) = .error ()) :
    ∃ kind idx, extractorFires P (outCSiteExtractorR lr P t0 kind idx) s := by
  have hrReady : StateReady s.prepared s.unusedJoint t0 .outC st := hr
  set vo := outInstanceVR lr P
  set head := jOutcSlotHead P.H vo ((cfgAlgsRC lr P).outRoots s) st.transcript
  set bga := OutcV.bga head.draws
  set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
  have hDet := hDetR st.transcript st.owner.pairs st.joint.census
    hrReady.keyed hrReady.pairsAgrees hrReady.pairsCount hrReady.censusLen hrReady.censusInv hgood
  unfold OutBodyQ at hDet
  rcases hDet with ⟨_, _, hCursorDet, _⟩
  obtain ⟨i, hi, cur, hcur, hag', _, _, _, hcs', hsc', _, hadvErr⟩ :=
    proveLoop_first_error P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgsRC lr P).outSlot s)
      s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 hrReady.pairsAgrees hrReady.censusLen hrReady.censusInv
      (by simp [cur0, OwnedSchedule.slotStart]) hloopErr
  simp only [Nat.zero_add] at hadvErr hcs' hsc'
  have hCurSlot : outSlotCurR lr P s t0 i = some cur := by
    unfold outSlotCurR; simp only [htrace, Bind.bind, Option.bind, hrReady.prepared]; exact hcur
  obtain ⟨hRt, hSelDet⟩ := hCursorDet i hi cur hcur
  have hChecks := out_loopErr_checksR lr P s st i hi cur
    (by simpa [cur0, OwnedSchedule.slotStart] using hcs')
    (by simpa [cur0, OwnedSchedule.slotStart] using hsc')
  cases hsel : jOutcSel i with
  | none =>
    exact out_loopErr_none_coverR lr P t0 s st htrace i hi cur hCurSlot hsel
      (fun df hdf => by have h := hChecks df hdf; rw [hsel] at h; exact h) hadvErr
  | some lane =>
    have hChecks' := hChecks
    dsimp only [vo, head, bga] at hChecks'
    exact out_loopErr_some_coverR lr P t0 s st htrace i hi cur lane hCurSlot hag' hsel
      hRt hSelDet (fun df hdf => by have h := hChecks' df hdf; rw [hsel] at h; exact h) hadvErr

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a slot index; premise: it is one of OUT-C's eight slots; conclusion: at every rule and
instance the rule-`lr` slot's extension round count is at most `18`, and (failure control) slot `8` is past OUT-C's
selection schedule. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n < 8
  honestAccepts n := (∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance),
      (slotShape (StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN) n).2.1 ≤ 18) ∧
    jOutcSel 8 = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(7 : ℕ), (show (7 : ℕ) < 8 by decide), ⟨fun lr P => slotShape_e_bound_outCR lr P 7 (by decide), by decide⟩⟩

end ZK60.Lib.SegmentRun.JHonest.OutSlotCoverRJ
