/- Opening-phase data at the actual rule-lr endpoint records. -/
import ZK60Formal.Lib.SegmentRun.JHonest.AstOpenClaims
import ZK60Formal.Lib.SegmentRun.JHonest.AstOpenPhase
import ZK60Formal.Lib.SegmentRun.JHonest.OutOpenRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.AstOpenData

open ZK60 ZK60.Exec ZK60.Exec.StageV ZK60.Circuit
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (inInstanceVR outInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.AstOpenPhase (Data)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)

noncomputable def inData (P : ShieldInstance) (s : NativeSample) (cur : SlotCursor) (draws : List Fp2) : Data where
  tag := P.stageTag
  ns := 4
  mask := s.input.m
  a := s.input.a
  h := s.input.h draws
  aRows := (inInstanceVR lrV2 P).lay.aRows
  hRows := (inInstanceVR lrV2 P).lay.hRows
  fs := cur.acc.fs ++ cur.acc.hostFs
  ca := cur.acc.claims.a
  ch := cur.acc.claims.h ++ [(inInstanceVR lrV2 P).lay.logupSumClaim]

noncomputable def outData (P : ShieldInstance) (s : NativeSample) (cur : SlotCursor) (draws : List Fp2) : Data where
  tag := P.stageTag
  ns := 8
  mask := s.output.m
  a := s.output.a
  h := s.output.h draws
  aRows := (outInstanceVR lrV2 P).lay.aRows
  hRows := (outInstanceVR lrV2 P).lay.hRows
  fs := cur.acc.fs ++ cur.acc.hostFs
  ca := cur.acc.claims.a
  ch := cur.acc.claims.h ++ [(outInstanceVR lrV2 P).lay.logupSumClaim]

theorem in_rows (P : ShieldInstance) :
    (inInstanceVR lrV2 P).lay.aRows = 41 ∧ (inInstanceVR lrV2 P).lay.hRows = 76 := by
  rw [InSwapRJ.inVR_lay]
  exact ⟨(HonestSampleData.inV_rows P).1, (HonestSampleData.inV_rows P).2.1⟩

theorem out_rows (P : ShieldInstance) :
    (outInstanceVR lrV2 P).lay.aRows = 76 ∧ (outInstanceVR lrV2 P).lay.hRows = 38 := by
  rw [OutSwapRJ.outVR_lay]
  exact HonestSampleData.outV_rows P

theorem inData_rowOk (P : ShieldInstance) (s : NativeSample) (cur : SlotCursor) (draws : List Fp2)
    (h : InOpenRJ.HonestInDataR lrV2 P s) : (inData P s cur draws).rowOk :=
  ⟨h.hInARows, h.hInHRows draws⟩

theorem outData_rowOk (P : ShieldInstance) (s : NativeSample) (cur : SlotCursor) (draws : List Fp2)
    (h : OutOpenRJ.HonestOutDataR lrV2 P s) : (outData P s cur draws).rowOk :=
  ⟨h.hOutARows, h.hOutHRows draws⟩

theorem inData_fits (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) (draws : List Fp2) (h : InOpenRJ.HonestInDataR lrV2 P s)
    (hc : SiteInCurJ.inCurAt P s st 4 = some cur) : (inData P s cur draws).fits := by
  have hr := in_rows P
  have hn := AstOpenClaims.inCurAt_open_counts P s st cur hc ((inInstanceVR lrV2 P).lay.logupSumClaim)
  dsimp only [Data.fits, inData]
  refine ⟨by decide, ?_, ?_, by omega, by omega, by omega, by omega⟩
  · rw [h.hInARows, hr.1]; omega
  · rw [h.hInHRows, hr.2]

theorem outData_fits (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) (draws : List Fp2) (h : OutOpenRJ.HonestOutDataR lrV2 P s)
    (hc : SiteOutCurJ.outCurAt P s st 8 = some cur) : (outData P s cur draws).fits := by
  have hr := out_rows P
  have hn := AstOpenClaims.outCurAt_open_counts P s st cur hc ((outInstanceVR lrV2 P).lay.logupSumClaim)
  dsimp only [Data.fits, outData]
  refine ⟨by decide, ?_, ?_, by omega, by omega, by omega, by omega⟩
  · rw [h.hOutARows, hr.1]
  · rw [h.hOutHRows, hr.2]; omega

theorem aProx_add_two (l : Lay) : l.aProx + 2 = l.aRows := rfl
theorem hProx_add_two (l : Lay) : l.hProx + 2 = l.hRows := rfl

theorem in_prox (P : ShieldInstance) :
    (inInstanceVR lrV2 P).lay.aProx = 39 ∧ (inInstanceVR lrV2 P).lay.hProx = 74 := by
  have hr := in_rows P
  have ha := aProx_add_two (inInstanceVR lrV2 P).lay
  have hh := hProx_add_two (inInstanceVR lrV2 P).lay
  omega

theorem out_prox (P : ShieldInstance) :
    (outInstanceVR lrV2 P).lay.aProx = 74 ∧ (outInstanceVR lrV2 P).lay.hProx = 36 := by
  have hr := out_rows P
  have ha := aProx_add_two (outInstanceVR lrV2 P).lay
  have hh := hProx_add_two (outInstanceVR lrV2 P).lay
  omega

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 40
  honestAccepts n := n + 74 + 1 < 256 ∧ ¬ (256 + 74 + 1 : ℕ) < 256

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(40 : ℕ), rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.AstOpenData
