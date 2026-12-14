/- The opening extractors expressed through the shared endpoint anchors. -/
import ZK60Formal.Lib.SegmentRun.JHonest.AstOpenSelect

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 200000
set_option maxRecDepth 512

namespace ZK60.Lib.SegmentRun.JHonest.AstOpenExtract

open ZK60 ZK60.Exec ZK60.Circuit
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeSample)
open ZK60.Lib.SegmentRun.JHonest.AstOpenPhase (Phase)
open ZK60.Lib.SegmentRun.JHonest.AstOpenShared
open ZK60.Lib.SegmentRun.JHonest.AstOpenAt
open ZK60.Lib.SegmentRun.JHonest.AstOpenSelect
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (drawTrAt lineBadExtractor)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)

noncomputable def inChecks (P : ShieldInstance) (s : NativeSample) (t0 : Tr) : Phase → Option (Tr × ℕ × ℕ)
  | .a => InSitesRJ.inCheckATrR lrV2 P s t0
  | .h => InSitesRJ.inCheckHTrR lrV2 P s t0
  | .ep => (InSitesRJ.inCheckEpTrR lrV2 P s t0).map (fun t => (t, (0, 4)))

noncomputable def outChecks (P : ShieldInstance) (s : NativeSample) (t0 : Tr) (isA : Bool) : Option (Tr × ℕ × ℕ) :=
  if isA then OutSitesRJ.outCheckATrR lrV2 P s t0 else OutSitesRJ.outCheckHTrR lrV2 P s t0

theorem map_shared {S C A B : Type} (o : Option S) (cursor : S → Option C) (f : S → C → Option A) (g : A → B) :
    (sharedStateCursor o cursor f).map g = sharedStateCursor o cursor (fun st c => (f st c).map g) := by
  unfold sharedStateCursor
  cases o with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    cases cursor st <;> rfl

theorem inChecks_shared (P : ShieldInstance) (s : NativeSample) (t0 : Tr) (p : Phase) :
    inChecks P s t0 p = sharedStateCursor (traceStateAtRC lrV2 P s t0 .inC)
      (fun st => SiteInCurJ.inCurAt P s st 4) (fun st cur => inPhaseAt P s st cur p) := by
  cases p with
  | a => simp only [inChecks, inCheckA_shared, inPhaseAt_a]
  | h => simp only [inChecks, inCheckH_shared, inPhaseAt_h]
  | ep => simp only [inChecks, inCheckEp_shared, map_shared, inPhaseAt_ep_pair]

theorem outChecks_shared (P : ShieldInstance) (s : NativeSample) (t0 : Tr) (isA : Bool) :
    outChecks P s t0 isA = sharedStateCursor (traceStateAtRC lrV2 P s t0 .outC)
      (fun st => SiteOutCurJ.outCurAt P s st 8) (fun st cur => outPhaseAt P s st cur (if isA then .a else .h)) := by
  cases isA with
  | false => simp only [outChecks, Bool.false_eq_true, ite_false, outCheckH_shared, outPhaseAt_h]
  | true => simp only [outChecks, ite_true, outCheckA_shared, outPhaseAt_a]

theorem inChecks_bound (P : ShieldInstance) (s : NativeSample) (t0 : Tr) (p : Phase)
    (t : Tr) (y : ℕ × ℕ) (h : inChecks P s t0 p = some (t, y)) : y.1 + y.2 + 1 ≤ 115 := by
  rw [inChecks_shared] at h
  unfold sharedStateCursor at h
  obtain ⟨st, _, hc⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cur, hcur, hp⟩ := Option.bind_eq_some_iff.mp hc
  have hy := AstOpenS.phaseAt_meta false P s st cur p t y
    (by simpa only [AstOpenS.phaseAt, Bool.false_eq_true, ite_false] using hp)
  simp only [AstOpenAnchor.metaAt, Bool.false_eq_true, ite_false] at hy
  rw [hy]
  exact inMeta_bound P s st cur hcur p

theorem outChecks_bound (P : ShieldInstance) (s : NativeSample) (t0 : Tr) (isA : Bool)
    (t : Tr) (y : ℕ × ℕ) (h : outChecks P s t0 isA = some (t, y)) : y.1 + y.2 + 1 ≤ 115 := by
  rw [outChecks_shared] at h
  unfold sharedStateCursor at h
  obtain ⟨st, _, hc⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cur, hcur, hp⟩ := Option.bind_eq_some_iff.mp hc
  have hy := AstOpenS.phaseAt_meta true P s st cur (if isA then .a else .h) t y
    (by simpa only [AstOpenS.phaseAt, ite_true] using hp)
  simp only [AstOpenAnchor.metaAt, ite_true] at hy
  rw [hy]
  exact outMeta_bound P s st cur hcur _

theorem pairE_inC0 (P : ShieldInstance) (s : NativeSample) (t0 : Tr) (idx : Fin (cursorSiteCounts .inC 0)) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 .inC 0 idx) s = linePair P.H (inChecks P s t0 (linePhase idx.val)) := by
  have hc : CollFireJ.collSlot .inC 0 idx.val = none := rfl
  show pairE (InCollRJ.inSiteCR lrV2 P t0 0 idx) s = _
  unfold InCollRJ.inSiteCR
  rw [hc]
  dsimp only [InSitesRJ.inCSiteExtractorR]
  cases hi : idx.val with
  | zero =>
    change pairE (lineBadExtractor (fun s => (InSitesRJ.inCheckATrR lrV2 P s t0).map fun p => (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), ZK60.HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2)))) s = _
    rw [pairE_line]
    simp only [linePhase, ite_true, inChecks, linePair, Option.map_map]
    rfl
  | succ j =>
    cases j with
    | zero =>
      change pairE (lineBadExtractor (fun s => (InSitesRJ.inCheckHTrR lrV2 P s t0).map fun p => (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), ZK60.HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2)))) s = _
      rw [pairE_line]
      have hp : linePhase 1 = .h := rfl
      rw [hp]
      simp only [inChecks, linePair, Option.map_map]
      rfl
    | succ j =>
      change pairE (lineBadExtractor (fun s => (InSitesRJ.inCheckEpTrR lrV2 P s t0).map fun t => (drawTrAt P.H t 5, ZK60.HonestOpen.drawAt P.H t 4))) s = _
      rw [pairE_line]
      have hp : linePhase (j + 1 + 1) = .ep := by
        unfold linePhase
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hp]
      simp only [inChecks, linePair, Option.map_map]
      rfl

theorem pairE_outC0 (P : ShieldInstance) (s : NativeSample) (t0 : Tr) (idx : Fin (cursorSiteCounts .outC 0)) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 .outC 0 idx) s =
      linePair P.H (outChecks P s t0 (decide (idx.val = 0))) := by
  have hc : CollFireJ.collSlot .outC 0 idx.val = none := rfl
  show pairE (OutCollRJ.outSiteCR lrV2 P t0 0 idx) s = _
  unfold OutCollRJ.outSiteCR
  rw [hc]
  dsimp only [OutSitesRJ.outCSiteExtractorR]
  cases hi : idx.val with
  | zero =>
    change pairE (lineBadExtractor (fun s => (OutSitesRJ.outCheckATrR lrV2 P s t0).map fun p => (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), ZK60.HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2)))) s = _
    rw [pairE_line]
    simp only [outChecks, decide_true, ite_true, linePair, Option.map_map]
    rfl
  | succ j =>
    change pairE (lineBadExtractor (fun s => (OutSitesRJ.outCheckHTrR lrV2 P s t0).map fun p => (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), ZK60.HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2)))) s = _
    rw [pairE_line]
    have hn : decide (j + 1 = 0) = false := by simp
    rw [hn]
    simp only [outChecks, Bool.false_eq_true, ite_false, linePair, Option.map_map]
    rfl

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Option Nat
  premises o := o = some 1
  honestAccepts o := (sharedStateCursor o (fun _ => some 2) (fun s c => some (s + c))).map (fun n => n + 1) = some 4 ∧
    (sharedStateCursor o (fun _ => (none : Option Nat)) (fun s c => some (s + c))).map (fun n => n + 1) = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨some 1, rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.AstOpenExtract
