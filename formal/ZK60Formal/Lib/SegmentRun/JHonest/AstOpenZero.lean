/- The opening extractors expressed through the shared endpoint anchors. -/
import ZK60Formal.Lib.SegmentRun.JHonest.AstOpenExtract

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 200000
set_option maxRecDepth 512

namespace ZK60.Lib.SegmentRun.JHonest.AstOpenZero

open ZK60 ZK60.Exec ZK60.Circuit
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeSample)
open ZK60.Lib.SegmentRun.JHonest.AstOpenPhase (Phase)
open ZK60.Lib.SegmentRun.JHonest.AstOpenShared
open ZK60.Lib.SegmentRun.JHonest.AstOpenAt
open ZK60.Lib.SegmentRun.JHonest.AstOpenSelect
open ZK60.Lib.SegmentRun.JHonest.AstOpenExtract
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)

open ZK60.Lib.SegmentRun.JHonest.AstOpenExtract
open ZK60.Lib.SegmentRun.JHonest.AstOpenS (proxStep)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (drawTrAt unitZeroExtractor)

theorem pairE_zero (f : NativeSample → Option Tr) (s : NativeSample) :
    pairE (unitZeroExtractor f) s = (f s).map (fun t => (t, zeroSet (0, 0) [])) := by
  unfold pairE unitZeroExtractor
  dsimp only
  cases f s <;> rfl

theorem tailPair_claim (H : HIn → Dig) (r : Option (Tr × ℕ × ℕ)) (j : ℕ) :
    tailPair H r (fun y => if j < y.1 then some j else none) zeroSet =
      (match r with
        | some (t, n, _) => if j < n then some (drawTrAt H t j) else none
        | none => none).map
        (fun t => (t, zeroSet (0, 0) [])) := by
  cases r with
  | none => rfl
  | some a =>
    rcases a with ⟨t, n, prox⟩
    unfold tailPair
    dsimp only [Option.bind_some]
    split <;> rfl

theorem tailPair_prox (H : HIn → Dig) (r : Option (Tr × ℕ × ℕ))
    (hb : ∀ t y, r = some (t, y) → y.1 + y.2 + 1 ≤ 115) :
    tailPair H r proxStep zeroSet =
      (match r with | some (t, n, prox) => some (drawTrAt H t (n + prox)) | none => none).map
        (fun t => (t, zeroSet (0, 0) [])) := by
  cases r with
  | none => rfl
  | some a =>
    rcases a with ⟨t, n, prox⟩
    have h := hb t (n, prox) rfl
    unfold tailPair
    dsimp only [Option.bind_some]
    unfold proxStep
    rw [ite_eq_left h]
    rfl

theorem tailPair_ep (H : HIn → Dig) (r : Option Tr) (j : ℕ) :
    tailPair H (r.map (fun t => (t, (0, 4)))) (fun _ => some j) zeroSet =
      (match r with | some t => some (drawTrAt H t j) | none => none).map (fun t => (t, zeroSet (0, 0) [])) := by
  cases r <;> rfl

theorem pairE_inC1 (P : ShieldInstance) (s : NativeSample) (t0 : Tr)
    (idx : Fin (cursorSiteCounts .inC 1)) (hi : idx.val < 32772)
    (hb : ∀ p t y, inChecks P s t0 p = some (t, y) → y.1 + y.2 + 1 ≤ 115) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 .inC 1 idx) s =
      tailPair P.H (inChecks P s t0 (zeroPhase false idx.val)) (zeroStep false idx.val) zeroSet := by
  have hc : CollFireJ.collSlot .inC 1 idx.val = none := by
    change (if 32772 ≤ idx.val ∧ idx.val < 32781 then some (true, idx.val - 32772) else none) = none
    rw [ite_eq_right (by omega)]
  show pairE (InCollRJ.inSiteCR lrV2 P t0 1 idx) s = _
  unfold InCollRJ.inSiteCR
  rw [hc]
  dsimp only [InSitesRJ.inCSiteExtractorR]
  rw [pairE_zero]
  unfold InSitesRJ.incOpenZeroTrR zeroPhase zeroStep
  simp only [Bool.false_eq_true, ite_false]
  by_cases h0 : idx.val < 16384
  · simp only [h0, ite_true, show idx.val ≤ 16384 by omega, inChecks]
    exact (tailPair_claim P.H _ _).symm
  · rw [ite_eq_right h0]
    by_cases h1 : idx.val = 16384
    · simp only [h1, le_refl, Nat.lt_irrefl, ite_true, ite_false, inChecks]
      exact (tailPair_prox P.H _ (hb .a)).symm
    · have h1' : ¬ idx.val ≤ 16384 := by omega
      rw [ite_eq_right h1, ite_eq_right h1']
      by_cases h2 : idx.val < 32769
      · simp only [h0, h1, h2, ite_true, ite_false, show idx.val ≤ 32769 by omega, inChecks]
        exact (tailPair_claim P.H _ _).symm
      · rw [ite_eq_right h2]
        by_cases h3 : idx.val = 32769
        · simp only [h3, le_refl, Nat.lt_irrefl, ite_true, ite_false, inChecks]
          exact (tailPair_prox P.H _ (hb .h)).symm
        · have h3' : ¬ idx.val ≤ 32769 := by omega
          rw [ite_eq_right h3, ite_eq_right h3']
          by_cases h4 : idx.val = 32770
          · simp only [h4, ite_true, inChecks]
            exact (tailPair_ep P.H _ 0).symm
          · have h5 : idx.val = 32771 := by omega
            simp only [h5, ite_true, inChecks]
            exact (tailPair_ep P.H _ 4).symm

theorem pairE_outC1 (P : ShieldInstance) (s : NativeSample) (t0 : Tr)
    (idx : Fin (cursorSiteCounts .outC 1)) (hi : idx.val < 24002)
    (hb : ∀ isA t y, outChecks P s t0 isA = some (t, y) → y.1 + y.2 + 1 ≤ 115) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 .outC 1 idx) s =
      tailPair P.H (outChecks P s t0 (decide (idx.val ≤ 12000))) (zeroStep true idx.val) zeroSet := by
  have hc : CollFireJ.collSlot .outC 1 idx.val = none := by
    change (if 24002 ≤ idx.val ∧ idx.val < 24132 then some (false, idx.val - 24002) else none) = none
    rw [ite_eq_right (by omega)]
  show pairE (OutCollRJ.outSiteCR lrV2 P t0 1 idx) s = _
  unfold OutCollRJ.outSiteCR
  rw [hc]
  dsimp only [OutSitesRJ.outCSiteExtractorR]
  rw [pairE_zero]
  unfold OutSitesRJ.outOpenZeroTrR zeroStep
  simp only [ite_true]
  by_cases h0 : idx.val < 12000
  · have hle : idx.val ≤ 12000 := by omega
    simp only [h0, ite_eq_left, hle, decide_true, outChecks]
    exact (tailPair_claim P.H _ _).symm
  · rw [ite_eq_right h0]
    by_cases h1 : idx.val = 12000
    · simp only [h1, le_refl, Nat.lt_irrefl, ite_true, ite_false, decide_true, outChecks]
      exact (tailPair_prox P.H _ (hb true)).symm
    · have h1' : ¬ idx.val ≤ 12000 := by omega
      simp only [h1, ite_false, h1', decide_false, outChecks, Bool.false_eq_true]
      by_cases h2 : idx.val < 24001
      · simp only [h0, h2, ite_true, ite_false]
        exact (tailPair_claim P.H _ _).symm
      · have h3 : idx.val = 24001 := by omega
        simp only [h3, ite_true]
        exact (tailPair_prox P.H _ (hb false)).symm

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises j := j = 32771
  honestAccepts j := zeroStep false j (0, 4) = some 4 ∧ zeroStep false (j + 1) (0, 4) = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(32771 : ℕ), rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.AstOpenZero
