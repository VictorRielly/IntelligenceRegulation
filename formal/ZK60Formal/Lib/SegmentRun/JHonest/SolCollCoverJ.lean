/-
The corrected prefix family preserves the original refusal cover and its
per-kind budgets. Every old firing remains at the same cursor and index.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SolCollCoreJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SolCollCoverJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open JRunInterface (Cursor)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (StateReady)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (JointCoinsOk)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (TowerCoinsOk jointCfgJ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (planStepR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC)
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (TraceReachableRC InstalledLocalCoverRC)
open ZK60.Lib.SegmentRun.JHonest.InOpenRJ (HonestInDataR)
open ZK60.Lib.SegmentRun.JHonest.InDetSJ (HonestInDetR)
open ZK60.Lib.SegmentRun.JHonest.BlkDetSJ (HonestBlkDetR)
open ZK60.Lib.SegmentRun.JHonest.BlkOkRJ (BlkFactsR)
open ZK60.Lib.SegmentRun.JHonest.OutOpenRJ (HonestOutDataR)
open ZK60.Lib.SegmentRun.JHonest.OutDetSJ (HonestOutDetR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh
open ZK60.Lib.SegmentRun.JHonest.SolCollCoreJ

variable (lr : LeafRule)

/-- Same reserved failure, with the prefix extractor at each actual site. -/
noncomputable def prefixSiteFires (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample) : Prop :=
  (c ≠ .done ∧ kind.val = 2 ∧ idx.val = 0 ∧ ¬ SealedCoverRJ.SealedPremisesRC lr P t0 s) ∨
    extractorFires P (prefixSiteCR lr P t0 c kind idx) s

theorem prefixSiteFires_of_old (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample)
    (h : SealedCoverRJ.sealedSiteFiresRC lr P t0 c kind idx s) : prefixSiteFires lr P t0 c kind idx s := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (prefixSiteCR_fires lr P t0 c kind idx s h)

/-- A refusing reachable step still fires at its original site. -/
theorem prefix_fires (P : NativeWiring.ShieldInstance) (t0 : Tr) (c : Cursor) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (hc : c ≠ .done)
    (hr : StateReady s.prepared s.unusedJoint t0 c st) (htr : TraceReachableRC lr P s t0 c st)
    (hstep : planStepR lr (shieldPlanRC lr P) c s st = .error ()) :
    ∃ kind idx, prefixSiteFires lr P t0 c kind idx s := by
  obtain ⟨kind, idx, hf⟩ := SealedCoverRJ.sealedRC_fires lr P t0 c s st hc hr htr hstep
  exact ⟨kind, idx, prefixSiteFires_of_old lr P t0 c kind idx s hf⟩

/-- The corrected cover uses exactly the original cursor counts and terms. -/
noncomputable def prefixCoverRC (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    InstalledLocalCoverRC lr Unit P t0 (fun s c st => StateReady s.prepared s.unusedJoint t0 c st) where
  eventsOf c := cursorEventsOf c (prefixSiteFires lr P t0 c)
  coverOf c s st hne hr htr hstep := by
    obtain ⟨kind, idx, hf⟩ := prefix_fires lr P t0 c s st hne hr htr hstep
    refine ⟨⟨prefixSiteFires lr P t0 c kind idx, j8SiteTerm kind⟩, ?_, hf⟩
    unfold cursorEventsOf
    rw [List.mem_flatMap]
    refine ⟨kind, List.mem_finRange kind, ?_⟩
    rw [List.mem_map]
    exact ⟨idx, List.mem_finRange idx, rfl⟩

noncomputable def prefixCtx (lr : LeafRule) (Lq : ℕ) (P : NativeWiring.ShieldInstance) (t0 : Tr) (c : Cursor)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample) :
    Option (QB Lq × Finset Dig) :=
  match (prefixSiteCR lr P t0 c kind idx).trOf s, (prefixSiteCR lr P t0 c kind idx).prevOf s with
  | some tr, some x => (toQB Lq (squeezeIn tr)).map fun y => (y, badDigs ((prefixSiteCR lr P t0 c kind idx).bad x))
  | _, _ => none

/-- **At most `kPer kind · fibC` bad digests** at every site. -/
theorem prefixCtx_card (lr : LeafRule) (Lq : ℕ) (P : NativeWiring.ShieldInstance) (t0 : Tr) (c : Cursor)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample) (y : QB Lq) (B : Finset Dig)
    (h : prefixCtx lr Lq P t0 c kind idx s = some (y, B)) :
    B.card ≤ kPer gP (2 ^ 17) (2 ^ 20) kind * fibC := by
  unfold prefixCtx at h
  split at h
  · rename_i tr x _ _
    obtain ⟨y', _, e⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact (chal_bad_card shdP_U shdP_hbij _).trans (Nat.mul_le_mul_right fibC
      (((prefixSiteCR lr P t0 c kind idx).card_le x).trans (prefixSiteCR_bound lr P t0 c kind idx)))
  · cases h

/-- **A firing extractor is a hit of its site context**, when the instance hashes with `liftH G`. -/
theorem prefixCtx_hit (lr : LeafRule) (Lq : ℕ) (hLq : 47 ≤ Lq) (G : QB Lq → Dig) (P : NativeWiring.ShieldInstance)
    (hH : P.H = liftH G) (t0 : Tr) (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (s : NativeWiring.NativeSample) (hf : extractorFires P (prefixSiteCR lr P t0 c kind idx) s) :
    ∃ y B, prefixCtx lr Lq P t0 c kind idx s = some (y, B) ∧ G y ∈ B := by
  obtain ⟨tr, x, htr, hx, hmem⟩ := hf
  obtain ⟨y, hy⟩ := toQB_squeezeIn Lq hLq tr
  refine ⟨y, badDigs ((prefixSiteCR lr P t0 c kind idx).bad x), ?_, ?_⟩
  · unfold prefixCtx
    rw [htr, hx]
    simp only [hy, Option.map_some]
  · rw [hH, liftH_of_toQB G _ y hy] at hmem
    simp only [badDigs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem

theorem prefixCtx_pair (Lq : ℕ) (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample) :
    prefixCtx lr Lq P t0 c kind idx s =
      FreshLogJ.ctxOfTB Lq (SiteTailJ.pairE (prefixSiteCR lr P t0 c kind idx) s) := by
  unfold prefixCtx FreshLogJ.ctxOfTB SiteTailJ.pairE
  cases (prefixSiteCR lr P t0 c kind idx).trOf s <;>
    cases (prefixSiteCR lr P t0 c kind idx).prevOf s <;> rfl

/-- The prefix regression gives the concrete accepted and refused controls. -/
def nonVacuitySpec := SolCollCoreJ.nonVacuitySpec

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := SolCollCoreJ.nonVacuity

end ZK60.Lib.SegmentRun.JHonest.SolCollCoverJ
