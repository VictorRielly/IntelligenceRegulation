/-
J8 completeness, the squeeze-freshness premise, part 20 (item 3 of the session-45 brief): **the run key of the state
at every cursor**.

`SiteTailJ.squeezeFreshSR_of_disc` asks that each site transcript carry the run key. Every site is read from the
canonical state `TraceStateRJ.traceStateAtRC lrV2` at its cursor, so it suffices that that state's transcript carries
the start transcript's key:

* **`reach_of_traceStateFromRC`**: a state the walk names along a `next`-chain of cursors (none `.done`) from a
  reachable state is reachable (`RefusalFrameRJ.TraceReachableRC`); **`reach_of_traceStateAtRC`**: every state
  `traceStateAtRC lr` names is reachable (the converse of `TraceStateRJ.traceStateAtRC_of_traceReachable`);
* **`traceStateAtRC_key`**: its transcript carries the start's key, when the start's key is some and the joint coins
  are well formed (through `CensusReadyRJ.stateReadyT_reachableRC`);
* **`stateKeyS`**: at S's objects, the state's transcript key is the run key `cfg.key` at every oracle and coins, when
  the run key is some (a field of the public pins `JConfigPinsS`: `keySome`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the cursor list is a `next`-chain from `.inC` with no `.done`; failure
control: the chain breaks if a cursor is skipped (`[.inC, .outC]` is not a chain), so the chain premise is
load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteTailJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SiteKeyJ

open ZK60 ZK60.Exec ZK60.J
open JRunInterface (Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (planStepR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC)
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (TraceReachableRC startOfRC)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateFromRC traceStateAtRC)
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (JointCoinsOk)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. Reachability of the named states -/

section Reach

/-- **A `next`-chain of cursors** from `a`. -/
def nextChainB : Cursor → List Cursor → Bool
  | _, [] => true
  | a, b :: l => decide (b = a.next) && nextChainB b l

variable (lr : LeafRule) (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr) (c : Cursor)

/-- **The walk names reachable states** along a `next`-chain of cursors from a reachable state. -/
theorem reach_of_traceStateFromRC : ∀ (cs : List Cursor) (c0 : Cursor) (st st' : WireRun.RunState ProverTower.Committed),
    nextChainB c0 cs = true → (∀ x ∈ c0 :: cs, x ≠ .done) →
    TraceReachableRC lr P s t0 c0 st → traceStateFromRC lr P s (c0 :: cs) st c = some st' →
    TraceReachableRC lr P s t0 c st'
  | cs, c0, st, st', hch, hnd, htr, h => by
    unfold traceStateFromRC at h
    by_cases hc : c0 = c
    · rw [if_pos hc] at h
      cases h
      exact hc ▸ htr
    · rw [if_neg hc] at h
      cases hp : planStepR lr (shieldPlanRC lr P) c0 s st with
      | error e => simp only [hp] at h; cases h
      | ok p =>
        obtain ⟨st1, f⟩ := p
        simp only [hp] at h
        cases cs with
        | nil => unfold traceStateFromRC at h; cases h
        | cons c1 cs' =>
          have hch2 : decide (c1 = c0.next) = true ∧ nextChainB c1 cs' = true := by
            unfold nextChainB at hch
            exact Bool.and_eq_true_iff.mp hch
          have hc1 : c1 = c0.next := of_decide_eq_true hch2.1
          have hch' := hch2.2
          have htr1 : TraceReachableRC lr P s t0 c1 st1 :=
            TraceReachableRC.step (hnd c0 (List.mem_cons_self ..)) hc1 htr hp
          exact reach_of_traceStateFromRC cs' c1 st1 st' hch'
            (fun x hx => hnd x (List.mem_cons_of_mem _ hx)) htr1 h

/-- The cursor list is a `next`-chain from `.inC`. -/
theorem orderedCursors_nextChainB : nextChainB .inC orderedCursors.tail = true := by decide

theorem orderedCursors_not_done : ∀ x ∈ (Cursor.inC :: orderedCursors.tail), x ≠ .done := by decide

/-- **Every state `traceStateAtRC` names is reachable.** -/
theorem reach_of_traceStateAtRC (st : WireRun.RunState ProverTower.Committed)
    (h : traceStateAtRC lr P s t0 c = some st) : TraceReachableRC lr P s t0 c st := by
  unfold traceStateAtRC at h
  cases h0 : startOfRC lr P s t0 with
  | none => rw [h0] at h; cases h
  | some st0 =>
    rw [h0] at h
    exact reach_of_traceStateFromRC lr P s t0 c orderedCursors.tail .inC st0 st orderedCursors_nextChainB
      orderedCursors_not_done (TraceReachableRC.start h0) h

/-- **The named state's transcript carries the start's key.** -/
theorem traceStateAtRC_key (hkey : t0.key.isSome = true) (hJC : JointCoinsOk s)
    (st : WireRun.RunState ProverTower.Committed) (h : traceStateAtRC lr P s t0 c = some st) :
    st.transcript.key = t0.key :=
  (CensusReadyRJ.stateReadyT_reachableRC lr P s t0 hkey hJC c st (reach_of_traceStateAtRC lr P s t0 c st h)).ready.keyed

end Reach

/-! ## 2. At S's objects -/

section S

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1 ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS dT0R_key dSampleS_jointCoins)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- **At S's objects the state's transcript carries the run key**, at every oracle, coins and cursor. -/
theorem stateKeyS (hks : cfg.key.isSome = true) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor)
    (st : WireRun.RunState ProverTower.Committed)
    (h : traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c = some st) :
    st.transcript.key = cfg.key := by
  have hk0 := dT0R_key Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)
  refine (traceStateAtRC_key lrV2 _ _ _ c (by rw [hk0]; exact hks)
    (dSampleS_jointCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st h).trans hk0

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a cursor list after `.inC`; premise: it is the deployed list's tail; conclusion: it is a
`next`-chain from `.inC` with no `.done`; failure control: `[.outC]` after `.inC` is not a chain. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Cursor
  premises l := l = orderedCursors.tail
  honestAccepts l := nextChainB .inC l = true ∧ (∀ x ∈ (Cursor.inC :: l), x ≠ .done) ∧
    nextChainB .inC [.outC] = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨orderedCursors.tail, rfl, orderedCursors_nextChainB, orderedCursors_not_done, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.SiteKeyJ
