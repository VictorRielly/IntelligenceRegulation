/-
The shared query-log model of the honest prover, part 38: the OUT-C stage verifier's query budget.

* **`outcVB`** and **`outcVerifyOC_bounded`**: `QLVStage.outcVerifyOC` asks at most `outcVB bd V nS lr' q` queries at a
  segment with `nS` slots (the head and the stage slot loop, the mask check at `S = 8`, the `A` and `H` opening and
  PCS checks).

The proof abstracts the two opening geometries and the stage layout (`generalize`) before the first step: the OUT-C
layout `outcLay V.pub V.geo.bLogN` has a closed site list, and the elaborator otherwise evaluates `claimB (ogeoA V)`
while checking the next goal.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a segment with two closes is refused by `outcVerifyOC` before any query
(the failure control on a concrete segment), and that run is bounded by `0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLVStage

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.QLVStageB

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLVStage (outcVerifyOC ogeoA ogeoH outcSlotsOC_bounded ebind_ret_bounded ncSeg)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLStSlots (stSlotsB)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskFieldOC_bounded maskVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpenB (claimB checkOpeningOC_bounded checkOpeningOC_claims pAtB pcsAtOC_bounded')
open ZK60.Lib.SegmentRun.JPrivacy.QLBlockB (ebind_bounded_dep)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)

section Budget

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The OUT-C verifier's budget at `nS` slots. -/
def outcVB (bd : ℕ) (V : OutcV) (nS lr' q : ℕ) : ℕ :=
  (6 + (2 + (3 + (stSlotsB V.bp (fun _ => V.bp.endpointLogN) 0 nS + 0)))) + ((maskVB bd 8 + 0 + 0) +
    ((claimB (ogeoA V) + ((ogeoA V).rows + 0)) + ((pAtB bd V.lay.logN lr' q V.lay.aRows (claimB (ogeoA V)) + 0) +
    ((claimB (ogeoH V) + ((ogeoH V).rows + 0)) + ((pAtB bd V.lay.logN lr' q V.lay.hRows (claimB (ogeoH V)) + 0) + 0)))))

/-- **The OUT-C verifier's budget.** -/
theorem outcVerifyOC_bounded (V : OutcV) (tag : MTag) (lr' q : ℕ) (seg : StageSeg) (t : Tr) (nS : ℕ)
    (hn : seg.core.slots.length = nS) :
    (outcVerifyOC lo V tag lr' q seg t).Bounded (outcVB lo.bd V nS lr' q) := by
  unfold outcVerifyOC outcVB
  generalize ogeoA V = gA
  generalize ogeoH V = gH
  generalize V.lay = ly
  refine ebind_ret_bounded _ _ _ fun _ => ebind_ret_bounded _ _ _ fun _ => ebind_ret_bounded _ _ _ fun _ =>
    ebind_ret_bounded _ _ _ fun _ => ?_
  refine ebind_bounded (OC.Bounded.mono (outcSlotsOC_bounded V seg.core t) (by rw [hn])) fun r => ?_
  refine ebind_ret_bounded _ _ _ fun _ => ?_
  refine ebind_bounded (OC.Bounded.bind (maskFieldOC_bounded lo _ _ _ _ _ _) fun _ =>
    ret_bounded (I := QB L) (O := Dig) _ 0) fun t5 => ?_
  refine ebind_ret_bounded _ _ _ fun _ => ?_
  refine ebind_bounded_dep (Q := fun _ => r.2.2.1.claims.a.length ≤ claimB gA)
    (checkOpeningOC_bounded _ _ _ t5) (checkOpeningOC_claims _ _ _ t5) fun _ hcA => ?_
  refine ebind_bounded (OC.Bounded.bind (OC.Bounded.mono (pcsAtOC_bounded' lo _ _ _ _ _ _ _ _ t5)
    (by unfold pAtB; omega)) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0) fun t6 => ?_
  refine ebind_bounded_dep (Q := fun _ => (r.2.2.1.claims.h ++ [ly.logupSumClaim]).length ≤ claimB gH)
    (checkOpeningOC_bounded _ _ _ t6) (checkOpeningOC_claims _ _ _ t6) fun _ hcH => ?_
  refine ebind_bounded (OC.Bounded.bind (OC.Bounded.mono (pcsAtOC_bounded' lo _ _ _ _ _ _ _ _ t6)
    (by unfold pAtB; omega)) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0) fun t7 => ?_
  exact ret_bounded (I := QB L) (O := Dig) _ 0

end Budget

/-! ## Non-vacuity -/

section NonVac

/-- **Failure control.** The OUT-C verifier refuses a segment with two closes, with no query. -/
theorem ncOutc_closes (V : OutcV) (tag : MTag) (lr' q : ℕ) (t : Tr) (G : QB 64 → Dig) :
    (outcVerifyOC lrV2OC V tag lr' q ncSeg t).run G
      = .error "classifier: stage OUT-C's segment parts are not the run schedule's" := rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := StageSeg
  premises s := s = ncSeg
  honestAccepts s := s.closes.length = 2 ∧ ∀ (V : OutcV) (tag : MTag) (t : Tr),
    (outcVerifyOC (L := 64) lrV2OC V tag 2 256 s t).Bounded 0 ∧ ∀ G : QB 64 → Dig,
    (outcVerifyOC lrV2OC V tag 2 256 s t).run G
      = .error "classifier: stage OUT-C's segment parts are not the run schedule's"

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨ncSeg, rfl, rfl, fun V tag t => ⟨trivial, fun G => ncOutc_closes V tag 2 256 t G⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLVStageB
