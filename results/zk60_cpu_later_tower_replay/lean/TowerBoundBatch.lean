import TowerFirstAtSource
import TowerFirstCounter
import TowerLaterSchedule

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 260000

namespace TowerFold

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn MTag Fp2)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (BlockSrc Batch Role WTerm)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 firstBlockReplayR)
open SlotVerify (HashAgrees)
open SlotIrEval (toWord)
open alloc.vec (Vec)
open private TowerFold.firstResultView from TowerFirstNative
open private TowerTerm.keyFits from TowerTermRun

theorem result_witness_of_view {A B : Type} (run : Result A) (view : A → B) (expected : B)
    (checked : (do let returned ← run; ok (view returned)) = ok expected) :
    ∃ returned, run = ok returned ∧ view returned = expected := by
  cases run using Result.cases with
  | div => simp at checked
  | vis _ _ => simp at checked
  | ret returned => exact ⟨returned, rfl, Result.ok_injective (by simpa only [bind_ok] using checked)⟩

/-- Replay from the batch actually returned by the native claim bind. -/
theorem first_at_bound_batch_refines {Backend Merkle : Type} {K : Type} [Field K] [Algebra GF K]
    (step : StepHash Backend) (hash : Backend) (impl : cpu_merkle_authenticate.MerkleHash Merkle)
    (merkle : Merkle) (H : HIn → Dig) (agrees : HashAgrees step hash H)
    (merkleAgrees : CpuMerkleAuthenticate.HashAgrees impl merkle H)
    (u : K) (sq : u ^ 2 = algebraMap GF K 7) (tags : Role → MTag)
    (key parent aRoot hRoot : Array U8 32#usize)
    (authentication : old_columns.FirstShapes)
    (auth : TowerColumn.FirstShapesAgree tags (blockFirstGeometry (toExecDig key) 21) authentication)
    (authRounds : authentication.rounds.val = 7)
    (batch : batch_claims.ClaimBatch)
    (accepted : ClaimBind.batchShape batch = (128#usize, 1048576#usize, 7#usize, true))
    (proof : replay_first.DecodedFirst) (src : BlockSrc) (draws : List Fp2)
    (weighted : List WTerm)
    (batched : sourceBatch src draws = some (toWord batch.target, weighted))
    (ports : batch.terms.val.map ClaimBind.nativeTermValue = weighted.map ClaimBind.weightedTermValue)
    (termFacts : ∀ t ∈ weighted, TowerTerm.keyFits 1048576 (TowerTerm.weightedWord t).1 ∧
      TowerTerm.keyCanon (TowerTerm.weightedWord t).1) :
    ∃ result, replay_first.replay_first step impl hash merkle key installedFirstGeometry authentication
        installedBatGeometry batch parent aRoot hRoot proof = ok result ∧
      TowerFold.firstResultView result =
        firstBlockReplayR lrV2 H tags (blockFirstGeometry (toExecDig key) 21) (toExecDig key) 21 true
          src (toExecDig parent) draws (toExecDig aRoot) (toExecDig hRoot) (viewFirstRung proof) ∧
      ∀ out, result = .Ok out → out.tr.counter.val ≤ 628 := by
  let geo := blockFirstGeometry (toExecDig key) 21
  let next := fun (input : Fp2 × List WTerm) =>
    (firstScalar H geo (toExecDig key) (toExecDig parent) (toExecDig aRoot) (toExecDig hRoot)
      true input.1 (viewFirstRung proof).fold).bind
      (replayAfterScalar lrV2 H tags geo 21 true (toExecDig aRoot) (toExecDig hRoot)
        (viewFirstRung proof) input.2)
  have geometryRounds : geo.k = 7 := by change ZK60.B6b.rowVars 76 = 7; decide +kernel
  have geometryWidth : geo.a.width = 1048576 := rfl
  have geometryRows : geo.a.rows = 36 := rfl
  have modelReplay :
      firstBlockReplayR lrV2 H tags geo (toExecDig key) 21 true src (toExecDig parent) draws
        (toExecDig aRoot) (toExecDig hRoot) (viewFirstRung proof) =
      next (toWord batch.target, weighted) := by
    rw [first_replay_scalar_split]
    have joined : (sourceBatch src draws).bind next = next (toWord batch.target, weighted) := by
      rw [batched, Option.bind_some]
    simpa only [sourceBatch, next, geometryRounds, geometryWidth, geometryRows, Option.bind_eq_bind,
      Option.bind_assoc] using joined
  have layout : ∀ t ∈ weighted, TowerTerm.keyFits geo.a.width (TowerTerm.weightedWord t).1 := by
    rw [geometryWidth]
    exact fun t found => (termFacts t found).1
  have canonical : ∀ t ∈ weighted, TowerTerm.keyCanon (TowerTerm.weightedWord t).1 :=
    fun t found => (termFacts t found).2
  have nativeFits := TowerBatch.native_term_fit_of_ports geo.a.width batch.terms.val weighted ports layout
  have computed := replay_first_refines step hash impl merkle H agrees merkleAgrees u sq tags
    key parent aRoot hRoot batch authentication auth authRounds accepted proof weighted
    nativeFits layout canonical ports
  obtain ⟨result, ran, same⟩ := result_witness_of_view _ TowerFold.firstResultView _ computed
  refine ⟨result, ran, same.trans modelReplay.symm, ?_⟩
  intro out outcome
  have emitted : next (toWord batch.target, weighted) = some (TowerLater.readBatch out) := by
    rw [outcome] at same
    exact same.symm
  have counter := first_child_counter step hash H agrees tags key parent aRoot hRoot batch accepted proof
    weighted (TowerLater.readBatch out) emitted
  change out.tr.counter.bv.toNat ≤ 628
  simpa only [TowerLater.readBatch, SlotVerify.modelTr, UInt64.toNat_ofBitVec] using counter

#print axioms result_witness_of_view
#print axioms first_at_bound_batch_refines

end TowerFold
