import ClaimBatchNative
import TowerFirstNative
import TowerFirstTermFit
import TowerFirstReplay

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 230000
set_option maxRecDepth 128

namespace TowerFold

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn MTag Fp2)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (BlockSrc Batch Role WTerm claimBatch)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 firstBlockReplayR)
open SlotVerify (HashAgrees)
open SlotIrEval (toWord)
open alloc.vec (Vec)
open private TowerFold.firstResultView from TowerFirstNative
open private TowerTerm.keyFits from TowerTermRun

def sourceBatch (src : BlockSrc) (weights : List Fp2) : Option (Fp2 × List WTerm) := do
  guard (src.a ≠ [] ∧ src.h ≠ [] ∧ src.auditOk = true)
  claimBatch 7 1048576 true [(0, src.a), (36, src.h)] weights

theorem model_batch_source (a h : Slice batch_claims.SourceClaim) (weights : List Fp2) :
    ClaimBind.modelBatch a h true weights =
      (sourceBatch (ClaimBind.preparedSource a h) weights).map
        (fun (target, terms) => (target, terms.map ClaimBind.weightedTermValue)) := by
  simp only [ClaimBind.modelBatch, sourceBatch, Option.bind_eq_bind, Option.map_bind, Function.comp_apply]

theorem first_at_source_refines {Backend Merkle : Type} {K : Type} [Field K] [Algebra GF K]
    (step : StepHash Backend) (hash : Backend) (impl : cpu_merkle_authenticate.MerkleHash Merkle)
    (merkle : Merkle) (H : HIn → Dig) (agrees : HashAgrees step hash H)
    (merkleAgrees : CpuMerkleAuthenticate.HashAgrees impl merkle H)
    (u : K) (sq : u ^ 2 = algebraMap GF K 7) (tags : Role → MTag)
    (key parent aRoot hRoot : Array U8 32#usize)
    (authentication : old_columns.FirstShapes)
    (auth : TowerColumn.FirstShapesAgree tags (blockFirstGeometry (toExecDig key) 21) authentication)
    (authRounds : authentication.rounds.val = 7)
    (a h : Slice batch_claims.SourceClaim) (aDraws hDraws : Slice field.Fp2)
    (placed : ClaimBind.InstalledClaimInputs a h)
    (aCount : a.length = aDraws.length) (hCount : h.length = hDraws.length)
    (proof : replay_first.DecodedFirst)
    (termFacts : ∀ value weighted,
      sourceBatch (ClaimBind.preparedSource a h) (aDraws.val.map toWord ++ hDraws.val.map toWord) =
        some (value, weighted) →
      ∀ t ∈ weighted, TowerTerm.keyFits 1048576 (TowerTerm.weightedWord t).1 ∧
        TowerTerm.keyCanon (TowerTerm.weightedWord t).1) :
    (do
      let b ← batch_claims.from_weighted ClaimBind.shieldALayout ClaimBind.shieldHLayout a h aDraws hDraws true
      match b with
      | .Err _ => ok none
      | .Ok batch => do
        let result ← replay_first.replay_first step impl hash merkle key installedFirstGeometry authentication
          installedBatGeometry batch parent aRoot hRoot proof
        ok (TowerFold.firstResultView result)) =
    ok (firstBlockReplayR lrV2 H tags (blockFirstGeometry (toExecDig key) 21) (toExecDig key) 21 true
      (ClaimBind.preparedSource a h) (toExecDig parent) (aDraws.val.map toWord ++ hDraws.val.map toWord)
      (toExecDig aRoot) (toExecDig hRoot) (viewFirstRung proof)) := by
  let geo := blockFirstGeometry (toExecDig key) 21
  let src := ClaimBind.preparedSource a h
  let weights := aDraws.val.map toWord ++ hDraws.val.map toWord
  let model := sourceBatch src weights
  let advance := fun (input : Fp2 × List WTerm) =>
    (firstScalar H geo (toExecDig key) (toExecDig parent) (toExecDig aRoot) (toExecDig hRoot)
      true input.1 (viewFirstRung proof).fold).bind
      (replayAfterScalar lrV2 H tags geo 21 true (toExecDig aRoot) (toExecDig hRoot)
        (viewFirstRung proof) input.2)
  have geometryRounds : geo.k = 7 := by change ZK60.B6b.rowVars 76 = 7; decide +kernel
  have geometryWidth : geo.a.width = 1048576 := rfl
  have geometryRows : geo.a.rows = 36 := rfl
  have modelReplay : firstBlockReplayR lrV2 H tags geo (toExecDig key) 21 true
      src (toExecDig parent) weights (toExecDig aRoot) (toExecDig hRoot) (viewFirstRung proof) =
      model.bind advance := by
    rw [first_replay_scalar_split]
    simp only [model, sourceBatch, advance, geometryRounds, geometryWidth, geometryRows, Option.bind_eq_bind,
      Option.bind_assoc]
  change _ = ok (firstBlockReplayR lrV2 H tags geo (toExecDig key) 21 true src (toExecDig parent)
    weights (toExecDig aRoot) (toExecDig hRoot) (viewFirstRung proof))
  rw [modelReplay]
  obtain ⟨b, batchRun, batchShape, observed⟩ :=
    ClaimBind.native_installed_batch a h aDraws hDraws true placed aCount hCount
  rw [model_batch_source] at observed
  change ClaimBind.batchObservation b =
    model.map (fun (target, terms) => (target, terms.map ClaimBind.weightedTermValue)) at observed
  rw [batchRun, bind_ok]
  cases outcome : model with
  | none =>
    cases b with
    | Err _ => rfl
    | Ok _ => simp [outcome, ClaimBind.batchObservation] at observed
  | some data =>
    obtain ⟨target, weighted⟩ := data
    cases b with
    | Err _ => simp [outcome, ClaimBind.batchObservation] at observed
    | Ok batch =>
      have matched : (toWord batch.target, batch.terms.val.map ClaimBind.nativeTermValue) =
          (target, weighted.map ClaimBind.weightedTermValue) := by
        apply Option.some.inj
        simpa only [outcome, ClaimBind.batchObservation, Option.map_some] using observed
      have sameTarget : toWord batch.target = target := congrArg Prod.fst matched
      have termsEq : batch.terms.val.map ClaimBind.nativeTermValue = weighted.map ClaimBind.weightedTermValue :=
        congrArg Prod.snd matched
      have facts := termFacts target weighted outcome
      have layout : ∀ t ∈ weighted, TowerTerm.keyFits geo.a.width (TowerTerm.weightedWord t).1 := by
        rw [geometryWidth]
        exact fun t h => (facts t h).1
      have points : ∀ t ∈ weighted, TowerTerm.keyCanon (TowerTerm.weightedWord t).1 := fun t h => (facts t h).2
      have termFit := TowerBatch.native_term_fit_of_ports geo.a.width batch.terms.val weighted termsEq layout
      have folded := replay_first_refines step hash impl merkle H agrees merkleAgrees u sq tags
        key parent aRoot hRoot batch authentication auth authRounds (batchShape batch rfl) proof weighted
        termFit layout points termsEq
      rw [sameTarget] at folded
      simpa only [advance, Option.bind_some] using folded

#print axioms first_at_source_refines

end TowerFold
