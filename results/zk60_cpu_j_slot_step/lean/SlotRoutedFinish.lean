import SlotRoutedClaims
import SlotRoutedFinishAcc

set_option autoImplicit false

namespace SlotVerify.Routed

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Tr)
open ZK60.Exec.Block (BlockParams Hist SlotDef SlotRec Acc slotShape)
open ZK60.J (Lane TermClaim)
open ZK60.J.Blk (jSlotClaims)
open SlotIrEval (values)
open SlotVerify.Accumulate (modelAcc modelClaims modelPrivate mainSlice vec_read)
open SlotVerify.Whole (modelStepResult proofOf finish AccReady DefinitionData DefinitionDataMatches)
open private main_slice extension_slice from SlotAccumulator

abbrev StepOutcome :=
  core.result.Result (slot_step.Accepted × Records) routed_step.RoutedRefusal

abbrev NativeResult := StepOutcome × Transcript × accumulator.Accumulator

def modelRoutedResult (P : BlockParams) (slot : Nat) (names : U32 → String) (proof : Proof)
    (result : NativeResult) : Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr) :=
  match result.1 with
  | .Err .TerminalLayout => .error "joint boundary: unexpected block terminal layout"
  | .Err .TerminalRecord => .error "joint boundary: terminal record"
  | .Err (.Step cause) =>
    (modelStepResult P slot names proof (.Err cause, result.2.1, result.2.2)).map
      (fun (r, acc, t) => (r, acc, [], t))
  | .Ok (value, records) =>
    (modelStepResult P slot names proof (.Ok value, result.2.1, result.2.2)).map
      (fun (r, acc, t) => (r, acc, modelRecords records, t))

def finishModel (P : BlockParams) (sel : Option Lane) (df : SlotDef) (acc : Acc)
    (raw : Except String (SlotRec × Acc × Tr)) : Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr) := do
  let (r, updated, tr) ← raw
  let (claims, records) ← jSlotClaims P sel r.rho r.es r.terms df.tabs 0 acc.claims []
  pure (r, { updated with claims }, records, tr)

theorem finishNative_checked (P : BlockParams) (schedule : accumulator.Schedule)
    (e : slot_step.Entry) (data : DefinitionData) (df : SlotDef) (lane : Option routed_step.Lane)
    (names : U32 → String) (p : Proof) (draws : WordsVec) (v : Verified) (ending : Transcript)
    (acc : accumulator.Accumulator) (relation : DefinitionDataMatches P e.slot.val data df)
    (ready : AccReady P schedule acc e.slot data v p) :
    ∃ out : StepOutcome × accumulator.Accumulator,
      routed_step.finish_routed acc schedule e data lane p draws v = ok out ∧
      modelRoutedResult P e.slot.val names p (out.1, ending, out.2) =
        finishModel P (lane.map modelLane) df (modelAcc acc)
          (finish P e.slot.val (values draws.deref) (proofOf p) (modelAcc acc) df
            (.ok (modelOut v), modelTr ending)) := by
  let main := data.core.main_rounds
  let full := v.challenges.deref
  have count : main.val = (slotShape P e.slot.val).1 := relation.main
  have tables :
      data.private_tables.deref.val.map modelPrivate = SlotVerify.Accumulate.privateTables df.tabs := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using relation.claimTables
  obtain ⟨state, claimsRun, claimsModel⟩ := routed_claims_refine P schedule lane acc.claims data.private_tables.deref
    (mainSlice full main) (full.drop main) p.terminals.deref df.tabs tables ready.tables ready.claims
  have first : values (mainSlice full main) = (modelOut v).rhoFull.take (slotShape P e.slot.val).1 := by
    simp only [values, mainSlice, Slice.from_val, List.map_take, modelOut, full, alloc.vec.Vec.deref, count]
  have rest : values (full.drop main) = (modelOut v).rhoFull.drop (slotShape P e.slot.val).1 := by
    simp only [values, Slice.drop, Slice.from_val, List.map_drop, modelOut, full, alloc.vec.Vec.deref, count]
  have terms : values p.terminals.deref = (proofOf p).terms := by
    simp only [values, proofOf, modelProof, alloc.vec.Vec.deref, Slice.from_val]
  have initialClaims : (modelAcc acc).claims = modelClaims acc.claims := rfl
  rw [first, rest, terms, ← initialClaims] at claimsModel
  have shape := vec_read schedule.shape e.slot ready.fits.slotBound
  have splitAt :
      (schedule.shape.val[e.slot.val]'ready.fits.slotBound).main = main := ready.main
  have sameSlice : v.challenges.slice = full := by
    apply (Slice.eq_iff _ _).mpr
    simp only [full, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val]
  have mainIndex : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp2)
      v.challenges ⟨main⟩ = ok (mainSlice full main) := by
    unfold alloc.vec.Vec.index
    rw [sameSlice]
    exact main_slice full main ready.cut
  have restIndex : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp2)
      v.challenges ⟨main⟩ = ok (full.drop main) := by
    unfold alloc.vec.Vec.index
    rw [sameSlice]
    exact extension_slice full main ready.cut
  cases passed : state.2.2 with
  | false =>
    refine ⟨(.Err .TerminalRecord, { acc with claims := state.1 }), ?_, ?_⟩
    · simp only [routed_step.finish_routed, shape, bind_ok, splitAt, mainIndex, restIndex, claimsRun, finishState, passed,
        Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [modelState, passed, Bool.false_eq_true, ↓reduceIte] at claimsModel
      simp only [modelRoutedResult, finishModel, finish, Bind.bind, Except.bind]
      rw [← claimsModel]
  | true =>
    obtain ⟨updated, completeRun, completeModel⟩ := advance_refines P schedule e.slot data df p v acc state.1 relation ready
    refine ⟨(.Ok (⟨draws, v⟩, state.2.1), updated), ?_, ?_⟩
    · simp only [routed_step.finish_routed, shape, bind_ok, splitAt, mainIndex, restIndex, claimsRun, finishState, passed, ↓reduceIte]
      calc _ = (do
          let next ← advance schedule e.slot data p v acc state.1
          ok (.Ok (⟨draws, v⟩, state.2.1), next)) := by
            simp only [advance, Aeneas.Std.bind_assoc, bind_ok]
            rfl
        _ = _ := by simp only [completeRun, bind_ok]
    · simp only [modelState, passed, ↓reduceIte] at claimsModel
      simp only [modelRoutedResult, modelStepResult, Except.map, finishModel, finish, Bind.bind, Except.bind]
      rw [← claimsModel, completeModel]
      simp only [pure, Except.pure, proofOf, modelOut, modelProof, values, alloc.vec.Vec.deref, Slice.from_val]

end SlotVerify.Routed

#print axioms SlotVerify.Routed.finishNative_checked
