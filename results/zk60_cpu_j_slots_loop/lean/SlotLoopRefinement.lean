import SlotLoopNative
import SlotLoopBounds

set_option autoImplicit false

namespace SlotVerify.Ordered

open Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (HIn Dig Fp2 Tr)
open ZK60.Exec.Block
open ZK60.J (Lane TermClaim)
open ZK60.J.Blk (jSlotStep jSlotsLoop)
open SlotIrEval (toWord)
open SlotVerify.Accumulate (modelAcc modelClaims ClaimCapacity)
open SlotVerify.Whole (BuiltDefinition AccReady proofOf)
open SlotVerify.Routed (RoutesMatch BuilderAgreesOnDraws modelRoutedResult modelRecords)
open ZK60.Exec.Slot (slotVerifyW)

/-- The entry vector is the checked decoder's ordered block schedule. -/
structure ScheduleLimits {Backend Builder : Type} (program : Program Backend Builder)
    (P : BlockParams) : Prop where
  length : program.entries.length = program.proofs.length
  bounded : program.proofs.length ≤ 23
  ordinal : ∀ i (h : i < program.entries.length), program.entries.val[i].slot.val = i
  terms : ∀ i, i < program.proofs.length → slotTerms P i ≤ 32

/-- A prefix reachable in this native call by successful loop iterations. -/
inductive Reached {Backend Builder : Type} (program : Program Backend Builder)
    (initial : Transcript) (start : accumulator.Accumulator) (seed : slots_loop.History) :
    Usize → Transcript → accumulator.Accumulator → slots_loop.History → Completed → Prop where
  | initial : Reached program initial start seed 0#usize initial start seed (alloc.vec.Vec.new _)
  | advance {i next t t' acc after history past completed prior} :
    Reached program initial start seed i t acc history completed →
    bodyAt program t acc history completed i = ok (cont (t', after, past, prior, none, next)) →
    Reached program initial start seed next t' after past prior

structure LocalRoom (acc : accumulator.Accumulator) (i : Nat) : Prop where
  priorChallenges : acc.challenges.length = i
  priorScalars : acc.scalars.deref.length = i
  regular : acc.functionals.length + 2 ≤ Usize.max
  host : acc.host_functionals.length + 1 ≤ Usize.max
  claims : ClaimCapacity acc.claims 32

structure StepInputs {Backend Builder : Type} (program : Program Backend Builder)
    (H : HIn → Dig) (P : BlockParams) (k : Nat) (names : U32 → String)
    (t : Transcript) (acc : accumulator.Accumulator) (history : slots_loop.History)
    (e : slot_step.Entry) (proof : Proof) : Prop where
  builder : BuilderAgreesOnDraws program.hashFn program.hash
    (slots_loop.AtHistory.Insts.Slot_ir_evalSlot_stepDefinitionBuilder program.builderFn)
    ⟨program.builder, history⟩ names P e (modelHistory history) t
  route : RoutesMatch program.routes k
  draws : e.draw_count.val = P.draws e.slot.val
  counter : t.counter.val + e.draw_count.val ≤ U64.max
  expected : e.expected_terms.val = slotTerms P e.slot.val
  shift : (slotShape P e.slot.val).1 < UScalarTy.Usize.numBits
  geometry : ∀ after data df, BuiltDefinition program.hashFn program.hash
      (slots_loop.AtHistory.Insts.Slot_ir_evalSlot_stepDefinitionBuilder program.builderFn)
      ⟨program.builder, history⟩ H P (modelHistory history) t e after data df →
    slotDefChecks P e.slot.val (modelAcc acc) df = .ok () → StepGeometry after data.core acc.scalars.deref
  capacity : ∀ after data df v, BuiltDefinition program.hashFn program.hash
      (slots_loop.AtHistory.Insts.Slot_ir_evalSlot_stepDefinitionBuilder program.builderFn)
      ⟨program.builder, history⟩ H P (modelHistory history) t e after data df →
    slotDefChecks P e.slot.val (modelAcc acc) df = .ok () →
    (slotVerifyW H (modelSlot data.core) (modelAcc acc).scalars (modelProof proof) (modelTr after)).1 =
      .ok (modelOut v) → AccReady P program.schedule acc e.slot data v proof

private theorem atSlot_refines {Backend Builder : Type} (program : Program Backend Builder)
    (H : HIn → Dig) (agrees : HashAgrees program.hashFn program.hash H) (P : BlockParams) (k : Nat)
    (names : U32 → String) (t : Transcript) (acc : accumulator.Accumulator) (history : slots_loop.History)
    (e : slot_step.Entry) (p : Proof) (inputs : StepInputs program H P k names t acc history e p) :
    ∃ out, atSlot program t acc history e p = ok out ∧ modelRoutedResult P e.slot.val names p out =
      jSlotStep H P k e.slot.val (modelHistory history) (proofOf p) (modelAcc acc) (modelTr t) :=
  SlotVerify.Routed.step_refines program.hashFn program.hash
    (slots_loop.AtHistory.Insts.Slot_ir_evalSlot_stepDefinitionBuilder program.builderFn)
    ⟨program.builder, history⟩ names H agrees P k (modelHistory history) t program.schedule e program.routes p acc
    inputs.builder inputs.route inputs.draws inputs.counter inputs.expected inputs.shift inputs.geometry inputs.capacity

def CallsReady {Backend Builder : Type} (program : Program Backend Builder) (H : HIn → Dig)
    (P : BlockParams) (k : Nat) (names : U32 → String)
    (initial : Transcript) (start : accumulator.Accumulator) (seed : slots_loop.History) : Prop :=
  ∀ (i : Usize) (t : Transcript) (acc : accumulator.Accumulator) (history : slots_loop.History) (completed : Completed)
    (h : i.val < program.proofs.length) (sched : i.val < program.entries.length),
    Reached program initial start seed i t acc history completed →
    LocalRoom acc i.val →
    StepInputs program H P k names t acc history program.entries.val[i.val] program.proofs.val[i.val]

abbrev ModelResult := List SlotRec × Acc × List (Lane × TermClaim) × Tr

def modelState (P : BlockParams) (names : U32 → String) (proofs : Slice Proof) (state : NativeState) :
    Except String ModelResult :=
  match state.2.2.2.2 with
  | some first => .error (refusalText P names first.slot.val first.reason)
  | none => .ok (slotsView P 0 proofs.val state.2.2.2.1.val, modelAcc state.2.1,
      censusView state.2.2.2.1.val, modelTr state.1)

private structure Prefix {Backend Builder : Type} (program : Program Backend Builder) (P : BlockParams)
    (seed history : slots_loop.History) (acc : accumulator.Accumulator)
    (completed : Completed) (i left : Nat) : Prop where
  count : completed.length = i
  challenges : acc.challenges.length = i
  scalars : acc.scalars.length = i
  history : modelHistory history = histOf (toWord seed.beta) (toWord seed.gamma) (toWord seed.alpha)
    (slotsView P 0 (program.proofs.val.take i) completed.val)
  room : Room acc left

private theorem prefix_local {Backend Builder : Type} (program : Program Backend Builder) (P : BlockParams)
    (seed history : slots_loop.History) (acc : accumulator.Accumulator) (completed : Completed) (i left : Nat)
    (p : Prefix program P seed history acc completed i (left + 1)) : LocalRoom acc i := by
  have scalars : acc.scalars.deref.length = i := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val, Slice.length, alloc.vec.Vec.length] using p.scalars
  obtain ⟨regular, host, a, h, input, output⟩ := p.room
  exact ⟨p.challenges, scalars, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem walk {Backend Builder : Type} (program : Program Backend Builder)
    (H : HIn → Dig) (agrees : HashAgrees program.hashFn program.hash H) (P : BlockParams) (k : Nat)
    (names : U32 → String) (initial : Transcript) (start : accumulator.Accumulator) (seed : slots_loop.History)
    (limits : ScheduleLimits program P) (ready : CallsReady program H P k names initial start seed) :
    ∀ (left : Nat) (i : Usize) (t : Transcript) (acc : accumulator.Accumulator)
      (history : slots_loop.History) (completed : Completed),
      i.val + left = program.proofs.length →
      Reached program initial start seed i t acc history completed →
      Prefix program P seed history acc completed i.val left →
      ∃ out, runFrom program t acc history completed none i = ok out ∧
        modelState P names program.proofs out = jSlotsLoop H P k (toWord seed.beta) (toWord seed.gamma)
          (toWord seed.alpha) (slotsView P 0 (program.proofs.val.take i.val) completed.val) i.val
          ((program.proofs.val.drop i.val).map proofOf) (modelAcc acc) (censusView completed.val) (modelTr t) := by
  intro left
  induction left with
  | zero =>
    intro i t acc history completed following _ _
    have stop : program.proofs.length ≤ i.val := by omega
    have taken : program.proofs.val.take i.val = program.proofs.val := List.take_of_length_le stop
    have noProofs : program.proofs.val.drop i.val = [] := List.drop_eq_nil_of_le stop
    refine ⟨(t, acc, history, completed, none), done_run program t acc history completed i stop, ?_⟩
    simp only [modelState, taken, noProofs, List.map_nil, jSlotsLoop]
  | succ left ih =>
    intro i t acc history completed following live priorModel
    have within : i.val < program.proofs.length := by omega
    have scheduled : i.val < program.entries.length := by rw [limits.length]; exact within
    let entry := program.entries.val[i.val]
    let proof := program.proofs.val[i.val]
    let recs := slotsView P 0 (program.proofs.val.take i.val) completed.val
    have ord : entry.slot.val = i.val := limits.ordinal i.val scheduled
    have count : (program.proofs.val.take i.val).length = completed.val.length := by
      rw [List.length_take, Nat.min_eq_left within.le]
      exact priorModel.count.symm
    have remaining : (program.proofs.val.drop i.val).map proofOf =
        proofOf proof :: (program.proofs.val.drop (i.val + 1)).map proofOf := by
      rw [List.drop_eq_getElem_cons within, List.map_cons]
    have historyEq : modelHistory history = histOf (toWord seed.beta) (toWord seed.gamma) (toWord seed.alpha) recs :=
      priorModel.history
    have inputs := ready i t acc history completed within scheduled live
      (prefix_local program P seed history acc completed i.val left priorModel)
    obtain ⟨⟨result, ending, nextAcc⟩, step, projected⟩ :=
      atSlot_refines program H agrees P k names t acc history entry proof inputs
    rw [ord, historyEq] at projected
    cases result with
    | Err reason =>
      have refused : jSlotStep H P k i.val (histOf (toWord seed.beta) (toWord seed.gamma) (toWord seed.alpha) recs)
          (proofOf proof) (modelAcc acc) (modelTr t) = .error (refusalText P names i.val reason) :=
        projected.symm.trans (refused_view P i.val names proof reason ending nextAcc)
      refine ⟨(ending, nextAcc, history, completed, some ⟨entry.slot, reason⟩),
        refuse_next program t ending acc nextAcc history completed i within scheduled reason step, ?_⟩
      rw [remaining]
      simp only [jSlotsLoop, ← show recs = slotsView P 0 (program.proofs.val.take i.val) completed.val from rfl,
        refused, modelState, ord]
    | Ok accepted =>
      obtain ⟨value, records⟩ := accepted
      let last : slots_loop.CompletedSlot := ⟨value, records⟩
      have acceptedModel :
          jSlotStep H P k i.val (histOf (toWord seed.beta) (toWord seed.gamma) (toWord seed.alpha) recs)
            (proofOf proof) (modelAcc acc) (modelTr t) =
          .ok (slotRecord P i.val proof value, modelAcc nextAcc, modelRecords records, modelTr ending) :=
        projected.symm.trans (accepted_view P i.val names proof value records ending nextAcc)
      have maxSize : 23 < Usize.max := by scalar_tac
      have small : i.val < Usize.max := within.trans_le (limits.bounded.trans maxSize.le)
      have completedRoom : completed.length < Usize.max := by rw [priorModel.count]; exact small
      have histRoom : history.draws.length < Usize.max := by
        have h := congrArg (fun x : Hist => x.draws.length) historyEq
        simp only [modelHistory, histOf, List.length_map] at h
        change history.draws.length = recs.length at h
        rw [h, view_size P 0 _ _ count]
        exact completedRoom
      obtain ⟨next, past, prior, nextEq, histEq, priorEq, nativeBody, transition⟩ :=
        accept_next program t ending acc nextAcc history completed i within scheduled histRoom completedRoom last step
      have extendedView :
          slotsView P 0 (program.proofs.val.take next.val) prior.val =
            recs ++ [slotRecord P i.val proof value] := by
        rw [nextEq, List.take_succ_eq_append_getElem within, priorEq, view_snoc P 0 _ _ count]
        have priorCount : completed.val.length = i.val := priorModel.count
        simp only [Nat.zero_add, priorCount, last, recs, proof]
      have priorSize : prior.length = next.val := by
        simp only [alloc.vec.Vec.length, priorEq, List.length_append, List.length_singleton, nextEq, ← priorModel.count]
      obtain ⟨challengeSize, scalarSize, _, _⟩ :=
        accepted_lengths H P k i.val _ proof t acc nextAcc last ending acceptedModel
      have nextRoom := room_after H P k i.val _ proof t acc nextAcc last ending acceptedModel
        (limits.terms i.val within) left priorModel.room
      have historyNext : modelHistory past = histOf (toWord seed.beta) (toWord seed.gamma) (toWord seed.alpha)
          (slotsView P 0 (program.proofs.val.take next.val) prior.val) := by
        rw [histEq, extendedView, historyEq]
        simp only [histOf, List.map_append, List.map_singleton, slotRecord, last]
      have prefixNext : Prefix program P seed past nextAcc prior next.val left :=
        ⟨priorSize, by rw [challengeSize, priorModel.challenges, nextEq],
          by rw [scalarSize, priorModel.scalars, nextEq], historyNext, nextRoom⟩
      obtain ⟨out, later, eq⟩ :=
        ih next ending nextAcc past prior (by omega) (.advance live nativeBody) prefixNext
      refine ⟨out, transition.trans later, ?_⟩
      rw [eq, extendedView, nextEq, priorEq, census_snoc, remaining]
      simp only [jSlotsLoop, ← show recs = slotsView P 0 (program.proofs.val.take i.val) completed.val from rfl,
        acceptedModel, last]

def modelRun (P : BlockParams) (names : U32 → String) (proofs : Slice Proof)
    (result : core.result.Result Completed slots_loop.LoopRefusal × Transcript × accumulator.Accumulator × slots_loop.History) :
    Except String ModelResult :=
  match result.1 with
  | .Err refusal => .error (refusalText P names refusal.slot.val refusal.reason)
  | .Ok completed => .ok (slotsView P 0 proofs.val completed.val,
    modelAcc result.2.2.1, censusView completed.val, modelTr result.2.1)

/-- The ordered native loop refines the model from the empty accumulator and
the block's initial three challenges. The next definition receives the draw
vectors from the already verified slots, in order. -/
theorem run_refines {Backend Builder : Type} (program : Program Backend Builder)
    (H : HIn → Dig) (agrees : HashAgrees program.hashFn program.hash H) (P : BlockParams) (k : Nat)
    (names : U32 → String) (t : Transcript) (acc : accumulator.Accumulator) (history : slots_loop.History)
    (limits : ScheduleLimits program P)
    (noClaims : modelAcc acc = {}) (noHistory : history.draws.val = [])
    (ready : CallsReady program H P k names t acc history) :
    ∃ out, slots_loop.run program.hashFn program.builderFn t program.hash program.builder program.schedule
      program.entries program.routes program.proofs acc history = ok out ∧
      modelRun P names program.proofs out =
        jSlotsLoop H P k (toWord history.beta) (toWord history.gamma) (toWord history.alpha) [] 0
          (program.proofs.val.map proofOf) (modelAcc acc) [] (modelTr t) := by
  have hc := congrArg (fun a : Acc => a.cs.length) noClaims
  have hs := congrArg (fun a : Acc => a.scalars.length) noClaims
  have hreg := congrArg (fun a : Acc => a.fs.length) noClaims
  have hhost := congrArg (fun a : Acc => a.hostFs.length) noClaims
  have ha := congrArg (fun a : Acc => a.claims.a.length) noClaims
  have hh := congrArg (fun a : Acc => a.claims.h.length) noClaims
  have hin := congrArg (fun a : Acc => a.claims.inp.length) noClaims
  have hout := congrArg (fun a : Acc => a.claims.out.length) noClaims
  simp only [modelAcc, modelClaims, List.length_map, List.length_nil] at hc hs hreg hhost ha hh hin hout
  have budget : 32 * 23 ≤ Usize.max := by scalar_tac
  have hmax := limits.bounded
  have room : Room acc program.proofs.length := by
    refine ⟨?_, ?_, ?_⟩
    · change acc.functionals.val.length + 2 * program.proofs.length ≤ Usize.max
      omega
    · change acc.host_functionals.val.length + program.proofs.length ≤ Usize.max
      omega
    · unfold ClaimCapacity
      change acc.claims.a.val.length + 32 * program.proofs.length ≤ Usize.max ∧
        acc.claims.h.val.length + 32 * program.proofs.length ≤ Usize.max ∧
        acc.claims.input.val.length + 32 * program.proofs.length ≤ Usize.max ∧
        acc.claims.output.val.length + 32 * program.proofs.length ≤ Usize.max
      omega
  have base : Prefix program P history history acc (alloc.vec.Vec.new _) 0 program.proofs.length :=
    ⟨rfl, hc, hs, by simp only [modelHistory, histOf, List.take_zero, slotsView, noHistory, List.map_nil], room⟩
  obtain ⟨out, ran, modeled⟩ := walk program H agrees P k names t acc history limits ready program.proofs.length
    0#usize t acc history (alloc.vec.Vec.new _) (by simp) .initial base
  refine ⟨finishRun out, start_run program t acc history out ran, ?_⟩
  have state : modelRun P names program.proofs (finishRun out) = modelState P names program.proofs out := by
    rcases out with ⟨ending, next, past, completed, refused⟩
    cases refused <;> rfl
  rw [state]
  simpa only [UScalar.ofNatCore_val_eq, List.take_zero, List.drop_zero, slotsView, censusView,
    alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.flatMap_nil] using modeled

end SlotVerify.Ordered
#print axioms SlotVerify.Ordered.run_refines
