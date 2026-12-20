import SlotWholeRefinement
import SlotCaptureAccGeometry

set_option autoImplicit false

namespace SlotVerify.Whole

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr Fp2)
open ZK60.Exec.Block (BlockParams Hist SlotDef slotShape slotTerms slotStep)
open ZK60.Exec.Slot (SlotDefW SlotProofW SlotOutW slotVerifyW privCount)
open ZK60.Exec.SlotStep (scVerify_challenge_count)
open SlotVerify.Accumulate (ScheduleFits ClaimCapacity modelShape mainSlice modelAcc)
open SlotVerify.Capture (Geometry snapshot ClaimExtent claimExtents AccBounds privateCount
  claimTablesFit_of_capture functionalFits_of_capture stepGeometry_of_capture)
open private count_extents from SlotCaptureGeometry

theorem accepted_sizes (H : HIn → Dig) (d : SlotDefW) (prior : List Fp2) (proof : SlotProofW)
    (t : Tr) (out : SlotOutW) (degree : 1 ≤ d.degree)
    (accepted : (slotVerifyW H d prior proof t).1 = .ok out) :
    out.rhoFull.length = d.n + d.ext ∧ proof.terms.length = privCount d.tabs := by
  rcases ran : slotVerifyW H d prior proof t with ⟨result, ending⟩
  have h : result = .ok out := (congrArg Prod.fst ran).symm.trans accepted
  subst result
  obtain ⟨_, _, count, _, sumcheck, _⟩ := ZK60.Exec.Slot.slotVerifyW_ok H d prior proof t out ending ran
  exact ⟨scVerify_challenge_count H d.degree (d.n + d.ext) degree _ proof.rounds _ out.fin out.rhoFull
    sumcheck, count⟩

/-- The IR and accumulator row snapshots supply the machine bounds. The
only accumulator premises here are its current lengths and spare capacity. -/
theorem ready_of_capture (H : HIn → Dig) (P : BlockParams) (schedule : accumulator.Schedule)
    (acc : accumulator.Accumulator) (slot : Usize) (df : SlotDef) (data : DefinitionData) (v : Verified)
    (proof : Proof) (entryTr : Transcript) (g : Geometry) (claims : List ClaimExtent) (columns endpoint : Nat)
    (captured : snapshot data.core = g) (privateCaptured : claimExtents data.private_tables.deref = claims)
    (geometry : g.valid slot.val) (accBounds : AccBounds g claims columns endpoint)
    (defRel : DefinitionDataMatches P slot.val data df) (fit : ScheduleFits P schedule)
    (scheduled : slot.val < schedule.shape.length)
    (columnsNative : schedule.log_columns.val = columns) (endpointNative : schedule.endpoint_log.val = endpoint)
    (columnsModel : P.logCols = columns) (endpointModel : P.endpointLogN = endpoint)
    (prior : acc.challenges.length = slot.val)
    (ordinaryRoom : acc.functionals.length + 2 ≤ Usize.max)
    (hostRoom : acc.host_functionals.length + 1 ≤ Usize.max)
    (claimRoom : ClaimCapacity acc.claims data.private_tables.deref.length)
    (appendChallenge : acc.challenges.length < Usize.max) (appendScalar : acc.scalars.length < Usize.max)
    (h : (slotVerifyW H (modelSlot data.core) (modelAcc acc).scalars (modelProof proof) (modelTr entryTr)).1 =
      .ok (modelOut v)) :
    AccReady P schedule acc slot data v proof := by
  have main : data.core.main_rounds.val = g.main := congrArg Geometry.main captured
  have ext : data.core.extension_rounds.val = g.extension := congrArg Geometry.extension captured
  have degree : data.core.degree.val = g.degree := congrArg Geometry.degree captured
  have shape : slotShape P slot.val = (g.main, g.extension, g.degree) := by
    apply Prod.ext
    · exact defRel.main.symm.trans main
    · apply Prod.ext
      · exact defRel.extension.symm.trans ext
      · exact defRel.degree.symm.trans degree
  have hDegree : 1 ≤ (modelSlot data.core).degree := by
    change 1 ≤ data.core.degree.val
    rw [degree]
    exact geometry.1.1
  have sizes := accepted_sizes H _ _ _ _ _ hDegree h
  have all : v.challenges.deref.length = g.main + g.extension := by
    have hs := sizes.1
    change (v.challenges.val.map SlotIrEval.toWord).length = data.core.main_rounds.val + data.core.extension_rounds.val at hs
    simpa only [List.length_map, main, ext, alloc.vec.Vec.deref, Slice.from_val, Slice.length] using hs
  have mainCut : data.core.main_rounds.val ≤ v.challenges.deref.length := by rw [main, all]; omega
  have leftSize : (mainSlice v.challenges.deref data.core.main_rounds).length = g.main := by
    have bound : g.main ≤ v.challenges.deref.val.length := by rw [← main]; exact mainCut
    simp only [mainSlice, Slice.length, Slice.from_val, List.length_take, Nat.min_eq_left bound, main]
  have rightSize : (v.challenges.deref.drop data.core.main_rounds).length = g.extension := by
    have length : v.challenges.deref.val.length = g.main + g.extension := all
    simp only [Slice.drop, Slice.length, Slice.from_val, List.length_drop, length, main]
    omega
  have count : privateCount g = privCount (modelSlot data.core).tabs := by
    rw [← captured]
    exact count_extents data.core.tables.val
  have terminals : proof.terminals.deref.length = privateCount g := by
    have ht := sizes.2
    change (proof.terminals.val.map SlotIrEval.toWord).length = _ at ht
    simpa only [List.length_map, count, alloc.vec.Vec.deref, Slice.from_val, Slice.length] using ht
  have seenHosts : data.core.hosted.deref.val.map (fun e => e.1.val) = g.hosts := by
    simpa only [snapshot, alloc.vec.Vec.deref, Slice.from_val] using congrArg Geometry.hosts captured
  let f := functionalFits_of_capture P schedule acc slot data.core.hosted.deref v.challenges.deref g claims columns endpoint
    geometry accBounds fit scheduled shape seenHosts prior all ordinaryRoom hostRoom
  have booked : (schedule.shape.val[slot.val]'f.slotBound).main = data.core.main_rounds := by
    have hshape := congrArg Prod.fst (fit.shape slot.val scheduled)
    apply UScalar.eq_of_val_eq
    exact hshape.trans defRel.main.symm
  exact ⟨f, booked, mainCut, claimTablesFit_of_capture P schedule data.private_tables.deref
    (mainSlice v.challenges.deref data.core.main_rounds) (v.challenges.deref.drop data.core.main_rounds)
    proof.terminals.deref g claims columns endpoint privateCaptured accBounds columnsNative endpointNative
    columnsModel endpointModel leftSize rightSize terminals, claimRoom, appendChallenge, appendScalar⟩

/-- Capacity supplied by the running verifier, measured before the definition draws. -/
structure RunRoom (t : Transcript) (e : slot_step.Entry) (acc : accumulator.Accumulator)
    (g : Geometry) (claims : List ClaimExtent) : Prop where
  counter : t.counter.val + e.draw_count.val + 1 + (g.main + g.extension) ≤ U64.max
  priorChallenges : acc.challenges.length = e.slot.val
  priorScalars : acc.scalars.deref.length = e.slot.val
  ordinary : acc.functionals.length + 2 ≤ Usize.max
  hosted : acc.host_functionals.length + 1 ≤ Usize.max
  claims : ClaimCapacity acc.claims claims.length

/-- The numerical certificates apply to the definition produced by this call. The
captured projections include sizes and references, and leave field values arbitrary. -/
theorem step_refines_captured {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (names : U32 → String)
    (H : HIn → Dig) (hashAgrees : HashAgrees hashFn hash H) (P : BlockParams) (hist : Hist)
    (t : Transcript) (schedule : accumulator.Schedule) (e : slot_step.Entry) (p : Proof)
    (acc : accumulator.Accumulator) (g : Geometry) (claims : List ClaimExtent) (columns endpoint : Nat)
    (builderAgrees : BuilderAgrees builderFn builder names P e.slot hist)
    (drawCount : e.draw_count.val = P.draws e.slot.val) (expected : e.expected_terms.val = slotTerms P e.slot.val)
    (shape : slotShape P e.slot.val = (g.main, g.extension, g.degree)) (shift32 : g.main < 32)
    (valid : g.valid e.slot.val) (accBounds : AccBounds g claims columns endpoint)
    (scheduleFits : ScheduleFits P schedule) (scheduled : e.slot.val < schedule.shape.length)
    (columnsNative : schedule.log_columns.val = columns) (endpointNative : schedule.endpoint_log.val = endpoint)
    (columnsModel : P.logCols = columns) (endpointModel : P.endpointLogN = endpoint)
    (captured : ∀ t' data df, BuiltDefinition hashFn hash builderFn builder H P hist t e t' data df →
      snapshot data.core = g ∧ claimExtents data.private_tables.deref = claims)
    (room : RunRoom t e acc g claims) :
    ∃ out, slot_step.step hashFn builderFn t hash builder schedule e p acc = ok out ∧
      modelStepResult P e.slot.val names p out =
        slotStep H P e.slot.val hist (proofOf p) (modelAcc acc) (modelTr t) := by
  have drawRoom : t.counter.val + e.draw_count.val ≤ U64.max := by
    have h := room.counter
    omega
  have width : 32 ≤ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> omega
  refine step_refines hashFn hash builderFn builder names H hashAgrees P hist t schedule e p acc
    builderAgrees drawCount drawRoom expected ?_ ?_ ?_
  · rw [shape]
    exact shift32.trans_le width
  · intro after data df actual _
    have snap := (captured after data df actual).1
    obtain ⟨words, ran, _⟩ := actual.draws
    obtain ⟨⟨otherWords, otherAfter⟩, run, _, _, counter⟩ :=
      definition_draws_refines hashFn hash H hashAgrees t e.draw_count drawRoom
    rw [ran] at run
    have pairs : (words, after) = (otherWords, otherAfter) := Result.ok_injective run
    have sameAfter : after = otherAfter := congrArg Prod.snd pairs
    rw [← sameAfter] at counter
    apply stepGeometry_of_capture after data.core acc.scalars.deref g snap e.slot.val room.priorScalars valid
    have main : data.core.main_rounds.val = g.main := congrArg Geometry.main snap
    have ext : data.core.extension_rounds.val = g.extension := congrArg Geometry.extension snap
    rw [counter, main, ext]
    exact room.counter
  · intro after data df v actual _ accepted
    obtain ⟨snap, privateSnap⟩ := captured after data df actual
    have cap := room.claims
    have sameCount : claims.length = data.private_tables.deref.length := by
      rw [← privateSnap]
      simp only [claimExtents, List.length_map, Slice.length]
    rw [sameCount] at cap
    have slotBound : e.slot.val < Usize.max := by
      have size : schedule.shape.length ≤ Usize.max := by scalar_tac
      omega
    have appendCs : acc.challenges.length < Usize.max := by
      rw [room.priorChallenges]
      exact slotBound
    have appendScalars : acc.scalars.length < Usize.max := by
      have prior : acc.scalars.length = e.slot.val := by
        simpa only [alloc.vec.Vec.length, alloc.vec.Vec.deref, Slice.from_val, Slice.length] using room.priorScalars
      rw [prior]
      exact slotBound
    exact ready_of_capture H P schedule acc e.slot df data v p after g claims columns endpoint snap privateSnap
      valid accBounds actual.relation scheduleFits scheduled columnsNative endpointNative columnsModel endpointModel
      room.priorChallenges room.ordinary room.hosted cap appendCs appendScalars accepted

end SlotVerify.Whole

#print axioms SlotVerify.Whole.ready_of_capture
#print axioms SlotVerify.Whole.step_refines_captured
