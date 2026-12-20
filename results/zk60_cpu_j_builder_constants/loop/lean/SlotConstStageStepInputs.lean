import SlotLoopCaptured

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.Ordered

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig)
open ZK60.Exec.Block
open SlotVerify.Accumulate (ClaimCapacity)
open SlotVerify.Capture (Geometry ClaimExtent snapshot claimExtents stepGeometry_of_capture)
open SlotVerify.Whole (BuiltDefinition ready_of_capture definition_draws_refines)
open SlotVerify.Routed (BuilderAgreesOnDraws RoutesMatch)

/-- Use the symbolic program's geometry after the slot's definition checks pass. -/
theorem definition_step_inputs {Backend Builder : Type} (program : Program Backend Builder) (H : HIn → Dig)
    (hashAgrees : HashAgrees program.hashFn program.hash H)
    (P : BlockParams) (block : Nat) (names : U32 → String) (t : Transcript)
    (acc : accumulator.Accumulator) (history : slots_loop.History) (entry : slot_step.Entry) (proof : Proof)
    (g : Geometry) (claims : List ClaimExtent) (bounds : CapturedBounds P program.schedule entry g claims)
    (routes : RoutesMatch program.routes block) (drawCount : entry.draw_count.val = P.draws entry.slot.val)
    (expected : entry.expected_terms.val = slotTerms P entry.slot.val)
    (builder : BuilderAgreesOnDraws program.hashFn program.hash
      (slots_loop.AtHistory.Insts.Slot_ir_evalSlot_stepDefinitionBuilder program.builderFn)
      ⟨program.builder, history⟩ names P entry (modelHistory history) t)
    (geometry : ∀ after data df, BuiltDefinition program.hashFn program.hash
      (slots_loop.AtHistory.Insts.Slot_ir_evalSlot_stepDefinitionBuilder program.builderFn)
      ⟨program.builder, history⟩ H P (modelHistory history) t entry after data df →
      slotDefChecks P entry.slot.val (SlotVerify.Accumulate.modelAcc acc) df = .ok () →
      snapshot data.core = g ∧ claimExtents data.private_tables.deref = claims)
    (space : LocalRoom acc entry.slot.val)
    (counter : t.counter.val + entry.draw_count.val + 1 + (g.main + g.extension) ≤ U64.max) :
    StepInputs program H P block names t acc history entry proof := by
  have drawRoom : t.counter.val + entry.draw_count.val ≤ U64.max := by omega
  have width : 32 ≤ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> omega
  have shift : (slotShape P entry.slot.val).1 < UScalarTy.Usize.numBits := by
    rw [bounds.dims]
    exact bounds.shift.trans_le width
  have slotFit : entry.slot.val < Usize.max :=
    bounds.scheduled.trans_le (alloc.vec.Vec.property program.schedule.shape)
  have appendC : acc.challenges.length < Usize.max := by rw [space.priorChallenges]; exact slotFit
  have appendS : acc.scalars.length < Usize.max := by
    have prior : acc.scalars.length = entry.slot.val := by
      simpa only [alloc.vec.Vec.length, alloc.vec.Vec.deref, Slice.from_val, Slice.length] using space.priorScalars
    rw [prior]
    exact slotFit
  refine ⟨builder, routes, drawCount, drawRoom, expected, shift, ?_, ?_⟩
  · intro after data df actual valid
    have snap := (geometry after data df actual valid).1
    obtain ⟨_, actualDraws, _⟩ := actual.draws
    obtain ⟨⟨otherWords, otherAfter⟩, checked, _, _, advanced⟩ :=
      definition_draws_refines program.hashFn program.hash H hashAgrees t entry.draw_count drawRoom
    rw [actualDraws] at checked
    have sameAfter : after = otherAfter := congrArg Prod.snd (Result.ok_injective checked)
    rw [← sameAfter] at advanced
    have main : data.core.main_rounds.val = g.main := congrArg Geometry.main snap
    have ext : data.core.extension_rounds.val = g.extension := congrArg Geometry.extension snap
    apply stepGeometry_of_capture after data.core acc.scalars.deref g snap entry.slot.val space.priorScalars bounds.geometry
    rw [advanced, main, ext]
    exact counter
  · intro after data df v actual valid accepted
    obtain ⟨snap, privateSnap⟩ := geometry after data df actual valid
    have tableCount : data.private_tables.deref.length = claims.length := by
      simpa only [claimExtents, List.length_map, Slice.length] using congrArg List.length privateSnap
    have cap : data.private_tables.deref.length ≤ 32 :=
      tableCount.trans_le (bounds.offsets.1.trans_le (bounds.count.trans_le bounds.countsMachine))
    obtain ⟨a, h, inp, out⟩ := space.claims
    have claimsRoom : ClaimCapacity acc.claims data.private_tables.deref.length :=
      ⟨by omega, by omega, by omega, by omega⟩
    exact ready_of_capture H P program.schedule acc entry.slot df data v proof after g claims 14 12 snap privateSnap
      bounds.geometry bounds.offsets actual.relation bounds.fits bounds.scheduled bounds.columns bounds.endpoint
      bounds.modelColumns bounds.modelEndpoint space.priorChallenges space.regular space.host claimsRoom
      appendC appendS accepted

end SlotVerify.Ordered

#print axioms SlotVerify.Ordered.definition_step_inputs
