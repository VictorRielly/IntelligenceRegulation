import SlotLoopInstalled

set_option autoImplicit false

namespace SlotVerify.Ordered

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig)
open ZK60.Exec.Block
open SlotVerify.Accumulate (ClaimCapacity ScheduleFits modelAcc)
open SlotVerify.Capture (Geometry ClaimExtent AccBounds privateCount stepGeometry_of_capture)
open SlotVerify.Whole (BuiltDefinition ready_of_capture definition_draws_refines)
open SlotVerify.Routed (CaptureOnDraws RoutesMatch)
open private actual_snapshot from SlotRoutedCaptured

/-- The checked per-slot geometry and the static accumulator schedule. -/
structure CapturedBounds (P : BlockParams) (schedule : accumulator.Schedule) (e : slot_step.Entry)
    (g : Geometry) (claims : List ClaimExtent) : Prop where
  dims : slotShape P e.slot.val = (g.main, g.extension, g.degree)
  shift : g.main < 32
  geometry : g.valid e.slot.val
  offsets : AccBounds g claims 14 12
  count : privateCount g = slotTerms P e.slot.val
  countsMachine : slotTerms P e.slot.val ≤ 32
  fits : ScheduleFits P schedule
  scheduled : e.slot.val < schedule.shape.length
  columns : schedule.log_columns.val = 14
  endpoint : schedule.endpoint_log.val = 12
  modelColumns : P.logCols = 14
  modelEndpoint : P.endpointLogN = 12

/-- The loop provides both prior word lengths and all current accumulator room.
The actual builder projection and the remaining counter range come from this run. -/
theorem captured_inputs {Backend Builder : Type} (program : Program Backend Builder) (H : HIn → Dig)
    (agrees : HashAgrees program.hashFn program.hash H)
    (P : BlockParams) (k : Nat) (names : U32 → String)
    (t : Transcript) (acc : accumulator.Accumulator) (history : slots_loop.History) (e : slot_step.Entry) (p : Proof)
    (g : Geometry) (claims : List ClaimExtent) (bounds : CapturedBounds P program.schedule e g claims)
    (route : RoutesMatch program.routes k) (draws : e.draw_count.val = P.draws e.slot.val)
    (expected : e.expected_terms.val = slotTerms P e.slot.val)
    (capture : CaptureOnDraws program.hashFn program.hash
      (slots_loop.AtHistory.Insts.Slot_ir_evalSlot_stepDefinitionBuilder program.builderFn)
      ⟨program.builder, history⟩ names P e (modelHistory history) t g claims)
    (space : LocalRoom acc e.slot.val)
    (counter : t.counter.val + e.draw_count.val + 1 + (g.main + g.extension) ≤ U64.max) :
    StepInputs program H P k names t acc history e p := by
  have drawRoom : t.counter.val + e.draw_count.val ≤ U64.max := by omega
  have width : 32 ≤ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> omega
  have shift : (slotShape P e.slot.val).1 < UScalarTy.Usize.numBits := by
    rw [bounds.dims]
    exact bounds.shift.trans_le width
  let captured := actual_snapshot program.hashFn program.hash
    (slots_loop.AtHistory.Insts.Slot_ir_evalSlot_stepDefinitionBuilder program.builderFn) ⟨program.builder, history⟩
    names H P e (modelHistory history) t g claims capture
  have slotFit : e.slot.val < Usize.max :=
    bounds.scheduled.trans_le (alloc.vec.Vec.property program.schedule.shape)
  have appendC : acc.challenges.length < Usize.max := by rw [space.priorChallenges]; exact slotFit
  have appendS : acc.scalars.length < Usize.max := by
    have prior : acc.scalars.length = e.slot.val := by
      simpa only [alloc.vec.Vec.length, alloc.vec.Vec.deref, Slice.from_val, Slice.length] using space.priorScalars
    rw [prior]
    exact slotFit
  refine ⟨capture.agrees, route, draws, drawRoom, expected, shift, ?_, ?_⟩
  · intro after data df actual _
    have snap := (captured after data df actual).1
    obtain ⟨_, actualDraws, _⟩ := actual.draws
    obtain ⟨⟨otherWords, otherAfter⟩, checked, _, _, advanced⟩ :=
      definition_draws_refines program.hashFn program.hash H agrees t e.draw_count drawRoom
    rw [actualDraws] at checked
    have sameAfter : after = otherAfter := congrArg Prod.snd (Result.ok_injective checked)
    rw [← sameAfter] at advanced
    have main : data.core.main_rounds.val = g.main := congrArg Geometry.main snap
    have ext : data.core.extension_rounds.val = g.extension := congrArg Geometry.extension snap
    apply stepGeometry_of_capture after data.core acc.scalars.deref g snap e.slot.val space.priorScalars bounds.geometry
    rw [advanced, main, ext]
    exact counter
  · intro after data df v actual _ accepted
    obtain ⟨snap, privateSnap⟩ := captured after data df actual
    have tableCount : data.private_tables.deref.length = claims.length := by
      simpa only [SlotVerify.Capture.claimExtents, List.length_map, Slice.length] using congrArg List.length privateSnap
    have cap : data.private_tables.deref.length ≤ 32 :=
      tableCount.trans_le (bounds.offsets.1.trans_le (bounds.count.trans_le bounds.countsMachine))
    obtain ⟨a, h, inp, out⟩ := space.claims
    have claimsRoom : ClaimCapacity acc.claims data.private_tables.deref.length :=
      ⟨by omega, by omega, by omega, by omega⟩
    exact ready_of_capture H P program.schedule acc e.slot df data v p after g claims 14 12 snap privateSnap
      bounds.geometry bounds.offsets actual.relation bounds.fits bounds.scheduled bounds.columns bounds.endpoint
      bounds.modelColumns bounds.modelEndpoint space.priorChallenges space.regular space.host claimsRoom
      appendC appendS accepted

end SlotVerify.Ordered

#print axioms SlotVerify.Ordered.captured_inputs
