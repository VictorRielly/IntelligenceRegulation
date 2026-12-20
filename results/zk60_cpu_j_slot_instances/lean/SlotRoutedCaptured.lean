import SlotRoutedLanes
import SlotWholeExamples

set_option autoImplicit false

namespace SlotVerify.Routed

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr MTag)
open ZK60.Exec.Block
open ZK60.J (blocks Lane TermClaim)
open ZK60.J.Blk (selected jSlotStep)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule jPkR lrV2)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open SlotVerify.Accumulate (modelAcc ClaimCapacity)
open SlotVerify.Capture (Geometry ClaimExtent AccBounds snapshot claimExtents stepGeometry_of_capture)
open SlotVerify.Whole (BuiltDefinition RunRoom proofOf captureSchedule installedNumbers_jPkR
  definition_draws_refines ready_of_capture)
open SlotVerify.Endpoint (project routed_program routesEveryDefinition)
open private captureSchedule_fits from SlotWholeExamples

/-- A successful builder call in the instrumented run returned the recorded
sizes and references. Its fields still agree with the model on these draws. -/
structure CaptureOnDraws {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (names : U32 → String)
    (P : BlockParams) (entry : slot_step.Entry) (hist : Hist) (t : Transcript)
    (g : Geometry) (claims : List ClaimExtent) : Prop where
  agrees : BuilderAgreesOnDraws hashFn hash builderFn builder names P entry hist t
  recorded : ∃ words after data,
    slot_step.definition_draws hashFn t hash entry.draw_count = ok (words, after) ∧
    builderFn.define builder entry.slot words.deref = ok (.Ok data) ∧
    snapshot data.core = g ∧ claimExtents data.private_tables.deref = claims

private theorem actual_snapshot {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (names : U32 → String)
    (H : HIn → Dig) (P : BlockParams) (entry : slot_step.Entry) (hist : Hist) (t : Transcript)
    (g : Geometry) (claims : List ClaimExtent)
    (capture : CaptureOnDraws hashFn hash builderFn builder names P entry hist t g claims)
    (after : Transcript) (data : SlotVerify.Whole.DefinitionData) (df : SlotDef)
    (actual : BuiltDefinition hashFn hash builderFn builder H P hist t entry after data df) :
    snapshot data.core = g ∧ claimExtents data.private_tables.deref = claims := by
  obtain ⟨draws, ending, recordedData, recordedDraws, recordedBuild, snap, privateSnap⟩ := capture.recorded
  obtain ⟨words, drawn, built⟩ := actual.draws
  rw [recordedDraws] at drawn
  have same := congrArg Prod.fst (Result.ok_injective drawn)
  dsimp at same
  subst words
  rw [recordedBuild] at built
  have dataEq : recordedData = data := by
    have result := Result.ok_injective built
    injection result
  simpa only [dataEq] using And.intro snap privateSnap

private theorem jPkR_routed (lr : LeafRule) (tag : MTag) (ioIn ioOut : Nat)
    (co : (HIn → Dig) → Cm → List ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (block : Fin blocks) :
    routesEveryDefinition (jPkR lr tag ioIn ioOut co Rp block.val) block.val := by
  obtain ⟨lay, pub, installed⟩ :=
    ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst.jPkR_cov lr tag ioIn ioOut co Rp block.val
  apply routed_program _ block lay.cnA lay.cnM ioIn ioOut
  rw [installed]
  rfl

/-- The abstract native builder for a layer-zero slot uses the measured compact
endpoint rows. Selected records do not read this legacy mask row. -/
def capturedParams (P : BlockParams) : BlockParams := project P compactEndpoint 128 128

def CapturedResult (H : HIn → Dig) (P : BlockParams) (block slot : Nat) (hist : Hist)
    (t : Transcript) (p : Proof) (acc : accumulator.Accumulator) (names : U32 → String)
    (out : NativeResult) (lanes : List Lane) : Prop :=
  modelRoutedResult P slot names p out = jSlotStep H P block slot hist (proofOf p) (modelAcc acc) (modelTr t) ∧
  ∀ r a records ending, modelRoutedResult P slot names p out = .ok (r, a, records, ending) →
    records.map Prod.fst = lanes

private theorem captured_step {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (names : U32 → String)
    (H : HIn → Dig) (hashAgrees : HashAgrees hashFn hash H)
    (tag : MTag) (ioIn ioOut : Nat) (co : (HIn → Dig) → Cm → List ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (block : Fin blocks)
    (hist : Hist) (t : Transcript) (e : slot_step.Entry) (p : Proof) (acc : accumulator.Accumulator)
    (g : Geometry) (claims : List ClaimExtent) (lanes : List Lane)
    (picked : (selected block.val e.slot.val).toList = lanes)
    (drawn : e.draw_count.val = W16R2.shieldDraws e.slot.val)
    (terms : e.expected_terms.val = W16R2.shieldTerms.getD e.slot.val 0)
    (shape : W16R2.shieldSlots.getD e.slot.val (0, 0, 0) = (g.main, g.extension, g.degree))
    (scheduled : e.slot.val < 23) (shift : g.main < 32)
    (geometric : g.valid e.slot.val) (bounds : AccBounds g claims 14 12)
    (capture : CaptureOnDraws hashFn hash builderFn builder names
      (capturedParams (jPkR lrV2 tag ioIn ioOut co Rp block.val)) e hist t g claims)
    (room : RunRoom t e acc g claims) :
    ∃ out, routed_step.step hashFn builderFn t hash builder captureSchedule e ⟨true, true⟩ p acc = ok out ∧
      CapturedResult H (jPkR lrV2 tag ioIn ioOut co Rp block.val) block.val e.slot.val hist t p acc names out lanes := by
  let installed := jPkR lrV2 tag ioIn ioOut co Rp block.val
  let P := capturedParams installed
  let numbers := installedNumbers_jPkR lrV2 tag ioIn ioOut co Rp block.val
  have drawRoom : t.counter.val + e.draw_count.val ≤ U64.max := by
    have h := room.counter
    omega
  have width : 32 ≤ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> omega
  have shapeFrom : slotShape P e.slot.val = (g.main, g.extension, g.degree) := by
    unfold slotShape
    have shared : P.geom.slots = W16R2.shieldSlots := numbers.shapes
    rw [shared]
    exact shape
  have captured := actual_snapshot hashFn hash builderFn builder names H P e hist t g claims capture
  have fits := captureSchedule_fits P numbers.shapes
  have slotBound : e.slot.val < captureSchedule.shape.length := scheduled
  have slotFit : e.slot.val < Usize.max := by
    have cap : captureSchedule.shape.length ≤ Usize.max := alloc.vec.Vec.property _
    omega
  have appendC : acc.challenges.length < Usize.max := by rw [room.priorChallenges]; exact slotFit
  have appendS : acc.scalars.length < Usize.max := by
    have prior : acc.scalars.length = e.slot.val := by
      simpa only [alloc.vec.Vec.length, alloc.vec.Vec.deref, Slice.from_val, Slice.length] using room.priorScalars
    rw [prior]
    exact slotFit
  have drawCount : e.draw_count.val = P.draws e.slot.val := drawn.trans (congrFun numbers.draws e.slot.val).symm
  have expected : e.expected_terms.val = slotTerms P e.slot.val := terms.trans (numbers.terms e.slot.val).symm
  have shiftWidth : (slotShape P e.slot.val).1 < UScalarTy.Usize.numBits := by
    rw [shapeFrom]
    exact shift.trans_le width
  obtain ⟨out, native, model⟩ := SlotVerify.Routed.step_refines hashFn hash builderFn builder names H hashAgrees
    P block.val hist t captureSchedule e ⟨true, true⟩ p acc capture.agrees (installedRoutesMatch block)
    drawCount drawRoom expected shiftWidth
    (by
      intro after data df actual _
      have snap := (captured after data df actual).1
      obtain ⟨words, ran, _⟩ := actual.draws
      obtain ⟨⟨otherWords, otherAfter⟩, run, _, _, counter⟩ :=
        definition_draws_refines hashFn hash H hashAgrees t e.draw_count drawRoom
      rw [ran] at run
      have sameAfter : after = otherAfter := congrArg Prod.snd (Result.ok_injective run)
      rw [← sameAfter] at counter
      have main : data.core.main_rounds.val = g.main := congrArg Geometry.main snap
      have ext : data.core.extension_rounds.val = g.extension := congrArg Geometry.extension snap
      apply stepGeometry_of_capture after data.core acc.scalars.deref g snap e.slot.val room.priorScalars geometric
      rw [counter, main, ext]
      exact room.counter)
    (by
      intro after data df v actual _ accepted
      obtain ⟨snap, privateSnap⟩ := captured after data df actual
      have cap := room.claims
      have sameCount : claims.length = data.private_tables.deref.length := by
        rw [← privateSnap]
        simp only [claimExtents, List.length_map, Slice.length]
      rw [sameCount] at cap
      exact ready_of_capture H P captureSchedule acc e.slot df data v p after g claims 14 12 snap privateSnap
        geometric bounds actual.relation fits slotBound rfl rfl numbers.columns rfl room.priorChallenges
        room.ordinary room.hosted cap appendC appendS accepted)
  have final := output_project H installed 128 128 block.val e.slot.val hist names p (modelAcc acc) (modelTr t)
    out (jPkR_routed lrV2 tag ioIn ioOut co Rp block) model
  refine ⟨out, native, final, ?_⟩
  intro r a records ending accepted
  rw [← picked]
  exact accepted_lanes H installed block.val e.slot.val hist (proofOf p) (modelAcc acc) (modelTr t)
    r a records ending (final.symm.trans accepted)

open SlotVerify.Capture

section
variable (tag : MTag) (ioIn ioOut : Nat)
    (co : (HIn → Dig) → Cm → List ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (block : Fin blocks)
local notation "Installed" => jPkR lrV2 tag ioIn ioOut co Rp block.val

theorem capture_input {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (names : U32 → String)
    (H : HIn → Dig) (hashAgrees : HashAgrees hashFn hash H) (hist : Hist) (t : Transcript)
    (p : Proof) (acc : accumulator.Accumulator)
    (capture : CaptureOnDraws hashFn hash builderFn builder names (capturedParams Installed)
      ⟨21#usize, 19#usize, 2#usize⟩ hist t layer_0_slot_21 layer_0_slot_21_claims)
    (room : RunRoom t ⟨21#usize, 19#usize, 2#usize⟩ acc layer_0_slot_21 layer_0_slot_21_claims) :
    ∃ out, routed_step.step hashFn builderFn t hash builder captureSchedule ⟨21#usize, 19#usize, 2#usize⟩ ⟨true, true⟩ p acc =
      ok out ∧ CapturedResult H Installed block.val 21 hist t p acc names out [.input] :=
  captured_step hashFn hash builderFn builder names H hashAgrees tag ioIn ioOut co Rp block hist t
    ⟨21#usize, 19#usize, 2#usize⟩ p acc layer_0_slot_21 layer_0_slot_21_claims [.input]
    (by simpa only [UScalar.ofNatCore_val_eq, Option.toList] using
      congrArg Option.toList (ZK60.Lib.SegmentRun.JHonest.BlkIoWireJ.blk_sel21 block)) (by decide +kernel) (by decide +kernel) layer_0_slot_21_shape
    (by decide +kernel) (by decide +kernel) layer_0_slot_21_valid layer_0_slot_21_acc capture room

theorem capture_output {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (names : U32 → String)
    (H : HIn → Dig) (hashAgrees : HashAgrees hashFn hash H) (hist : Hist) (t : Transcript)
    (p : Proof) (acc : accumulator.Accumulator)
    (capture : CaptureOnDraws hashFn hash builderFn builder names (capturedParams Installed)
      ⟨22#usize, 19#usize, 2#usize⟩ hist t layer_0_slot_22 layer_0_slot_22_claims)
    (room : RunRoom t ⟨22#usize, 19#usize, 2#usize⟩ acc layer_0_slot_22 layer_0_slot_22_claims) :
    ∃ out, routed_step.step hashFn builderFn t hash builder captureSchedule ⟨22#usize, 19#usize, 2#usize⟩ ⟨true, true⟩ p acc =
      ok out ∧ CapturedResult H Installed block.val 22 hist t p acc names out [.output] :=
  captured_step hashFn hash builderFn builder names H hashAgrees tag ioIn ioOut co Rp block hist t
    ⟨22#usize, 19#usize, 2#usize⟩ p acc layer_0_slot_22 layer_0_slot_22_claims [.output]
    (by simpa only [UScalar.ofNatCore_val_eq, Option.toList] using
      congrArg Option.toList (ZK60.Lib.SegmentRun.JHonest.BlkIoWireJ.blk_sel22 block)) (by decide +kernel) (by decide +kernel) layer_0_slot_22_shape
    (by decide +kernel) (by decide +kernel) layer_0_slot_22_valid layer_0_slot_22_acc capture room

theorem capture_ordinary {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (names : U32 → String)
    (H : HIn → Dig) (hashAgrees : HashAgrees hashFn hash H) (hist : Hist) (t : Transcript)
    (p : Proof) (acc : accumulator.Accumulator)
    (capture : CaptureOnDraws hashFn hash builderFn builder names (capturedParams Installed)
      ⟨20#usize, 0#usize, 1#usize⟩ hist t layer_0_slot_20 layer_0_slot_20_claims)
    (room : RunRoom t ⟨20#usize, 0#usize, 1#usize⟩ acc layer_0_slot_20 layer_0_slot_20_claims) :
    ∃ out, routed_step.step hashFn builderFn t hash builder captureSchedule ⟨20#usize, 0#usize, 1#usize⟩ ⟨true, true⟩ p acc =
      ok out ∧ CapturedResult H Installed block.val 20 hist t p acc names out [] :=
  captured_step hashFn hash builderFn builder names H hashAgrees tag ioIn ioOut co Rp block hist t
    ⟨20#usize, 0#usize, 1#usize⟩ p acc layer_0_slot_20 layer_0_slot_20_claims []
    (by simp [selected, ZK60.J.Blk.scIoIn, ZK60.J.Blk.scIoOut, Option.toList]) (by decide +kernel) (by decide +kernel) layer_0_slot_20_shape
    (by decide +kernel) (by decide +kernel) layer_0_slot_20_valid layer_0_slot_20_acc capture room

end

end SlotVerify.Routed

#print axioms SlotVerify.Routed.capture_input
#print axioms SlotVerify.Routed.capture_output
#print axioms SlotVerify.Routed.capture_ordinary
