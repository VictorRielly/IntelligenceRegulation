import SlotWholeCapture
import SlotCaptureCertificates
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHs2

set_option autoImplicit false

namespace SlotVerify.Whole

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr MTag)
open ZK60.Exec.Block (BlockParams Hist SlotDef slotShape slotTerms slotStep Cm ZClaim)
open ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule jPkR)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open SlotVerify.Accumulate (ScheduleFits modelShape modelAcc)
open SlotVerify.Capture

private def nativeShapes : List accumulator.SlotShape :=
  [⟨19#usize, 1#usize, 4#usize⟩, ⟨19#usize, 1#usize, 4#usize⟩, ⟨7#usize, 1#usize, 3#usize⟩,
   ⟨14#usize, 1#usize, 4#usize⟩, ⟨19#usize, 1#usize, 3#usize⟩, ⟨12#usize, 1#usize, 2#usize⟩,
   ⟨12#usize, 1#usize, 2#usize⟩, ⟨12#usize, 1#usize, 2#usize⟩, ⟨10#usize, 2#usize, 3#usize⟩,
   ⟨10#usize, 2#usize, 3#usize⟩, ⟨12#usize, 1#usize, 2#usize⟩, ⟨12#usize, 1#usize, 2#usize⟩,
   ⟨12#usize, 1#usize, 2#usize⟩, ⟨14#usize, 1#usize, 2#usize⟩, ⟨19#usize, 1#usize, 5#usize⟩,
   ⟨19#usize, 1#usize, 4#usize⟩, ⟨17#usize, 1#usize, 4#usize⟩, ⟨19#usize, 1#usize, 4#usize⟩,
   ⟨21#usize, 1#usize, 5#usize⟩, ⟨14#usize, 1#usize, 3#usize⟩, ⟨14#usize, 1#usize, 2#usize⟩,
   ⟨19#usize, 1#usize, 2#usize⟩, ⟨19#usize, 1#usize, 2#usize⟩]

/-- Schedule and commitment row logs measured in the compact capture. -/
def captureSchedule : accumulator.Schedule :=
  ⟨alloc.vec.Vec.from nativeShapes ((by decide : nativeShapes.length ≤ sizeFloor).trans sizeFloor_le), 14#usize, 12#usize⟩

private theorem captureSchedule_fits (P : BlockParams) (shapes : P.geom.slots = W16R2.shieldSlots) :
    ScheduleFits P captureSchedule := by
  have listEq : captureSchedule.shape.val.map modelShape = W16R2.shieldSlots := by decide +kernel
  constructor
  · intro i hi
    have bound : i < captureSchedule.shape.val.length := hi
    unfold slotShape
    rw [shapes, ← listEq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem bound]
    rfl
  · intro shape mem
    have sizes : ∀ s ∈ nativeShapes, 1 ≤ s.main.val + s.extension.val ∧ s.main.val + s.extension.val < 64 ∧
        (s.main.val + s.extension.val) * s.degree.val + 2 ≤ sizeFloor := by decide +kernel
    obtain ⟨positive, shift, room⟩ := sizes shape mem
    exact ⟨positive, shift, room.trans sizeFloor_le⟩

/-- Projection of the block parameters used by the evidence crate's raw slot step. -/
def compactParams (P : BlockParams) : BlockParams := { P with endpointLogN := 12 }

structure InstalledNumbers (P : BlockParams) : Prop where
  shapes : P.geom.slots = W16R2.shieldSlots
  terms : ∀ i, slotTerms P i = W16R2.shieldTerms.getD i 0
  draws : P.draws = W16R2.shieldDraws
  columns : P.logCols = 14

open ZK60.J.Run (jPk_terms) in
open ZK60.Lib.SegmentRun.JRunSoundClosure in
theorem installedNumbers_jPkR (lr : LeafRule)
    (tag : MTag) (ioIn ioOut : Nat) (co : (HIn → Dig) → Cm → List ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : Nat) :
    InstalledNumbers (jPkR lr tag ioIn ioOut co Rp k) := by
  refine ⟨SBPar.jPkR_slots lr tag ioIn ioOut co Rp k, ?_,
    SBHs2.jPkR_draws lr tag ioIn ioOut co Rp k, SBInst.jPkR_logCols lr tag ioIn ioOut co Rp k⟩
  intro i
  rw [SBPar.jPkR_slotTerms]
  unfold slotTerms
  rw [jPk_terms]

/-- Agreement of the deployed adapter with the model and the recorded capture for
this invocation. The extracted step consumes these data through the builder. -/
structure CapturedBuilder {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (names : U32 → String)
    (H : HIn → Dig) (P : BlockParams) (hist : Hist) (t : Transcript) (e : slot_step.Entry)
    (g : Geometry) (claims : List ClaimExtent) : Prop where
  agrees : BuilderAgrees builderFn builder names P e.slot hist
  recorded : ∃ words after data,
    slot_step.definition_draws hashFn t hash e.draw_count = ok (words, after) ∧
    builderFn.define builder e.slot words.deref = ok (.Ok data) ∧
    snapshot data.core = g ∧ claimExtents data.private_tables.deref = claims

private theorem w16Step {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (names : U32 → String)
    (H : HIn → Dig) (hashAgrees : HashAgrees hashFn hash H) (P : BlockParams) (numbers : InstalledNumbers P)
    (hist : Hist) (t : Transcript) (e : slot_step.Entry) (p : Proof) (acc : accumulator.Accumulator)
    (g : Geometry) (claims : List ClaimExtent)
    (count : e.draw_count.val = W16R2.shieldDraws e.slot.val)
    (terms : e.expected_terms.val = W16R2.shieldTerms.getD e.slot.val 0)
    (shape : W16R2.shieldSlots.getD e.slot.val (0, 0, 0) = (g.main, g.extension, g.degree))
    (scheduled : e.slot.val < 23) (shift : g.main < 32)
    (geometry : g.valid e.slot.val) (bounds : AccBounds g claims 14 12)
    (supplied : CapturedBuilder hashFn hash builderFn builder names H (compactParams P) hist t e g claims)
    (room : RunRoom t e acc g claims) :
    ∃ out, slot_step.step hashFn builderFn t hash builder captureSchedule e p acc = ok out ∧
      modelStepResult (compactParams P) e.slot.val names p out =
        slotStep H (compactParams P) e.slot.val hist (proofOf p) (modelAcc acc) (modelTr t) := by
  refine step_refines_captured hashFn hash builderFn builder names H hashAgrees (compactParams P) hist t
    captureSchedule e p acc g claims 14 12 supplied.agrees ?_ ?_ ?_ shift geometry bounds
    (captureSchedule_fits (compactParams P) numbers.shapes) scheduled rfl rfl numbers.columns rfl ?_ room
  · exact count.trans (congrFun numbers.draws e.slot.val).symm
  · exact terms.trans (numbers.terms e.slot.val).symm
  · unfold slotShape
    rw [show (compactParams P).geom.slots = W16R2.shieldSlots from numbers.shapes]
    exact shape
  · intro after data df actual
    obtain ⟨draws, ending, recordedData, recordedDraws, recordedBuild, snap, privateSnap⟩ := supplied.recorded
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

section
variable (lr : LeafRule) (tag : MTag) (ioIn ioOut : Nat)
    (co : (HIn → Dig) → Cm → List ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : Nat)
local notation "InstalledP" => jPkR lr tag ioIn ioOut co Rp k

/-- The compact layer-zero capture's private step. -/
theorem capture_private_refines {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (names : U32 → String)
    (H : HIn → Dig) (hashAgrees : HashAgrees hashFn hash H)
    (hist : Hist) (t : Transcript) (p : Proof) (acc : accumulator.Accumulator)
    (supplied : CapturedBuilder hashFn hash builderFn builder names H (compactParams InstalledP) hist t
      ⟨0#usize, 7#usize, 1#usize⟩ layer_0_slot_0 layer_0_slot_0_claims)
    (room : RunRoom t ⟨0#usize, 7#usize, 1#usize⟩ acc layer_0_slot_0 layer_0_slot_0_claims) :
    ∃ out, slot_step.step hashFn builderFn t hash builder captureSchedule ⟨0#usize, 7#usize, 1#usize⟩ p acc = ok out ∧
      modelStepResult (compactParams InstalledP) 0 names p out =
        slotStep H (compactParams InstalledP) 0 hist (proofOf p) (modelAcc acc) (modelTr t) :=
  w16Step hashFn hash builderFn builder names H hashAgrees InstalledP (installedNumbers_jPkR lr tag ioIn ioOut co Rp k) hist t ⟨0#usize, 7#usize, 1#usize⟩ p acc
    layer_0_slot_0 layer_0_slot_0_claims (by decide +kernel) (by decide +kernel) layer_0_slot_0_shape
    (by decide +kernel) (by decide +kernel) layer_0_slot_0_valid layer_0_slot_0_acc supplied room

/-- The compact layer-zero capture's standalone step. -/
theorem capture_standalone_refines {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (names : U32 → String)
    (H : HIn → Dig) (hashAgrees : HashAgrees hashFn hash H)
    (hist : Hist) (t : Transcript) (p : Proof) (acc : accumulator.Accumulator)
    (supplied : CapturedBuilder hashFn hash builderFn builder names H (compactParams InstalledP) hist t
      ⟨3#usize, 16#usize, 3#usize⟩ layer_0_slot_3 layer_0_slot_3_claims)
    (room : RunRoom t ⟨3#usize, 16#usize, 3#usize⟩ acc layer_0_slot_3 layer_0_slot_3_claims) :
    ∃ out, slot_step.step hashFn builderFn t hash builder captureSchedule ⟨3#usize, 16#usize, 3#usize⟩ p acc = ok out ∧
      modelStepResult (compactParams InstalledP) 3 names p out =
        slotStep H (compactParams InstalledP) 3 hist (proofOf p) (modelAcc acc) (modelTr t) :=
  w16Step hashFn hash builderFn builder names H hashAgrees InstalledP (installedNumbers_jPkR lr tag ioIn ioOut co Rp k) hist t ⟨3#usize, 16#usize, 3#usize⟩ p acc
    layer_0_slot_3 layer_0_slot_3_claims (by decide +kernel) (by decide +kernel) layer_0_slot_3_shape
    (by decide +kernel) (by decide +kernel) layer_0_slot_3_valid layer_0_slot_3_acc supplied room

/-- The compact layer-zero capture's host step. -/
theorem capture_host_refines {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (names : U32 → String)
    (H : HIn → Dig) (hashAgrees : HashAgrees hashFn hash H)
    (hist : Hist) (t : Transcript) (p : Proof) (acc : accumulator.Accumulator)
    (supplied : CapturedBuilder hashFn hash builderFn builder names H (compactParams InstalledP) hist t
      ⟨2#usize, 15#usize, 22#usize⟩ layer_0_slot_2 layer_0_slot_2_claims)
    (room : RunRoom t ⟨2#usize, 15#usize, 22#usize⟩ acc layer_0_slot_2 layer_0_slot_2_claims) :
    ∃ out, slot_step.step hashFn builderFn t hash builder captureSchedule ⟨2#usize, 15#usize, 22#usize⟩ p acc = ok out ∧
      modelStepResult (compactParams InstalledP) 2 names p out =
        slotStep H (compactParams InstalledP) 2 hist (proofOf p) (modelAcc acc) (modelTr t) :=
  w16Step hashFn hash builderFn builder names H hashAgrees InstalledP (installedNumbers_jPkR lr tag ioIn ioOut co Rp k) hist t ⟨2#usize, 15#usize, 22#usize⟩ p acc
    layer_0_slot_2 layer_0_slot_2_claims (by decide +kernel) (by decide +kernel) layer_0_slot_2_shape
    (by decide +kernel) (by decide +kernel) layer_0_slot_2_valid layer_0_slot_2_acc supplied room

end

end SlotVerify.Whole

#print axioms SlotVerify.Whole.installedNumbers_jPkR
#print axioms SlotVerify.Whole.capture_private_refines
#print axioms SlotVerify.Whole.capture_standalone_refines
#print axioms SlotVerify.Whole.capture_host_refines
