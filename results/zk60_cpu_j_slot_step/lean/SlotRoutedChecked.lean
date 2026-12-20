import SlotRoutedFinish

set_option autoImplicit false

namespace SlotVerify.Routed

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig)
open ZK60.Exec.Block (BlockParams SlotDef SlotRec Acc slotShape slotTerms slotDefChecks)
open ZK60.Exec.Slot (slotVerifyW)
open SlotIrEval (values)
open SlotVerify.Accumulate (modelAcc)
open SlotVerify.Whole (DefinitionData DefinitionDataMatches AccReady proofOf finish modelStepResult
  entry_checks_refine checkReason)

def checkedModel (H : HIn → Dig) (P : BlockParams) (slot : Nat) (data : DefinitionData) (df : SlotDef)
    (t : Transcript) (p : Proof) (draws : WordsVec) (acc : accumulator.Accumulator) :=
  (do
    slotDefChecks P slot (modelAcc acc) df
    finish P slot (values draws.deref) (proofOf p) (modelAcc acc) df
      (slotVerifyW H (modelSlot data.core) (modelAcc acc).scalars (modelProof p) (modelTr t)))

private theorem refuses_checks {B : Type} (hashFn : StepHash B) (hash : B)
    (t : Transcript) (acc : accumulator.Accumulator) (schedule : accumulator.Schedule) (e : slot_step.Entry)
    (data : DefinitionData) (lane : Option routed_step.Lane) (p : Proof) (draws : WordsVec) (reason : slot_step.StepRefusal)
    (checked : slot_step.entry_checks e acc data = ok (.Err reason)) :
    routed_step.checked_routed hashFn t hash acc schedule e data lane p draws =
      ok (.Err (.Step reason), t, acc) := by
  simp only [routed_step.checked_routed, checked, bind_ok]

private theorem refuses_core {B : Type} (hashFn : StepHash B) (hash : B)
    (t ending : Transcript) (acc : accumulator.Accumulator) (schedule : accumulator.Schedule) (e : slot_step.Entry)
    (data : DefinitionData) (lane : Option routed_step.Lane) (p : Proof) (draws : WordsVec) (cause : SlotRefusal)
    (checked : slot_step.entry_checks e acc data = ok (.Ok ()))
    (ran : verify hashFn hash t data.core acc.scalars.deref p = ok (.Err cause, ending)) :
    routed_step.checked_routed hashFn t hash acc schedule e data lane p draws =
      ok (.Err (.Step (.Verification cause)), ending, acc) := by
  simp only [routed_step.checked_routed, checked, ran, bind_ok]
  rfl

private theorem accepts_core {B : Type} (hashFn : StepHash B) (hash : B)
    (t ending : Transcript) (acc : accumulator.Accumulator) (schedule : accumulator.Schedule) (e : slot_step.Entry)
    (data : DefinitionData) (lane : Option routed_step.Lane) (p : Proof) (draws : WordsVec) (v : Verified)
    (out : StepOutcome × accumulator.Accumulator)
    (checked : slot_step.entry_checks e acc data = ok (.Ok ()))
    (ran : verify hashFn hash t data.core acc.scalars.deref p = ok (.Ok v, ending))
    (finished : routed_step.finish_routed acc schedule e data lane p draws v = ok out) :
    routed_step.checked_routed hashFn t hash acc schedule e data lane p draws =
      ok (out.1, ending, out.2) := by
  simp only [routed_step.checked_routed, checked, ran, bind_ok]
  change (do
      let (result, next) ← routed_step.finish_routed acc schedule e data lane p draws v
      ok (result, ending, next)) = _
  rw [finished]
  rcases out with ⟨result, next⟩
  simp only [bind_tc_ok]

private theorem modeled_core {B : Type} (hashFn : StepHash B) (hash : B)
    (P : BlockParams) (names : U32 → String) (t ending : Transcript) (acc : accumulator.Accumulator)
    (schedule : accumulator.Schedule) (e : slot_step.Entry) (data : DefinitionData) (df : SlotDef)
    (lane : Option routed_step.Lane) (p : Proof) (draws : WordsVec)
    (core : core.result.Result Verified SlotRefusal)
    (checked : slot_step.entry_checks e acc data = ok (.Ok ()))
    (ran : verify hashFn hash t data.core acc.scalars.deref p = ok (core, ending))
    (relation : DefinitionDataMatches P e.slot.val data df)
    (ready : ∀ v, core = .Ok v → AccReady P schedule acc e.slot data v p) :
    ∃ out, routed_step.checked_routed hashFn t hash acc schedule e data lane p draws = ok out ∧
      modelRoutedResult P e.slot.val names p out =
        finishModel P (lane.map modelLane) df (modelAcc acc)
          (finish P e.slot.val (values draws.deref) (proofOf p) (modelAcc acc) df (modelResult core, modelTr ending)) := by
  cases core with
  | Err cause =>
    exact ⟨(.Err (.Step (.Verification cause)), ending, acc),
      refuses_core hashFn hash t ending acc schedule e data lane p draws cause checked ran, rfl⟩
  | Ok v =>
    obtain ⟨out, finished, modeled⟩ :=
      finishNative_checked P schedule e data df lane names p draws v ending acc relation (ready v rfl)
    exact ⟨(out.1, ending, out.2),
      accepts_core hashFn hash t ending acc schedule e data lane p draws v out checked ran finished, modeled⟩

private theorem decoded_core {B : Type} (hashFn : StepHash B) (hash : B)
    (H : HIn → Dig) (agrees : HashAgrees hashFn hash H) (t : Transcript) (data : DefinitionData)
    (acc : accumulator.Accumulator) (p : Proof) (geometry : StepGeometry t data.core acc.scalars.deref) :
    ∃ core ending, verify hashFn hash t data.core acc.scalars.deref p = ok (core, ending) ∧
      (modelResult core, modelTr ending) =
        slotVerifyW H (modelSlot data.core) (modelAcc acc).scalars (modelProof p) (modelTr t) := by
  obtain ⟨⟨core, ending⟩, ran, decoded⟩ :=
    verify_refines hashFn hash H agrees t data.core acc.scalars.deref p geometry
  have scalars : values acc.scalars.deref = (modelAcc acc).scalars := by
    simp only [values, alloc.vec.Vec.deref, Slice.from_val, modelAcc]
  rw [scalars] at decoded
  exact ⟨core, ending, ran, decoded⟩

set_option maxHeartbeats 55000 in
theorem checked_refines {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (hashAgrees : HashAgrees hashFn hash H) (P : BlockParams) (names : U32 → String)
    (t : Transcript) (schedule : accumulator.Schedule) (e : slot_step.Entry) (data : DefinitionData)
    (df : SlotDef) (lane : Option routed_step.Lane) (p : Proof) (draws : WordsVec) (acc : accumulator.Accumulator)
    (relation : DefinitionDataMatches P e.slot.val data df)
    (expected : e.expected_terms.val = slotTerms P e.slot.val)
    (shift : (slotShape P e.slot.val).1 < UScalarTy.Usize.numBits)
    (geometry : slotDefChecks P e.slot.val (modelAcc acc) df = .ok () → StepGeometry t data.core acc.scalars.deref)
    (capacity : ∀ v, slotDefChecks P e.slot.val (modelAcc acc) df = .ok () →
      (slotVerifyW H (modelSlot data.core) (modelAcc acc).scalars (modelProof p) (modelTr t)).1 =
        .ok (modelOut v) → AccReady P schedule acc e.slot data v p) :
    ∃ out, routed_step.checked_routed hashFn t hash acc schedule e data lane p draws = ok out ∧
      modelRoutedResult P e.slot.val names p out =
        finishModel P (lane.map modelLane) df (modelAcc acc) (checkedModel H P e.slot.val data df t p draws acc) := by
  have mainShift : data.core.main_rounds.val < UScalarTy.Usize.numBits := by
    change (modelSlot data.core).n < UScalarTy.Usize.numBits
    rw [relation.main]
    exact shift
  obtain ⟨checks, checkRun, checkEq, onlyValidation⟩ :=
    entry_checks_refine P e df data acc relation expected mainShift
  cases checks with
  | Err reason =>
    have failed : slotDefChecks P e.slot.val (modelAcc acc) df = .error (checkReason e.slot.val reason) := checkEq.symm
    refine ⟨(.Err (.Step reason), t, acc), ?_, ?_⟩
    · exact refuses_checks hashFn hash t acc schedule e data lane p draws reason checkRun
    · unfold checkedModel
      rw [failed]
      cases reason <;> first | rfl | exact False.elim onlyValidation
  | Ok unitValue =>
    cases unitValue
    have passed : slotDefChecks P e.slot.val (modelAcc acc) df = .ok () := checkEq.symm
    obtain ⟨core, ending, ran, projected⟩ :=
      decoded_core hashFn hash H hashAgrees t data acc p (geometry passed)
    have afterChecks :
        checkedModel H P e.slot.val data df t p draws acc =
          finish P e.slot.val (values draws.deref) (proofOf p) (modelAcc acc) df (modelResult core, modelTr ending) := by
      unfold checkedModel
      rw [passed, ← projected]
      rfl
    have ready : ∀ v, core = .Ok v → AccReady P schedule acc e.slot data v p := by
      intro v accepted
      apply capacity v passed
      rw [← projected, accepted]
      rfl
    obtain ⟨out, native, model⟩ :=
      modeled_core hashFn hash P names t ending acc schedule e data df lane p draws core checkRun ran relation ready
    exact ⟨out, native, by rw [afterChecks]; exact model⟩

end SlotVerify.Routed

#print axioms SlotVerify.Routed.checked_refines
