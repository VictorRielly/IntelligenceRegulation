import SlotWholeRefinement

set_option autoImplicit false

namespace SlotVerify.Routed

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec.Block (Acc BlockParams SlotDef slotAcc)
open SlotIrEval (toWord values)
open SlotVerify.Accumulate (modelAcc modelClaims modelKind FunctionalFits
  append_functionals_refines updatedFunctionals push sumAt)
open SlotVerify.Whole (DefinitionData AccReady DefinitionDataMatches)

/-- The shared accumulator operations following the choice of the claim vector. -/
def advance (schedule : accumulator.Schedule) (slot : Usize) (data : DefinitionData)
    (proof : Proof) (v : Verified) (acc : accumulator.Accumulator) (claims : accumulator.Claims) :
    Result accumulator.Accumulator := do
  let withFunctionals ← accumulator.append_functionals { acc with claims } schedule slot data.kind
    data.core.hosted.deref v.c proof.scalar v.challenges.deref v.mask_value
  let challenges ← alloc.vec.Vec.push withFunctionals.challenges v.c
  let scalars ← alloc.vec.Vec.push withFunctionals.scalars proof.scalar
  ok { withFunctionals with challenges, scalars }

/-- Routing changes the claims. The two functional lists and word appends are
the shared operations certified for the ordinary slot step. -/
theorem advance_refines (P : BlockParams) (schedule : accumulator.Schedule) (slot : Usize)
    (data : DefinitionData) (df : SlotDef) (proof : Proof) (v : Verified)
    (acc : accumulator.Accumulator) (claims : accumulator.Claims)
    (relation : DefinitionDataMatches P slot.val data df) (ready : AccReady P schedule acc slot data v proof) :
    ∃ out, advance schedule slot data proof v acc claims = ok out ∧
      modelAcc out = { slotAcc P slot.val (modelAcc acc) df (toWord v.c) (toWord proof.scalar)
        (toWord v.mask_value) (values v.challenges.deref) (values proof.terminals.deref) with
          claims := modelClaims claims } := by
  let withClaims := { acc with claims }
  have old := ready.fits
  have fits : FunctionalFits P schedule withClaims slot data.core.hosted.deref v.challenges.deref :=
    ⟨old.scheduleFit, old.slotBound, old.hostedIndex, old.hostedCount, old.evaluation, old.regularSpace, old.hostSpace⟩
  obtain ⟨updated, updatedRun, updatedModel⟩ := append_functionals_refines P schedule withClaims slot
    data.kind data.core.hosted.deref v.c proof.scalar v.challenges.deref v.mask_value fits
  have challengeRoom : updated.challenges.length < Usize.max := by
    have h := congrArg (fun a : Acc => a.cs.length) updatedModel
    simp only [modelAcc, updatedFunctionals, withClaims, List.length_map] at h
    change updated.challenges.val.length < Usize.max
    rw [h]
    exact ready.challenges
  have scalarRoom : updated.scalars.length < Usize.max := by
    have h := congrArg (fun a : Acc => a.scalars.length) updatedModel
    simp only [modelAcc, updatedFunctionals, withClaims, List.length_map] at h
    change updated.scalars.val.length < Usize.max
    rw [h]
    exact ready.scalars
  have hosts : SlotVerify.Accumulate.modelHosted data.core.hosted.deref = df.hosted := by
    have h := relation.hosted
    change data.core.hosted.val.map (fun entry => (entry.1.val, toWord entry.2)) = _ at h
    simpa only [SlotVerify.Accumulate.modelHosted, alloc.vec.Vec.deref, Slice.from_val] using h
  obtain ⟨challengeVec, pushC, challengeValue⟩ := push updated.challenges v.c challengeRoom
  obtain ⟨scalarVec, pushS, scalarValue⟩ := push updated.scalars proof.scalar scalarRoom
  refine ⟨{ updated with challenges := challengeVec, scalars := scalarVec }, ?_, ?_⟩
  · have run := updatedRun
    simp only [withClaims] at run
    simp only [advance, run, bind_ok, pushC, pushS]
  · have extend : modelAcc { updated with challenges := challengeVec, scalars := scalarVec } =
        { (modelAcc updated) with
          cs := (modelAcc updated).cs ++ [toWord v.c]
          scalars := (modelAcc updated).scalars ++ [toWord proof.scalar] } := by
      simp [modelAcc, challengeValue, scalarValue]
    rw [extend, updatedModel, relation.kind, hosts]
    simp only [updatedFunctionals, withClaims, modelAcc, sumAt, slotAcc]
    cases P.kind slot.val <;> rfl

end SlotVerify.Routed

#print axioms SlotVerify.Routed.advance_refines
