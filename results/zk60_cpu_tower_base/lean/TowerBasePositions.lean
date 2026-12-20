import TowerBasePositionsTrace

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open ZK60.Exec (HIn Dig Tr)
open ZK60.B6b.TowerExec (canon)

private theorem length_eq {A : Type} (values : Slice A) (size : Usize) :
    values.len = size ↔ values.length = size.val := by
  have len : values.len.val = values.length := rfl
  constructor
  · intro same
    simpa only [len] using congrArg UScalar.val same
  · intro same
    apply UScalar.eq_of_val_eq
    rw [len]
    exact same

theorem positions_normalized {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (shape : base_check.Shape) (t : Transcript) (message pads : Slice field.Fp2)
    (domain : Usize) (domainRun : base_arith.domain shape.code_log = ok (some domain)) :
    base_check.positions step hash t shape message pads =
      if message.length = shape.width.val ∧ pads.length = shape.pads.val then
        if ((message.val.map toWord) ++ (pads.val.map toWord)).all canon then (do
          let (indices, ending) ← positionsTail step hash shape t message pads domain
          ok ((core.result.Result.Ok indices : core.result.Result (alloc.vec.Vec Usize) base_check.Refusal), ending))
        else ok (.Err .NonCanonical, t)
      else ok (.Err .Geometry, t) := by
  have mlen := length_eq message shape.width
  have plen := length_eq pads shape.pads
  by_cases msgSize : message.length = shape.width.val
  · by_cases padSize : pads.length = shape.pads.val
    · cases msgOk : (message.val.map toWord).all canon <;>
        cases padOk : (pads.val.map toWord).all canon <;>
        simp [base_check.positions, mlen, plen, msgSize, padSize, canonical_refines,
          domainRun, msgOk, padOk, List.all_append, positionsTail, Labels.message, Labels.pads,
          lift, bind_ok]
    · simp [base_check.positions, mlen, plen, msgSize, padSize]
  · simp [base_check.positions, mlen, msgSize]

theorem positions_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (shape : base_check.Shape)
    (t : Transcript) (message pads : Slice field.Fp2)
    (bits : System.Platform.numBits = 64) (supported : shape.code_log.val ≤ 32)
    (width : shape.width.val ≤ 2^32) (padWidth : shape.pads.val ≤ 2^32)
    (room : t.counter.val + (shape.checks.val + 3) / 4 ≤ U64.max) :
    ∃ (out : core.result.Result (alloc.vec.Vec Usize) base_check.Refusal) (ending : Transcript),
      base_check.positions step hash t shape message pads = ok (out, ending) ∧
      observe (fun indices => (indices.val.map UScalar.val, modelTr ending)) out =
        positionsModel H (shapeOf shape) (modelTr t) (message.val.map toWord) (pads.val.map toWord) ∧
      (∀ indices, out = .Ok indices →
        ending.counter.val = t.counter.val + (shape.checks.val + 3) / 4) := by
  obtain ⟨domain, domainRun, domainValue⟩ := domain_refines shape.code_log bits (by omega)
  rw [positions_normalized step hash shape t message pads domain domainRun]
  by_cases geometry : message.length = shape.width.val ∧ pads.length = shape.pads.val
  · rw [ite_eq_left geometry]
    cases valid : ((message.val.map toWord) ++ (pads.val.map toWord)).all canon with
    | false =>
      refine ⟨.Err .NonCanonical, t, rfl, ?_, ?_⟩
      · simp [positionsModel, observe, shapeOf, List.length_map, geometry.1, geometry.2, valid]
      · intro indices impossible; cases impossible
    | true =>
      obtain ⟨messageFit, padsFit⟩ := configured_buffer_fits bits shape width padWidth message pads
        geometry.1 geometry.2
      obtain ⟨indices, values, finish, run, modelRun, view, length, count⟩ :=
        positions_tail_refines step hash H agrees shape t message pads domain domainValue messageFit padsFit room
      refine ⟨.Ok indices, nativeTr finish, ?_, ?_, ?_⟩
      · simp only [run, bind_ok, uncurry_apply_pair, ↓reduceIte]
      · simp only [observe, modelTr_nativeTr, view]
        have normalized : positionsModel H (shapeOf shape) (modelTr t)
            (message.val.map toWord) (pads.val.map toWord) =
            (positionsState H (modelTr t) (message.val.map toWord) (pads.val.map toWord)).challengeIndices
              H shape.checks.val (2^shape.code_log.val) := by
          simp [positionsModel, positionsState, shapeOf, List.length_map, geometry.1, geometry.2, valid,
            ZK60.B6b.TowerExec.Shp.domain]
        rw [normalized, modelRun]
      · intro _ _
        exact count
  · refine ⟨.Err .Geometry, t, by simp [geometry], ?_, ?_⟩
    · have bad : ¬ ((message.val.map toWord).length = (shapeOf shape).width ∧
          (pads.val.map toWord).length = (shapeOf shape).pads) := by
        simpa only [List.length_map, shapeOf] using geometry
      have badSimple : ¬ (message.val.length = shape.width.val ∧ pads.val.length = shape.pads.val) := geometry
      simp [observe, positionsModel, shapeOf, badSimple]
    · intro indices impossible; cases impossible

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.positions_normalized
#print axioms SlotVerify.TowerBase.positions_refines
