import TowerBaseStartTrace

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open CpuMerkleAuthenticate (RustDigest)
open ZK60.Exec (HIn Dig)
open ZK60.B6b.TowerExec (Role canon)

def startGeometry (shape : base_check.Shape) (batch : base_check.Batch) : Prop :=
  roleOf shape.role = .w4 ∧ shape.rows.val = 1 ∧ batch.rows.val = 1 ∧
    batch.width.val = shape.width.val ∧ batch.weights.length = shape.width.val

instance (shape : base_check.Shape) (batch : base_check.Batch) : Decidable (startGeometry shape batch) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def startTail {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (shape : base_check.Shape) (batch : base_check.Batch) (root maskRoot : RustDigest)
    (maskTarget : field.Fp2) : Result (core.result.Result (Transcript × field.Fp2) base_check.Refusal) := do
  let t ← startAbsorbs step hash shape batch.transcript root maskRoot batch.target maskTarget
  let (out, ending) ← base_check.draw_field step hash t batch.allow_zero
  match out with
  | .Ok lambda => ok (.Ok (ending, lambda))
  | .Err reason => ok (.Err reason)

private theorem role_ne_w4 (role : base_check.Role) :
    core.cmp.PartialEq.ne.trait_default base_check.Role.Insts.CoreCmpPartialEqRole role .W4 =
      ok (decide (roleOf role ≠ .w4)) := by
  cases role <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    base_check.Role.Insts.CoreCmpPartialEqRole.eq, roleOf,
    base_check.Role.read_discriminant]

private theorem canonical_value (value : field.Fp2) : canon (toWord value) =
    (decide (value.c0.val < field.P.val) && decide (value.c1.val < field.P.val)) := by
  rw [canon, field.P]
  rfl


theorem start_normalized {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (shape : base_check.Shape) (batch : base_check.Batch) (root maskRoot : RustDigest)
    (maskTarget : field.Fp2) : base_check.start step hash shape batch root maskRoot maskTarget =
      if startGeometry shape batch then
        if canon (toWord maskTarget) then startTail step hash shape batch root maskRoot maskTarget
        else ok (.Err .NonCanonical)
      else ok (.Err .Geometry) := by
  simp only [base_check.start, role_ne_w4, bind_ok, decide_eq_true_eq, bne_iff_ne]
  have width : batch.weights.len.val = batch.weights.length := rfl
  try simp only [show (1#usize).val = 1 from rfl, width]
  by_cases role : roleOf shape.role = .w4
  · by_cases rows : shape.rows.val = 1
    · by_cases batchRows : batch.rows.val = 1
      · by_cases batchWidth : batch.width.val = shape.width.val
        · by_cases weights : batch.weights.length = shape.width.val
          · have geom : startGeometry shape batch := ⟨role, rows, batchRows, batchWidth, weights⟩
            simp [role, rows, batchRows, batchWidth, weights, geom]
            change (if field.P.val ≤ maskTarget.c0.val then
                (ok (.Err .NonCanonical) : Result (core.result.Result (Transcript × field.Fp2) base_check.Refusal))
              else if field.P.val ≤ maskTarget.c1.val then ok (.Err .NonCanonical)
              else _) = _
            by_cases lo : maskTarget.c0.val < field.P.val
            · have noLo : ¬ field.P.val ≤ maskTarget.c0.val := by omega
              by_cases hi : maskTarget.c1.val < field.P.val
              · have noHi : ¬ field.P.val ≤ maskTarget.c1.val := by omega
                simp only [noLo, noHi, ↓reduceIte, canonical_value, lo, hi,
                  decide_true, Bool.true_and]
                simp only [startTail, startAbsorbs, Labels.geometry, Labels.dataRoot,
                  Labels.maskRoot, Labels.targets, lift, bind_ok, Aeneas.Std.bind_assoc]
                congr 1
                funext bytes
                congr 1
                funext t0
                congr 1
                funext t1
                congr 1
                funext t2
                congr 1
                funext t3
                congr 1
                funext pair
                rcases pair with ⟨out, ending⟩
                cases out <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
              · have yesHi : field.P.val ≤ maskTarget.c1.val := by omega
                simp only [noLo, yesHi, ↓reduceIte, canonical_value, lo, hi,
                  decide_true, decide_false, Bool.true_and, Bool.false_eq_true]
            · have yesLo : field.P.val ≤ maskTarget.c0.val := by omega
              simp only [yesLo, ↓reduceIte, canonical_value, lo, decide_false,
                Bool.false_and, Bool.false_eq_true]
          · simp [startGeometry, role, rows, batchRows, batchWidth, weights]
        · simp [startGeometry, role, rows, batchRows, batchWidth]
      · simp [startGeometry, role, rows, batchRows]
    · simp [startGeometry, role, rows]
  · simp [startGeometry, role]

theorem start_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (shape : base_check.Shape)
    (batch : base_check.Batch) (root maskRoot : RustDigest) (maskTarget : field.Fp2)
    (room : batch.transcript.counter.val < U64.max) : ∃ out,
      base_check.start step hash shape batch root maskRoot maskTarget = ok out ∧
      observe (fun p => (modelTr p.1, toWord p.2)) out =
        startModel H (shapeOf shape) (batchOf batch) (toExecDig root) (toExecDig maskRoot)
          (toWord maskTarget) := by
  rw [start_normalized]
  by_cases geom : startGeometry shape batch
  · rw [ite_eq_left geom]
    cases canonical : canon (toWord maskTarget) with
    | false =>
      refine ⟨.Err .NonCanonical, rfl, ?_⟩
      simp [observe, startModel, shapeOf, batchOf, startGeometry, List.length_map, canonical] at geom ⊢
    | true =>
      let state := startState H (shapeOf shape) (modelTr batch.transcript) (toExecDig root)
        (toExecDig maskRoot) (toWord batch.target) (toWord maskTarget)
      have stateRoom : (nativeTr state).counter.val < U64.max := by
        change state.counter.toNat < U64.max
        exact room
      obtain ⟨draw, run, observed⟩ := draw_field_refines step hash H agrees (nativeTr state)
        batch.allow_zero stateRoom
      simp only [modelTr_nativeTr] at observed run
      cases draw with
      | Ok lambda =>
        refine ⟨.Ok (nativeTr (state.challengeFp2 H).2, lambda), ?_, ?_⟩
        · simp only [startTail, start_absorbs_refines step hash H agrees, bind_ok,
            run, state, uncurry_apply_pair, ↓reduceIte]
        · have shapeGuard : (shapeOf shape).role = .w4 ∧ (shapeOf shape).rows = 1 ∧
              (batchOf batch).rows = 1 ∧ (batchOf batch).width = (shapeOf shape).width ∧
              (batchOf batch).weights.length = (shapeOf shape).width := by
            simpa only [startGeometry, shapeOf, batchOf, List.length_map] using geom
          have normalized : startModel H (shapeOf shape) (batchOf batch) (toExecDig root)
              (toExecDig maskRoot) (toWord maskTarget) =
              (ZK60.B6b.TowerExec.drawField H state batch.allow_zero).map (fun x => (x.2, x.1)) := by
            rcases geom with ⟨gRole, gRows, gBatchRows, gWidth, gWeights⟩
            simp [startModel, canonical, state, startState, batchOf, shapeOf,
              gRole, gRows, gBatchRows, gWidth, gWeights, Option.map_eq_bind]
          rw [normalized, ← observed]
          simp only [observe, Option.map_some, modelTr_nativeTr]
      | Err reason =>
        refine ⟨.Err reason, ?_, ?_⟩
        · simp only [startTail, start_absorbs_refines step hash H agrees, bind_ok,
            run, state, uncurry_apply_pair, ↓reduceIte]
        · have shapeGuard : (shapeOf shape).role = .w4 ∧ (shapeOf shape).rows = 1 ∧
              (batchOf batch).rows = 1 ∧ (batchOf batch).width = (shapeOf shape).width ∧
              (batchOf batch).weights.length = (shapeOf shape).width := by
            simpa only [startGeometry, shapeOf, batchOf, List.length_map] using geom
          have normalized : startModel H (shapeOf shape) (batchOf batch) (toExecDig root)
              (toExecDig maskRoot) (toWord maskTarget) =
              (ZK60.B6b.TowerExec.drawField H state batch.allow_zero).map (fun x => (x.2, x.1)) := by
            rcases geom with ⟨gRole, gRows, gBatchRows, gWidth, gWeights⟩
            simp [startModel, canonical, state, startState, batchOf, shapeOf,
              gRole, gRows, gBatchRows, gWidth, gWeights, Option.map_eq_bind]
          rw [normalized, ← observed]
          simp only [observe, Option.map_none]
  · refine ⟨.Err .Geometry, by simp [geom], ?_⟩
    have shapeGuard : ¬ ((shapeOf shape).role = .w4 ∧ (shapeOf shape).rows = 1 ∧
        (batchOf batch).rows = 1 ∧ (batchOf batch).width = (shapeOf shape).width ∧
        (batchOf batch).weights.length = (shapeOf shape).width) := by
      simpa only [startGeometry, shapeOf, batchOf, List.length_map] using geom
    simp [observe, startModel, shapeGuard]

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.start_normalized
#print axioms SlotVerify.TowerBase.start_refines
