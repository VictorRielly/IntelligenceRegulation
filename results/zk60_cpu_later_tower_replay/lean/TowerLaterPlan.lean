import TowerLaterPlanInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 220000
set_option maxRecDepth 128

namespace TowerLater

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2 MTag ascii)
open ZK60.B6b.TowerExec (Role Trans Batch LaterP Shp foldRounds)
open SlotVerify (HashAgrees modelTr nativeTr)
open SlotIrEval (toWord fromWord toWord_fromWord)
open CpuMerkleAuthenticate (RustDigest)

theorem later_plan_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tags : Role → MTag)
    (wire : later_rung.Transition) (T : Trans) (nttLog : Nat) (shape : LaterShapeAgrees tags T nttLog wire)
    (root : RustDigest) (batch : first_bat.OutgoingBatch) (proof : later_rung.DecodedLater)
    (room : batch.tr.counter.val + 1 + wire.row_vars.val + (wire.source.checks.val + 3) / 4 ≤ U64.max) :
    ∃ result, later_rung.plan_later step hash wire root batch proof = ok result ∧
      laterPlanResult result = laterSchedule H T (toExecDig root) (readBatch batch) (readLaterProof proof) ∧
      ∀ planned, result = .Ok planned →
        planned.tr.counter.val ≤ batch.tr.counter.val + 1 + wire.row_vars.val + (wire.source.checks.val + 3) / 4 := by
  let b := readBatch batch
  let p := readLaterProof proof
  let k := toExecDig root
  have geometry := later_geometry_refines tags T nttLog wire shape batch proof
  by_cases fits : laterGeometry T b p
  · have checked : later_rung.later_geometry_ok wire batch proof = ok true := by
      simpa only [b, p, fits, decide_true] using geometry
    have startRoom : batch.tr.counter.val < U64.max := by omega
    obtain ⟨epsResult, t, startRun, tCount, modelStart⟩ :=
      installed_start_later_refines step hash H agrees tags wire T nttLog shape root batch proof startRoom
    have schedule : laterSchedule H T k b p =
        (laterStartView epsResult t).bind (fun (eps, tr) => scheduleAfterDraw H T b p eps tr) := by
      rw [later_schedule_factor]
      simp only [guard, fits, if_true, pure_bind, k, b, p, ← modelStart, Option.bind_eq_bind]
    have roundsLen : proof.rounds.deref.length = wire.row_vars.val := by
      simpa only [laterGeometry, p, readLaterProof, List.length_map, alloc.vec.Vec.deref,
        Slice.from_val, Slice.length, ← shape.rowVars] using fits.1
    cases epsResult with
    | Err why =>
      refine ⟨.Err why, ?_, ?_, ?_⟩
      · simp [later_rung.plan_later, checked, startRun, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
      · simp only [k, b, p] at schedule
        simp [schedule, laterPlanResult, laterStartView]
      · intro _ impossible
        cases impossible
    | Ok epsilon =>
      obtain ⟨padResult, paddingRun, modelPad⟩ :=
        installed_pad_coefficients_refines tags wire T nttLog shape batch
      have afterDraw : laterSchedule H T k b p =
          (paddedView padResult).bind (fun words =>
            (foldRounds H p.fold.rounds [] (p.fold.maskSum.add ((toWord epsilon).mul b.target))
              (modelTr t) words).bind (finishSchedule H T p.nextRoot (toWord epsilon))) := by
        rw [schedule]
        change scheduleAfterDraw H T b p (toWord epsilon) (modelTr t) = _
        simp only [scheduleAfterDraw, Option.bind_eq_bind, ← modelPad, b]
      cases padResult with
      | Err why =>
        refine ⟨.Err why, ?_, ?_, ?_⟩
        · simp [later_rung.plan_later, checked, startRun, paddingRun, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
        · simp only [k, b, p] at afterDraw
          simp [afterDraw, laterPlanResult, paddedView]
        · intro _ impossible
          cases impossible
      | Ok coeff =>
        let aim := fromWord ((toWord proof.mask_sum).add ((toWord epsilon).mul (toWord batch.target)))
        have aimRoom : t.counter.val + proof.rounds.deref.length ≤ U64.max := by rw [roundsLen]; omega
        obtain ⟨foldResultRaw, foldEnd, foldRun, foldCount, foldView⟩ :=
          fold_later_refines step hash H agrees t proof.rounds.deref aim coeff aimRoom
        have afterFold : laterSchedule H T k b p =
            (foldResult foldResultRaw foldEnd).bind (finishSchedule H T p.nextRoot (toWord epsilon)) := by
          rw [afterDraw]
          have view : foldResult foldResultRaw foldEnd =
              foldRounds H p.fold.rounds [] (p.fold.maskSum.add ((toWord epsilon).mul b.target))
                (modelTr t) (coeff.val.map toWord) := by
            simpa only [p, b, readLaterProof, readBatch, aim, toWord_fromWord, alloc.vec.Vec.deref,
              Slice.from_val] using foldView
          simp only [paddedView, Option.bind_some, ← view]
        cases foldResultRaw with
        | Err why =>
          refine ⟨.Err why, ?_, ?_, ?_⟩
          · simp [later_rung.plan_later, checked, startRun, paddingRun, foldRun, aim,
              SlotIrEval.mul_run, SlotIrEval.add_run, toWord_fromWord, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
          · simp only [k, b, p] at afterFold
            simp [afterFold, laterPlanResult, foldResult]
          · intro _ impossible
            cases impossible
        | Ok folded =>
          obtain ⟨point, target, weights⟩ := folded
          have cap : wire.source.code_log.val < Usize.numBits := by
            rw [Usize.numBits, UScalarTy.Usize_numBits_eq]
            exact shape.supported.trans_lt shape.platform
          have finalRoom : foldEnd.counter.val + (wire.source.checks.val + 3) / 4 ≤ U64.max := by
            rw [roundsLen] at foldCount
            omega
          obtain ⟨positions, indices, ending, indexRun, drawn, view, _, finalCount⟩ :=
            later_positions_refines step hash H agrees foldEnd wire.source proof.next_root cap finalRoom
          let result : later_rung.PlannedLater := ⟨epsilon, point, target, weights, positions, nativeTr ending⟩
          refine ⟨.Ok result, ?_, ?_, ?_⟩
          · simp (config := { zetaHave := true }) [later_rung.plan_later, checked, startRun, paddingRun, foldRun,
              indexRun, SlotIrEval.mul_run, SlotIrEval.add_run, toWord_fromWord, aim, result,
              core.result.Result.Insts.CoreOpsTry.branch]
          · have exactIndices : ((modelTr foldEnd).absorb H (ascii "b6b-later-bind-next-before-old-positions")
                p.nextRoot.toList).challengeIndices H T.src.checks T.src.domain = some (indices, ending) := by
              obtain ⟨_, _, _, checks, code, _, _⟩ := later_shape_fields tags T nttLog wire shape
              simpa only [p, readLaterProof, checks, code, Shp.domain] using drawn
            simp only [k, b, p] at afterFold
            simp only [laterPlanResult, result, afterFold, foldResult, Option.bind_some,
              schedule_positions_factor, p, exactIndices, Option.map_some, view, SlotVerify.modelTr_nativeTr]
            rfl
          · intro planned accepted
            cases accepted
            change ending.counter.toNat ≤ batch.tr.counter.val + 1 + wire.row_vars.val +
              (wire.source.checks.val + 3) / 4
            rw [roundsLen] at foldCount
            omega
  · have invalid : later_rung.later_geometry_ok wire batch proof = ok false := by
      simpa only [b, p, fits, decide_false] using geometry
    have refused : laterSchedule H T k b p = none := by
      rw [later_schedule_factor]
      simp [fits, guard]
    refine ⟨.Err .Geometry, ?_, ?_, ?_⟩
    · simp [later_rung.plan_later, invalid]
    · exact refused.symm
    · intro _ impossible
      cases impossible

#print axioms later_plan_refines

end TowerLater
