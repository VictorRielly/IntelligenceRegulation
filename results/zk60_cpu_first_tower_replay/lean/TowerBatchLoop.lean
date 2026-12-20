import TowerBatchDraw

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

namespace TowerBatch

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2 ascii)
open ZK60.B6b.TowerExec (drawField drawStep draws)
open SlotVerify (HashAgrees modelTr nativeTr spec_success)
open SlotIrEval (toWord fromWord toWord_fromWord next_index slice_read)
open D102.TranscriptBridge (toExecBytes)
open alloc.vec (Vec)

def drawsView (r : core.result.Result first_batch.Draws first_batch.Refusal) (tr : Transcript) :
    Option (Fp2 × Fp2 × List Draw × Tr) :=
  match r with
  | .Ok res => some (toWord res.scalar, toWord res.target, res.samples.val.map modelDraw, modelTr tr)
  | .Err _ => none

private theorem fold_draw_none (H : HIn → Dig) (allow : Bool) (generators : List Draw) :
    generators.foldl (drawStep H allow) none = none := by
  induction generators with
  | nil => rfl
  | cons p ps ih => exact ih

private theorem draw_targets_loop_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H)
    (generators : Slice first_batch.GeneratorTarget) (allow : Bool) (scalar : field.Fp2)
    (remaining : Nat) (start : Transcript) (aim : field.Fp2) (samples : Vec NativeDraw) (i : Usize)
    (left : i.val + remaining = generators.length) (count : samples.length = i.val)
    (room : start.counter.val + 2 * remaining ≤ U64.max) :
    ∃ result ending,
      first_batch.draw_targets_loop step hash start generators allow scalar aim samples i = ok (result, ending) ∧
      ending.counter.val ≤ start.counter.val + 2 * remaining ∧
      drawsView result ending =
        (((generators.val.drop i.val).map modelGen).foldl (drawStep H allow)
          (some (toWord aim, samples.val.map modelDraw, modelTr start))).map
          (fun (target, ps, t) => (toWord scalar, target, ps, t)) := by
  induction remaining generalizing start aim samples i with
  | zero =>
    have stop : ¬ i < generators.len := by
      change ¬ i.val < generators.length
      omega
    have empty : generators.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using left.ge)
    refine ⟨.Ok ⟨scalar, aim, samples⟩, start, ?_, by omega, by simp [drawsView, empty]⟩
    unfold first_batch.draw_targets_loop
    rw [loop]
    simp [first_batch.draw_targets_loop.body, stop]
  | succ remaining ih =>
    have active : i.val < generators.length := by omega
    have live : i < generators.len := active
    let item := generators.val[i.val]
    have read : Slice.index_usize generators i = ok item := slice_read generators i active
    have peel : generators.val.drop i.val = item :: generators.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons active
    obtain ⟨r, after, runSample, bound, oneModel⟩ :=
      draw_sample_refines step hash H agrees start item aim allow (by omega)
    cases r with
    | Err reason =>
      have noStep : modelSampleStep H (modelTr start) (modelGen item) (toWord aim) allow = none :=
        oneModel.symm
      refine ⟨.Err reason, after, ?_, by omega, ?_⟩
      · unfold first_batch.draw_targets_loop
        rw [loop]
        simp [first_batch.draw_targets_loop.body, live, read, runSample,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · simp [drawsView, peel, draw_step_pair, noStep, fold_draw_none]
    | Ok pair =>
      obtain ⟨sample, next⟩ := pair
      have haveStep : modelSampleStep H (modelTr start) (modelGen item) (toWord aim) allow =
          some (modelDraw sample, toWord next, modelTr after) := oneModel.symm
      have fits : samples.length < Usize.max := by
        have s : generators.length ≤ Usize.max := generators.length_ineq
        omega
      obtain ⟨appended, pushed, pushedVal⟩ := spec_success (Vec.push_spec samples sample fits)
      obtain ⟨j, inc, jVal⟩ := next_index i generators.length active generators.length_ineq
      have nextSize : appended.length = j.val := by simp [Vec.length, pushedVal, jVal, count]
      obtain ⟨result, ending, run, endBound, modeled⟩ := ih after next appended j (by omega) nextSize (by omega)
      refine ⟨result, ending, ?_, by omega, ?_⟩
      · have body : first_batch.draw_targets_loop.body step hash generators allow scalar start aim samples i =
            ok (cont (after, next, appended, j)) := by
          simp [first_batch.draw_targets_loop.body, live, read, runSample, pushed, inc,
            core.result.Result.Insts.CoreOpsTry.branch]
        unfold first_batch.draw_targets_loop
        rw [loop]
        simp only [body, bind_ok]
        exact run
      · rw [modeled, peel, List.map_cons, List.foldl_cons, draw_step_pair, haveStep, jVal]
        simp [pushedVal]

private def drawsDomain : Array U8 27#usize := Array.make _ [
  115#u8, 99#u8, 97#u8, 108#u8, 97#u8, 114#u8, 44#u8, 111#u8, 114#u8, 100#u8,
  101#u8, 114#u8, 101#u8, 100#u8, 45#u8, 115#u8, 111#u8, 117#u8, 114#u8, 99#u8,
  101#u8, 45#u8, 97#u8, 110#u8, 100#u8, 45#u8, 117#u8]

/-- Scalar draw, then the two independent draws for every ordered target. -/
theorem draw_targets_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (start : Transcript)
    (label : Slice U8) (goals : Slice first_batch.GeneratorTarget) (target : field.Fp2) (allow : Bool)
    (labelFits : 32 + 8 + label.length + 8 + 27 ≤ Usize.max)
    (room : start.counter.val + 1 + 2 * goals.length ≤ U64.max) :
    ∃ result ending, first_batch.draw_targets step hash start label target goals allow = ok (result, ending) ∧
      ending.counter.val ≤ start.counter.val + 1 + 2 * goals.length ∧
      drawsView result ending =
        draws H (modelTr start) (toExecBytes label.val) (toWord target) (goals.val.map modelGen) allow := by
  let ready := (modelTr start).absorb H (toExecBytes label.val) (ascii "scalar,ordered-source-and-u")
  let nativeReady := nativeTr ready
  have readyEq : ready = (modelTr start).absorb H (toExecBytes label.val) (ascii "scalar,ordered-source-and-u") := rfl
  have encoded : toExecBytes drawsDomain.val = ascii "scalar,ordered-source-and-u" := by decide +kernel
  have absorbed : Transcript.absorb step start hash label drawsDomain.to_slice = ok nativeReady := by
    simpa only [nativeReady, ready, Array.val_to_slice, encoded] using
      SlotVerify.absorb_refines step hash H agrees start label drawsDomain.to_slice (by simpa using labelFits)
  unfold drawsDomain at absorbed
  have startCounter : nativeReady.counter.val = start.counter.val := by
    change (nativeTr (modelTr start)).counter.val = _
    rw [SlotVerify.nativeTr_modelTr]
  obtain ⟨sc, after, firstRun, firstCount, firstView⟩ :=
    draw_field_refines step hash H agrees nativeReady allow (by omega)
  cases sc with
  | Err reason =>
    have denied : drawField H ready allow = none := by
      simpa only [fieldView, nativeReady, SlotVerify.modelTr_nativeTr] using firstView.symm
    exact ⟨.Err reason, after, by
      simp [first_batch.draw_targets, lift, bind_ok, absorbed, firstRun, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], by omega,
      by simp [draws, ← readyEq, denied, drawsView]⟩
  | Ok scalar =>
    let initial := fromWord ((toWord target).mul (toWord scalar))
    let empty := Vec.with_capacity NativeDraw goals.len
    have before : drawField H ready allow = some (toWord scalar, modelTr after) := by
      simpa only [fieldView, nativeReady, SlotVerify.modelTr_nativeTr] using firstView.symm
    obtain ⟨result, ending, runs, counts, exactView⟩ :=
      draw_targets_loop_refines step hash H agrees goals allow scalar goals.length after initial empty 0#usize
        (by simp) rfl (by omega)
    refine ⟨result, ending, ?_, by omega, ?_⟩
    · simp [first_batch.draw_targets, lift, bind_ok, absorbed, firstRun, core.result.Result.Insts.CoreOpsTry.branch]
      exact runs
    · have emptyVal : empty.val = [] := rfl
      simpa only [draws, ← readyEq, before, emptyVal, List.map_nil,
        show (0#usize).val = 0 from rfl, List.drop_zero, initial, toWord_fromWord] using exactView

#print axioms draw_targets_refines

end TowerBatch
