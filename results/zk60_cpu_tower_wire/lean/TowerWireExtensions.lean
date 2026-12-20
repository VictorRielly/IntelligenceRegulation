import TowerWireScalars

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open D102.FieldBridge (toExecFp)
open ZK60.B6b.TowerExec

theorem extension_refines : ReaderRefines (extReader.read ()) toWord rdExt := by
  intro wire
  obtain ⟨first, firstRun, firstModel⟩ := word_refines wire
  cases first with
  | Err reason =>
    refine ⟨.Err reason, ?_, ?_⟩
    · simp only [extReader, tower_read.ExtReader.Insts.Slot_ir_evalTower_readReaderFp2.read,
        wordReader] at firstRun ⊢
      simp only [firstRun, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · rw [rdExt, ← firstModel]
      rfl
  | Ok pair =>
    rcases pair with ⟨a, rest⟩
    obtain ⟨second, secondRun, secondModel⟩ := word_refines rest
    cases second with
    | Err reason =>
      refine ⟨.Err reason, ?_, ?_⟩
      · simp only [extReader, tower_read.ExtReader.Insts.Slot_ir_evalTower_readReaderFp2.read,
          wordReader] at firstRun secondRun ⊢
        simp only [firstRun, secondRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
      · rw [rdExt, ← firstModel]
        change none = (rdWord (D102.TranscriptBridge.toExecBytes rest.val)).map _
        rw [← secondModel]
        rfl
    | Ok pair =>
      rcases pair with ⟨b, ending⟩
      refine ⟨.Ok ((⟨a, b⟩ : field.Fp2), ending), ?_, ?_⟩
      · simp only [extReader, tower_read.ExtReader.Insts.Slot_ir_evalTower_readReaderFp2.read,
          wordReader] at firstRun secondRun ⊢
        simp only [firstRun, secondRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          uncurry_apply_pair, field.Fp2.new]
      · rw [rdExt, ← firstModel]
        change some _ = (rdWord (D102.TranscriptBridge.toExecBytes rest.val)).map _
        rw [← secondModel]
        rfl

def pairModel : Rd (ZK60.Exec.Fp2 × ZK60.Exec.Fp2) := fun bytes =>
  match rdExt bytes with
  | none => none
  | some (a, rest) => (rdExt rest).map fun (b, ending) => ((a, b), ending)

theorem pair_refines : ReaderRefines (pairReader.read ())
    (fun pair : field.Fp2 × field.Fp2 => (toWord pair.1, toWord pair.2)) pairModel := by
  intro wire
  obtain ⟨first, firstRun, firstModel⟩ := extension_refines wire
  cases first with
  | Err reason =>
    refine ⟨.Err reason, ?_, ?_⟩
    · simp only [pairReader, tower_read.PairReader.Insts.Slot_ir_evalTower_readReaderPairFp2Fp2.read,
        extReader] at firstRun ⊢
      simp only [firstRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · rw [pairModel, ← firstModel]
      rfl
  | Ok pair =>
    rcases pair with ⟨a, rest⟩
    obtain ⟨second, secondRun, secondModel⟩ := extension_refines rest
    cases second with
    | Err reason =>
      refine ⟨.Err reason, ?_, ?_⟩
      · simp only [pairReader, tower_read.PairReader.Insts.Slot_ir_evalTower_readReaderPairFp2Fp2.read,
          extReader] at firstRun secondRun ⊢
        simp only [firstRun, secondRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
      · rw [pairModel, ← firstModel]
        change none = (rdExt (D102.TranscriptBridge.toExecBytes rest.val)).map _
        rw [← secondModel]
        rfl
    | Ok pair =>
      rcases pair with ⟨b, ending⟩
      refine ⟨.Ok ((a, b), ending), ?_, ?_⟩
      · simp only [pairReader, tower_read.PairReader.Insts.Slot_ir_evalTower_readReaderPairFp2Fp2.read,
          extReader] at firstRun secondRun ⊢
        simp only [firstRun, secondRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          uncurry_apply_pair]
      · rw [pairModel, ← firstModel]
        change some _ = (rdExt (D102.TranscriptBridge.toExecBytes rest.val)).map _
        rw [← secondModel]
        rfl

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.extension_refines
#print axioms SlotVerify.TowerWire.pair_refines
