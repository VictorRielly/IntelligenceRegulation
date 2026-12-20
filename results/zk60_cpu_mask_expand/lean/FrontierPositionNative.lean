import FrontierPositionReadModel
import FrontierPositionBounds

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPositionRead

open Aeneas Aeneas.Std Result slot_ir_eval
open FrontierRead (observe message word_success word_refused)
open D102.TranscriptBridge (toExecBytes toExecBytes_length)
open ZK60.Exec (leNat)
open private rdPosition from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem position_refines (wire : Slice U8) (depth : Usize) (supported : depth.val ≤ 30)
    (count rows : Nat) :
    ∃ out, frontier_position_read.position wire depth = ok out ∧
      observe (fun p => (p.1.val, toExecBytes p.2.val)) out =
        rdPosition ⟨count, rows, depth.val⟩ (toExecBytes wire.val) := by
  by_cases present : 8 ≤ wire.length
  · obtain ⟨value, rest, wordRun, valueEq, restValues⟩ := word_success wire present
    obtain ⟨domain, domainRun, domainValue, _⟩ := domain_refines depth supported
    have enoughModel : 8 ≤ (toExecBytes wire.val).length := by
      simpa only [toExecBytes_length] using present
    have wordModel : leNat ((toExecBytes wire.val).take 8) = value.val := by
      rw [valueEq]
      simp only [toExecBytes, List.map_take]
    have restModel : toExecBytes rest.val = (toExecBytes wire.val).drop 8 := by
      simp only [restValues, toExecBytes, List.map_drop]
    by_cases outside : 2^depth.val ≤ value.val
    · have refused : value >= domain := by change domain.val ≤ value.val; rwa [domainValue]
      refine ⟨.Err .Position, ?_, ?_⟩
      · simp only [frontier_position_read.position, wordRun, domainRun, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, refused, ↓reduceIte]
      · rw [position_model, ite_eq_left enoughModel, wordModel, ite_eq_left outside]
        rfl
    · have allowed : ¬ value >= domain := by change ¬ domain.val ≤ value.val; rwa [domainValue]
      have castValue := position_cast value depth supported (by omega)
      refine ⟨.Ok (UScalar.cast .Usize value, rest), ?_, ?_⟩
      · simp only [frontier_position_read.position, wordRun, domainRun, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, allowed, ↓reduceIte, lift]
      · rw [position_model, ite_eq_left enoughModel, wordModel, ite_eq_right outside]
        simp only [observe, castValue, restModel]
  · have absent : wire.length < 8 := by omega
    refine ⟨.Err .Truncated, ?_, ?_⟩
    · simp only [frontier_position_read.position, word_refused wire absent, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · have short : ¬ 8 ≤ (toExecBytes wire.val).length := by
        simpa only [toExecBytes_length] using present
      rw [position_model, ite_eq_right short]
      rfl

end SlotVerify.FrontierPositionRead

#print axioms SlotVerify.FrontierPositionRead.position_refines
