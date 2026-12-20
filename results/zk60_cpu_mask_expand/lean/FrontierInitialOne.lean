import FrontierPayloadRule
import FrontierInitialModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierInitial

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (spec_success)
open FrontierRead (observe message take_refines)
open ZK60.Exec (HIn Dig MTag)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (payloadLeafR)
open D102.TranscriptBridge (toExecBytes)
open private nativeTake from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

def initialRead (H : HIn → Dig) (tag : MTag) (D : Columns) (wire : List UInt8) :
    Except String (List UInt8 × Dig × List UInt8) := do
  let (payload, rest) ← nativeTake (8 * D.rows + 32) wire
  let digest ← payloadLeafR lrV2 H tag D payload
  .ok (payload, digest, rest)

theorem bytes_to_vec (payload : Slice U8) :
    ∃ owned, alloc.slice.Slice.to_vec core.clone.CloneU8 payload = ok owned ∧
      owned.val = payload.val := by
  obtain ⟨owned, copied, identity⟩ := spec_success
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 payload (by intro value _; rfl))
  refine ⟨owned, copied, ?_⟩
  exact (congrArg Slice.val identity).symm

theorem initial_one_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tag : MTag)
    (count depth : Nat) (rows payloadLength : Usize) (wire : Slice U8)
    (lengthEq : payloadLength.val = 8 * rows.val + 32) :
    ∃ result, frontier_initial.initial_one step hash (tag.leaf.map ofExecDig) rows
        payloadLength wire = ok result ∧
      observe (fun p => (toExecBytes p.1.val, toExecDig p.2.1, toExecBytes p.2.2.val)) result =
        initialRead H tag ⟨count, rows.val, depth⟩ (toExecBytes wire.val) := by
  obtain ⟨taken, takeRun, takeModel⟩ := take_refines wire payloadLength
  rw [lengthEq] at takeModel
  cases taken with
  | Err error =>
    refine ⟨.Err error, ?_, ?_⟩
    · simp only [frontier_initial.initial_one, takeRun, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · rw [initialRead, ← takeModel]
      rfl
  | Ok pair =>
    rcases pair with ⟨payload, rest⟩
    obtain ⟨hashed, hashRun, hashModel⟩ :=
      FrontierPayload.leaf_refines_rule step hash H agrees tag count depth rows payload
    cases hashed with
    | Err error =>
      refine ⟨.Err error, ?_, ?_⟩
      · simp only [frontier_initial.initial_one, takeRun, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair,
          hashRun, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
      · rw [initialRead, ← takeModel]
        simp only [observe, Bind.bind, Except.bind]
        rw [← hashModel]
        rfl
    | Ok digest =>
      obtain ⟨owned, copyRun, copyValues⟩ := bytes_to_vec payload
      refine ⟨.Ok (owned, digest, rest), ?_, ?_⟩
      · simp only [frontier_initial.initial_one, takeRun, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, hashRun, copyRun]
      · rw [initialRead, ← takeModel]
        simp only [observe, Bind.bind, Except.bind]
        rw [← hashModel]
        simp only [observe, copyValues, Bind.bind, Except.bind]

end SlotVerify.FrontierInitial

#print axioms SlotVerify.FrontierInitial.bytes_to_vec
#print axioms SlotVerify.FrontierInitial.initial_one_refines
