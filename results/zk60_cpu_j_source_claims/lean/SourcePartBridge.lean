import SlotAccModel
import SourcePartCheck
import SourcePartRefusal
import SourceSplitLoop

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.B6b.TowerExec (TermJ guard_some_iff)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open ZK60.Lib.SegmentRun.JTowerSound.DySplit (dataPart_ok)
open SlotVerify.Accumulate (modelPart)
open SlotIrEval (toWord)
open private dataPart splitDyadic from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

private theorem data_part_ready (g : SourceLayout) (layout : batch_claims.ClaimLayout) (part : accumulator.Part)
    (evaluation : Bool) (terms : List TermJ) (sameMessage : layout.message_words.val = g.messageWords)
    (accepted : dataPart g (modelPart part) evaluation = some terms) : partReady layout part evaluation := by
  unfold dataPart at accepted
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at accepted
  obtain ⟨_, ⟨logFit, inside⟩, _, pointFits, _, canonicals, _⟩ := accepted
  rw [Bool.and_eq_true] at canonicals
  refine ⟨logFit, ?_, ?_, canonicals.1, canonicals.2⟩
  · rw [sameMessage]
    exact inside
  · cases evaluation with
    | false =>
      change (modelPart part).point = [] at pointFits
      have length := congrArg List.length pointFits
      simpa [modelPart] using length
    | true =>
      change (modelPart part).point.length = (modelPart part).logSize at pointFits
      simpa [modelPart] using pointFits

/-- Every model-admitted logical part yields exactly the same native dyadic terms. -/
theorem native_data_part_accepts (g : SourceLayout) (layout : batch_claims.ClaimLayout) (part : accumulator.Part)
    (evaluation : Bool) (terms : List TermJ)
    (sameWidth : layout.width_log.val = g.packedLog) (sameMessage : layout.message_words.val = g.messageWords)
    (widthFits : layout.width_log.val < Usize.numBits)
    (accepted : dataPart g (modelPart part) evaluation = some terms) :
    ∃ out, source_prepare.split_data_part layout part evaluation = ok (.Ok out) ∧
      out.val.map ClaimBind.sourceTerm = terms := by
  have ready := data_part_ready g layout part evaluation terms sameMessage accepted
  obtain ⟨length, checked, lengthValue⟩ := native_check_data_accepts layout part evaluation ready
  have within := ready.2.1
  rw [← lengthValue] at within
  have arity : evaluation = true → part.point.val.length = part.log_size.val := by
    intro enabled
    simpa only [enabled, ↓reduceIte] using ready.2.2.1
  have input : SplitInput g layout part evaluation length := ⟨sameWidth, widthFits, lengthValue, within, arity⟩
  let empty := alloc.vec.Vec.new batch_claims.ClaimTerm
  have capacity : empty.val.length + (length.val - (0#usize).val) ≤ Usize.max := by
    change 0 + (length.val - 0) ≤ Usize.max
    simpa only [Nat.zero_add, Nat.sub_zero, UScalar.rMax_eq_pow_numBits, Usize.max, Usize.numBits] using length.hrBounds
  have fuel : length.val ≤ (0#usize).val + 2 ^ part.log_size.val := by
    change length.val ≤ 0 + 2 ^ part.log_size.val
    rw [lengthValue, Nat.zero_add]
  obtain ⟨out, run, view⟩ := native_split_loop g layout part evaluation length input (2 ^ part.log_size.val) 0#usize empty fuel capacity
  obtain ⟨_, _, _, _, termsEq⟩ := dataPart_ok accepted
  refine ⟨out, ?_, ?_⟩
  · simp [source_prepare.split_data_part, checked, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, run, empty]
  · rw [termsEq, view]
    rfl

private theorem model_data_part_exists (g : SourceLayout) (layout : batch_claims.ClaimLayout)
    (part : accumulator.Part) (evaluation : Bool) (sameMessage : layout.message_words.val = g.messageWords)
    (ready : partReady layout part evaluation) :
    ∃ terms, dataPart g (modelPart part) evaluation = some terms := by
  obtain ⟨bits, inside, arity, coefficient, points⟩ := ready
  have modelInside : (modelPart part).offset + 2 ^ (modelPart part).logSize ≤ g.messageWords := by
    rw [← sameMessage]
    exact inside
  have arityGuard : if evaluation then (modelPart part).point.length = (modelPart part).logSize
      else (modelPart part).point = [] := by
    cases evaluation with
    | true => simpa [modelPart] using arity
    | false =>
      change (modelPart part).point = []
      apply List.length_eq_zero_iff.mp
      simpa [modelPart] using arity
  have geometry : (modelPart part).logSize < 64 ∧
      (modelPart part).offset + 2 ^ (modelPart part).logSize ≤ g.messageWords := ⟨bits, modelInside⟩
  have canonicals : (ZK60.B6b.TowerExec.canon (modelPart part).coef &&
      (modelPart part).point.all ZK60.B6b.TowerExec.canon) = true := by
    rw [Bool.and_eq_true]
    exact ⟨coefficient, points⟩
  refine ⟨splitDyadic g (modelPart part).offset (modelPart part).logSize (modelPart part).coef
    (if evaluation then some (modelPart part).point else none) (2 ^ (modelPart part).logSize) 0, ?_⟩
  simp [dataPart, geometry, arityGuard, canonicals, Option.bind_eq_bind, guard]

def observeDataPart (result : core.result.Result (alloc.vec.Vec batch_claims.ClaimTerm) source_prepare.SourceRefusal) :
    Option (List TermJ) :=
  match result with
  | .Err _ => none
  | .Ok terms => some (terms.val.map ClaimBind.sourceTerm)

theorem model_part_length (g : SourceLayout) (part : accumulator.Part) (evaluation : Bool)
    (terms : List TermJ) (accepted : dataPart g (modelPart part) evaluation = some terms) :
    terms.length ≤ g.messageWords := by
  obtain ⟨inside, _, _, _, rfl⟩ := dataPart_ok accepted
  exact (split_length_le _ _ _ _ _ _ _).trans (by omega)

/-- The whole native part splitter gives the model's exact ordered terms or refusal. -/
theorem native_data_part_result (g : SourceLayout) (layout : batch_claims.ClaimLayout) (part : accumulator.Part)
    (evaluation : Bool) (sameWidth : layout.width_log.val = g.packedLog)
    (sameMessage : layout.message_words.val = g.messageWords) (widthFits : layout.width_log.val < Usize.numBits) :
    ∃ result, source_prepare.split_data_part layout part evaluation = ok result ∧
      observeDataPart result = dataPart g (modelPart part) evaluation := by
  cases model : dataPart g (modelPart part) evaluation with
  | none =>
    have rejected : ¬ partReady layout part evaluation := by
      intro ready
      obtain ⟨terms, accepted⟩ := model_data_part_exists g layout part evaluation sameMessage ready
      rw [model] at accepted
      cases accepted
    obtain ⟨reason, refusal⟩ := native_check_data_refuses layout part evaluation rejected
    refine ⟨.Err reason, ?_, rfl⟩
    simp [source_prepare.split_data_part, refusal, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok]
  | some terms =>
    obtain ⟨actual, ran, view⟩ := native_data_part_accepts g layout part evaluation terms
      sameWidth sameMessage widthFits model
    exact ⟨.Ok actual, ran, congrArg some view⟩

theorem native_data_part_refines (g : SourceLayout) (layout : batch_claims.ClaimLayout) (part : accumulator.Part)
    (evaluation : Bool) (sameWidth : layout.width_log.val = g.packedLog)
    (sameMessage : layout.message_words.val = g.messageWords) (widthFits : layout.width_log.val < Usize.numBits) :
    (do let result ← source_prepare.split_data_part layout part evaluation
        ok (observeDataPart result)) = ok (dataPart g (modelPart part) evaluation) := by
  obtain ⟨result, ran, observed⟩ := native_data_part_result g layout part evaluation sameWidth sameMessage widthFits
  simp [ran, observed]

end ClaimSource

#print axioms ClaimSource.native_data_part_accepts
#print axioms ClaimSource.native_data_part_result
#print axioms ClaimSource.native_data_part_refines
