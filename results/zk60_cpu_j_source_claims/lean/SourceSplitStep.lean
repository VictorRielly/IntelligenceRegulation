import SourcePayload
import SourceChunk
import SourceTerm
import SplitModelStep

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace ClaimSource

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open ZK60.Lib.SegmentRun.JTowerSound.DySplit (chunk_props)
open private termOf boundedTz from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
open SlotIrEval (toWord)

structure SplitInput (g : SourceLayout) (layout : batch_claims.ClaimLayout) (part : accumulator.Part)
    (evaluation : Bool) (length : Usize) : Prop where
  widthLog : layout.width_log.val = g.packedLog
  widthFit : layout.width_log.val < Usize.numBits
  cubeLength : length.val = 2 ^ part.log_size.val
  inside : part.offset.val + length.val ≤ layout.message_words.val
  arity : evaluation = true → part.point.val.length = part.log_size.val

/-- One native splitter iteration appends the corresponding model term and advances by its span. -/
theorem native_split_step (g : SourceLayout) (layout : batch_claims.ClaimLayout) (part : accumulator.Part)
    (evaluation : Bool) (length i : Usize) (before : alloc.vec.Vec batch_claims.ClaimTerm)
    (input : SplitInput g layout part evaluation length) (live : i.val < length.val)
    (room : before.val.length < Usize.max) :
    let chunk := chunkExponent g.packedLog (length.val - i.val) i.val (part.offset.val + i.val)
    let point := if evaluation then some (part.point.val.map toWord) else none
    ∃ after next,
      source_prepare.split_data_part_loop.body layout part evaluation length before i = ok (cont (after, next)) ∧
      next.val = i.val + 2 ^ chunk ∧ next.val ≤ length.val ∧
      after.val.map ClaimBind.sourceTerm = before.val.map ClaimBind.sourceTerm ++
        [partTerm g (part.offset.val + i.val) part.log_size.val i.val chunk (toWord part.coefficient) point] ∧
      after.val.length = before.val.length + 1 := by
  let chunkModel := chunkExponent g.packedLog (length.val - i.val) i.val (part.offset.val + i.val)
  have maxBound : layout.message_words.val ≤ Usize.max := by
    simpa only [UScalar.rMax_eq_max, UScalar.max, Usize.max, Usize.numBits] using layout.message_words.hrBounds
  have addFits : part.offset.val + i.val ≤ Usize.max := by
    have := input.inside
    omega
  obtain ⟨physical, physicalRun, physicalValue⟩ := SlotIrEval.spec_success
    (Usize.add_spec (x := part.offset) (y := i) addFits)
  obtain ⟨remaining, remainingRun, remainingValue, _⟩ := SlotIrEval.spec_success
    (Usize.sub_spec (x := length) (y := i) (by omega))
  have positive : 0 < remaining.val := by omega
  obtain ⟨chunk, chunkRun, computed⟩ := native_chunk_log layout.width_log remaining i physical positive
    (Nat.le_of_lt input.widthFit)
  have chunkValue : chunk.val = chunkModel := by
    simpa only [remainingValue, physicalValue, input.widthLog, chunkModel, chunkExponent] using computed
  have liveModel : i.val < 2 ^ part.log_size.val := input.cubeLength ▸ live
  obtain ⟨cap, fits, _, _⟩ := chunk_props g.packedLog part.offset.val part.log_size.val i.val liveModel
  have capChunk : chunk.val ≤ layout.width_log.val := by
    simpa only [chunkValue, chunkModel, chunkExponent, input.cubeLength, input.widthLog] using cap
  have nextFits : i.val + 2 ^ chunk.val ≤ length.val := by
    simpa only [chunkValue, chunkModel, chunkExponent, input.cubeLength] using fits
  have chunkWidth : chunk.val < Usize.numBits := Nat.lt_of_le_of_lt capChunk input.widthFit
  have logFits : part.log_size.val ≤ Usize.numBits := by
    have below : length.val < 2 ^ Usize.numBits := by
      rw [Usize.numBits]
      exact length.hBounds
    rw [input.cubeLength] at below
    exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp below)
  have inPart : chunk.val ≤ part.log_size.val := by
    by_contra! overflow
    have big := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) overflow
    have positive := Nat.two_pow_pos part.log_size.val
    rw [Nat.pow_succ] at big
    rw [input.cubeLength] at nextFits
    omega
  obtain ⟨coef, point, payloadRun, payloadView⟩ :=
    native_chunk_payload part evaluation chunk i chunkWidth inPart logFits input.arity
  obtain ⟨term, termRun, termView⟩ := native_term g layout physical chunk coef point input.widthLog input.widthFit
  have projected : ClaimBind.sourceTerm term = partTerm g (part.offset.val + i.val) part.log_size.val
      i.val chunkModel (toWord part.coefficient) (if evaluation then some (part.point.val.map toWord) else none) := by
    have coefficientEq : toWord coef = (payload part evaluation chunk i).1 := congrArg Prod.fst payloadView
    have pointEq : point.map (fun pts => pts.val.map toWord) = (payload part evaluation chunk i).2 :=
      congrArg Prod.snd payloadView
    rw [termView, coefficientEq, pointEq, payload_as_term, physicalValue, chunkValue]
  obtain ⟨after, pushRun, afterValue⟩ := SlotVerify.spec_success (alloc.vec.Vec.push_spec before term room)
  obtain ⟨step, shiftRun, span⟩ := ClaimBind.weighted_span chunk chunkWidth
  have incrementFits : i.val + step.val ≤ Usize.max := by
    rw [span]
    have fitsWord : length.val ≤ Usize.max := by simpa only [UScalar.rMax_eq_max, UScalar.max, Usize.max, Usize.numBits] using length.hrBounds
    exact Nat.le_trans nextFits fitsWord
  obtain ⟨next, incrementRun, nextValue⟩ := SlotIrEval.spec_success (Usize.add_spec (x := i) (y := step) incrementFits)
  have ordinal : next.val = i.val + 2 ^ chunkModel := by rw [nextValue, span, chunkValue]
  have active : i < length := live
  refine ⟨after, next, ?_, ordinal, ?_, ?_, ?_⟩
  · unfold source_prepare.split_data_part_loop.body
    rw [ite_eq_left active, physicalRun, bind_ok, remainingRun, bind_ok, chunkRun, bind_ok, payloadRun, bind_ok]
    change Aeneas.Std.bind (source_prepare.term layout physical chunk coef point)
      (fun ct => Aeneas.Std.bind (alloc.vec.Vec.push before ct)
        (fun out => Aeneas.Std.bind ((1#usize : Usize) <<< chunk) (fun s =>
          Aeneas.Std.bind (i + s) (fun j => ok (cont (out, j)))))) = _
    rw [termRun, bind_ok, pushRun, bind_ok, shiftRun, bind_ok, incrementRun, bind_ok]
  · rwa [nextValue, span]
  · rw [afterValue, List.map_append, List.map_singleton, projected]
  · rw [afterValue, List.length_append, List.length_singleton]

end ClaimSource

#print axioms ClaimSource.native_split_step
