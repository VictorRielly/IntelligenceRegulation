import SourcePrefix
import SourceSuffix
import SplitModelStep

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (eqW)
open SlotIrEval (toWord fromWord toWord_fromWord)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open private termOf from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

def payload (part : accumulator.Part) (evaluation : Bool) (chunk : U32) (i : Usize) :
    Fp2 × Option (List Fp2) :=
  if evaluation then
    let point := part.point.val.map toWord
    let start := part.log_size.val - chunk.val
    ((toWord part.coefficient).mul (eqW (point.take start) (i.val >>> chunk.val)), some (point.drop start))
  else (toWord part.coefficient, none)

theorem payload_as_term (layout : SourceLayout) (physical : Nat) (part : accumulator.Part)
    (evaluation : Bool) (chunk : U32) (i : Usize) :
    termOf layout physical chunk.val (payload part evaluation chunk i).1 (payload part evaluation chunk i).2 =
      partTerm layout physical part.log_size.val i.val chunk.val (toWord part.coefficient)
        (if evaluation then some (part.point.val.map toWord) else none) := by
  cases evaluation <;> rfl

/-- The coefficient uses the folded prefix and retains exactly the unused suffix. -/
theorem native_chunk_payload (part : accumulator.Part) (evaluation : Bool) (chunk : U32) (i : Usize)
    (chunkWidth : chunk.val < Usize.numBits) (inPart : chunk.val ≤ part.log_size.val)
    (logFits : part.log_size.val ≤ Usize.numBits)
    (arity : evaluation = true → part.point.val.length = part.log_size.val) :
    ∃ coef point, source_prepare.chunk_payload part evaluation chunk i = ok (coef, point) ∧
      (toWord coef, point.map fun pts => pts.val.map toWord) = payload part evaluation chunk i := by
  cases evaluation with
  | false => exact ⟨part.coefficient, none, rfl, rfl⟩
  | true =>
    have cast : (UScalar.cast .Usize chunk).val = chunk.val := U32.cast_Usize_val_eq _
    let count := UScalar.cast .Usize chunk
    have enough : count.val ≤ part.log_size.val := cast.symm ▸ inPart
    obtain ⟨start, startRun, startValue, _⟩ := SlotIrEval.spec_success
      (Usize.sub_spec (x := part.log_size) (y := count) enough)
    have startExact : start.val = part.log_size.val - chunk.val := startValue.trans (congrArg (part.log_size.val - ·) cast)
    have width : chunk.val < System.Platform.numBits := by
      simpa [Usize.numBits, UScalarTy.Usize_numBits_eq] using chunkWidth
    obtain ⟨key, keyRun, keyValue, _⟩ := SlotIrEval.spec_success (Usize.ShiftRight_spec i chunk width)
    let coords := alloc.vec.Vec.deref part.point
    have coordView : coords.val = part.point.val := by simp [coords, alloc.vec.Vec.deref]
    have fits : start.val ≤ coords.val.length := by rw [coordView, arity rfl, startExact]; omega
    have startFits : start.val ≤ Usize.numBits := by omega
    obtain ⟨weight, weightRun, weightValue⟩ := native_coefficient_prefix coords start key fits startFits
    obtain ⟨tail, tailRun, tailValue⟩ := native_suffix coords start fits
    let coef := fromWord ((toWord part.coefficient).mul (toWord weight))
    refine ⟨coef, some tail, ?_, ?_⟩
    · simp only [source_prepare.chunk_payload, ↓reduceIte, lift, ← show count = UScalar.cast .Usize chunk from rfl,
        startRun, keyRun, ← show coords = alloc.vec.Vec.deref part.point from rfl, weightRun,
        SlotIrEval.mul_run, tailRun, bind_ok, coef]
    · simp only [coef, toWord_fromWord, payload, ↓reduceIte, weightValue, coordView,
        startExact, keyValue, Option.map_some, tailValue, List.map_drop]

end ClaimSource

#print axioms ClaimSource.native_chunk_payload
