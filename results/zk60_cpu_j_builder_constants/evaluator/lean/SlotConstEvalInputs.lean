import SlotConstEvalRead

set_option autoImplicit false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec ZK60.Exec.Block
open SlotIrEval (slice_read)

/-- The fixed-stride Rust buffer stores the current slot's draws and the
preceding history at their original indices. All missing entries read as zero
through the model's `drawAt` default. -/
structure DrawBufferMatches (buffer : Slice field.Fp2) (hist : Hist) (slot : Nat) (current : List Fp2) : Prop where
  length : buffer.length = 23 * 64
  word (source offset : Nat) (sourceBound : source < 23) (offsetBound : offset < 64) :
    buffer.val[64 * source + offset]?.map toWord = some (drawAt hist slot current source offset)

theorem draw_read (buffer : Slice field.Fp2) (hist : Hist) (slot : Nat) (current : List Fp2)
    (view : DrawBufferMatches buffer hist slot current) (source offset : Nat)
    (sourceBound : source < 23) (offsetBound : offset < 64)
    (index : Usize) (address : index.val = 64 * source + offset) :
    Slice.index_usize buffer index = ok (fromWord (drawAt hist slot current source offset)) := by
  have fits : index.val < buffer.length := by
    rw [address, view.length]
    omega
  have word := view.word source offset sourceBound offsetBound
  rw [← address, List.getElem?_eq_getElem fits, Option.map_some] at word
  rw [slice_read buffer index fits, ← Option.some.inj word, fromWord_toWord]

/-- The zero-filled layout used by the recorded numeric evaluator checks. -/
def filledDrawBuffer (hist : Hist) (slot : Nat) (current : List Fp2) : Slice field.Fp2 :=
  Slice.from ((List.range (23 * 64)).map fun index =>
    fromWord (drawAt hist slot current (index / 64) (index % 64)))
    (by
      rw [List.length_map, List.length_range]
      exact usizeFits 1472#usize)

theorem filledDrawBuffer_matches (hist : Hist) (slot : Nat) (current : List Fp2) :
    DrawBufferMatches (filledDrawBuffer hist slot current) hist slot current := by
  refine ⟨by simp [filledDrawBuffer, Slice.length], ?_⟩
  intro source offset hs ho
  have address : 64 * source + offset < 23 * 64 := by omega
  have div : (64 * source + offset) / 64 = source := by omega
  have mod : (64 * source + offset) % 64 = offset := by omega
  simp [filledDrawBuffer, List.getElem?_range address, div, mod]


end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.draw_read
#print axioms SlotVerify.TableBuilder.Native.filledDrawBuffer_matches
