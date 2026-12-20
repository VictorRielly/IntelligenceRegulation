import SlotVerifyBytes

set_option autoImplicit false
set_option Elab.async false

namespace TowerFold

open Aeneas Aeneas.Std Result
open ZK60.Exec (le64)
open D102.TranscriptBridge (toExecBytes toExecBytes_append u64_to_le_bytes_eq)
open private cast_usize from SlotVerifyBytes

def countBytes (n : Usize) :=
  (core.num.U64.to_le_bytes (UScalar.cast .U64 n)).to_slice

theorem count_bytes (n : Usize) :
    toExecBytes (countBytes n).val = le64 (UInt64.ofNat n.val) := by
  simp only [countBytes, Array.val_to_slice, u64_to_le_bytes_eq, cast_usize]

private theorem append_count (buffer : SlotVerify.ByteVec) (n : Usize)
    (room : buffer.length + 8 ≤ Usize.max) :
    ∃ result, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buffer (countBytes n) = ok result ∧
      result.length = buffer.length + 8 ∧
      toExecBytes result.val = toExecBytes buffer.val ++ le64 (UInt64.ofNat n.val) := by
  have length : (countBytes n).length = 8 := Array.length_to_slice _
  obtain ⟨result, run, view⟩ := SlotVerify.extend_bytes buffer (countBytes n)
    (by simpa only [length] using room)
  refine ⟨result, run, ?_, ?_⟩
  · change result.val.length = buffer.val.length + 8
    rw [view, List.length_append]
    exact congrArg (buffer.val.length + ·) length
  · rw [view, toExecBytes_append, count_bytes]

/-- The five native little-endian words of a shape or a fold header. -/
theorem five_words_refines (a b c d e : Usize) :
    ∃ bytes, slot_ir_eval.first_fold.five_words a b c d e = ok bytes ∧ bytes.length = 40 ∧
      toExecBytes bytes.val =
        le64 (UInt64.ofNat a.val) ++ le64 (UInt64.ofNat b.val) ++ le64 (UInt64.ofNat c.val) ++
          le64 (UInt64.ofNat d.val) ++ le64 (UInt64.ofNat e.val) := by
  let empty := alloc.vec.Vec.new U8
  have emptyLength : empty.length = 0 := rfl
  have maximum : 40 ≤ Usize.max := by scalar_tac
  obtain ⟨one, aRan, aLength, aValue⟩ := append_count empty a (by omega)
  obtain ⟨two, bRan, bLength, bValue⟩ := append_count one b (by omega)
  obtain ⟨three, cRan, cLength, cValue⟩ := append_count two c (by omega)
  obtain ⟨four, dRan, dLength, dValue⟩ := append_count three d (by omega)
  obtain ⟨five, eRan, eLength, eValue⟩ := append_count four e (by omega)
  refine ⟨five, ?_, by omega, ?_⟩
  · unfold slot_ir_eval.first_fold.five_words
    simp only [lift, bind_ok]
    change (do
      let p ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 empty (countBytes a)
      let p ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 p (countBytes b)
      let p ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 p (countBytes c)
      let p ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 p (countBytes d)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 p (countBytes e)) = _
    simp only [aRan, bRan, cRan, dRan, eRan, bind_ok, bind_tc_ok]
  · rw [eValue, dValue, cValue, bValue, aValue]
    simp [empty, List.append_assoc, D102.TranscriptBridge.toExecBytes_nil]

#print axioms five_words_refines

end TowerFold
