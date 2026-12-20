import OpeningIndexSqueeze

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.OpeningIndex

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig)
open private challenge_indices_inner_eq from TranscriptBridge

/-- The extracted inner loop is definitionally the previously checked transcript loop. -/
theorem inner_eq (n bound : Usize) (out : alloc.vec.Vec Usize) (digest : Array Std.U8 32#usize) (c : Usize) :
    opening_indices.inner n bound out digest c =
      transcript_spike.transcript.Transcript.challenge_indices_loop0_loop0 n bound out digest c := by
  rfl

theorem inner_refines (steps : Nat) (n bound : Usize) (out : alloc.vec.Vec Usize)
    (digest : Dig) (c : Usize) (power : ZK60.Exec.isPow2 bound.val = true)
    (within : c.val ≤ 4) (left : 4 - c.val = steps) (length : out.length ≤ n.val) :
    ∃ result : alloc.vec.Vec Usize,
      opening_indices.inner n bound out (ofExecDig digest) c = ok result ∧
      result.val.map UScalar.val = out.val.map UScalar.val ++
        (((ZK60.Exec.chunks8 digest).map (fun ch => ZK60.Exec.leNat ch &&& (bound.val - 1))).drop c.val).take
          (n.val - out.length) := by
  rw [inner_eq]
  exact challenge_indices_inner_eq steps n bound out digest c power within left length

end SlotVerify.OpeningIndex

#print axioms SlotVerify.OpeningIndex.inner_eq
#print axioms SlotVerify.OpeningIndex.inner_refines
