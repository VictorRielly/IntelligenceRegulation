import OpeningIndexLoop
import ZK60Formal.ExecOpeningM

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.OpeningIndex

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr mQ mDom)

/-- The query positions shared by the installed mask verifier, with their exact counter cost. -/
theorem mask_indices_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (room : t.counter.val + 64 ≤ U64.max) :
    ∃ (out : alloc.vec.Vec Usize) (indices : List Nat) (ending : Tr),
      (modelTr t).challengeIndices H mQ mDom = some (indices, ending) ∧
      opening_indices.indices step t hash 256#usize 4096#usize = ok (out, nativeTr ending) ∧
      out.val.map UScalar.val = indices ∧ indices.length = 256 ∧
      ending.counter.toNat = t.counter.val + 64 := by
  obtain ⟨out, indices, ending, model, native, values, length, counter⟩ :=
    indices_refines step hash H agrees t 256#usize 4096#usize (by decide) (by simpa using room)
  refine ⟨out, indices, ending, model, native, values, ?_, counter⟩
  have sameLength := congrArg List.length values
  simp only [List.length_map] at sameLength
  change out.val.length = 256 at length
  omega

end SlotVerify.OpeningIndex

#print axioms SlotVerify.OpeningIndex.mask_indices_refines
