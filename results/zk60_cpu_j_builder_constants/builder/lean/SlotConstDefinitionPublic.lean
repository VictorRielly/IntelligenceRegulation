import SlotConstEvalRead

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open alloc.vec (Vec)
open SlotIrEval (slice_read)

theorem resolve_public_outside (provider : Slice (Option (Vec field.Fp2))) (index : Usize)
    (missing : provider.length ≤ index.val) :
    definition.resolve_table (.Public index) provider = ok (.Err .MalformedTable, provider) := by
  simp [definition.resolve_table, missing]

theorem resolve_public_inside (provider : Slice (Option (Vec field.Fp2))) (index : Usize)
    (within : index.val < provider.length) :
    definition.resolve_table (.Public index) provider =
      ok ((match provider.val[index.val] with
        | none => .Err .MalformedTable
        | some values => .Ok (.Public values)), provider.set index none) := by
  have read := slice_read provider index within
  cases h : provider.val[index.val] <;>
    simp [definition.resolve_table, Nat.not_le.mpr within, Slice.index_mut_usize,
      read, h, core.mem.replace]

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.resolve_public_outside
#print axioms SlotVerify.TableBuilder.Native.resolve_public_inside
