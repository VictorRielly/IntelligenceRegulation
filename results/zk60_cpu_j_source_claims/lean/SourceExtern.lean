import SlotIrEval.FunsExternal
import ZK60Formal.JBlockVerify

set_option autoImplicit false

namespace ClaimSource

open Aeneas Aeneas.Std Result
open ZK60.J.Blk (splitLast)

/-- Rust returns the last value before the prefix, and the Lean model orders them the other way. -/
theorem split_last_view {T V : Type} (source : Slice T) (view : T → V) :
    (do let r ← core.slice.Slice.split_last source
        ok (r.map fun (last, rest) => (rest.val.map view, view last))) =
      ok (splitLast (source.val.map view)) := by
  simp [core.slice.Slice.split_last, splitLast, bind_ok, Option.map_map, Function.comp_def]

/-- The elements from the right queue follow the existing prefix in the appended vector. -/
theorem vec_append_view {T : Type} (allocator : Type) (left right : alloc.vec.Vec T)
    (room : left.length + right.length ≤ Usize.max) :
    (do let (combined, emptied) ← alloc.vec.Vec.append allocator left right
        ok (combined.val, emptied.val)) = ok (left.val ++ right.val, []) := by
  change left.val.length + right.val.length ≤ Usize.max at room
  simp [alloc.vec.Vec.append, room, alloc.vec.Vec.new]

end ClaimSource

#print axioms ClaimSource.split_last_view
#print axioms ClaimSource.vec_append_view
