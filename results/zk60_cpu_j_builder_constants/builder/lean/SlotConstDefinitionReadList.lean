import SlotConstDefinitionRanges

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result ControlFlow slot_table_eval
open alloc.vec (Vec)
open SlotIrEval (spec_success next_index)

def readListBody {α : Type} (read : Usize → Result (Option α × Usize))
    (count : Usize) (state : Usize × Vec α × Usize × Bool) :
    Result (ControlFlow (Usize × Vec α × Usize × Bool) (Usize × Vec α × Bool)) := do
  let position := state.1
  let out := state.2.1
  let index := state.2.2.1
  let valid := state.2.2.2
  if index < count then
    if valid then
      let (value, rest) ← read position
      let (updated, healthy) ← match value with
        | none => ok (out, false)
        | some item => do
          let result ← alloc.vec.Vec.push out item
          ok (result, valid)
      let next ← index + 1#usize
      ok (cont (rest, updated, next, healthy))
    else ok (done (position, out, valid))
  else ok (done (position, out, valid))

/-- A sequence of successful element reads records the advancing word position
for each element, including elements with nested variable-length lists. -/
inductive ReadElements {α : Type} (read : Usize → Result (Option α × Usize)) :
    Usize → List α → Usize → Prop where
  | done (position : Usize) : ReadElements read position [] position
  | next {position middle finish : Usize} {item : α} {items : List α}
      (head : read position = ok (some item, middle))
      (tail : ReadElements read middle items finish) :
    ReadElements read position (item :: items) finish

theorem readList_run {α : Type} (read : Usize → Result (Option α × Usize))
    (count : Usize) {position finish : Usize} {items : List α}
    (elements : ReadElements read position items finish)
    (out : Vec α) (index : Usize) (size : index.val + items.length = count.val)
    (filled : out.val.length = index.val) :
    ∃ values, loop (readListBody read count) (position, out, index, true) =
      ok (finish, values, true) ∧ values.val = out.val ++ items := by
  induction elements generalizing out index with
  | done position =>
    have stop : ¬ index.val < count.val := by
      simp at size
      omega
    refine ⟨out, ?_, by simp⟩
    rw [loop]
    simp [readListBody, stop]
  | @next position middle finish item items head tail ih =>
    have more : index.val < count.val := by simp at size; omega
    have room : out.val.length < Usize.max := by
      have limit := usizeFits count
      omega
    obtain ⟨next, increment, progress⟩ := next_index index count.val more (usizeFits count)
    obtain ⟨added, pushed, appended⟩ := spec_success (alloc.vec.Vec.push_spec out item room)
    have size' : next.val + items.length = count.val := by simp at size; omega
    have filled' : added.val.length = next.val := by simp [appended, progress, filled]
    obtain ⟨values, run, view⟩ := ih added next size' filled'
    have step : readListBody read count (position, out, index, true) =
        ok (cont (middle, added, next, true)) := by
      simp [readListBody, more, head, pushed, increment]
    refine ⟨values, ?_, by simp [view, appended, List.append_assoc]⟩
    rw [loop]
    simpa only [step, bind_ok] using run

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.readList_run
