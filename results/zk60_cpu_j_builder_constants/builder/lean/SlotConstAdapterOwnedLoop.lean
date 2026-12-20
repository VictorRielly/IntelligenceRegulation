import SlotIrEval.Loop

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec (Vec)
open alloc.vec.into_iter (IntoIter)
open SlotIrEval (spec_success)

theorem owned_next_empty {α : Type} (source : Vec α) (empty : source.val = []) :
    alloc.vec.into_iter.IteratorIntoIter.next source = ok ((none, source) : Option α × IntoIter α) := by
  have exactness : source = alloc.vec.Vec.from [] (by simp) := by
    exact alloc.vec.Vec.ext _ _ (by simpa using empty)
  subst source
  rfl

theorem owned_next_cons {α : Type} (source : Vec α) (head : α) (tail : List α)
    (contents : source.val = head :: tail) :
    ∃ rest : Vec α, alloc.vec.into_iter.IteratorIntoIter.next source = ok ((some head, rest) : Option α × IntoIter α) ∧
      rest.val = tail := by
  have bound : tail.length ≤ Usize.max := by
    have fit := source.property
    rw [contents, List.length_cons] at fit
    omega
  have full : (head :: tail).length ≤ Usize.max := contents ▸ source.property
  have exactness : source = alloc.vec.Vec.from (head :: tail) full := by
    exact alloc.vec.Vec.ext _ _ (by simpa using contents)
  refine ⟨alloc.vec.Vec.from tail bound, ?_, by simp⟩
  rw [exactness]
  have toList : (Aeneas.Data.ListN.ListN.fromList tail).toList = tail :=
    Aeneas.Data.ListN.ListN.from_to_inverse
  have bounded : (Aeneas.Data.ListN.ListN.fromList tail).toList.length ≤ Usize.max := by
    simpa only [toList] using bound
  change (ok ((some head, alloc.vec.Vec.from _ bounded) : Option α × IntoIter α)) = _
  apply congrArg ok
  have tailEq : alloc.vec.Vec.from _ bounded = alloc.vec.Vec.from tail bound := by
    apply alloc.vec.Vec.ext
    simpa only [alloc.vec.Vec.from_val] using toList
  exact congrArg (fun v : Vec α => ((some head, v) : Option α × IntoIter α)) tailEq

theorem owned_fold {α σ model : Type} (step : model → α → model)
    (body : Vec α × σ → Result (ControlFlow (Vec α × σ) σ))
    (invariant : List α → σ → model → Prop)
    (atEnd : ∀ iter state, iter.val = [] → body (iter, state) = ok (done state))
    (advance : ∀ iter state expected first rest, iter.val = first :: rest →
      invariant (first :: rest) state expected →
      ∃ iter' state', body (iter, state) = ok (cont (iter', state')) ∧ iter'.val = rest ∧
        invariant rest state' (step expected first)) :
    ∀ inputs : List α, ∀ iter state expected, iter.val = inputs → invariant inputs state expected →
      ∃ out, loop body (iter, state) = ok out ∧ invariant [] out (inputs.foldl step expected) := by
  intro inputs
  induction inputs with
  | nil =>
    intro iter state expected contents view
    exact ⟨state, by rw [loop]; simp only [atEnd iter state contents, bind_ok], view⟩
  | cons first rest ih =>
    intro iter state expected contents view
    obtain ⟨iter', state', advanceRun, left, stepView⟩ := advance iter state expected first rest contents view
    obtain ⟨output, run, related⟩ := ih iter' state' (step expected first) left stepView
    exact ⟨output, by rw [loop]; simpa only [advanceRun, bind_ok] using run, related⟩

def ownedMapBody {α β : Type} (convert : α → Result β) (state : Vec α × Vec β) :
    Result (ControlFlow (Vec α × Vec β) (Vec β)) :=
  Aeneas.Std.bind (alloc.vec.into_iter.IteratorIntoIter.next state.1) fun pair =>
    match pair.1 with
    | none => ok (done state.2)
    | some value =>
      Aeneas.Std.bind (convert value) fun mapped =>
        Aeneas.Std.bind (alloc.vec.Vec.push state.2 mapped) fun out => ok (cont (pair.2, out))

theorem owned_map {α β : Type} (source : Vec α) (convert : α → Result β) (expected : α → β)
    (follows : ∀ value ∈ source.val, convert value = ok (expected value)) :
    ∃ output, loop (ownedMapBody convert) (source, alloc.vec.Vec.with_capacity β (alloc.vec.Vec.len source)) =
      ok output ∧ output.val = source.val.map expected := by
  let step := fun (previous : List β) (value : α) => previous ++ [expected value]
  let view := fun (remaining : List α) (out : Vec β) (model : List β) =>
    out.val = model ∧ out.val.length + remaining.length = source.val.length ∧ remaining ⊆ source.val
  have atEnd : ∀ iter out, iter.val = [] → ownedMapBody convert (iter, out) = ok (done out) := by
    intro iter out finished
    unfold ownedMapBody
    rw [owned_next_empty iter finished, Aeneas.Std.bind_ok]
  have stepAt : ∀ iter out model first rest, iter.val = first :: rest → view (first :: rest) out model →
      ∃ iter' out', ownedMapBody convert (iter, out) = ok (cont (iter', out')) ∧
        iter'.val = rest ∧ view rest out' (step model first) := by
    intro iter out model first rest contents ready
    obtain ⟨same, size, subset⟩ := ready
    have evaluated : convert first = ok (expected first) := follows _ (subset List.mem_cons_self)
    have space : out.val.length < Usize.max := by
      have bound := source.property
      simp only [List.length_cons] at size
      omega
    obtain ⟨remaining, read, restView⟩ := owned_next_cons iter first rest contents
    obtain ⟨added, pushed, appended⟩ := spec_success (alloc.vec.Vec.push_spec out (expected first) space)
    refine ⟨remaining, added, ?_, restView,
      by simp [appended, same, step], ?_, ?_⟩
    · unfold ownedMapBody
      rw [read, Aeneas.Std.bind_ok]
      change Aeneas.Std.bind (convert first) _ = _
      rw [evaluated, Aeneas.Std.bind_ok, pushed, Aeneas.Std.bind_ok]
    · simp only [appended, List.length_append, List.length_cons, List.length_nil] at size ⊢
      omega
    · intro item occurs
      exact subset (List.mem_cons_of_mem _ occurs)
  obtain ⟨out, ran, result, _, _⟩ := owned_fold step (ownedMapBody convert) view atEnd stepAt source.val
    source (alloc.vec.Vec.with_capacity β (alloc.vec.Vec.len source)) [] rfl (by
      simp [view, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  have shape (values : List α) (start : List β) : values.foldl step start = start ++ values.map expected := by
    induction values generalizing start with
    | nil => simp
    | cons first rest ih => simp [step, ih, List.append_assoc]
  exact ⟨out, ran, by simpa [shape] using result⟩

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.owned_fold
#print axioms SlotVerify.TableBuilder.Native.owned_map
