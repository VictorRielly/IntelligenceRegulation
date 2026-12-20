import SlotConstDefinitionReadExpr
import SlotConstDefinitionReadList

set_option autoImplicit false
set_option Elab.async false
set_option linter.auxLemma false

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result slot_table_eval
open SlotIrEval (spec_success)
open ZK60.Exec.Block
open alloc.vec (Vec)

def ReaderImplements {α β : Type} (words : Slice U64)
    (read : Usize → Result (Option α × Usize)) (model : Reader β) (agrees : α → β → Prop) : Prop :=
  ∀ start item tail, model (codeSuffix words start) = some (item, tail) →
    ∃ value finish, read start = ok (some value, finish) ∧ agrees value item ∧
      start.val < finish.val ∧ finish.val ≤ words.length ∧ codeSuffix words finish = tail

def ReaderWordsFit (words : Slice U64) : Prop :=
  ∀ word ∈ words.val, word.val ≤ Usize.max

theorem take_index_view (words : Slice U64) (small : ReaderWordsFit words) :
    ReaderImplements words (definition.take_index words) word (fun result index => result.val = index) := by
  intro start item tail parsed
  have hasWord : start.val < words.length := by
    by_contra outside
    have nil : words.val.drop start.val = [] := List.drop_eq_nil_of_le (Nat.le_of_not_gt outside)
    simp [codeSuffix, nil, word] at parsed
  have size := small _ (List.getElem_mem hasWord)
  obtain ⟨value, finish, ran, valueEq, finished⟩ := take_index_run words start hasWord size
  have seen : codeSuffix words start = words.val[start.val].val :: codeSuffix words finish := by
    unfold codeSuffix
    rw [List.drop_eq_getElem_cons hasWord, List.map_cons, finished]
  rw [seen] at parsed
  have output := Option.some.inj parsed
  refine ⟨value, finish, ran, valueEq.trans (congrArg Prod.fst output), by omega, by omega, ?_⟩
  exact congrArg Prod.snd output

theorem read_elements_view {α β : Type} (words : Slice U64)
    (read : Usize → Result (Option α × Usize)) (model : Reader β) (agrees : α → β → Prop)
    (refines : ReaderImplements words read model agrees)
    (count : Nat) (start : Usize) (within : start.val ≤ words.length)
    (items : List β) (tail : List Nat)
    (parsed : repeatRead model count (codeSuffix words start) = some (items, tail)) :
    ∃ values finish, ReadElements read start values finish ∧ List.Forall₂ agrees values items ∧
      values.length = count ∧ start.val + count ≤ finish.val ∧ finish.val ≤ words.length ∧
      codeSuffix words finish = tail := by
  induction count generalizing start items tail with
  | zero =>
    have view : some ([], codeSuffix words start) = some (items, tail) := parsed
    have equal := Option.some.inj view
    have empty : items = [] := (congrArg Prod.fst equal).symm
    subst items
    exact ⟨[], start, .done start, .nil, rfl, by omega, within, congrArg Prod.snd equal⟩
  | succ count ih =>
    have equation : (do
      let (head, left) ← model (codeSuffix words start)
      let (rest, after) ← repeatRead model count left
      pure (head :: rest, after)) = some (items, tail) := parsed
    obtain ⟨⟨head, left⟩, current, further⟩ := Option.bind_eq_some_iff.mp equation
    obtain ⟨⟨rest, after⟩, remainder, complete⟩ := Option.bind_eq_some_iff.mp further
    have equal := Option.some.inj complete
    have seen : items = head :: rest := (congrArg Prod.fst equal).symm
    have leftover : tail = after := (congrArg Prod.snd equal).symm
    subst items tail
    obtain ⟨value, middle, ran, related, advanced, safe, source⟩ := refines start head left current
    obtain ⟨values, finish, more, all, length, passed, final, last⟩ :=
      ih middle safe rest after (source.symm ▸ remainder)
    exact ⟨value :: values, finish, .next ran more, .cons related all,
      by simp [length], by omega, final, last⟩

def ExpressionModels (calibration : Calibration) (words : Slice U64)
    (expression : definition.Expression) (symbol : Sym) : Prop :=
  ExpressionWithin words expression ∧
    checkedProgram calibration (expression.end.val - expression.start.val)
      ((expressionWords words expression).map UScalar.val) [] = some symbol

theorem expression_reader (calibration : Calibration) (words : Slice U64) :
    ReaderImplements words (definition.read_expression words) (readCheckedSym calibration)
      (ExpressionModels calibration words) := by
  intro start item tail parsed
  obtain ⟨value, finish, ran, within, checked, progress, safe, rest⟩ :=
    read_expression_view calibration words start item tail parsed
  exact ⟨value, finish, ran, ⟨within, checked⟩, progress, safe, rest⟩

def readCounted {α : Type} (words : Slice U64)
    (read : Usize → Result (Option α × Usize)) (count cursor : Usize) :
    Result (Option (Vec α) × Usize) := do
  let space ← Slice.len words - cursor
  if count > space then ok (none, cursor)
  else
    let out := alloc.vec.Vec.with_capacity α count
    let (finish, values, valid) ← loop (readListBody read count) (cursor, out, 0#usize, true)
    if valid then ok (some values, finish) else ok (none, finish)

theorem read_counted_trace {α β : Type} (words : Slice U64)
    (read : Usize → Result (Option α × Usize)) (model : Reader β) (agrees : α → β → Prop)
    (refines : ReaderImplements words read model agrees)
    (count cursor : Usize) (within : cursor.val ≤ words.length)
    (items : List β) (tail : List Nat)
    (parsed : repeatRead model count.val (codeSuffix words cursor) = some (items, tail)) :
    ∃ values finish space,
      Slice.len words - cursor = ok space ∧ count.val ≤ space.val ∧
      loop (readListBody read count) (cursor, alloc.vec.Vec.with_capacity α count, 0#usize, true) =
        ok (finish, values, true) ∧
      List.Forall₂ agrees values.val items ∧ cursor.val + count.val ≤ finish.val ∧
      finish.val ≤ words.length ∧ codeSuffix words finish = tail := by
  obtain ⟨entries, finish, elements, related, length, passed, safe, rest⟩ :=
    read_elements_view words read model agrees refines count.val cursor within items tail parsed
  have subtractable : cursor.val ≤ (Slice.len words).val := by rwa [Slice.len_val]
  obtain ⟨space, subtraction, countEq⟩ := spec_success (Usize.sub_spec subtractable)
  have fits : count.val ≤ space.val := by
    rw [countEq.1, Slice.len_val]
    omega
  obtain ⟨values, ran, collected⟩ := readList_run read count elements
    (alloc.vec.Vec.with_capacity α count) 0#usize (by simpa) (by rfl)
  have relation : List.Forall₂ agrees values.val items := by
    rw [collected]
    simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using related
  exact ⟨values, finish, space, subtraction, fits, ran, relation, passed, safe, rest⟩

def readVector {α : Type} (words : Slice U64)
    (read : Usize → Result (Option α × Usize)) (start : Usize) :
    Result (Option (Vec α) × Usize) := do
  let (count, cursor) ← definition.take_index words start
  match count with
  | none => ok (none, cursor)
  | some count => readCounted words read count cursor

theorem read_vector_trace {α β : Type} (words : Slice U64) (small : ReaderWordsFit words)
    (read : Usize → Result (Option α × Usize)) (model : Reader β) (agrees : α → β → Prop)
    (refines : ReaderImplements words read model agrees)
    (start : Usize) (items : List β) (tail : List Nat)
    (parsed : readList model (codeSuffix words start) = some (items, tail)) :
    ∃ values finish cursor count space, definition.take_index words start = ok (some count, cursor) ∧
      Slice.len words - cursor = ok space ∧ count.val ≤ space.val ∧
      loop (readListBody read count) (cursor, alloc.vec.Vec.with_capacity α count, 0#usize, true) =
        ok (finish, values, true) ∧
      List.Forall₂ agrees values.val items ∧ start.val < finish.val ∧
      finish.val ≤ words.length ∧ codeSuffix words finish = tail := by
  have equation : (do
    let (count, rest) ← word (codeSuffix words start)
    repeatRead model count rest) = some (items, tail) := parsed
  obtain ⟨⟨count, rest⟩, head, readRest⟩ := Option.bind_eq_some_iff.mp equation
  obtain ⟨value, cursor, readCount, countVal, advanced, safe, tailView⟩ :=
    take_index_view words small start count rest head
  have remaining : repeatRead model value.val (codeSuffix words cursor) = some (items, tail) := by
    rwa [countVal, tailView]
  obtain ⟨entries, finish, space, subtraction, fitsCount, ran, related, progress, fits, more⟩ :=
    read_counted_trace words read model agrees refines value cursor safe items tail remaining
  exact ⟨entries, finish, cursor, value, space, readCount, subtraction, fitsCount, ran,
    related, by omega, fits, more⟩

theorem read_vector_view {α β : Type} (words : Slice U64) (small : ReaderWordsFit words)
    (read : Usize → Result (Option α × Usize)) (model : Reader β) (agrees : α → β → Prop)
    (refines : ReaderImplements words read model agrees) :
    ReaderImplements words (readVector words read) (readList model)
      (fun result expected => List.Forall₂ agrees result.val expected) := by
  intro start items tail parsed
  obtain ⟨entries, finish, cursor, count, space, readCount, subtraction, fits, ran,
    related, progress, safe, more⟩ :=
    read_vector_trace words small read model agrees refines start items tail parsed
  exact ⟨entries, finish, by simp [readVector, readCount, readCounted, subtraction, fits, ran],
    related, progress, safe, more⟩

open Lean Elab Tactic in
elab "unfold_generated_matches" : tactic => do
  let target ← (← getMainGoal).getType
  let names := target.foldConsts (#[] : Array Name) (fun declName accum =>
    match declName with
    | .str _ last => if last.startsWith "match_" && !accum.contains declName then accum.push declName else accum
    | _ => accum)
  let identifiers := names.map mkIdent
  unless identifiers.isEmpty do
    evalTactic (← `(tactic| unfold $[$identifiers:ident]*))

/- Corresponding generated loops can reuse an option matcher emitted elsewhere
in the same extraction. Reduce the matchers that actually occur in the goal. -/
macro "use_native_read_loop " nativeLoop:ident nativeBody:ident " from " trace:term : tactic =>
  `(tactic| (
    unfold $nativeLoop
    refine (congrArg (fun body => Aeneas.Std.loop body _) ?_).trans $trace
    funext state
    rcases state with ⟨position, out, index, valid⟩
    unfold $nativeBody readListBody
    unfold_generated_matches
    rfl))

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.take_index_view
#print axioms SlotVerify.TableBuilder.Native.read_elements_view

#print axioms SlotVerify.TableBuilder.Native.expression_reader
#print axioms SlotVerify.TableBuilder.Native.read_counted_trace

#print axioms SlotVerify.TableBuilder.Native.read_vector_view

#print axioms SlotVerify.TableBuilder.Native.read_vector_trace
