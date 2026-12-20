import SlotConstEvalRead
import SlotConstEvalPower

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result ControlFlow slot_table_eval
open ZK60.Exec
open SlotIrEval (spec_success next_index)

abbrev OperandStack := Array field.Fp2 16#usize

def stackWords (storage : OperandStack) (depth : Nat) : List Fp2 :=
  ((storage.val.take depth).map toWord).reverse

private theorem take_set_at_end {α : Type} (l : List α) (i : Nat) (x : α) (inside : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  induction l generalizing i with
  | nil => simp at inside
  | cons head tail ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      rw [ih i (by simpa using inside)]

theorem stack_top (storage : OperandStack) (i : Nat) (inside : i < storage.length) :
    stackWords storage (i + 1) = toWord storage.val[i] :: stackWords storage i := by
  simp only [stackWords, List.take_succ_eq_append_getElem inside, List.map_append,
    List.reverse_append, List.map_cons, List.map_nil, List.reverse_singleton, List.singleton_append]

theorem stack_update (storage : OperandStack) (i : Usize) (value : field.Fp2) (inside : i.val < storage.length) :
    stackWords (storage.set i value) (i.val + 1) = toWord value :: stackWords storage i.val := by
  simp only [stackWords, Array.set_val_eq, take_set_at_end storage.val i.val value inside,
    List.map_append, List.reverse_append, List.map_cons, List.map_nil, List.reverse_singleton,
    List.singleton_append]

theorem stack_read (storage : OperandStack) (i : Usize) (inside : i.val < storage.length) :
    storage.index_usize i = ok storage.val[i.val] := by
  obtain ⟨value, run, eq⟩ := spec_success (Array.index_usize_spec storage i inside)
  simpa [eq] using run

theorem update_run (storage : OperandStack) (i : Usize) (value : field.Fp2) (inside : i.val < storage.length) :
    storage.update i value = ok (storage.set i value) := by
  obtain ⟨out, run, eq⟩ := spec_success (Array.update_spec storage i value inside)
  simpa [eq] using run

theorem apply_push_run (storage : OperandStack) (depth : Usize) (value : field.Fp2) (room : depth.val < 16) :
    ∃ next, apply (.Push value) storage depth = ok (some (), storage.set depth value, next) ∧
      next.val = depth.val + 1 ∧
      stackWords (storage.set depth value) next.val = toWord value :: stackWords storage depth.val := by
  have inside : depth.val < storage.length := by simpa [OperandStack] using room
  have notFull : depth ≠ STACK_LIMIT := by
    intro e
    simp [e, STACK_LIMIT] at room
  obtain ⟨next, increment, nextVal⟩ := next_index depth 16 room (usizeFits 16#usize)
  exact ⟨next, by simp [apply, notFull, update_run storage depth value inside, increment, bind_ok],
    nextVal, by simpa [nextVal] using stack_update storage depth value inside⟩

private theorem subtract_index (x y : Usize) (fits : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, run, val, _⟩ := spec_success (Usize.sub_spec (x := x) (y := y) fits)
  exact ⟨z, run, val⟩

private theorem depth_not_zero (depth : Usize) (nonempty : 0 < depth.val) : depth ≠ 0#usize := by
  intro eq
  simp [eq] at nonempty

theorem apply_neg_run (storage : OperandStack) (depth : Usize)
    (room : depth.val ≤ storage.length) (nonempty : 0 < depth.val)
    (canonical : ∀ word ∈ stackWords storage depth.val, word.Canon) :
    ∃ before top rest after,
      stackWords storage depth.val = top :: rest ∧
      apply .Neg storage depth = ok (some (), after, depth) ∧
      after = storage.set before (fromWord top.neg) ∧
      stackWords after depth.val = top.neg :: rest := by
  obtain ⟨last, decrement, lastVal⟩ :=
    subtract_index depth 1#usize (by change 1 ≤ depth.val; omega)
  change last.val = depth.val - 1 at lastVal
  have ds : depth.val = last.val + 1 := by omega
  have inside : last.val < storage.length := by omega
  let top := toWord storage.val[last.val]
  let rest := stackWords storage last.val
  have old : stackWords storage depth.val = top :: rest := by
    rw [ds]
    exact stack_top storage last.val inside
  have topCanon : top.Canon := canonical top (by rw [old]; exact List.mem_cons_self)
  let replaced := storage.set last (fromWord top.neg)
  refine ⟨last, top, rest, replaced, old, ?_, rfl, ?_⟩
  · simp only [apply, depth_not_zero depth nonempty, ↓reduceIte, decrement, bind_ok,
      stack_read storage last inside, neg_run _ topCanon, top, update_run storage last _ inside, replaced]
  · rw [ds, stack_update storage last _ inside, toWord_fromWord]

theorem apply_pow_run (storage : OperandStack) (depth : Usize) (exponent : Usize)
    (room : depth.val ≤ storage.length) (nonempty : 0 < depth.val) :
    ∃ before top rest after,
      stackWords storage depth.val = top :: rest ∧
      apply (.Pow exponent) storage depth = ok (some (), after, depth) ∧
      after = storage.set before (fromWord (ZK60.Exec.Block.zpowW top exponent.val)) ∧
      stackWords after depth.val = ZK60.Exec.Block.zpowW top exponent.val :: rest := by
  obtain ⟨last, decrement, lastVal⟩ :=
    subtract_index depth 1#usize (by change 1 ≤ depth.val; omega)
  change last.val = depth.val - 1 at lastVal
  have ds : depth.val = last.val + 1 := by omega
  have inside : last.val < storage.length := by omega
  let top := toWord storage.val[last.val]
  let rest := stackWords storage last.val
  have old : stackWords storage depth.val = top :: rest := by
    rw [ds]
    exact stack_top storage last.val inside
  let replaced := storage.set last (fromWord (ZK60.Exec.Block.zpowW top exponent.val))
  refine ⟨last, top, rest, replaced, old, ?_, rfl, ?_⟩
  · simp only [apply, depth_not_zero depth nonempty, ↓reduceIte, decrement, bind_ok,
      stack_read storage last inside, power_run, top, update_run storage last _ inside, replaced]
  · rw [ds, stack_update storage last _ inside, toWord_fromWord]

private def applyBinary (operator : field.Fp2 → field.Fp2 → Result field.Fp2)
    (storage : OperandStack) (depth : Usize) :
    Result ((Option Unit) × OperandStack × Usize) := do
  if depth < 2#usize then ok (none, storage, depth)
  else
    let leftIndex ← depth - 2#usize
    let left ← storage.index_usize leftIndex
    let rightIndex ← depth - 1#usize
    let right ← storage.index_usize rightIndex
    let value ← operator left right
    let writeIndex ← rightIndex - 1#usize
    let next ← storage.update writeIndex value
    ok (some (), next, rightIndex)

private theorem applyBinary_run (operator : field.Fp2 → field.Fp2 → Result field.Fp2)
    (model : Fp2 → Fp2 → Fp2)
    (operator_run : ∀ a b, operator a b = ok (fromWord (model (toWord a) (toWord b))))
    (storage : OperandStack) (depth : Usize)
    (room : depth.val ≤ storage.length) (nonempty : 2 ≤ depth.val) :
    ∃ left right rest after next,
      stackWords storage depth.val = right :: left :: rest ∧
      applyBinary operator storage depth = ok (some (), after, next) ∧
      next.val + 1 = depth.val ∧
      stackWords after next.val = model left right :: rest := by
  obtain ⟨leftIndex, indexLeft, leftVal⟩ :=
    subtract_index depth 2#usize nonempty
  change leftIndex.val = depth.val - 2 at leftVal
  obtain ⟨rightIndex, indexRight, rightVal⟩ :=
    subtract_index depth 1#usize (by change 1 ≤ depth.val; omega)
  change rightIndex.val = depth.val - 1 at rightVal
  obtain ⟨writeIndex, indexWrite, writeVal⟩ :=
    subtract_index rightIndex 1#usize (by change 1 ≤ rightIndex.val; omega)
  change writeIndex.val = rightIndex.val - 1 at writeVal
  have leftRoom : leftIndex.val < storage.length := by omega
  have rightRoom : rightIndex.val < storage.length := by omega
  have writeRoom : writeIndex.val < storage.length := by omega
  have topRight : depth.val = rightIndex.val + 1 := by omega
  have topLeft : rightIndex.val = leftIndex.val + 1 := by omega
  have writeAt : writeIndex.val = leftIndex.val := by omega
  have content : stackWords storage depth.val =
      toWord storage.val[rightIndex.val] :: toWord storage.val[leftIndex.val] :: stackWords storage leftIndex.val := by
    calc
      stackWords storage depth.val = toWord storage.val[rightIndex.val] :: stackWords storage rightIndex.val := by
        rw [topRight]
        exact stack_top storage rightIndex.val rightRoom
      _ = _ := by
        congr 1
        rw [topLeft]
        exact stack_top storage leftIndex.val leftRoom
  let left := toWord storage.val[leftIndex.val]
  let right := toWord storage.val[rightIndex.val]
  let newer := storage.set writeIndex (fromWord (model left right))
  have enough : ¬ depth < 2#usize := by
    change ¬ depth.val < 2
    omega
  refine ⟨left, right, stackWords storage leftIndex.val, newer, rightIndex, content, ?_, topRight.symm, ?_⟩
  · simp only [applyBinary, enough, ↓reduceIte, indexLeft, indexRight, indexWrite, bind_ok,
      stack_read storage leftIndex leftRoom, stack_read storage rightIndex rightRoom,
      operator_run, update_run storage writeIndex _ writeRoom, left, right, newer]
  · have nextDepth : rightIndex.val = writeIndex.val + 1 := by omega
    rw [nextDepth, stack_update storage writeIndex _ writeRoom, toWord_fromWord, writeAt]

theorem apply_add_run (storage : OperandStack) (depth : Usize)
    (room : depth.val ≤ storage.length) (nonempty : 2 ≤ depth.val) :
    ∃ left right rest after next,
      stackWords storage depth.val = right :: left :: rest ∧
      apply .Add storage depth = ok (some (), after, next) ∧
      next.val + 1 = depth.val ∧
      stackWords after next.val = left.add right :: rest :=
  applyBinary_run field.Fp2.add Fp2.add add_run storage depth room nonempty

theorem apply_sub_run (storage : OperandStack) (depth : Usize)
    (room : depth.val ≤ storage.length) (nonempty : 2 ≤ depth.val) :
    ∃ left right rest after next,
      stackWords storage depth.val = right :: left :: rest ∧
      apply .Sub storage depth = ok (some (), after, next) ∧
      next.val + 1 = depth.val ∧
      stackWords after next.val = left.sub right :: rest :=
  applyBinary_run field.Fp2.sub Fp2.sub sub_run storage depth room nonempty

theorem apply_mul_run (storage : OperandStack) (depth : Usize)
    (room : depth.val ≤ storage.length) (nonempty : 2 ≤ depth.val) :
    ∃ left right rest after next,
      stackWords storage depth.val = right :: left :: rest ∧
      apply .Mul storage depth = ok (some (), after, next) ∧
      next.val + 1 = depth.val ∧
      stackWords after next.val = left.mul right :: rest :=
  applyBinary_run field.Fp2.mul Fp2.mul mul_run storage depth room nonempty

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.apply_push_run
#print axioms SlotVerify.TableBuilder.Native.apply_neg_run
#print axioms SlotVerify.TableBuilder.Native.apply_pow_run
#print axioms SlotVerify.TableBuilder.Native.apply_add_run
#print axioms SlotVerify.TableBuilder.Native.apply_sub_run
#print axioms SlotVerify.TableBuilder.Native.apply_mul_run
