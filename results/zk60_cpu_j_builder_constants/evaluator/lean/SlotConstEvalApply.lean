import SlotConstEvalParse
import SlotConstEvalStack

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec ZK60.Exec.Block

private theorem stackLength (storage : OperandStack) (depth : Usize) (room : depth.val ≤ storage.length) :
    (stackWords storage depth.val).length = depth.val := by
  change depth.val ≤ storage.val.length at room
  simp only [stackWords, List.length_reverse, List.length_map, List.length_take, Nat.min_eq_left room]

private def binaryValue (operation : Fp2 → Fp2 → Fp2) : List Fp2 → Option (List Fp2)
  | right :: left :: rest => some (operation left right :: rest)
  | _ => none

private theorem apply_binary_refines (native : Instruction) (operation : Fp2 → Fp2 → Fp2)
    (storage : OperandStack) (depth : Usize) (room : depth.val ≤ storage.length)
    (binaryRun : 2 ≤ depth.val → ∃ left right rest after next,
      stackWords storage depth.val = right :: left :: rest ∧
      apply native storage depth = ok (some (), after, next) ∧
      next.val + 1 = depth.val ∧
      stackWords after next.val = operation left right :: rest)
    (out : List Fp2) (step : binaryValue operation (stackWords storage depth.val) = some out) :
    ∃ after next, apply native storage depth = ok (some (), after, next) ∧
      next.val ≤ after.length ∧ stackWords after next.val = out := by
  have length := stackLength storage depth room
  have needed : 2 ≤ depth.val := by
    cases ws : stackWords storage depth.val with
    | nil => simp [ws, binaryValue] at step
    | cons b tail =>
      cases tail with
      | nil => simp [ws, binaryValue] at step
      | cons a rest => rw [ws] at length; simp only [List.length_cons] at length; omega
  obtain ⟨left, right, rest, after, next, old, run, following, new⟩ := binaryRun needed
  rw [old] at step
  have same : operation left right :: rest = out := Option.some.inj step
  have roomAfter : next.val ≤ after.length := by
    simp only [Array.length_eq] at room ⊢
    omega
  exact ⟨after, next, run, roomAfter, new.trans same⟩

theorem apply_refines (native : Instruction) (symbolic : Instr)
    (storage : OperandStack) (depth : Usize) (room : depth.val ≤ storage.length)
    (hist : Hist) (slot : Nat) (draws : List Fp2)
    (aligned : InstructionMatches hist slot draws native symbolic)
    (canonical : ∀ word ∈ stackWords storage depth.val, word.Canon)
    (out : List Fp2) (step : execValue hist slot draws symbolic (stackWords storage depth.val) = some out)
    (outputFits : out.length ≤ 16) :
    ∃ after next, apply native storage depth = ok (some (), after, next) ∧
      next.val ≤ after.length ∧ stackWords after next.val = out := by
  cases symbolic <;> cases native <;> simp only [InstructionMatches] at aligned
  all_goals try contradiction
  case push.Push sym value =>
    have eq : sym.eval hist slot draws :: stackWords storage depth.val = out := Option.some.inj step
    rw [← eq, List.length_cons, stackLength storage depth room] at outputFits
    obtain ⟨next, run, nextVal, content⟩ := apply_push_run storage depth value (by omega)
    have fits : next.val ≤ (storage.set depth value).length := by
      simp only [Array.length_eq]
      exact nextVal ▸ outputFits
    exact ⟨_, next, run, fits, by rw [content, aligned, eq]⟩
  case add.Add =>
    exact apply_binary_refines .Add Fp2.add storage depth room
      (apply_add_run storage depth room) out (by
        rcases h : stackWords storage depth.val with _ | ⟨b, _ | ⟨a, rest⟩⟩ <;>
          simpa [h, execValue, binaryValue] using step)
  case sub.Sub =>
    exact apply_binary_refines .Sub Fp2.sub storage depth room
      (apply_sub_run storage depth room) out (by
        rcases h : stackWords storage depth.val with _ | ⟨b, _ | ⟨a, rest⟩⟩ <;>
          simpa [h, execValue, binaryValue] using step)
  case mul.Mul =>
    exact apply_binary_refines .Mul Fp2.mul storage depth room
      (apply_mul_run storage depth room) out (by
        rcases h : stackWords storage depth.val with _ | ⟨b, _ | ⟨a, rest⟩⟩ <;>
          simpa [h, execValue, binaryValue] using step)
  case neg.Neg =>
    have nonempty : 0 < depth.val := by
      by_contra no
      have empty : stackWords storage depth.val = [] := by
        apply List.length_eq_zero_iff.mp
        rw [stackLength storage depth room]; omega
      simp [empty, execValue] at step
    obtain ⟨before, top, rest, after, old, run, effect, new⟩ :=
      apply_neg_run storage depth room nonempty canonical
    rw [old] at step
    have same : top.neg :: rest = out := Option.some.inj step
    exact ⟨after, depth, run, by simpa [effect, Array.set_length] using room, new.trans same⟩
  case pow.Pow exponent n =>
    have nonempty : 0 < depth.val := by
      by_contra no
      have empty : stackWords storage depth.val = [] := by
        apply List.length_eq_zero_iff.mp
        rw [stackLength storage depth room]; omega
      simp [empty, execValue] at step
    obtain ⟨before, top, rest, after, old, run, effect, new⟩ :=
      apply_pow_run storage depth n room nonempty
    rw [old, ← aligned] at step
    have same : zpowW top n.val :: rest = out := Option.some.inj step
    exact ⟨after, depth, run, by simpa [effect, Array.set_length] using room, new.trans same⟩

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.apply_refines
