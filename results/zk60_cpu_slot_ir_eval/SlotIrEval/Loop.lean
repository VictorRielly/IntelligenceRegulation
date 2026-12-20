import SlotIrEval.Funs
import FieldBridge

set_option autoImplicit false
set_option Elab.async false

namespace SlotIrEval

open Aeneas Aeneas.Std Result ControlFlow
open slot_ir_eval

abbrev Word := ZK60.Exec.Fp2

private def fieldCast (x : field.Fp2) : field_spike.field.Fp2 := ⟨x.c0, x.c1⟩

def toWord (x : field.Fp2) : Word := D102.FieldBridge.toExecFp2 (fieldCast x)

def fromWord (x : Word) : field.Fp2 := ⟨D102.FieldBridge.ofExecFp x.c0, D102.FieldBridge.ofExecFp x.c1⟩

@[simp] theorem toWord_fromWord (x : Word) : toWord (fromWord x) = x := by
  cases x
  simp [toWord, fromWord, fieldCast, D102.FieldBridge.toExecFp2]

@[simp] theorem toWord_zero : toWord field.Fp2.ZERO = ZK60.Exec.Fp2.zero := by
  rw [field.Fp2.ZERO, field.Fp.ZERO]
  rfl

private theorem sameP : field.P = field_spike.field.P := by rw [field.P, field_spike.field.P]
private theorem sameEps : field.EPSILON = field_spike.field.EPSILON := by
  rw [field.EPSILON, field_spike.field.EPSILON]
private theorem sameNonresidue : field.NONRESIDUE = field_spike.field.NONRESIDUE := by
  rw [field.NONRESIDUE, field_spike.field.NONRESIDUE]
private theorem sameNew (x : Std.U64) : field.Fp.new x = field_spike.field.Fp.new x := by
  simp only [field.Fp.new, field_spike.field.Fp.new, sameP]
private theorem sameAdd (x y : Std.U64) : field.Fp.add x y = field_spike.field.Fp.add x y := by
  simp only [field.Fp.add, field_spike.field.Fp.add, sameEps, sameNew]
private theorem sameReduce (x : Std.U128) : field.reduce128 x = field_spike.field.reduce128 x := by
  simp only [field.reduce128, field_spike.field.reduce128, sameEps, sameNew]
private theorem sameMul (x y : Std.U64) : field.Fp.mul x y = field_spike.field.Fp.mul x y := by
  simp only [field.Fp.mul, field_spike.field.Fp.mul, sameReduce]

@[simp] theorem add_run (x y : field.Fp2) : field.Fp2.add x y = ok (fromWord ((toWord x).add (toWord y))) := by
  simp only [field.Fp2.add, sameAdd, D102.FieldBridge.Fp.add_eq, bind_ok, toWord, fieldCast,
    D102.FieldBridge.toExecFp2, fromWord, ZK60.Exec.Fp2.add]

@[simp] theorem mul_run (x y : field.Fp2) : field.Fp2.mul x y = ok (fromWord ((toWord x).mul (toWord y))) := by
  simp only [field.Fp2.mul, sameAdd, sameMul, sameNonresidue, D102.FieldBridge.Fp.mul_eq,
    D102.FieldBridge.Fp.add_eq, D102.FieldBridge.toExecFp_ofExecFp, D102.FieldBridge.NONRESIDUE_eq,
    bind_ok, toWord, fieldCast, D102.FieldBridge.toExecFp2, fromWord, ZK60.Exec.Fp2.mul]

theorem spec_success {α : Type} {r : Result α} {post : α → Prop}
    (h : WP.spec r post) : ∃ value, r = ok value ∧ post value := by
  cases r <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

theorem next_index (j : Std.Usize) (n : Nat) (below : j.val < n) (limit : n ≤ Usize.max) :
    ∃ next, j + 1#usize = ok next ∧ next.val = j.val + 1 := by
  have fits : j.val + (1#usize).val ≤ Usize.max := by
    change j.val + 1 ≤ Usize.max
    omega
  exact spec_success (Usize.add_spec fits)

theorem u16_index (k : Std.U16) : ∃ j : Std.Usize, UScalar.cast .Usize k = j ∧ j.val = k.val := by
  refine ⟨UScalar.cast .Usize k, rfl, ?_⟩
  scalar_tac

theorem slice_read {α : Type} (s : Slice α) (j : Std.Usize) (below : j.val < s.length) :
    Slice.index_usize s j = ok s.val[j.val] := by
  obtain ⟨value, run, eq⟩ := spec_success (Slice.index_usize_spec s j below)
  simpa [eq] using run

/-- A bounded loop refines the fold over the remaining input list. `inv` relates the
    Rust accumulator and model accumulator at each index, including the exit index. -/
theorem indexed_loop {A S M : Type} (xs : List A) (step : M → A → M)
    (body : S × Std.Usize → Result (ControlFlow (S × Std.Usize) S))
    (inv : Nat → S → M → Prop)
    (atEnd : ∀ s j, j.val = xs.length → body (s, j) = ok (done s))
    (advance : ∀ s j a (bound : j.val < xs.length), inv j.val s a →
      ∃ next k, body (s, j) = ok (cont (next, k)) ∧ k.val = j.val + 1 ∧
        inv k.val next (step a xs[j.val]))
    (remaining : Nat) : ∀ s j a, j.val + remaining = xs.length → inv j.val s a →
    ∃ out, loop body (s, j) = ok out ∧ inv xs.length out ((xs.drop j.val).foldl step a) := by
  induction remaining with
  | zero =>
    intro s j a hlen h
    have doneNow : j.val = xs.length := by omega
    refine ⟨s, ?_, ?_⟩
    · rw [loop]
      simp [atEnd s j doneNow]
    · simpa [doneNow] using h
  | succ remaining ih =>
    intro s j a hlen h
    have bound : j.val < xs.length := by omega
    obtain ⟨next, k, run, hk, nextInv⟩ := advance s j a bound h
    obtain ⟨out, rest, hrest⟩ := ih next k (step a xs[j.val]) (by omega) nextInv
    refine ⟨out, ?_, ?_⟩
    · rw [loop]
      simp only [run, bind_ok]
      exact rest
    · rw [List.drop_eq_getElem_cons bound, List.foldl_cons, ← hk]
      exact hrest

end SlotIrEval
