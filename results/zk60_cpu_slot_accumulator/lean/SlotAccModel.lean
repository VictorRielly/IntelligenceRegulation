import SlotVerifyStep
import ZK60Formal.ExecBlockVerify

set_option autoImplicit false

namespace SlotVerify.Accumulate

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.Exec.Block (Acc BlockParams Claims4 Cm Coord MaskFunctional Priv SlotDef SlotKind Tab ZClaim ZPart)
open SlotIrEval (toWord fromWord values next_index slice_read)

abbrev Vec := alloc.vec.Vec

def modelCommitment : accumulator.Commitment → Cm
  | .A => .a
  | .H => .h
  | .Input => .inp
  | .Output => .out

def modelCoordinate : accumulator.Coordinate → Coord
  | .Challenge i => .rho i.val
  | .Complement i => .flip i.val
  | .Fixed value => .fixed (toWord value)

def modelPrivate (t : accumulator.PrivateTable) : Priv :=
  ⟨modelCommitment t.commitment, t.slices.val.map fun entry => (entry.1.val, toWord entry.2),
    t.log_size.val, t.point.val.map modelCoordinate, t.mask_row.val, t.extension_round.val⟩

def privateTables : List Tab → List Priv :=
  List.filterMap fun
    | .priv p => some p
    | _ => none

def modelKind : accumulator.Kind → SlotKind
  | .Private => .priv
  | .Standalone => .standalone
  | .Host => .host

def modelShape (s : accumulator.SlotShape) : Nat × Nat × Nat :=
  (s.main.val, s.extension.val, s.degree.val)

def modelPart (p : accumulator.Part) : ZPart :=
  ⟨p.offset.val, p.log_size.val, toWord p.coefficient, p.point.val.map toWord⟩

def modelClaim (c : accumulator.Claim) : ZClaim :=
  ⟨c.parts.val.map modelPart, toWord c.value⟩

def modelClaims (c : accumulator.Claims) : Claims4 :=
  ⟨c.a.val.map modelClaim, c.h.val.map modelClaim, c.input.val.map modelClaim, c.output.val.map modelClaim⟩

def modelFunctional (f : accumulator.Functional) : MaskFunctional :=
  ⟨f.weights.val.map fun (slot, weights) => (slot.val, weights.val.map toWord), toWord f.value⟩

def modelAcc (acc : accumulator.Accumulator) : Acc :=
  ⟨acc.challenges.val.map toWord, acc.scalars.val.map toWord, modelClaims acc.claims,
    acc.functionals.val.map modelFunctional, acc.host_functionals.val.map modelFunctional⟩

def modelHosted (entries : Slice (Std.Usize × field.Fp2)) : List (Nat × Fp2) :=
  entries.val.map fun entry => (entry.1.val, toWord entry.2)

theorem vec_read {α : Type} (v : Vec α) (i : Std.Usize) (h : i.val < v.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, run, result⟩ := spec_success (alloc.vec.Vec.index_usize_spec v i h)
  simpa only [result] using run

theorem push {α : Type} (out : Vec α) (value : α) (room : out.length < Usize.max) :
    ∃ next, alloc.vec.Vec.push out value = ok next ∧ next.val = out.val ++ [value] :=
  spec_success (alloc.vec.Vec.push_spec out value room)

@[simp] theorem word_u : toWord field.Fp2.U = ZK60.Exec.Block.fp2U := by
  rw [field.Fp2.U, field.Fp.ZERO, field.Fp.ONE]
  rfl

private theorem copyTailLoop (point : Slice field.Fp2) : ∀ (remaining : Nat)
    (start : Std.Usize) (out : Vec field.Fp2), start.val + remaining = point.length →
    out.length + remaining ≤ Usize.max →
    ∃ result, accumulator.copy_tail_loop point out start = ok result ∧
      result.val = out.val ++ point.val.drop start.val := by
  intro remaining
  induction remaining with
  | zero =>
    intro start out size _
    have stop : ¬start < point.len := by change ¬start.val < point.length; omega
    refine ⟨out, ?_, by simp [List.drop_eq_nil_of_le (by simpa using size.ge)]⟩
    unfold accumulator.copy_tail_loop
    rw [loop]
    simp only [accumulator.copy_tail_loop.body, stop, ↓reduceIte, bind_ok]
  | succ remaining ih =>
    intro start out size room
    have more : start.val < point.length := by omega
    obtain ⟨next, moved, inc⟩ := next_index start point.length more point.length_ineq
    obtain ⟨extended, added, content⟩ := push out point.val[start.val] (by omega)
    have outSize : extended.length = out.length + 1 := by
      simp only [alloc.vec.Vec.length, content, List.length_append, List.length_singleton]
    obtain ⟨result, rest, equation⟩ := ih next extended (by omega) (by omega)
    have advance : accumulator.copy_tail_loop.body point out start = ok (cont (extended, next)) := by
      have active : start < point.len := more
      simp only [accumulator.copy_tail_loop.body, active, ↓reduceIte, slice_read point start more,
        bind_ok, added, moved]
    refine ⟨result, ?_, ?_⟩
    · unfold accumulator.copy_tail_loop
      rw [loop]
      simp only [advance, bind_ok]
      exact rest
    · rw [equation, content, inc, List.drop_eq_getElem_cons more]
      simp only [List.append_assoc, List.singleton_append]

theorem copy_tail_refines (point : Slice field.Fp2) (start : Std.Usize) (fits : start.val ≤ point.length) :
    ∃ result, accumulator.copy_tail point start = ok result ∧ result.val = point.val.drop start.val := by
  simpa [accumulator.copy_tail] using copyTailLoop point (point.length - start.val)
    start (alloc.vec.Vec.new field.Fp2) (by omega) (by simpa using point.length_ineq.trans' (Nat.sub_le _ _))

end SlotVerify.Accumulate
