import ZK60Formal.ExecWeightFoldPubs

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold

open ZK60.Exec

/-- Build each split out of the current front. The shipped model updates a preallocated buffer. -/
def growEq (table : List Fp2) (r : Fp2) : List Fp2 :=
  table.map (fun e => e.mul (Fp2.one.sub r)) ++ table.map (fun e => e.mul r)

private theorem grow_length (table : List Fp2) (r : Fp2) :
    (growEq table r).length = table.length * 2 := by simp [growEq, Nat.mul_two]

theorem eqTableAux_prefix (point front remaining : List Fp2) :
    eqTableAux point front.length (front ++ remaining) =
      point.foldl growEq front ++ remaining.drop (front.length * (2 ^ point.length - 1)) := by
  induction point generalizing front remaining with
  | nil => simp [eqTableAux]
  | cons r rest ih =>
    have split : eqStep front.length r (front ++ remaining) =
        growEq front r ++ remaining.drop front.length := by
      have empty : front.drop (2 * front.length) = [] := by
        apply List.drop_eq_nil_iff.mpr
        omega
      have difference : 2 * front.length - front.length = front.length := by omega
      simp [eqStep, growEq, List.drop_append, List.append_assoc, empty, difference]
    have skipped : front.length + (growEq front r).length * (2 ^ rest.length - 1) =
        front.length * (2 ^ (r :: rest).length - 1) := by
      have h : 0 < (2 : Nat) ^ rest.length := by positivity
      have arithmetic : 2 ^ rest.length * 2 - 1 = 1 + 2 * (2 ^ rest.length - 1) := by omega
      rw [grow_length, List.length_cons, Nat.pow_succ, arithmetic]
      ring
    simp only [eqTableAux, split, ← grow_length front r, ih, List.foldl_cons, List.drop_drop, skipped]

theorem grow_reverse_eqTableMsb (point : List Fp2) :
    point.reverse.foldl growEq [Fp2.one] = eqTableMsb point := by
  unfold eqTableMsb eqTable
  have filled : List.replicate (2 ^ point.reverse.length) Fp2.one =
      [Fp2.one] ++ List.replicate (2 ^ point.reverse.length - 1) Fp2.one := by
    have size : 0 < (2 : Nat) ^ point.reverse.length := by positivity
    conv_lhs => rw [show 2 ^ point.reverse.length = (2 ^ point.reverse.length - 1) + 1 by omega]
    rfl
  rw [filled]
  change _ = eqTableAux point.reverse [Fp2.one].length
    ([Fp2.one] ++ List.replicate (2 ^ point.reverse.length - 1) Fp2.one)
  rw [eqTableAux_prefix]
  simp

end SlotVerify.WeightFold

#print axioms SlotVerify.WeightFold.grow_reverse_eqTableMsb
