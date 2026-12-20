import HeaderDraws

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskPrefix

open Aeneas.Std
open ZK60.Exec (HIn Dig Tr Fp2)

theorem draws_length (H : HIn → Dig) (t : Tr) (n : Nat) :
    (t.challengeFp2Vec H n).1.length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [Tr.challengeFp2Vec, List.length_cons, ih]

theorem draws_counter (H : HIn → Dig) (t : Tr) (n : Nat)
    (room : t.counter.toNat + n ≤ U64.max) :
    (t.challengeFp2Vec H n).2.counter.toNat = t.counter.toNat + n := by
  induction n generalizing t with
  | zero => simp only [Tr.challengeFp2Vec, Nat.add_zero]
  | succ n ih =>
    have next := Header.next_counter H t (by omega)
    have rest := ih (t.challengeFp2 H).2 (by omega)
    change ((t.challengeFp2 H).2.challengeFp2Vec H n).2.counter.toNat = _
    omega

theorem draws_key (H : HIn → Dig) (t : Tr) (n : Nat) :
    (t.challengeFp2Vec H n).2.key = t.key := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    change ((t.challengeFp2 H).2.challengeFp2Vec H n).2.key = _
    rw [ih]
    rfl

end SlotVerify.MaskPrefix

#print axioms SlotVerify.MaskPrefix.draws_length
#print axioms SlotVerify.MaskPrefix.draws_counter
#print axioms SlotVerify.MaskPrefix.draws_key
