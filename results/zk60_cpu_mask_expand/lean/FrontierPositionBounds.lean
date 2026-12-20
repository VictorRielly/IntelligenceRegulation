import FrontierReadNative

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPositionRead

open Aeneas Aeneas.Std Result
open SlotIrEval (spec_success)

theorem domain_refines (depth : Usize) (supported : depth.val ≤ 30) :
    ∃ domain, (1#u64 <<< depth) = ok domain ∧ domain.val = 2^depth.val ∧ domain.val ≤ 2^30 := by
  obtain ⟨domain, ran, value, _⟩ := spec_success (U64.ShiftLeft_spec 1#u64 depth (by omega))
  have below : 2^depth.val < 2^64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have normalized : domain.val = 2^depth.val := by
    rw [U64.size, U64.numBits] at value
    simpa only [UScalarTy.numBits, show (1#u64).val = 1 from rfl, Nat.shiftLeft_eq, one_mul,
      Nat.mod_eq_of_lt below] using value
  refine ⟨domain, ran, normalized, ?_⟩
  rw [normalized]
  exact Nat.pow_le_pow_right (by decide) supported

theorem position_cast (value : U64) (depth : Usize) (supported : depth.val ≤ 30)
    (inside : value.val < 2^depth.val) : (UScalar.cast .Usize value).val = value.val := by
  have bits : 30 ≤ UScalarTy.Usize.numBits := by
    change 30 ≤ System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> omega
  have bounded : value.val < 2^UScalarTy.Usize.numBits :=
    lt_of_lt_of_le inside (Nat.pow_le_pow_right (by decide) (by omega))
  exact UScalar.cast_val_mod_pow_of_inBounds_eq .Usize value bounded

end SlotVerify.FrontierPositionRead

#print axioms SlotVerify.FrontierPositionRead.domain_refines
#print axioms SlotVerify.FrontierPositionRead.position_cast
