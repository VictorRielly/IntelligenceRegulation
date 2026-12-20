import ClaimBatchModel
import ClaimCollect

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000

namespace ClaimBind

open Aeneas Aeneas.Std Result slot_ir_eval

def shieldALayout : batch_claims.ClaimLayout :=
  ⟨20#u32, 37355520#usize, 111#usize, 36#usize, 37748736#usize⟩

def shieldHLayout : batch_claims.ClaimLayout :=
  ⟨20#u32, 41222144#usize, 44#usize, 40#usize, 41943040#usize⟩

private theorem known_checked_add (x y z : Usize) (sum : x.val + y.val = z.val) :
    Usize.checked_add x y = some z := by
  have spec := Usize.checked_add_bv_spec x y
  cases calculated : Usize.checked_add x y with
  | none =>
    rw [calculated] at spec
    change Usize.max < x.val + y.val at spec
    have max := z.bv.isLt
    scalar_tac
  | some value =>
    rw [calculated] at spec
    exact congrArg some (UScalar.eq_of_val_eq (spec.2.1.trans sum))

private theorem known_checked_mul (x y z : Usize) (prod : x.val * y.val = z.val) :
    Usize.checked_mul x y = some z := by
  have spec := Usize.checked_mul_bv_spec x y
  cases calculated : Usize.checked_mul x y with
  | none =>
    rw [calculated] at spec
    change Usize.max < x.val * y.val at spec
    have max := z.bv.isLt
    scalar_tac
  | some value =>
    rw [calculated] at spec
    exact congrArg some (UScalar.eq_of_val_eq (spec.2.1.trans prod))

theorem installed_rows_checked :
    Usize.checked_add shieldALayout.rows shieldHLayout.rows = some 76#usize :=
  known_checked_add _ _ _ (by unfold shieldALayout shieldHLayout; scalar_tac)

theorem installed_extent_checked :
    core.num.Usize.checked_next_power_of_two 76#usize = ok (some 128#usize) := by
  have extent : Nat.nextPowerOfTwo 76 = 128 := installed_dimensions.2.2.2.1
  have raw : (76#usize).val = 76 := by scalar_tac
  unfold core.num.Usize.checked_next_power_of_two
  simp only [raw, extent]
  split
  · congr 2
  · scalar_tac

theorem installed_rounds_checked :
    core.num.Usize.trailing_zeros 128#usize = ok 7#u32 := by
  have word : (128#usize).bv = BitVec.ofNat UScalarTy.Usize.numBits 128 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have size : 128 < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    rw [Nat.mod_eq_of_lt size]
    change (128#usize).val = 128
    scalar_tac
  have literal : (BitVec.ofNat UScalarTy.Usize.numBits 128).ctz.toNat = 7 := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide +kernel
  have trailing : ((128#usize).bv.ctz).toNat = 7 :=
    (congrArg (fun x : BitVec UScalarTy.Usize.numBits => x.ctz.toNat) word).trans literal
  change ok (⟨BitVec.ofNat 32 ((128#usize).bv.ctz.toNat)⟩ : U32) = _
  exact congrArg (fun n => ok (⟨BitVec.ofNat 32 n⟩ : U32)) trailing

theorem installed_capacity_checked :
    Usize.checked_mul 128#usize 1048576#usize = some 134217728#usize :=
  known_checked_mul _ _ _ (by scalar_tac)

end ClaimBind

#print axioms ClaimBind.installed_rows_checked
#print axioms ClaimBind.installed_extent_checked
#print axioms ClaimBind.installed_rounds_checked
#print axioms ClaimBind.installed_capacity_checked
