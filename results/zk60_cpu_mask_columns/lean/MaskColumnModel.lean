import MaskPathNative
import MaskColumnRoots
import MaskColumnProximity
import MaskColumnProduct
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleExec

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskColumns

open Aeneas Aeneas.Std Result slot_ir_eval
open CpuMerkleAuthenticate (RustDigest)
open D102.FieldBridge (toExecFp)
open SlotIrEval (toWord)
open ZK60.Exec (HIn Dig MTag Fp Fp2 MErr OCol mEnc mProdAcc mProxAcc cosetPt)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (mColsCheckR lrV2)

abbrev NativeColumn := Usize × alloc.vec.Vec field.Fp × RustDigest × alloc.vec.Vec RustDigest

def columnOf (c : NativeColumn) : OCol :=
  (c.1.val, c.2.1.val.map toExecFp, toExecDig c.2.2.1, c.2.2.2.val.map toExecDig)

def errorOf : mask_columns.Refusal → MErr
  | .Index j => .colIndex j.val
  | .Length j => .colLen j.val
  | .PathLength j => .pathLen j.val
  | .Merkle j => .merkle j.val
  | .Product j => .product j.val
  | .Proximity j => .prox j.val

def oneOutcome (H : HIn → Dig) (tag : MTag) (omega512 omega4096 : Fp) (root : Dig)
    (ws : List (List Fp2)) (q prox rs : List Fp2) (c : OCol) (wanted : Nat) : Option MErr :=
  mColsCheckR lrV2 H tag omega512 omega4096 root 23 ws q prox rs [c] [wanted]

theorem columns_cons (H : HIn → Dig) (tag : MTag) (omega512 omega4096 : Fp) (root : Dig)
    (ws : List (List Fp2)) (q prox rs : List Fp2) (c : OCol) (wanted : Nat)
    (cs : List OCol) (indices : List Nat) :
    mColsCheckR lrV2 H tag omega512 omega4096 root 23 ws q prox rs (c :: cs) (wanted :: indices) =
      match oneOutcome H tag omega512 omega4096 root ws q prox rs c wanted with
      | some e => some e
      | none => mColsCheckR lrV2 H tag omega512 omega4096 root 23 ws q prox rs cs indices := by
  rcases c with ⟨j, col, salt, path⟩
  simp only [oneOutcome, mColsCheckR]
  split_ifs <;> rfl

theorem fp2_ne (a b : field.Fp2) : core.cmp.PartialEq.ne.trait_default field.Fp2.Insts.CoreCmpPartialEqFp2 a b =
    ok (decide (toWord a ≠ toWord b)) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, SlotVerify.eq_run, bind_ok]
  by_cases h : toWord a = toWord b <;> simp [h]

theorem scalar_eq_iff (a b : Usize) : a = b ↔ a.val = b.val := by
  constructor
  · exact congrArg UScalar.val
  · exact UScalar.eq_of_val_eq

theorem vec_count_eq {α : Type} (v : alloc.vec.Vec α) (n : Usize) :
    alloc.vec.Vec.len v = n ↔ v.val.length = n.val := by
  rw [scalar_eq_iff]
  rfl

end SlotVerify.MaskColumns

#print axioms SlotVerify.MaskColumns.columns_cons
#print axioms SlotVerify.MaskColumns.fp2_ne
#print axioms SlotVerify.MaskColumns.scalar_eq_iff
#print axioms SlotVerify.MaskColumns.vec_count_eq
