import SlotConstEvalRead

set_option autoImplicit false

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result ControlFlow slot_table_eval
open ZK60.Exec ZK60.Exec.Block
open D102.FieldBridge (toExecFp)
open SlotIrEval (next_index slice_read)

theorem is_zero_run (word : field.Fp2) :
    field.Fp2.is_zero word = ok (toWord word).isZero := by
  have base (part : field.Fp) : ((toExecFp part).v == 0) = decide (part = 0#u64) := by
    have same : (toExecFp part).v = 0 ↔ part = 0#u64 := by
      constructor
      · intro eq
        apply D102.FieldBridge.uscalar_eq_of_bv
        exact congrArg UInt64.toBitVec eq
      · rintro rfl
        rfl
    by_cases equal : part = 0#u64
    · rw [same.mpr equal]
      simp [equal]
    · simp [equal, mt same.mp equal]
  rcases word with ⟨left, right⟩
  change field.Fp2.is_zero _ = ok (((toExecFp left).v == 0) && ((toExecFp right).v == 0))
  rw [base, base]
  by_cases zero : left = 0#u64 <;> simp [field.Fp2.is_zero, field.Fp.is_zero, zero]

def zeroVerdict (values : List Fp2) : core.result.Result Unit DefinitionRefusal :=
  if values.any Fp2.isZero then .Err DefinitionRefusal.ZeroBatchingChallenge else .Ok ()

def modelZeroVerdict : core.result.Result Unit DefinitionRefusal → Except String Unit
  | .Err .ZeroBatchingChallenge => .error "zero batching challenge; discard attempt"
  | .Ok () => .ok ()

theorem modelZeroVerdict_eq (values : List Fp2) :
    modelZeroVerdict (zeroVerdict values) =
      if values.any Fp2.isZero then .error "zero batching challenge; discard attempt" else .ok () := by
  unfold zeroVerdict
  split <;> rfl

theorem check_nonzero_loop_refines (values : Slice field.Fp2) (remaining : Nat)
    (index : Usize) (size : index.val + remaining = values.length) :
    check_nonzero_loop values index = ok (zeroVerdict ((values.val.drop index.val).map toWord)) := by
  change loop (check_nonzero_loop.body values) index = _
  induction remaining generalizing index with
  | zero =>
    have atEnd : index.val = values.length := by omega
    have doneNow : ¬ index < values.len := by
      change ¬ index.val < values.len.val
      rw [Slice.len_val, atEnd]
      omega
    rw [loop]
    simp [check_nonzero_loop.body, doneNow, atEnd, zeroVerdict, bind_ok]
  | succ remaining ih =>
    have inside : index.val < values.length := by omega
    have openAt : index < values.len := by
      change index.val < values.len.val
      rwa [Slice.len_val]
    have lengthBound : values.length ≤ Usize.max := values.property
    have head := slice_read values index inside
    let value := values.val[index.val]
    have remainingValues : values.val.drop index.val = value :: values.val.drop (index.val + 1) :=
      List.drop_eq_getElem_cons inside
    rw [remainingValues, List.map_cons]
    by_cases zero : (toWord value).isZero = true
    · have zeroAt : (toWord values.val[index.val]).isZero = true := zero
      have refuses : check_nonzero_loop.body values index = ok (done (.Err .ZeroBatchingChallenge)) := by
        simp [check_nonzero_loop.body, openAt, head, bind_ok, is_zero_run]
        intro bad
        have impossible : true = false := zeroAt.symm.trans bad
        exact Bool.noConfusion impossible
      rw [loop]
      simp [refuses, zeroVerdict, zero, bind_ok]
    · have clearAt : (toWord values.val[index.val]).isZero = false := Bool.eq_false_of_not_eq_true zero
      obtain ⟨next, advance, nextVal⟩ := next_index index values.length inside lengthBound
      have continues : check_nonzero_loop.body values index = ok (cont next) := by
        simp [check_nonzero_loop.body, openAt, head, bind_ok, is_zero_run, advance]
        exact clearAt
      rw [loop]
      simp only [continues, bind_ok]
      rw [ih next (by omega), nextVal]
      simp [zeroVerdict, zero]

theorem check_nonzero_refines (values : Slice field.Fp2) :
    check_nonzero values = ok (zeroVerdict (values.val.map toWord)) := by
  unfold check_nonzero
  simpa using check_nonzero_loop_refines values values.length 0#usize (by simp)

theorem check_nonzero_model (values : Slice field.Fp2) (prog : SlotS)
    (hist : Hist) (slot : Nat) (draws : List Fp2)
    (evaluated : values.val.map toWord = prog.nonzero.map (Sym.eval hist slot draws)) :
    ∃ verdict, check_nonzero values = ok verdict ∧ modelZeroVerdict verdict =
      if prog.nonzero.any (fun sym => (sym.eval hist slot draws).isZero) then
        .error "zero batching challenge; discard attempt" else .ok () := by
  refine ⟨zeroVerdict (values.val.map toWord), check_nonzero_refines values, ?_⟩
  rw [modelZeroVerdict_eq, evaluated, List.any_map]
  rfl

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.check_nonzero_refines
#print axioms SlotVerify.TableBuilder.Native.check_nonzero_model
