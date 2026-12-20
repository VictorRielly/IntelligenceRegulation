import TowerTermApply
import TowerColumn
import SourcePartCheck
import SourceChunk

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000

namespace TowerTerm

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (eqW)
open SlotIrEval (toWord fromWord toWord_fromWord slice_read next_index spec_success)
open alloc.vec (Vec)

private theorem copy_point_refines (words : Slice field.Fp2) :
    ∃ out, merged_terms.copy_point words = ok out ∧ out.val = words.val := by
  have copy (rem : Nat) : ∀ (out : Vec field.Fp2) (i : Usize), i.val + rem = words.length →
    out.val = words.val.take i.val →
    ∃ copied, merged_terms.copy_point_loop words out i = ok copied ∧ copied.val = words.val := by
    induction rem with
    | zero =>
      intro out i count view
      have stop : ¬ i < words.len := by change ¬ i.val < words.length; omega
      have full : words.length ≤ i.val := by omega
      refine ⟨out, ?_, view.trans (List.take_of_length_le full)⟩
      unfold merged_terms.copy_point_loop
      rw [loop]
      simp [merged_terms.copy_point_loop.body, stop]
    | succ rem ih =>
      intro out i count view
      have active : i.val < words.length := by omega
      have live : i < words.len := active
      let word := words.val[i.val]
      have read : Slice.index_usize words i = ok word := slice_read words i active
      have length : out.length = i.val := by
        simp only [Vec.length, view, List.length_take, Nat.min_eq_left active.le]
      have room : out.length < Usize.max := by
        have total : words.length ≤ Usize.max := words.length_ineq
        omega
      obtain ⟨extended, pushed, extendedView⟩ := spec_success (Vec.push_spec out word room)
      obtain ⟨j, inc, jVal⟩ := next_index i words.length active words.length_ineq
      have prefixView : extended.val = words.val.take j.val := by
        rw [extendedView, view, jVal, List.take_succ_eq_append_getElem active]
        rfl
      obtain ⟨copied, ran, looking⟩ := ih extended j (by omega) prefixView
      refine ⟨copied, ?_, looking⟩
      have step : merged_terms.copy_point_loop.body words out i = ok (cont (extended, j)) := by
        simp [merged_terms.copy_point_loop.body, live, read, pushed, inc]
      unfold merged_terms.copy_point_loop
      rw [loop]
      simp only [step, bind_ok]
      exact ran
  exact copy words.length (Vec.with_capacity field.Fp2 words.len) 0#usize (by simp) rfl

def inputFits (width : Nat) (term : batch_claims.WeightedClaimTerm) : Prop :=
  term.column.val + term.len.val ≤ width ∧
    match term.point with
    | none => True
    | some p => p.length < Usize.numBits ∧ term.len.val = 2 ^ p.length

def preparedModel (point : List Fp2) (scale : Fp2) (t : batch_claims.WeightedClaimTerm) : WordKey × Fp2 :=
  ((t.column.val, t.len.val, t.point.map fun p => p.val.map toWord),
    (scale.mul (toWord t.coefficient)).mul (eqW point t.row.val))

theorem usize_bits_cast_value :
    (UScalar.cast .Usize core.num.Usize.BITS).val = Usize.numBits := by
  have size : UScalarTy.U32.numBits ≤ UScalarTy.Usize.numBits := by
    change 32 ≤ System.Platform.numBits
    rcases System.Platform.numBits_eq with n | n <;> rw [n] <;> decide +kernel
  exact (UScalar.cast_val_mod_pow_greater_numBits_eq .Usize core.num.Usize.BITS size).trans
    ClaimSource.usize_BITS_value

theorem prepare_refines (t : batch_claims.WeightedClaimTerm) (width : Usize)
    (point : Slice field.Fp2) (scale : field.Fp2) (bits : point.length ≤ Usize.numBits)
    (valid : inputFits width.val t) :
    ∃ prepared, merged_terms.prepare t width point scale = ok (.Ok prepared) ∧
      preparedFits width.val prepared ∧
      modelTerm prepared = preparedModel (point.val.map toWord) (toWord scale) t := by
  have room : t.column.val + t.len.val ≤ Usize.max := le_trans valid.1 (by scalar_tac)
  have checked := Usize.checked_add_bv_spec t.column t.len
  have added : ∃ stop, Usize.checked_add t.column t.len = some stop ∧ stop.val = t.column.val + t.len.val := by
    cases found : Usize.checked_add t.column t.len with
    | none => rw [found] at checked; omega
    | some stop => rw [found] at checked; exact ⟨stop, rfl, checked.2.1⟩
  obtain ⟨stop, runStop, endPosition⟩ := added
  have inside : stop.val ≤ width.val := by
    rw [endPosition]
    exact valid.1
  obtain ⟨w, rowRun, rowView⟩ := TowerColumn.row_weight_refines point t.row bits
  let amount := fromWord (((toWord scale).mul (toWord t.coefficient)).mul (toWord w))
  cases pointValue : t.point with
  | none =>
    refine ⟨⟨t.column, t.len, none, amount⟩, ?_, ⟨valid.1, trivial⟩, ?_⟩
    · simp [merged_terms.prepare, runStop, lift, core.option.Option.ok_or_some,
        core.result.Result.Insts.CoreOpsTry.branch, inside, pointValue, SlotIrEval.mul_run, rowRun,
        amount, toWord_fromWord]
    · simp [modelTerm, modelKey, preparedModel, pointValue, amount, toWord_fromWord, rowView]
  | some coords =>
    have pointFit := valid.2
    rw [pointValue] at pointFit
    obtain ⟨countFits, span⟩ := pointFit
    obtain ⟨size, shifted, sizeValue⟩ := ClaimSource.usize_span coords.len countFits
    have sameSpan : t.len = size := UScalar.eq_of_val_eq (span.trans sizeValue.symm)
    have fitsPlatform : ¬ System.Platform.numBits ≤ coords.val.length := by
      change ¬ System.Platform.numBits ≤ coords.length
      rw [← UScalarTy.Usize_numBits_eq, ← Usize.numBits]
      exact Nat.not_le.mpr countFits
    obtain ⟨copied, ranCopy, copyView⟩ := copy_point_refines coords.deref
    have copiedWords : copied.val = coords.val := by simpa [Vec.deref] using copyView
    have copiedSize : copied.length = coords.length := congrArg List.length copiedWords
    refine ⟨⟨t.column, t.len, some copied, amount⟩, ?_, ⟨valid.1, ?_⟩, ?_⟩
    · simp [merged_terms.prepare, runStop, lift, core.option.Option.ok_or_some,
        core.result.Result.Insts.CoreOpsTry.branch, pointValue, fitsPlatform, shifted, ranCopy,
        SlotIrEval.mul_run, rowRun, amount, toWord_fromWord]
      simp only [ite_eq_right (Nat.not_lt.mpr inside), ite_eq_left (congrArg UScalar.val sameSpan)]
    · change t.len.val = 2 ^ copied.length
      rwa [copiedSize]
    · simp [modelTerm, modelKey, preparedModel, pointValue, amount, toWord_fromWord, rowView, copiedWords]

#print axioms prepare_refines

end TowerTerm
