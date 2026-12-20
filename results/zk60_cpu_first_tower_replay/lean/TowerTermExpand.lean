import SlotVerifyField
import ZK60Formal.B6bTowerExec
import ZK60Formal.BatKernel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

namespace TowerTerm

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (vadd)
open SlotIrEval (toWord fromWord toWord_fromWord slice_read)
open SlotVerify (spec_success)

def expandedWords (amount : Fp2) : List Fp2 → List Fp2
  | [] => [amount]
  | x :: rest =>
    let right := amount.mul x
    expandedWords (amount.sub right) rest ++ expandedWords right rest

theorem expanded_words_length (amount : Fp2) (point : List Fp2) :
    (expandedWords amount point).length = 2 ^ point.length := by
  induction point generalizing amount with
  | nil => rfl
  | cons x rest ih =>
    simp only [expandedWords, List.length_append, ih, List.length_cons, pow_succ]
    omega

/-- One multiplication per internal node gives both halves of the dyadic expansion. -/
theorem expand_point_refines (point dst : Slice field.Fp2) (amount : field.Fp2)
    (size : dst.length = 2 ^ point.length) :
    ∃ out, merged_terms.expand_point dst point amount = ok out ∧ out.length = dst.length ∧
      out.val.map toWord = vadd (dst.val.map toWord) (expandedWords (toWord amount) (point.val.map toWord)) := by
  have aux (raw : List field.Fp2) : ∀ (p weights : Slice field.Fp2) (scale : field.Fp2),
      p.val = raw → weights.length = 2 ^ raw.length →
      ∃ out, merged_terms.expand_point weights p scale = ok out ∧ out.length = weights.length ∧
        out.val.map toWord = vadd (weights.val.map toWord) (expandedWords (toWord scale) (raw.map toWord)) := by
    induction raw with
    | nil =>
      intro p weights scale empty size
      have blank : core.slice.Slice.is_empty p = ok true := by simp [core.slice.Slice.is_empty, empty]
      have small : weights.val.length = 1 := size
      have singleton : ∃ old, weights.val = [old] := by
        cases h : weights.val with
        | nil => simp [h] at small
        | cons old rest =>
          have emptyRest : rest = [] := List.length_eq_zero_iff.mp (by simpa [h] using small)
          exact ⟨old, by rw [emptyRest]⟩
      obtain ⟨old, one⟩ := singleton
      have atZero : (0#usize).val < weights.length := by change 0 < weights.val.length; omega
      have read : Slice.index_usize weights 0#usize = ok old := by
        simp [Slice.index_usize, one]
      let val := fromWord ((toWord old).add (toWord scale))
      let result := weights.set 0#usize val
      obtain ⟨out, updated, view⟩ := spec_success (Slice.update_spec weights 0#usize val atZero)
      have set : Slice.update weights 0#usize val = ok result := updated.trans (congrArg Result.ok view)
      have valResult : result.val = [val] := by simp [result, Slice.set_val_eq, one]
      refine ⟨result, ?_, by simp [Slice.length, valResult, one], by simp [valResult, one, expandedWords, vadd, val]⟩
      rw [merged_terms.expand_point]
      simp only [blank, bind_ok, ↓reduceIte, read, SlotIrEval.add_run]
      exact set
    | cons x rest ih =>
      intro p weights scale full size
      have nonempty : core.slice.Slice.is_empty p = ok false := by simp [core.slice.Slice.is_empty, full]
      have ptActive : (0#usize).val < p.length := by change 0 < p.val.length; simp [full]
      have read : Slice.index_usize p 0#usize = ok x := by
        simp [Slice.index_usize, full]
      let n := 2 ^ rest.length
      have weightsLen : weights.length = n * 2 := by simpa only [List.length_cons, pow_succ, n] using size
      obtain ⟨mid, divided, middle⟩ := spec_success (Usize.div_spec weights.len (y := 2#usize) (by decide))
      have midExact : mid.val = n := by
        change mid.val = weights.length / 2 at middle
        rw [weightsLen] at middle
        omega
      have canSplit : mid.val ≤ weights.length := by omega
      obtain ⟨⟨⟨left, right⟩, close⟩, split, splitFacts⟩ :=
        spec_success (core.slice.Slice.split_at_mut.spec weights mid canSplit)
      obtain ⟨leftLen, rightLen, leftWords, rightWords, back⟩ := splitFacts
      have remaining : (1#usize).val ≤ p.length := by change 1 ≤ p.val.length; simp [full]
      obtain ⟨tail, tailRead, tailWords, _⟩ :=
        spec_success (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨1#usize⟩ p remaining)
      have tailExact : tail.val = rest := by simpa [full] using tailWords
      let amountR := fromWord ((toWord scale).mul (toWord x))
      let amountL := fromWord ((toWord scale).sub (toWord amountR))
      have leftExact : left.length = 2 ^ rest.length := by
        change left.length = mid.val at leftLen
        exact leftLen.trans midExact
      have rightExact : right.length = 2 ^ rest.length := by
        change right.length = weights.length - mid.val at rightLen
        change right.length = n
        omega
      obtain ⟨outL, runL, lenL, outLV⟩ := ih tail left amountL tailExact leftExact
      obtain ⟨outR, runR, lenR, outRV⟩ := ih tail right amountR tailExact rightExact
      obtain ⟨closed, length⟩ := back outL outR (lenL.trans leftLen) (lenR.trans rightLen)
      refine ⟨close (outL, outR), ?_, length, ?_⟩
      · rw [merged_terms.expand_point]
        simp only [nonempty, bind_ok, Bool.false_eq_true, ↓reduceIte, read, SlotIrEval.mul_run,
          SlotVerify.sub_run, divided, split, core.slice.index.Slice.index, tailRead, bind_ok]
        change (do let l ← merged_terms.expand_point left tail amountL
                   let r ← merged_terms.expand_point right tail amountR
                   ok (close (l, r))) = _
        simp only [runL, runR, bind_ok, bind_tc_ok]
      · rw [closed, List.map_append, outLV, outRV, leftWords, rightWords]
        have halves : (weights.val.take mid.val).length =
            (expandedWords (toWord amountL) (rest.map toWord)).length := by
          rw [List.length_take, expanded_words_length, List.length_map, Nat.min_eq_left canSplit, midExact]
        have putBack : (weights.val.take mid.val).map toWord ++ (weights.val.drop mid.val).map toWord =
            weights.val.map toWord := by rw [← List.map_append, List.take_append_drop]
        have zipHalves :
            vadd ((weights.val.take mid.val).map toWord) (expandedWords (toWord amountL) (rest.map toWord)) ++
              vadd ((weights.val.drop mid.val).map toWord) (expandedWords (toWord amountR) (rest.map toWord)) =
              vadd (weights.val.map toWord) (expandedWords (toWord amountL) (rest.map toWord) ++
                expandedWords (toWord amountR) (rest.map toWord)) := by
          rw [← putBack]
          unfold vadd
          have sameLength : ((weights.val.take mid.val).map toWord).length =
              (expandedWords (toWord amountL) (rest.map toWord)).length :=
            (List.length_map _).trans halves
          exact (List.zipWith_append sameLength).symm
        simpa only [expandedWords, List.map_cons, amountL, amountR, toWord_fromWord] using zipHalves
  exact aux point.val point dst amount rfl size

#print axioms expand_point_refines

end TowerTerm
