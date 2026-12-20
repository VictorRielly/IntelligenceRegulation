import ClaimCollect
import ClaimBatchModel
import SlotIrEval.Loop

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace ClaimBind

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (TermJ WTerm claimTerms)
open SlotIrEval (toWord fromWord toWord_fromWord)
open alloc.vec (Vec)

abbrev WeightedTerm := Nat × Nat × Nat × Option (List Fp2) × Fp2

def sourceTerm (t : batch_claims.ClaimTerm) : TermJ :=
  ⟨t.row.val, t.column.val, t.log.val, toWord t.coefficient, t.point.map (fun p => p.val.map toWord)⟩

def nativeTermValue (t : batch_claims.WeightedClaimTerm) : WeightedTerm :=
  (t.row.val, t.column.val, t.len.val, t.point.map (fun p => p.val.map toWord), toWord t.coefficient)

def weightedTermValue (t : WTerm) : WeightedTerm :=
  (t.1, t.2.1, 2 ^ t.2.2.1, t.2.2.2.1, t.2.2.2.2)

private theorem append_terms_loop_eq (out : Vec batch_claims.WeightedClaimTerm) (base : Usize)
    (terms : Vec batch_claims.ClaimTerm) (weight : field.Fp2) (j : Usize) :
    batch_claims.weighted_claims_loop0_loop1 out base terms weight j =
      batch_claims.weighted_claims_loop0_loop0 out base terms weight j := by
  simp only [batch_claims.weighted_claims_loop0_loop1, batch_claims.weighted_claims_loop0_loop0,
    batch_claims.weighted_claims_loop0_loop1.body, batch_claims.weighted_claims_loop0_loop0.body]

theorem weighted_span (log : U32) (fit : log.val < Usize.numBits) :
    ∃ span, (1#usize : Usize) <<< log = ok span ∧ span.val = 2 ^ log.val := by
  have inWidth : log.val < System.Platform.numBits := by
    simpa [Usize.numBits, UScalarTy.Usize_numBits_eq] using fit
  obtain ⟨span, compute, modular, _⟩ := SlotVerify.spec_success (Usize.ShiftLeft_spec 1#usize log inWidth)
  refine ⟨span, compute, ?_⟩
  have bound : 2 ^ log.val < Usize.size := by
    rw [Usize.size]
    exact Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) fit
  rw [modular, Nat.shiftLeft_eq]
  change (1 * 2 ^ log.val) % Usize.size = 2 ^ log.val
  rw [Nat.one_mul, Nat.mod_eq_of_lt bound]

def termFits (base : Usize) (term : batch_claims.ClaimTerm) : Prop :=
  base.val + term.row.val ≤ Usize.max ∧ term.log.val < Usize.numBits

theorem native_weighted_terms (out : Vec batch_claims.WeightedClaimTerm) (base : Usize)
    (terms : Vec batch_claims.ClaimTerm) (weight : field.Fp2)
    (fits : ∀ t ∈ terms.val, termFits base t)
    (room : out.length + terms.length ≤ Usize.max) :
    ∃ final, batch_claims.weighted_claims_loop0_loop0 out base terms weight 0#usize = ok final ∧
      batch_claims.weighted_claims_loop0_loop1 out base terms weight 0#usize = ok final ∧
      final.length = out.length + terms.length ∧
      final.val.map nativeTermValue = out.val.map nativeTermValue ++
        (claimTerms base.val (toWord weight) (terms.val.map sourceTerm)).map weightedTermValue := by
  let weighted (x : batch_claims.ClaimTerm) :=
    weightedTermValue (base.val + x.row.val, x.column.val, x.log.val,
      x.point.map (fun pts => pts.val.map toWord), (toWord weight).mul (toWord x.coefficient))
  have go (left : Nat) : ∀ (acc : Vec batch_claims.WeightedClaimTerm) (i : Usize),
      i.val + left = terms.length → acc.length + left ≤ Usize.max →
      ∃ final, batch_claims.weighted_claims_loop0_loop0 acc base terms weight i = ok final ∧
        final.length = acc.length + left ∧
        final.val.map nativeTermValue = acc.val.map nativeTermValue ++ (terms.val.drop i.val).map weighted := by
    induction left with
    | zero =>
      intro acc i done _
      have last : i.val = terms.length := by omega
      have stop : ¬ i < terms.len := by change ¬ i.val < terms.length; omega
      refine ⟨acc, ?_, by simp, ?_⟩
      · unfold batch_claims.weighted_claims_loop0_loop0
        rw [loop]
        simp [batch_claims.weighted_claims_loop0_loop0.body, stop]
      · have endVal : i.val = terms.val.length := last
        simp only [endVal, List.drop_length, List.map_nil, List.append_nil]
    | succ left ih =>
      intro acc i live capacity
      have inside : i.val < terms.length := by omega
      obtain ⟨term, indexed, val⟩ := SlotVerify.spec_success (Vec.index_usize_spec terms i inside)
      have read : Vec.index (core.slice.index.SliceIndexUsizeSlice batch_claims.ClaimTerm) terms i = ok term := indexed
      have member : term ∈ terms.val := by rw [val]; exact List.getElem_mem _
      obtain ⟨rowFits, logFits⟩ := fits term member
      obtain ⟨row, adds, rowOf⟩ := SlotVerify.spec_success (Usize.add_spec rowFits)
      obtain ⟨span, shifts, spanOf⟩ := weighted_span term.log logFits
      let amount := fromWord ((toWord weight).mul (toWord term.coefficient))
      let saved : batch_claims.WeightedClaimTerm := ⟨row, term.column, span, amount, term.point⟩
      have savedValue : nativeTermValue saved = weighted term := by
        simp [nativeTermValue, saved, weighted, weightedTermValue, rowOf, spanOf, amount]
      have reserve : acc.length < Usize.max := by omega
      obtain ⟨added, pushed, data⟩ := SlotVerify.spec_success (Vec.push_spec acc saved reserve)
      have length : added.length = acc.length + 1 := by
        change added.val.length = acc.val.length + 1
        simp [data]
      obtain ⟨j, advanced, jVal⟩ := SlotIrEval.next_index i terms.length inside terms.property
      obtain ⟨final, ran, finalLength, finalData⟩ := ih added j (by omega) (by omega)
      have active : i < terms.len := inside
      refine ⟨final, ?_, by omega, ?_⟩
      · have step : batch_claims.weighted_claims_loop0_loop0.body base terms weight acc i =
            ok (cont (added, j)) := by
          simp [batch_claims.weighted_claims_loop0_loop0.body, active, read, adds, shifts,
            SlotIrEval.mul_run, native_copy_point, pushed, advanced, saved, amount]
        unfold batch_claims.weighted_claims_loop0_loop0
        rw [loop]
        simp only [step, bind_ok]
        exact ran
      · have head := List.drop_eq_getElem_cons inside
        rw [← val] at head
        rw [finalData, data, List.map_append, List.map_singleton, savedValue, jVal, head,
          List.map_cons, List.append_assoc, List.singleton_append]
  obtain ⟨final, ran, length, weights⟩ := go terms.length out 0#usize (by simp) room
  refine ⟨final, ran, by rw [append_terms_loop_eq, ran], length, ?_⟩
  simpa [claimTerms, sourceTerm, weighted, weightedTermValue, List.map_map, Function.comp_def] using weights

end ClaimBind

#print axioms ClaimBind.native_weighted_terms
