import TowerBatchSections

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 160000
set_option maxRecDepth 128

namespace TowerLater

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp Fp2)
open ZK60.B6b.TowerExec (evalPt cosetGen powSeq vadd twoAdicRoot)
open D102.FieldBridge (ofExecFp toExecFp toExecFp_ofExecFp)
open SlotIrEval (toWord next_index slice_read spec_success)
open alloc.vec (Vec)
open TowerBatch (Draw NativeDraw modelDraw)
open private TowerBatch.native_root from TowerBatchSections
open private SlotVerify.samePow from SlotVerifyField
open private SlotVerify.cast_usize from SlotVerifyBytes

def addMessageSample (log : Nat) (weights : List Fp2) (sample : Draw) : List Fp2 :=
  vadd weights (powSeq sample.2.1 (evalPt log sample.1) weights.length)

theorem direct_message_refines (samples : Slice NativeDraw) (width : Usize)
    (code : U32) (supported : code.val ≤ 32) :
    ∃ out, later_rung.direct_message samples width code = ok out ∧
      out.length = width.val ∧
      out.val.map toWord = (samples.val.map modelDraw).foldl (addMessageSample code.val)
        (List.replicate width.val Fp2.zero) := by
  let omega := ofExecFp (twoAdicRoot code.val)
  have omegaModel : toExecFp omega = twoAdicRoot code.val := toExecFp_ofExecFp _
  have omegaRun : field.Fp.two_adic_root code = ok omega := TowerBatch.native_root code supported
  let step := addMessageSample code.val
  have process (rem : Nat) : ∀ (i : Usize) (message : Vec field.Fp2), i.val + rem = samples.length →
      ∃ out, later_rung.direct_message_loop samples message omega i = ok out ∧
        out.length = message.length ∧
        out.val.map toWord = ((samples.val.drop i.val).map modelDraw).foldl step (message.val.map toWord) := by
    induction rem with
    | zero =>
      intro i message finished
      have stop : ¬ i < samples.len := by change ¬ i.val < samples.length; omega
      have dropped : samples.val.drop i.val = [] := List.drop_eq_nil_of_le (by
        change samples.length ≤ i.val
        omega)
      refine ⟨message, ?_, rfl, by simp [dropped]⟩
      unfold later_rung.direct_message_loop
      rw [loop]
      simp [later_rung.direct_message_loop.body, stop]
    | succ rem ih =>
      intro i message remaining
      have active : i.val < samples.length := by omega
      have live : i < samples.len := active
      let sample := samples.val[i.val]
      have read : Slice.index_usize samples i = ok sample := slice_read samples i active
      let z := ofExecFp (evalPt code.val sample.1.val)
      let power := (twoAdicRoot code.val).pow (UInt64.ofNat sample.1.val)
      have generator : field.Fp.new field.GENERATOR = ok (ofExecFp cosetGen) := by
        rw [SlotVerify.fp_new, field.GENERATOR]
        rfl
      have powered : field.Fp.pow omega (UScalar.cast .U64 sample.1) = ok (ofExecFp power) := by
        simp only [power, SlotVerify.samePow, D102.FieldBridge.Fp.pow_eq, omegaModel, SlotVerify.cast_usize]
      have pointValue : field.Fp.mul (ofExecFp cosetGen) (ofExecFp power) = ok z := by
        simp only [SlotVerify.fp_mul, toExecFp_ofExecFp, power, z, evalPt]
      obtain ⟨changed, changedRun, changedLen, changedView⟩ := TowerBatch.add_powers_refines message.slice z sample.2.1
      let next : Vec field.Fp2 := ⟨changed⟩
      have nextLen : next.length = message.length := changedLen
      have nextModel : next.val.map toWord = step (message.val.map toWord) (modelDraw sample) := by
        simpa only [next, Vec.val, step, addMessageSample, modelDraw, List.length_map, Slice.length,
          z, toExecFp_ofExecFp] using changedView
      obtain ⟨j, inc, jVal⟩ := next_index i samples.length active samples.length_ineq
      obtain ⟨out, ran, size, result⟩ := ih j next (by omega)
      have body : later_rung.direct_message_loop.body samples omega message i = ok (cont (next, j)) := by
        simp only [later_rung.direct_message_loop.body, live, if_true, read, bind_ok, lift, Vec.deref_mut]
        obtain ⟨position, amount, mask⟩ := sample
        simp only [generator, bind_ok]
        change (do
          let w ← field.Fp.pow omega (UScalar.cast .U64 position)
          let z' ← field.Fp.mul (ofExecFp cosetGen) w
          let updated ← first_batch.add_powers message.slice z' amount
          let nextIndex ← i + 1#usize
          ok (cont ((⟨updated⟩ : Vec field.Fp2), nextIndex))) = _
        simp only [powered, pointValue, changedRun, inc, next, bind_ok, bind_tc_ok]
      refine ⟨out, ?_, size.trans nextLen, ?_⟩
      · unfold later_rung.direct_message_loop
        rw [loop]
        simp only [body, bind_ok]
        exact ran
      · rw [result, jVal, List.drop_eq_getElem_cons active, List.map_cons, List.foldl_cons, nextModel]
        rfl
  obtain ⟨initial, initialRun, initialWords, initialLen⟩ :=
    spec_success (alloc.vec.from_elem_global_spec field.Fp2.Insts.CoreCloneClone field.Fp2.ZERO width rfl)
  obtain ⟨out, ran, size, model⟩ := process samples.length 0#usize initial (by simp)
  refine ⟨out, ?_, size.trans initialLen, ?_⟩
  · simp only [later_rung.direct_message, initialRun, omegaRun, bind_ok, ran]
  · simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, initialWords, List.map_replicate,
      SlotIrEval.toWord_zero] using model

#print axioms direct_message_refines

end TowerLater
