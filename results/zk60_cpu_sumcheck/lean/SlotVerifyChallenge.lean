import SlotVerifyWords

set_option autoImplicit false

namespace SlotVerify

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (HIn Dig Tr squeezeMsg squeezeTag challengeFp2Of)
open D102.TranscriptBridge (ofExecDig_toExecDig toExecDig_toList toExecBytes toExecBytes_append
  u64_to_le_bytes_eq u128_from_le_bytes_val)

private abbrev Half := Array Std.U8 16#usize
private abbrev DigestArray := Array Std.U8 32#usize

private def prefixCopied (d : DigestArray) (k : Nat) (low high : Half) : Prop :=
  ∀ j < k, low.val[j]? = d.val[j]? ∧ high.val[j]? = d.val[16 + j]?

private theorem copy_loop (d : DigestArray) (remaining : Nat) :
    ∀ (lo hi : Half) (i : Std.Usize), i.val + remaining = 16 → prefixCopied d i.val lo hi →
      ∃ lo' hi', slot_ir_eval.Transcript.challenge_fp2_loop d lo hi i = ok (lo', hi') ∧
        prefixCopied d 16 lo' hi' := by
  induction remaining with
  | zero =>
    intro lo hi i length inv
    have eq : i.val = 16 := by omega
    have doneAt : ¬ i < 16#usize := by change ¬ i.val < 16; omega
    refine ⟨lo, hi, ?_, by simpa only [eq] using inv⟩
    unfold slot_ir_eval.Transcript.challenge_fp2_loop
    rw [loop]
    simp [slot_ir_eval.Transcript.challenge_fp2_loop.body, doneAt]
  | succ remaining ih =>
    intro lo hi i length inv
    have more : i < 16#usize := by change i.val < 16; omega
    have loBound : i.val < lo.length := by simpa using more
    have hiBound : i.val < hi.length := by simpa using more
    have sourceLength : d.length = 32 := by simp
    have loIndex : i.val < d.length := by omega
    have h16 : (16#usize).val = 16 := rfl
    have hMax : 32 ≤ Usize.max := by scalar_tac
    obtain ⟨j, add16, jVal⟩ := spec_success (Usize.add_spec (x := i) (y := 16#usize) (by omega))
    have hiIndex : j.val < d.length := by omega
    obtain ⟨low, readLow, lowVal⟩ := spec_success (Array.index_usize_spec d i loIndex)
    obtain ⟨high, readHigh, highVal⟩ := spec_success (Array.index_usize_spec d j hiIndex)
    obtain ⟨nextLo, updateLo, nextLoEq⟩ := spec_success (Array.update_spec lo i low loBound)
    obtain ⟨nextHi, updateHi, nextHiEq⟩ := spec_success (Array.update_spec hi i high hiBound)
    obtain ⟨next, inc, nextVal⟩ := SlotIrEval.next_index i 16 more (by omega)
    have updated : prefixCopied d next.val nextLo nextHi := by
      intro k hk
      have hiNat : j.val = 16 + i.val := by omega
      have loListBound : i.val < lo.val.length := loBound
      have hiListBound : i.val < hi.val.length := hiBound
      have sourceLo : i.val < d.val.length := loIndex
      have sourceHi : j.val < d.val.length := hiIndex
      rw [nextLoEq, nextHiEq, Array.set_val_eq, Array.set_val_eq]
      by_cases hcur : k = i.val
      · subst k
        rw [List.getElem?_set_eq_of_lt _ loListBound, List.getElem?_set_eq_of_lt _ hiListBound,
          ← hiNat, List.getElem?_eq_getElem sourceLo, List.getElem?_eq_getElem sourceHi, lowVal, highVal]
        exact ⟨rfl, rfl⟩
      · have earlier := inv k (by omega)
        simpa only [List.getElem?_set, hcur, Ne.symm hcur, ite_false, not_false_eq_true, ↓reduceIte] using earlier
    obtain ⟨lo', hi', rest, correct⟩ := ih nextLo nextHi next (by omega) updated
    have stepRun : slot_ir_eval.Transcript.challenge_fp2_loop.body d lo hi i =
        ok (cont (nextLo, nextHi, next)) := by
      simp only [slot_ir_eval.Transcript.challenge_fp2_loop.body, more, ↓reduceIte, readLow, readHigh,
        updateLo, updateHi, add16, inc, bind_ok]
    refine ⟨lo', hi', ?_, correct⟩
    unfold slot_ir_eval.Transcript.challenge_fp2_loop
    rw [loop]
    simp only [stepRun, bind_ok]
    exact rest

private theorem copied_halves (d : DigestArray) :
    ∃ low high, slot_ir_eval.Transcript.challenge_fp2_loop d (Array.repeat 16#usize 0#u8)
      (Array.repeat 16#usize 0#u8) 0#usize = ok (low, high) ∧
      low.val = d.val.take 16 ∧ high.val = d.val.drop 16 := by
  obtain ⟨low, high, run, hPrefix⟩ := copy_loop d 16 _ _ 0#usize (by simp) (by
    intro j hj
    change j < 0 at hj
    omega)
  have loLen : low.val.length = 16 := low.property
  have hiLen : high.val.length = 16 := high.property
  have dLen : d.val.length = 32 := d.property
  refine ⟨low, high, run, ?_, ?_⟩
  · apply List.ext_getElem?
    intro j
    by_cases hj : j < 16
    · rw [List.getElem?_take_of_lt hj]
      exact (hPrefix j hj).1
    · have noneLow : low.val[j]? = none := List.getElem?_eq_none (by omega)
      have noneTake : (d.val.take 16)[j]? = none := List.getElem?_eq_none (by simp [dLen]; omega)
      rw [noneLow, noneTake]
  · apply List.ext_getElem?
    intro j
    by_cases hj : j < 16
    · rw [List.getElem?_drop]
      exact (hPrefix j hj).2
    · have noneHigh : high.val[j]? = none := List.getElem?_eq_none (by omega)
      have noneDrop : (d.val.drop 16)[j]? = none := List.getElem?_eq_none (by simp [dLen]; omega)
      rw [noneHigh, noneDrop]

private theorem from_u128_refines (x : Std.U128) :
    field.Fp.from_u128 x = ok (D102.FieldBridge.ofExecFp (ZK60.Exec.Fp.fromU128 x.val)) := by
  have sameP : field.P = field_spike.field.P := by rw [field.P, field_spike.field.P]
  have sameEps : field.EPSILON = field_spike.field.EPSILON := by
    rw [field.EPSILON, field_spike.field.EPSILON]
  have sameNew (a : Std.U64) : field.Fp.new a = field_spike.field.Fp.new a := by
    simp only [field.Fp.new, field_spike.field.Fp.new, sameP]
  have sameReduce : field.reduce128 x = field_spike.field.reduce128 x := by
    simp only [field.reduce128, field_spike.field.reduce128, sameEps, sameNew]
  simpa only [field.Fp.from_u128, field_spike.field.Fp.from_u128, sameReduce] using
    D102.FieldBridge.Fp.from_u128_eq x

private theorem squeeze_input (t : Transcript) (fits : 47 ≤ Usize.max) :
    let label := Array.make 7#usize [115#u8, 113#u8, 117#u8, 101#u8, 101#u8, 122#u8, 101#u8]
    ∃ a b c : ByteVec,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new Std.U8) t.state.to_slice = ok a ∧
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 a label.to_slice = ok b ∧
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b (core.num.U64.to_le_bytes t.counter).to_slice = ok c ∧
      toExecBytes c.deref.val = squeezeMsg (modelTr t).state (modelTr t).counter := by
  intro label
  let empty := alloc.vec.Vec.new Std.U8
  let ctr := core.num.U64.to_le_bytes t.counter
  have emptyLen : empty.length = 0 := rfl
  have stateLen : t.state.to_slice.length = 32 := Array.length_to_slice _
  have labelLen : label.to_slice.length = 7 := Array.length_to_slice _
  have ctrLen : ctr.to_slice.length = 8 := Array.length_to_slice _
  obtain ⟨first, hFirst, firstVal⟩ := extend_bytes empty t.state.to_slice (by omega)
  have firstLen : first.length = 32 := by
    simpa [empty, Array.val_to_slice, t.state.property] using congrArg List.length firstVal
  obtain ⟨second, hSecond, secondVal⟩ := extend_bytes first label.to_slice (by omega)
  have secondLen : second.length = 39 := by
    have h : second.length = first.length + label.to_slice.length :=
      (congrArg List.length secondVal).trans List.length_append
    omega
  obtain ⟨final, hFinal, finalVal⟩ := extend_bytes second ctr.to_slice (by omega)
  refine ⟨first, second, final, hFirst, hSecond, hFinal, ?_⟩
  have tag : toExecBytes label.val = squeezeTag := by decide
  simp only [alloc.vec.Vec.deref, Slice.from_val, finalVal, secondVal, firstVal, Array.val_to_slice,
    empty, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append, toExecBytes_append,
    List.append_assoc, squeezeMsg, modelTr, toExecDig_toList, ctr, tag, u64_to_le_bytes_eq]

theorem challenge_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (hcounter : t.counter.val < U64.max) :
    let result := (modelTr t).challengeFp2 H
    slot_ir_eval.Transcript.challenge_fp2 step t hash = ok (SlotIrEval.fromWord result.1, nativeTr result.2) := by
  intro result
  obtain ⟨first, second, last, rFirst, rSecond, rLast, message⟩ := squeeze_input t (by scalar_tac)
  obtain ⟨ctr, advance, ctrVal⟩ := spec_success (U64.add_spec (x := t.counter) (y := 1#u64) (by scalar_tac))
  obtain ⟨digest, runHash, digestModel⟩ := agrees t.key last.deref
  obtain ⟨low, high, runCopy, lowVal, highVal⟩ := copied_halves digest
  have hlo : toExecBytes low.val = (toExecDig digest).toList.take 16 := by
    rw [lowVal, toExecDig_toList]
    exact List.map_take
  have hhi : toExecBytes high.val = (toExecDig digest).toList.drop 16 := by
    rw [highVal, toExecDig_toList]
    exact List.map_drop
  rw [message] at digestModel
  have modelState : (toExecDig digest) = ((modelTr t).squeeze H).1 := digestModel
  have countEq : (⟨((modelTr t).counter + 1).toBitVec⟩ : Std.U64) = ctr := by
    apply D102.FieldBridge.uscalar_eq_of_bv
    apply BitVec.eq_of_toNat_eq
    change (((modelTr t).counter + 1).toBitVec).toNat = ctr.val
    rw [UInt64.toNat_toBitVec, UInt64.toNat_add]
    change (t.counter.val + 1) % 2 ^ 64 = ctr.val
    rw [Nat.mod_eq_of_lt (by scalar_tac), ctrVal]
    rfl
  unfold slot_ir_eval.Transcript.challenge_fp2
  simp only [lift, bind_ok]
  rw [rFirst, bind_ok, rSecond, bind_ok, rLast, bind_ok, advance, bind_ok, runHash, bind_ok, runCopy, bind_ok]
  simp only [from_u128_refines, bind_ok, field.Fp2.new, u128_from_le_bytes_val]
  change ok ((⟨D102.FieldBridge.ofExecFp (ZK60.Exec.Fp.fromU128 (ZK60.Exec.leNat (toExecBytes low.val))),
    D102.FieldBridge.ofExecFp (ZK60.Exec.Fp.fromU128 (ZK60.Exec.leNat (toExecBytes high.val)))⟩ : field.Fp2),
      { t with state := digest, counter := ctr }) = _
  rw [hlo, hhi, modelState]
  have digestNative : ofExecDig (((modelTr t).squeeze H).1) = digest := by
    rw [← modelState, ofExecDig_toExecDig]
  have next : nativeTr ((modelTr t).squeeze H).2 = { t with state := digest, counter := ctr } := by
    rcases t with ⟨state, counter, key⟩
    simp only [Tr.squeeze, modelTr] at digestNative countEq
    simp only [Tr.squeeze, modelTr, nativeTr, digestNative, countEq, Option.map_map]
    cases key <;> simp
  change ok (SlotIrEval.fromWord (challengeFp2Of ((modelTr t).squeeze H).1),
    { t with state := digest, counter := ctr }) =
      ok (SlotIrEval.fromWord result.1, nativeTr result.2)
  rw [← next]
  rfl

end SlotVerify

#print axioms SlotVerify.challenge_refines
