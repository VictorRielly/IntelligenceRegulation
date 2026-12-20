import SlotVerifyChallenge
import SlotVerifyRoundCheck
import SlotVerifyInterp

set_option autoImplicit false

namespace SlotVerify

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Circuit (gP)
open ZK60.Exec (HIn Dig Tr Fp2 ScErr scLabel scLoop scVerify interpolateEval getD_zero_some getD_one_some)
open SlotIrEval (toWord fromWord toWord_fromWord values next_index slice_read)
open D102.TranscriptBridge (toExecBytes)

abbrev WordsVec := alloc.vec.Vec field.Fp2
abbrev RoundSlice := Slice WordsVec
abbrev NativeLoopOut := Transcript × field.Fp2 × WordsVec × Option Refusal
abbrev ModelScOut := Except ScErr (Fp2 × List Fp2) × Tr

def modelRounds (rounds : RoundSlice) : List (List Fp2) := rounds.val.map (fun row => row.val.map toWord)

private abbrev liftScOut (out : ModelScOut) : ModelScOut := out

def modelLoopOut (out : NativeLoopOut) : ModelScOut :=
  let (t, claim, rho, refusal) := out
  (match refusal with
    | none => .ok (toWord claim, rho.val.map toWord)
    | some refusal => .error (modelRefusal refusal), modelTr t)

/-- All bounds needed in a live round follow from its checked width. -/
structure RoundBounds (degree : Std.Usize) : Prop where
  positive : 1 ≤ degree.val
  allocation : 32 + 8 + 8 + 8 + 16 * (degree.val + 1) ≤ Usize.max
  signedCoords : ((degree.val + 1 : Nat) : Int) ≤ IScalar.max .I64
  fieldCoords : degree.val + 1 ≤ gP

private theorem lift_loop_step (H : HIn → Dig) (degree j : Nat) (positive : 1 ≤ degree)
    (claim : Fp2) (rho row : List Fp2) (rounds : List (List Fp2)) (t : Tr) :
    liftScOut (scLoop H degree j claim rho (row :: rounds) t) =
      match roundRefusal degree j row claim with
      | some refusal => (.error refusal, t)
      | none =>
        let step := (t.absorbFp2 H scLabel row).challengeFp2 H
        liftScOut (scLoop H degree (j + 1) (interpolateEval row step.1) (rho ++ [step.1]) rounds step.2) := by
  by_cases hl : row.length = degree + 1
  · have h0 := getD_zero_some row (by omega)
    have h1 := getD_one_some row (by omega)
    by_cases passes : (row.getD 0 Fp2.zero).add (row.getD 1 Fp2.zero) = claim
    · simp only [scLoop, roundRefusal, hl, ne_eq, not_true_eq_false, ↓reduceIte, h0, h1, passes]
    · simp only [scLoop, roundRefusal, hl, passes, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        h0, h1, liftScOut]
  · simp only [scLoop, roundRefusal, hl, liftScOut, ↓reduceIte, ne_eq, not_false_eq_true]

private theorem checked_length (degree index : Nat) (row : List Fp2) (claim : Fp2)
    (h : roundRefusal degree index row claim = none) : row.length = degree + 1 := by
  by_contra wrong
  simp [roundRefusal, wrong] at h

private def roundLabel : Slice Std.U8 :=
  (Array.make 8#usize [115#u8, 99#u8, 45#u8, 114#u8, 111#u8, 117#u8, 110#u8, 100#u8]).to_slice

private theorem roundLabel_exact : toExecBytes roundLabel.val = scLabel := by decide

private theorem counter_to_word (t : slot_ir_eval.Transcript) : (modelTr t).counter.toNat = t.counter.val := by
  simp only [modelTr, UInt64.toNat_ofBitVec]
  rfl

private theorem native_counter (t : Tr) : (nativeTr t).counter.val = t.counter.toNat := by
  simp only [nativeTr, UScalar.val, UInt64.toNat_toBitVec]

private theorem challenge_step_counter (H : HIn → Dig) (t : Tr) (h : t.counter.toNat < U64.max) :
    (t.challengeFp2 H).2.counter.toNat = t.counter.toNat + 1 := by
  simp only [Tr.challengeFp2, Tr.squeeze, UInt64.toNat_add]
  have hmax : U64.max = 2 ^ 64 - 1 := by rw [U64.max_eq]; norm_num
  rw [hmax] at h
  change (t.counter.toNat + 1) % 2 ^ 64 = t.counter.toNat + 1
  exact Nat.mod_eq_of_lt (by omega)

private theorem round_transcript {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript) (row : Slice field.Fp2)
    (capacity : 32 + 8 + 8 + 8 + 16 * row.length ≤ Usize.max) (hcounter : t.counter.val < U64.max) :
    let t1 := (modelTr t).absorbFp2 H scLabel (values row)
    let reply := t1.challengeFp2 H
    slot_ir_eval.Transcript.absorb_fp2 step t hash roundLabel row = ok (nativeTr t1) ∧
      slot_ir_eval.Transcript.challenge_fp2 step (nativeTr t1) hash = ok (fromWord reply.1, nativeTr reply.2) ∧
      (nativeTr reply.2).counter.val = t.counter.val + 1 := by
  intro t1 reply
  have labelLen : roundLabel.length = 8 := Array.length_to_slice _
  have h : t1.counter.toNat < U64.max := by
    simpa only [t1, Tr.absorbFp2, Tr.absorb, counter_to_word] using hcounter
  refine ⟨?_, ?_, ?_⟩
  · rw [absorb_fp2_refines step hash H agrees t roundLabel row (by omega), roundLabel_exact]
  · simpa only [modelTr_nativeTr] using challenge_refines step hash H agrees (nativeTr t1) (by rwa [native_counter])
  · rw [native_counter, show reply = t1.challengeFp2 H from rfl, challenge_step_counter H t1 h]
    simp only [t1, Tr.absorbFp2, Tr.absorb, counter_to_word]

private theorem stopped_loop {Backend : Type} (step : StepHash Backend) (hash : Backend) (degree : Std.Usize)
    (rounds : RoundSlice) (t : Transcript) (claim : field.Fp2) (rho : WordsVec) (refusal : Refusal) (i : Std.Usize) :
    slot_ir_eval.sumcheck_loop step hash t claim degree rounds rho (some refusal) i =
      ok (t, claim, rho, some refusal) := by
  unfold slot_ir_eval.sumcheck_loop
  rw [loop]
  by_cases h : i < rounds.len <;> simp [slot_ir_eval.sumcheck_loop.body, core.option.Option.is_none, h]

private theorem loop_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (degree : Std.Usize) (bounds : RoundBounds degree)
    (rounds : RoundSlice) (remaining : Nat) :
    ∀ (t : Transcript) (claim : field.Fp2) (rho : WordsVec) (i : Std.Usize),
      i.val + remaining = rounds.length → rho.length = i.val → t.counter.val + remaining ≤ U64.max →
      ∃ out, slot_ir_eval.sumcheck_loop step hash t claim degree rounds rho none i = ok out ∧
        modelLoopOut out = liftScOut (scLoop H degree.val i.val (toWord claim) (rho.val.map toWord)
          ((modelRounds rounds).drop i.val) (modelTr t)) := by
  induction remaining with
  | zero =>
    intro t claim rho i size _ _
    have doneAt : ¬ i < rounds.len := by change ¬ i.val < rounds.length; omega
    have len : (modelRounds rounds).length = rounds.length := by simp [modelRounds]
    have exhausted : (modelRounds rounds).drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨(t, claim, rho, none), ?_, by simp [exhausted, scLoop, modelLoopOut, liftScOut]⟩
    unfold slot_ir_eval.sumcheck_loop
    rw [loop]
    simp [slot_ir_eval.sumcheck_loop.body, doneAt]
  | succ remaining ih =>
    intro t claim rho i size rhoLen counters
    have more : i < rounds.len := by change i.val < rounds.length; omega
    let rowVec := rounds.val[i.val]
    let row := rowVec.deref
    have read : Slice.index_usize rounds i = ok rowVec := slice_read rounds i more
    obtain ⟨next, inc, nextVal⟩ := next_index i rounds.length more rounds.length_ineq
    have widthCap : degree.val < Usize.max := by have := bounds.allocation; omega
    obtain ⟨refusal, runCheck, modelCheck⟩ := check_round_refines row claim i degree bounds.positive widthCap
    simp only [row] at runCheck
    have rowMatch : (modelRounds rounds).drop i.val = values row :: (modelRounds rounds).drop next.val := by
      have peel : rounds.val.drop i.val = rowVec :: rounds.val.drop (i.val + 1) := List.drop_eq_getElem_cons more
      simp only [modelRounds, ← List.map_drop, peel, List.map_cons, nextVal, row, values, alloc.vec.Vec.deref,
        Slice.from_val]
    cases refusal with
    | none =>
      have passed : roundRefusal degree.val i.val (values row) (toWord claim) = none := by
        simpa only [Option.map_none] using modelCheck.symm
      have hwidth := checked_length degree.val i.val (values row) (toWord claim) passed
      have rowLen : row.length = degree.val + 1 := by simpa [values] using hwidth
      let reply := ((modelTr t).absorbFp2 H scLabel (values row)).challengeFp2 H
      have fits : 32 + 8 + 8 + 8 + 16 * row.length ≤ Usize.max := by rw [rowLen]; exact bounds.allocation
      obtain ⟨absorb, squeeze, updateCounter⟩ := round_transcript step hash H agrees t row fits (by omega)
      let nextClaim := fromWord (interpolateEval (values row) reply.1)
      have interp : slot_ir_eval.interpolate row (fromWord reply.1) = ok nextClaim := by
        simpa only [nextClaim, toWord_fromWord] using interpolate_refines row (fromWord reply.1)
          (by rw [rowLen]; exact bounds.signedCoords) (by rw [rowLen]; exact bounds.fieldCoords)
      have limit : rounds.length ≤ Usize.max := rounds.length_ineq
      have room : rho.val.length < Usize.max := by change rho.length < Usize.max; omega
      obtain ⟨nextRho, push, pushVal⟩ := spec_success (alloc.vec.Vec.push_spec rho (fromWord reply.1) room)
      have nextLen : nextRho.length = next.val := by
        change nextRho.val.length = next.val
        simp [pushVal, nextVal, ← rhoLen]
      have stepRun : slot_ir_eval.sumcheck_loop.body step hash degree rounds t claim rho none i =
          ok (cont (nativeTr reply.2, nextClaim, nextRho, none, next)) := by
        simp only [slot_ir_eval.sumcheck_loop.body, more, ↓reduceIte, core.option.Option.is_none, Option.isNone,
          read, runCheck, bind_ok, lift, inc]
        simp only [roundLabel] at absorb
        rw [absorb, bind_ok, squeeze, bind_ok]
        let collect := Aeneas.Std.bind (alloc.vec.Vec.push rho (fromWord reply.1)) fun qs =>
          Aeneas.Std.bind (slot_ir_eval.interpolate row (fromWord reply.1)) fun value =>
            ok (nativeTr reply.2, value, qs)
        have inner : collect = ok (nativeTr reply.2, nextClaim, nextRho) := by
          simp only [collect, push, interp, bind_ok]
        change Aeneas.Std.bind collect (fun result =>
          ok (cont (result.1, result.2.1, result.2.2, none, next))) = _
        rw [inner, bind_ok]
      have updated : (nativeTr reply.2).counter.val = t.counter.val + 1 := updateCounter
      obtain ⟨out, rest, correct⟩ := ih (nativeTr reply.2) nextClaim nextRho next (by omega) nextLen (by omega)
      refine ⟨out, ?_, ?_⟩
      · unfold slot_ir_eval.sumcheck_loop
        rw [loop]
        simp only [stepRun, bind_ok]
        exact rest
      · rw [rowMatch, lift_loop_step H degree.val i.val bounds.positive, passed, correct]
        simp only [nextClaim, pushVal, nextVal, List.map_append, List.map_singleton, toWord_fromWord,
          modelTr_nativeTr, reply]
    | some failure =>
      have modelFailure : roundRefusal degree.val i.val (values row) (toWord claim) = some (modelRefusal failure) :=
        modelCheck.symm
      have run : slot_ir_eval.sumcheck_loop.body step hash degree rounds t claim rho none i =
          ok (cont (t, claim, rho, some failure, next)) := by
        simp only [slot_ir_eval.sumcheck_loop.body, more, ↓reduceIte, core.option.Option.is_none, Option.isNone,
          read, runCheck, bind_ok, Bool.false_eq_true, inc]; rfl
      refine ⟨(t, claim, rho, some failure), ?_, ?_⟩
      · unfold slot_ir_eval.sumcheck_loop
        rw [loop]
        simp only [run, bind_ok]
        exact stopped_loop step hash degree rounds t claim rho failure next
      · simp only [rowMatch, lift_loop_step H degree.val i.val bounds.positive, modelFailure, modelLoopOut]

abbrev NativeScResult := core.result.Result (field.Fp2 × WordsVec) Refusal

def modelScResult (out : NativeScResult × Transcript) : ModelScOut :=
  (match out.1 with
    | .Ok (claim, rho) => .ok (toWord claim, rho.val.map toWord)
    | .Err refusal => .error (modelRefusal refusal), modelTr out.2)

theorem sumcheck_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (degree count : Std.Usize) (bounds : RoundBounds degree)
    (t : Transcript) (claim : field.Fp2) (rounds : RoundSlice) (counter : t.counter.val + count.val ≤ U64.max) :
    ∃ out, slot_ir_eval.sumcheck step hash t claim degree count rounds = ok out ∧
      modelScResult out = scVerify H (toWord claim) degree.val count.val (modelRounds rounds) (modelTr t) := by
  let empty := alloc.vec.Vec.new field.Fp2
  have len : (modelRounds rounds).length = rounds.length := by simp [modelRounds]
  by_cases width : rounds.len = count
  · have sz : rounds.length = count.val := by rw [← Slice.len_val, width]
    obtain ⟨⟨tr', claim', rho', refusal⟩, run, correct⟩ := loop_refines step hash H agrees degree bounds rounds rounds.length
      t claim empty 0#usize (by simp) (by rfl) (by rwa [sz])
    have ref : liftScOut (scLoop H degree.val 0 (toWord claim) [] (modelRounds rounds) (modelTr t)) =
        liftScOut (scVerify H (toWord claim) degree.val count.val (modelRounds rounds) (modelTr t)) := by
      simp [scVerify, len, sz]
    have correct' := correct.trans ref
    cases refusal with
    | none =>
      refine ⟨(.Ok (claim', rho'), tr'), ?_, ?_⟩
      · simp [slot_ir_eval.sumcheck, width, run, empty]
      · simpa [modelScResult, modelLoopOut, empty] using correct'
    | some reason =>
      refine ⟨(.Err reason, tr'), ?_, ?_⟩
      · simp [slot_ir_eval.sumcheck, width, run, empty]
      · simpa [modelScResult, modelLoopOut, empty] using correct'
  · have wrong : rounds.length ≠ count.val := by
      intro eq
      apply width
      apply D102.FieldBridge.uscalar_eq_of_bv
      apply BitVec.eq_of_toNat_eq
      change rounds.len.val = count.val
      rwa [Slice.len_val]
    have different : (rounds.len != count) = true := bne_iff_ne.mpr width
    refine ⟨(.Err (.RoundCount count rounds.len), t), ?_, ?_⟩
    · simp only [slot_ir_eval.sumcheck, different, ↓reduceIte]
    · simp [modelScResult, scVerify, len, wrong, modelRefusal]

end SlotVerify

#print axioms SlotVerify.round_transcript

#print axioms SlotVerify.sumcheck_refines
