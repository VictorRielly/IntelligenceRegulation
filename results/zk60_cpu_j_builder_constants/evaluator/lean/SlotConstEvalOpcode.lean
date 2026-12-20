import SlotConstEvalParse

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result slot_table_eval
open ZK60.Exec ZK60.Exec.Block
open SlotIrEval (spec_success)

theorem take_opcode (words : Slice U64) (cursor : Usize) (opcode : U64) (tail : List Nat)
    (source : codeSuffix words cursor = opcode.val :: tail) :
    ∃ next, take words cursor = ok (some opcode, next) ∧
      next.val = cursor.val + 1 ∧ codeSuffix words next = tail := by
  obtain ⟨next, read, result, pos, aligned, remaining⟩ :=
    take_code_run words cursor opcode.val tail source
  have value : read = opcode := UScalar.eq_of_val_eq aligned
  exact ⟨next, value ▸ result, pos, remaining⟩

private theorem literal_eq {word : U64} {value : Nat} (eq : word.val = value)
    (fits : value ≤ UScalar.cMax .U64) : word = U64.ofNat value fits :=
  UScalar.eq_of_val_eq eq

/-- The native evaluator receives the challenges plus the checked statement's
norm calibrations. Draws use the separate fixed-stride buffer relation. -/
structure InputFieldsMatch (native : Inputs) (calibration : Calibration) (hist : Hist) : Prop where
  alpha : toWord native.alpha = hist.alpha
  beta : toWord native.beta = hist.beta
  gamma : toWord native.gamma = hist.gamma
  cnA : native.cn_a.val = calibration.cnA
  cnM : native.cn_m.val = calibration.cnM
  rangeA : 1 ≤ calibration.cnA ∧ calibration.cnA ≤ 2 ^ 20
  rangeM : 1 ≤ calibration.cnM ∧ calibration.cnM ≤ 2 ^ 20

def zeroOperandOpcode : Nat → Option Instr
  | 0 => some (.push .one)
  | 1 => some (.push .negOne)
  | 2 => some (.push .zero)
  | 7 => some (.push .alpha)
  | 8 => some (.push .beta)
  | 11 => some .add
  | 12 => some .sub
  | 13 => some .mul
  | 14 => some .neg
  | _ => none

theorem instruction_simple (words : Slice U64) (cursor : Usize) (inputs : Inputs)
    (buffer : Slice field.Fp2) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (calibration : Calibration) (fields : InputFieldsMatch inputs calibration hist)
    (opcode : U64) (tail : List Nat) (source : codeSuffix words cursor = opcode.val :: tail)
    (ins : Instr) (tag : zeroOperandOpcode opcode.val = some ins) :
    ∃ next actual, instruction words cursor inputs buffer = ok (some actual, next) ∧
      next.val = cursor.val + 1 ∧ codeSuffix words next = tail ∧
      InstructionMatches hist slot draws actual ins := by
  obtain ⟨next, read, position, remaining⟩ := take_opcode words cursor opcode tail source
  have range : opcode.val < 15 := by
    by_contra outside
    have ge : 15 ≤ opcode.val := Nat.le_of_not_gt outside
    obtain ⟨n, hn⟩ : ∃ n, opcode.val = 15 + n := ⟨opcode.val - 15, by omega⟩
    rw [hn] at tag
    simp [zeroOperandOpcode, Nat.add_comm 15 n] at tag
  interval_cases h : opcode.val <;> simp only [zeroOperandOpcode, Option.some.injEq, reduceCtorEq] at tag
  all_goals try contradiction
  all_goals subst ins
  all_goals
    have actualTag := literal_eq h (by decide)
    rw [actualTag] at read
    refine ⟨next, ?_⟩
    simp [instruction, read, bind_ok, neg_run _ (by rw [word_one]; exact Fp2.canon_one),
      position, remaining, InstructionMatches, Sym.eval, word_one, word_zero, toWord_fromWord,
      fields.alpha, fields.beta, UScalar.ofNat, UScalar.ofNatCore]

private theorem take_at_one_operand (words : Slice U64) (cursor : Usize) (tag : U64)
    (operand : Nat) (tail : List Nat)
    (source : codeSuffix words cursor = tag.val :: operand :: tail) :
    ∃ afterTag next literal,
      take words cursor = ok (some tag, afterTag) ∧
      take words afterTag = ok (some literal, next) ∧
      next.val = cursor.val + 2 ∧ literal.val = operand ∧ codeSuffix words next = tail := by
  obtain ⟨afterTag, read, moved, rest⟩ := take_opcode words cursor tag _ source
  obtain ⟨next, literal, readOperand, advance, same, remain⟩ :=
    take_code_run words afterTag operand tail rest
  exact ⟨afterTag, next, literal, read, readOperand, by omega, same, remain⟩

theorem instruction_u64 (words : Slice U64) (cursor : Usize) (inputs : Inputs)
    (buffer : Slice field.Fp2) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (operand : Nat) (tail : List Nat) (source : codeSuffix words cursor = 6 :: operand :: tail) :
    ∃ next actual, instruction words cursor inputs buffer = ok (some actual, next) ∧
      next.val = cursor.val + 2 ∧ codeSuffix words next = tail ∧
      InstructionMatches hist slot draws actual (.push (.u64 operand)) := by
  obtain ⟨mid, next, literal, tag, read, advance, same, remain⟩ :=
    take_at_one_operand words cursor 6#u64 operand tail source
  refine ⟨next, .Push (fromWord (Fp2.fromU64 (UInt64.ofNat operand))), ?_, advance, remain, ?_⟩
  · simp [instruction, tag, read, bind_ok, from_u64_run, word_as_uint64, same,
      UScalar.ofNat, UScalar.ofNatCore]
  · simp [InstructionMatches, Sym.eval]

theorem instruction_gtag (words : Slice U64) (cursor : Usize) (inputs : Inputs)
    (buffer : Slice field.Fp2) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (calibration : Calibration) (fields : InputFieldsMatch inputs calibration hist)
    (operand : Nat) (tail : List Nat) (source : codeSuffix words cursor = 9 :: operand :: tail) :
    ∃ next actual, instruction words cursor inputs buffer = ok (some actual, next) ∧
      next.val = cursor.val + 2 ∧ codeSuffix words next = tail ∧
      InstructionMatches hist slot draws actual (.push (.gtag operand)) := by
  obtain ⟨mid, next, literal, tag, read, advance, same, remain⟩ :=
    take_at_one_operand words cursor 9#u64 operand tail source
  refine ⟨next, .Push (fromWord (hist.gamma.mulBase (Fp.new (UInt64.ofNat operand)))), ?_,
    advance, remain, ?_⟩
  · simp [instruction, tag, read, bind_ok, fp_new_run, mul_base_run,
      D102.FieldBridge.toExecFp_ofExecFp, word_as_uint64, same, fields.gamma, UScalar.ofNat, UScalar.ofNatCore]
  · simp [InstructionMatches, Sym.eval]

theorem usizeCastVal (word : U64) (small : word.val < 2 ^ 32) :
    (UScalar.cast .Usize word).val = word.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  rw [UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h
  · rwa [h]
  · rw [h]
    omega

theorem instruction_pow (words : Slice U64) (cursor : Usize) (inputs : Inputs)
    (buffer : Slice field.Fp2) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (exponent : Nat) (powerBound : exponent ≤ 64)
    (tail : List Nat) (source : codeSuffix words cursor = 15 :: exponent :: tail) :
    ∃ next actual, instruction words cursor inputs buffer = ok (some actual, next) ∧
      next.val = cursor.val + 2 ∧ codeSuffix words next = tail ∧
      InstructionMatches hist slot draws actual (.pow exponent) := by
  obtain ⟨mid, next, literal, tag, read, advance, same, remain⟩ :=
    take_at_one_operand words cursor 15#u64 exponent tail source
  have bound : literal.val ≤ MAX_EXPONENT.val := by
    rw [MAX_EXPONENT]
    change literal.val ≤ 64
    omega
  refine ⟨next, .Pow (UScalar.cast .Usize literal), ?_, advance, remain, ?_⟩
  · simp [instruction, tag, read, bind_ok, lift, bound, UScalar.ofNat, UScalar.ofNatCore]
  · have small : literal.val < 2 ^ 32 := by omega
    simp [InstructionMatches, usizeCastVal literal small, same]


private theorem take_two_operands (words : Slice U64) (cursor : Usize) (tag : U64)
    (first second : Nat) (tail : List Nat)
    (source : codeSuffix words cursor = tag.val :: first :: second :: tail) :
    ∃ afterTag afterFirst next firstWord secondWord,
      take words cursor = ok (some tag, afterTag) ∧
      take words afterTag = ok (some firstWord, afterFirst) ∧
      take words afterFirst = ok (some secondWord, next) ∧
      next.val = cursor.val + 3 ∧ firstWord.val = first ∧ secondWord.val = second ∧ codeSuffix words next = tail := by
  obtain ⟨afterTag, afterFirst, firstWord, readTag, readFirst, firstPos, firstEq, after⟩ :=
    take_at_one_operand words cursor tag first (second :: tail) source
  obtain ⟨next, secondWord, readSecond, nextPos, secondEq, remain⟩ :=
    take_code_run words afterFirst second tail after
  exact ⟨afterTag, afterFirst, next, firstWord, secondWord, readTag, readFirst, readSecond,
    by omega, firstEq, secondEq, remain⟩

theorem instruction_draw (words : Slice U64) (cursor : Usize) (inputs : Inputs)
    (buffer : Slice field.Fp2) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (layout : DrawBufferMatches buffer hist slot draws) (fromSlot index : Nat)
    (slotBound : fromSlot < 23) (drawBound : index < 64)
    (tail : List Nat) (source : codeSuffix words cursor = 10 :: fromSlot :: index :: tail) :
    ∃ next actual, instruction words cursor inputs buffer = ok (some actual, next) ∧
      next.val = cursor.val + 3 ∧ codeSuffix words next = tail ∧
      InstructionMatches hist slot draws actual (.push (.dr fromSlot index)) := by
  obtain ⟨mid, third, next, slotWord, drawWord, tag, readSlot, readDraw, advance, sameSlot, sameDraw, remain⟩ :=
    take_two_operands words cursor 10#u64 fromSlot index tail source
  have slotFits : ¬ SLOTS.val ≤ slotWord.val := by
    rw [SLOTS]
    change ¬ 23 ≤ slotWord.val
    omega
  have drawFits : ¬ DRAWS_PER_SLOT.val ≤ drawWord.val := by
    rw [DRAWS_PER_SLOT]
    change ¬ 64 ≤ drawWord.val
    omega
  obtain ⟨start, multiply, startVal⟩ :=
    spec_success (U64.mul_spec (x := slotWord) (y := DRAWS_PER_SLOT) (by
      rw [DRAWS_PER_SLOT, U64.max, U64.numBits, sameSlot]
      change fromSlot * 64 ≤ 2 ^ 64 - 1
      omega))
  have base : start.val = fromSlot * 64 := by
    rw [DRAWS_PER_SLOT, sameSlot] at startVal
    exact startVal
  obtain ⟨sum, add, sumVal⟩ := spec_success (U64.add_spec (x := start) (y := drawWord) (by
    rw [base, sameDraw, U64.max, U64.numBits, UScalarTy.U64_numBits_eq]
    omega))
  let address := UScalar.cast .Usize sum
  have point : address.val = 64 * fromSlot + index := by
    rw [usizeCastVal sum (by rw [sumVal, base, sameDraw]; omega), sumVal, base, sameDraw]
    omega
  refine ⟨next, .Push (fromWord (drawAt hist slot draws fromSlot index)), ?_, advance, remain, ?_⟩
  · simp [instruction, tag, readSlot, readDraw, bind_ok, lift, slotFits, drawFits,
      multiply, add, draw_read buffer hist slot draws layout fromSlot index slotBound drawBound address point,
      address, UScalar.ofNat, UScalar.ofNatCore]
  · simp [InstructionMatches, Sym.eval]

private theorem signed_magnitude (mag : U64) :
    (Fp.new (UInt64.ofNat mag.val)).neg = Fp.fromI64 (-(mag.val : Int)) := by
  apply Fp.toGF_injective (Fp.neg_canon _ (Fp.new_canon _))
  · unfold Fp.fromI64
    split_ifs <;> exact Fp.new_canon _
  · have limit : mag.val < 2 ^ 64 := U64.lt_succ_max mag
    rw [Fp.toGF_neg _ (Fp.new_canon _), Fp.toGF_new, UInt64.toNat_ofNat', Nat.mod_eq_of_lt limit,
      Fp.toGF_fromI64 _ (by omega) (by omega)]
    simp

theorem instruction_signed (words : Slice U64) (cursor : Usize) (inputs : Inputs)
    (buffer : Slice field.Fp2) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (sign : Bool) (magnitude : Nat) (tail : List Nat)
    (source : codeSuffix words cursor = 3 :: encodeBool sign :: magnitude :: tail) :
    ∃ next actual, instruction words cursor inputs buffer = ok (some actual, next) ∧
      next.val = cursor.val + 3 ∧ codeSuffix words next = tail ∧
      InstructionMatches hist slot draws actual
        (.push (.base (if sign then -(magnitude : Int) else magnitude))) := by
  obtain ⟨mid, third, next, signWord, mag, tag, readSign, readMag, advance, sameSign, sameMag, remain⟩ :=
    take_two_operands words cursor 3#u64 (encodeBool sign) magnitude tail source
  have magnitudeCanon : (Fp2.fromU64 (UInt64.ofNat magnitude)).Canon := Fp2.canon_fromU64 _
  cases sign with
  | false =>
    have signZero : signWord = 0#u64 := UScalar.eq_of_val_eq sameSign
    rw [signZero] at readSign
    refine ⟨next, .Push (fromWord (Fp2.fromU64 (UInt64.ofNat magnitude))), ?_, advance, remain, ?_⟩
    · simp [instruction, tag, readSign, readMag, bind_ok, from_u64_run, word_as_uint64, sameMag,
        UScalar.ofNat, UScalar.ofNatCore]
    · simp [InstructionMatches, Sym.eval, Fp2.fromU64, Fp.fromI64]
  | true =>
    have signOne : signWord = 1#u64 := UScalar.eq_of_val_eq sameSign
    rw [signOne] at readSign
    have nativeCanon : (toWord (fromWord (Fp2.fromU64 (UInt64.ofNat magnitude)))).Canon := by
      simpa only [toWord_fromWord] using magnitudeCanon
    refine ⟨next, .Push (fromWord (Fp2.fromU64 (UInt64.ofNat magnitude)).neg), ?_, advance, remain, ?_⟩
    · simp [instruction, tag, readSign, readMag, bind_ok, from_u64_run, word_as_uint64, sameMag,
        neg_run _ nativeCanon, UScalar.ofNat, UScalar.ofNatCore]
    · have sign := signed_magnitude mag
      rw [sameMag] at sign
      simp only [InstructionMatches, Sym.eval, if_true, toWord_fromWord, Fp2.fromU64, Fp2.fromBase, Fp2.neg, sign]
      rfl


private theorem scaleWord (stride operand : U64) (fits : stride.val * operand.val ≤ U64.max) :
    ∃ result, stride * operand = ok result ∧ result.val = stride.val * operand.val :=
  spec_success (U64.mul_spec (x := stride) (y := operand) fits)

private theorem powerOfTwoWord (exponent : U64) (fits : exponent.val < 64) :
    ∃ result, (1#u64 <<< exponent) = ok result ∧ result.val = 2 ^ exponent.val := by
  obtain ⟨result, shift, val, _⟩ := spec_success (U64.ShiftLeft_spec 1#u64 exponent fits)
  have size : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have powBound : 2 ^ exponent.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) fits
  have eq : (1#u64).val <<< exponent.val = 2 ^ exponent.val := by
    simp [Nat.shiftLeft_eq]
  rw [eq, size, Nat.mod_eq_of_lt powBound] at val
  exact ⟨result, shift, val⟩

private theorem limbValue (stride literal : U64) (fits : stride.val * literal.val < 64) :
    ∃ index value, stride * literal = ok index ∧ (1#u64 <<< index) = ok value ∧
      value.val = 2 ^ (stride.val * literal.val) := by
  obtain ⟨index, multiply, indexVal⟩ := scaleWord stride literal (by
    rw [U64.max, U64.numBits, UScalarTy.U64_numBits_eq]
    omega)
  obtain ⟨value, shift, val⟩ := powerOfTwoWord index (by rw [indexVal]; exact fits)
  exact ⟨index, value, multiply, shift, val.trans (congrArg (2 ^ ·) indexVal)⟩

theorem instruction_p16 (words : Slice U64) (cursor : Usize) (inputs : Inputs)
    (buffer : Slice field.Fp2) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (limb : Nat) (limbBound : limb < 4) (tail : List Nat)
    (source : codeSuffix words cursor = 4 :: limb :: tail) :
    ∃ next actual, instruction words cursor inputs buffer = ok (some actual, next) ∧
      next.val = cursor.val + 2 ∧ codeSuffix words next = tail ∧
      InstructionMatches hist slot draws actual (.push (.p16 limb)) := by
  obtain ⟨mid, next, literal, tag, read, advance, same, remain⟩ :=
    take_at_one_operand words cursor 4#u64 limb tail source
  obtain ⟨index, value, multiply, shift, val⟩ :=
    limbValue 16#u64 literal (by change 16 * literal.val < 64; omega)
  change value.val = 2 ^ (16 * literal.val) at val
  refine ⟨next, .Push (fromWord (Fp2.fromU64 (UInt64.ofNat (2 ^ (16 * limb))))),
    ?_, advance, remain, ?_⟩
  · simp [instruction, tag, read, bind_ok, same, UScalar.ofNatCore]
    split
    · rename_i bad
      change 4 ≤ limb at bad
      omega
    · change (do
        let amount ← 16#u64 * literal
        let word ← 1#u64 <<< amount
        let value ← field.Fp2.from_u64 word
        ok (some (Instruction.Push value), next)) = _
      rw [multiply, bind_tc_ok, shift, bind_tc_ok, from_u64_run, bind_tc_ok, word_as_uint64, val, same]
  · simp [InstructionMatches, Sym.eval, Fp2.fromU64]

theorem instruction_p256 (words : Slice U64) (cursor : Usize) (inputs : Inputs)
    (buffer : Slice field.Fp2) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (limb : Nat) (limbBound : limb < 8) (tail : List Nat)
    (source : codeSuffix words cursor = 5 :: limb :: tail) :
    ∃ next actual, instruction words cursor inputs buffer = ok (some actual, next) ∧
      next.val = cursor.val + 2 ∧ codeSuffix words next = tail ∧
      InstructionMatches hist slot draws actual (.push (.p256 limb)) := by
  obtain ⟨mid, next, literal, tag, read, advance, same, remain⟩ :=
    take_at_one_operand words cursor 5#u64 limb tail source
  obtain ⟨index, value, multiply, shift, val⟩ :=
    limbValue 8#u64 literal (by change 8 * literal.val < 64; omega)
  change value.val = 2 ^ (8 * literal.val) at val
  refine ⟨next, .Push (fromWord (Fp2.fromU64 (UInt64.ofNat (2 ^ (8 * limb))))),
    ?_, advance, remain, ?_⟩
  · simp [instruction, tag, read, bind_ok, same, UScalar.ofNatCore]
    split
    · rename_i bad
      change 8 ≤ limb at bad
      omega
    · change (do
        let amount ← 8#u64 * literal
        let word ← 1#u64 <<< amount
        let value ← field.Fp2.from_u64 word
        ok (some (Instruction.Push value), next)) = _
      rw [multiply, bind_tc_ok, shift, bind_tc_ok, from_u64_run, bind_tc_ok, word_as_uint64, val, same]
  · simp [InstructionMatches, Sym.eval]

private theorem evalCalibration (hist : Hist) (slot : Nat) (draws : List Fp2) (calibration : Nat) :
    (Sym.base (2 * (calibration : Int))).eval hist slot draws =
      Fp2.fromU64 (UInt64.ofNat (2 * calibration)) := by
  have nonnegative : 0 ≤ 2 * (calibration : Int) := by positivity
  have count : (2 * (calibration : Int)).toNat = 2 * calibration := by omega
  simp only [Sym.eval, Fp.fromI64, Fp2.fromU64, if_pos nonnegative, count]

theorem instruction_calibration (words : Slice U64) (cursor : Usize) (inputs : Inputs)
    (buffer : Slice field.Fp2) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (calibration : Calibration) (fields : InputFieldsMatch inputs calibration hist)
    (attention : Bool) (tail : List Nat)
    (source : codeSuffix words cursor = (if attention then 16 else 17) :: tail) :
    ∃ next actual, instruction words cursor inputs buffer = ok (some actual, next) ∧
      next.val = cursor.val + 1 ∧ codeSuffix words next = tail ∧
      InstructionMatches hist slot draws actual
        (.push (.base (2 * ((if attention then calibration.cnA else calibration.cnM) : Int)))) := by
  cases attention with
  | false =>
    obtain ⟨next, tag, advance, remain⟩ := take_opcode words cursor 17#u64 tail source
    obtain ⟨value, multiply, val⟩ := scaleWord 2#u64 inputs.cn_m (by
      rw [fields.cnM, U64.max, U64.numBits, UScalarTy.U64_numBits_eq]
      have max := fields.rangeM.2
      change 2 * calibration.cnM ≤ 2^64 - 1
      omega)
    change value.val = 2 * inputs.cn_m.val at val
    refine ⟨next, .Push (fromWord (Fp2.fromU64 (UInt64.ofNat (2 * calibration.cnM)))),
      ?_, advance, remain, ?_⟩
    · simp only [instruction, tag, bind_ok, UScalar.ofNat, UScalar.ofNatCore]
      change (do
        let word ← 2#u64 * inputs.cn_m
        let value ← field.Fp2.from_u64 word
        ok (some (Instruction.Push value), next)) = _
      rw [multiply, bind_tc_ok, from_u64_run, bind_tc_ok, word_as_uint64, val, fields.cnM]
    · simp [InstructionMatches, evalCalibration]
  | true =>
    obtain ⟨next, tag, advance, remain⟩ := take_opcode words cursor 16#u64 tail source
    obtain ⟨value, multiply, val⟩ := scaleWord 2#u64 inputs.cn_a (by
      rw [fields.cnA, U64.max, U64.numBits, UScalarTy.U64_numBits_eq]
      have max := fields.rangeA.2
      change 2 * calibration.cnA ≤ 2^64 - 1
      omega)
    change value.val = 2 * inputs.cn_a.val at val
    refine ⟨next, .Push (fromWord (Fp2.fromU64 (UInt64.ofNat (2 * calibration.cnA)))),
      ?_, advance, remain, ?_⟩
    · simp only [instruction, tag, bind_ok, UScalar.ofNat, UScalar.ofNatCore]
      change (do
        let word ← 2#u64 * inputs.cn_a
        let value ← field.Fp2.from_u64 word
        ok (some (Instruction.Push value), next)) = _
      rw [multiply, bind_tc_ok, from_u64_run, bind_tc_ok, word_as_uint64, val, fields.cnA]
    · simp [InstructionMatches, evalCalibration]

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.instruction_simple
#print axioms SlotVerify.TableBuilder.Native.instruction_u64
#print axioms SlotVerify.TableBuilder.Native.instruction_gtag
#print axioms SlotVerify.TableBuilder.Native.instruction_pow
#print axioms SlotVerify.TableBuilder.Native.instruction_draw
#print axioms SlotVerify.TableBuilder.Native.instruction_signed
#print axioms SlotVerify.TableBuilder.Native.instruction_p16
#print axioms SlotVerify.TableBuilder.Native.instruction_p256
#print axioms SlotVerify.TableBuilder.Native.instruction_calibration
