import SlotConstEvalOpcode

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result slot_table_eval
open ZK60.Exec ZK60.Exec.Block

@[simp] private theorem reader_bind {α β : Type} (parse : Reader α) (thenRead : α → Reader β)
    (words : List Nat) : (parse >>= thenRead) words =
      (parse words).bind (fun (value, rest) => thenRead value rest) := rfl

@[simp] private theorem reader_pure {α : Type} (value : α) (words : List Nat) :
    (pure value : Reader α) words = some (value, words) := rfl

/-- Bounds on operands used by the native representation. The program's
stack bound is checked on each step separately. -/
def InstructionFits : Instr → Prop
  | .push (.p16 n) => n < 4
  | .push (.p256 n) => n < 8
  | .push (.dr fromSlot n) => fromSlot < 23 ∧ n < 64
  | .pow exponent => exponent ≤ 64
  | _ => True

instance (ins : Instr) : Decidable (InstructionFits ins) := by
  cases ins with
  | push sym => cases sym <;> simp only [InstructionFits] <;> infer_instance
  | _ => simp only [InstructionFits]; infer_instance

private theorem remainingLength (words : Slice U64) (cursor : Usize) :
    (codeSuffix words cursor).length = words.length - cursor.val := by
  simp [codeSuffix, List.length_drop]

theorem instruction_of_decode (words : Slice U64) (cursor : Usize) (inputs : Inputs)
    (buffer : Slice field.Fp2) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (calibration : Calibration) (fields : InputFieldsMatch inputs calibration hist)
    (bufferMatch : DrawBufferMatches buffer hist slot draws)
    (encoded tail : List Nat) (ins : Instr)
    (source : codeSuffix words cursor = encoded)
    (parsed : readInstr calibration encoded = some (ins, tail)) (fits : InstructionFits ins) :
    ∃ next actual, instruction words cursor inputs buffer = ok (some actual, next) ∧
      cursor.val < next.val ∧ next.val ≤ words.length ∧ codeSuffix words next = tail ∧
      InstructionMatches hist slot draws actual ins := by
  have length : encoded.length = words.length - cursor.val := by rw [← source, remainingLength]
  have complete (consumed : Nat) (positive : 0 < consumed) (available : consumed ≤ encoded.length)
      (okRun : ∃ next actual, instruction words cursor inputs buffer = ok (some actual, next) ∧
        next.val = cursor.val + consumed ∧ codeSuffix words next = tail ∧
        InstructionMatches hist slot draws actual ins) :
      ∃ next actual, instruction words cursor inputs buffer = ok (some actual, next) ∧
        cursor.val < next.val ∧ next.val ≤ words.length ∧ codeSuffix words next = tail ∧
        InstructionMatches hist slot draws actual ins := by
    obtain ⟨next, actual, run, stepSize, suffix, aligned⟩ := okRun
    exact ⟨next, actual, run, by omega, by omega, suffix, aligned⟩
  have simple {tag : Nat} (fit : tag ≤ UScalar.cMax .U64) (src : codeSuffix words cursor = tag :: tail)
      (known : zeroOperandOpcode tag = some ins) :
      ∃ next actual, instruction words cursor inputs buffer = ok (some actual, next) ∧
        next.val = cursor.val + 1 ∧ codeSuffix words next = tail ∧
        InstructionMatches hist slot draws actual ins :=
    instruction_simple words cursor inputs buffer hist slot draws calibration fields (U64.ofNat tag fit) tail src ins known
  cases encoded with
  | nil => simp [readInstr, word] at parsed
  | cons tag args =>
    have tagRange : tag < 18 := by
      by_contra outside
      obtain ⟨n, hn⟩ : ∃ n, tag = n + 18 := ⟨tag - 18, by omega⟩
      have invalid : readInstr calibration ((n + 18) :: args) = none := rfl
      rw [hn, invalid] at parsed
      contradiction
    interval_cases tag
    all_goals try (
      simp [readInstr, word] at parsed
      obtain ⟨rfl, rfl⟩ := parsed
      exact complete 1 (by decide) (by simp)
        (simple (by decide) source rfl))
    · cases args with
      | nil => simp [readInstr, word, readBool, reject] at parsed
      | cons sign rest =>
        cases rest with
        | nil =>
          rcases sign with _ | _ | sign <;> simp [readInstr, word, readBool, reject] at parsed
        | cons magnitude rest =>
          rcases sign with _ | _ | sign <;>
            simp [readInstr, word, readBool, reject, Prod.mk.injEq] at parsed
          · obtain ⟨rfl, rfl⟩ := parsed
            exact complete 3 (by decide) (by simp)
              (instruction_signed words cursor inputs buffer hist slot draws false magnitude rest source)
          · obtain ⟨rfl, rfl⟩ := parsed
            exact complete 3 (by decide) (by simp)
              (instruction_signed words cursor inputs buffer hist slot draws true magnitude rest source)
    · cases args with
      | nil => simp [readInstr, word] at parsed
      | cons limb rest =>
        simp [readInstr, word, Prod.mk.injEq] at parsed
        obtain ⟨rfl, rfl⟩ := parsed
        exact complete 2 (by decide) (by simp)
          (instruction_p16 words cursor inputs buffer hist slot draws limb fits rest source)
    · cases args with
      | nil => simp [readInstr, word] at parsed
      | cons limb rest =>
        simp [readInstr, word, Prod.mk.injEq] at parsed
        obtain ⟨rfl, rfl⟩ := parsed
        exact complete 2 (by decide) (by simp)
          (instruction_p256 words cursor inputs buffer hist slot draws limb fits rest source)
    · cases args with
      | nil => simp [readInstr, word] at parsed
      | cons literal rest =>
        simp [readInstr, word, Prod.mk.injEq] at parsed
        obtain ⟨rfl, rfl⟩ := parsed
        exact complete 2 (by decide) (by simp)
          (instruction_u64 words cursor inputs buffer hist slot draws literal rest source)
    · cases args with
      | nil => simp [readInstr, word] at parsed
      | cons tableTag rest =>
        simp [readInstr, word, Prod.mk.injEq] at parsed
        obtain ⟨rfl, rfl⟩ := parsed
        exact complete 2 (by decide) (by simp)
          (instruction_gtag words cursor inputs buffer hist slot draws calibration fields tableTag rest source)
    · cases args with
      | nil => simp [readInstr, word] at parsed
      | cons fromSlot rest =>
        cases rest with
        | nil => simp [readInstr, word] at parsed
        | cons index rest =>
          simp [readInstr, word, Prod.mk.injEq] at parsed
          obtain ⟨rfl, rfl⟩ := parsed
          exact complete 3 (by decide) (by simp)
            (instruction_draw words cursor inputs buffer hist slot draws bufferMatch fromSlot index fits.1 fits.2 rest source)
    · cases args with
      | nil => simp [readInstr, word] at parsed
      | cons exponent rest =>
        simp [readInstr, word, Prod.mk.injEq] at parsed
        obtain ⟨rfl, rfl⟩ := parsed
        exact complete 2 (by decide) (by simp)
          (instruction_pow words cursor inputs buffer hist slot draws exponent fits rest source)
    · simp [readInstr, word, Prod.mk.injEq] at parsed
      obtain ⟨rfl, rfl⟩ := parsed
      exact complete 1 (by decide) (by simp)
        (instruction_calibration words cursor inputs buffer hist slot draws calibration fields true args source)
    · simp [readInstr, word, Prod.mk.injEq] at parsed
      obtain ⟨rfl, rfl⟩ := parsed
      exact complete 1 (by decide) (by simp)
        (instruction_calibration words cursor inputs buffer hist slot draws calibration fields false args source)

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.instruction_of_decode
