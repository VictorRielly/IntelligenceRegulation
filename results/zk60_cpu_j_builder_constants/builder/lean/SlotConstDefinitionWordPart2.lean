import SlotConstAgreement
import SlotConstEvalRead

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_const_pilot

private def words12 : List (Slice U64) :=
  [Array.to_slice SLOT_12_00]

theorem exact_words_12 (chunks : List (Slice U64))
    (read : readProgram 12#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 12#usize 0 32 = ok (some words12) := by
    simp [readProgram, slot_chunk, slot_12, words12, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words12 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words12
  unfold SLOT_12_00
  decide +kernel

private def words13 : List (Slice U64) :=
  [Array.to_slice SLOT_13_00]

theorem exact_words_13 (chunks : List (Slice U64))
    (read : readProgram 13#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 13#usize 0 32 = ok (some words13) := by
    simp [readProgram, slot_chunk, slot_13, words13, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words13 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words13
  unfold SLOT_13_00
  decide +kernel

private def words14 : List (Slice U64) :=
  [Array.to_slice SLOT_14_00,
   Array.to_slice SLOT_14_01,
   Array.to_slice SLOT_14_02,
   Array.to_slice SLOT_14_03,
   Array.to_slice SLOT_14_04,
   Array.to_slice SLOT_14_05,
   Array.to_slice SLOT_14_06,
   Array.to_slice SLOT_14_07,
   Array.to_slice SLOT_14_08,
   Array.to_slice SLOT_14_09,
   Array.to_slice SLOT_14_10,
   Array.to_slice SLOT_14_11,
   Array.to_slice SLOT_14_12,
   Array.to_slice SLOT_14_13,
   Array.to_slice SLOT_14_14,
   Array.to_slice SLOT_14_15,
   Array.to_slice SLOT_14_16,
   Array.to_slice SLOT_14_17,
   Array.to_slice SLOT_14_18,
   Array.to_slice SLOT_14_19,
   Array.to_slice SLOT_14_20,
   Array.to_slice SLOT_14_21]

theorem exact_words_14 (chunks : List (Slice U64))
    (read : readProgram 14#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 14#usize 0 32 = ok (some words14) := by
    simp [readProgram, slot_chunk, slot_14, words14, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words14 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words14
  unfold SLOT_14_00 SLOT_14_01 SLOT_14_02 SLOT_14_03 SLOT_14_04 SLOT_14_05 SLOT_14_06 SLOT_14_07 SLOT_14_08 SLOT_14_09 SLOT_14_10 SLOT_14_11 SLOT_14_12 SLOT_14_13 SLOT_14_14 SLOT_14_15 SLOT_14_16 SLOT_14_17 SLOT_14_18 SLOT_14_19 SLOT_14_20 SLOT_14_21
  decide +kernel

private def words15 : List (Slice U64) :=
  [Array.to_slice SLOT_15_00,
   Array.to_slice SLOT_15_01,
   Array.to_slice SLOT_15_02,
   Array.to_slice SLOT_15_03,
   Array.to_slice SLOT_15_04,
   Array.to_slice SLOT_15_05,
   Array.to_slice SLOT_15_06,
   Array.to_slice SLOT_15_07,
   Array.to_slice SLOT_15_08]

theorem exact_words_15 (chunks : List (Slice U64))
    (read : readProgram 15#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 15#usize 0 32 = ok (some words15) := by
    simp [readProgram, slot_chunk, slot_15, words15, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words15 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words15
  unfold SLOT_15_00 SLOT_15_01 SLOT_15_02 SLOT_15_03 SLOT_15_04 SLOT_15_05 SLOT_15_06 SLOT_15_07 SLOT_15_08
  decide +kernel

private def words16 : List (Slice U64) :=
  [Array.to_slice SLOT_16_00,
   Array.to_slice SLOT_16_01,
   Array.to_slice SLOT_16_02,
   Array.to_slice SLOT_16_03,
   Array.to_slice SLOT_16_04,
   Array.to_slice SLOT_16_05,
   Array.to_slice SLOT_16_06,
   Array.to_slice SLOT_16_07]

theorem exact_words_16 (chunks : List (Slice U64))
    (read : readProgram 16#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 16#usize 0 32 = ok (some words16) := by
    simp [readProgram, slot_chunk, slot_16, words16, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words16 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words16
  unfold SLOT_16_00 SLOT_16_01 SLOT_16_02 SLOT_16_03 SLOT_16_04 SLOT_16_05 SLOT_16_06 SLOT_16_07
  decide +kernel

private def words17 : List (Slice U64) :=
  [Array.to_slice SLOT_17_00,
   Array.to_slice SLOT_17_01,
   Array.to_slice SLOT_17_02,
   Array.to_slice SLOT_17_03,
   Array.to_slice SLOT_17_04,
   Array.to_slice SLOT_17_05,
   Array.to_slice SLOT_17_06,
   Array.to_slice SLOT_17_07,
   Array.to_slice SLOT_17_08,
   Array.to_slice SLOT_17_09,
   Array.to_slice SLOT_17_10]

theorem exact_words_17 (chunks : List (Slice U64))
    (read : readProgram 17#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 17#usize 0 32 = ok (some words17) := by
    simp [readProgram, slot_chunk, slot_17, words17, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words17 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words17
  unfold SLOT_17_00 SLOT_17_01 SLOT_17_02 SLOT_17_03 SLOT_17_04 SLOT_17_05 SLOT_17_06 SLOT_17_07 SLOT_17_08 SLOT_17_09 SLOT_17_10
  decide +kernel

end SlotVerify.TableBuilder.Native
