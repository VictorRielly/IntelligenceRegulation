import SlotConstAgreement
import SlotConstEvalRead

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_const_pilot

private def words06 : List (Slice U64) :=
  [Array.to_slice SLOT_06_00]

theorem exact_words_06 (chunks : List (Slice U64))
    (read : readProgram 6#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 6#usize 0 32 = ok (some words06) := by
    simp [readProgram, slot_chunk, slot_06, words06, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words06 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words06
  unfold SLOT_06_00
  decide +kernel

private def words07 : List (Slice U64) :=
  [Array.to_slice SLOT_07_00]

theorem exact_words_07 (chunks : List (Slice U64))
    (read : readProgram 7#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 7#usize 0 32 = ok (some words07) := by
    simp [readProgram, slot_chunk, slot_07, words07, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words07 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words07
  unfold SLOT_07_00
  decide +kernel

private def words08 : List (Slice U64) :=
  [Array.to_slice SLOT_08_00,
   Array.to_slice SLOT_08_01]

theorem exact_words_08 (chunks : List (Slice U64))
    (read : readProgram 8#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 8#usize 0 32 = ok (some words08) := by
    simp [readProgram, slot_chunk, slot_08, words08, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words08 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words08
  unfold SLOT_08_00 SLOT_08_01
  decide +kernel

private def words09 : List (Slice U64) :=
  [Array.to_slice SLOT_09_00,
   Array.to_slice SLOT_09_01]

theorem exact_words_09 (chunks : List (Slice U64))
    (read : readProgram 9#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 9#usize 0 32 = ok (some words09) := by
    simp [readProgram, slot_chunk, slot_09, words09, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words09 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words09
  unfold SLOT_09_00 SLOT_09_01
  decide +kernel

private def words10 : List (Slice U64) :=
  [Array.to_slice SLOT_10_00]

theorem exact_words_10 (chunks : List (Slice U64))
    (read : readProgram 10#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 10#usize 0 32 = ok (some words10) := by
    simp [readProgram, slot_chunk, slot_10, words10, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words10 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words10
  unfold SLOT_10_00
  decide +kernel

private def words11 : List (Slice U64) :=
  [Array.to_slice SLOT_11_00]

theorem exact_words_11 (chunks : List (Slice U64))
    (read : readProgram 11#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 11#usize 0 32 = ok (some words11) := by
    simp [readProgram, slot_chunk, slot_11, words11, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words11 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words11
  unfold SLOT_11_00
  decide +kernel

end SlotVerify.TableBuilder.Native
