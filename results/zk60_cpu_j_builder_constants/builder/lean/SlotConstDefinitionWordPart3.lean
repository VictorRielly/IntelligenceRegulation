import SlotConstAgreement
import SlotConstEvalRead

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_const_pilot

private def words18 : List (Slice U64) :=
  [Array.to_slice SLOT_18_00,
   Array.to_slice SLOT_18_01,
   Array.to_slice SLOT_18_02,
   Array.to_slice SLOT_18_03,
   Array.to_slice SLOT_18_04,
   Array.to_slice SLOT_18_05,
   Array.to_slice SLOT_18_06,
   Array.to_slice SLOT_18_07,
   Array.to_slice SLOT_18_08,
   Array.to_slice SLOT_18_09,
   Array.to_slice SLOT_18_10,
   Array.to_slice SLOT_18_11]

theorem exact_words_18 (chunks : List (Slice U64))
    (read : readProgram 18#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 18#usize 0 32 = ok (some words18) := by
    simp [readProgram, slot_chunk, slot_18, words18, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words18 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words18
  unfold SLOT_18_00 SLOT_18_01 SLOT_18_02 SLOT_18_03 SLOT_18_04 SLOT_18_05 SLOT_18_06 SLOT_18_07 SLOT_18_08 SLOT_18_09 SLOT_18_10 SLOT_18_11
  decide +kernel

private def words19 : List (Slice U64) :=
  [Array.to_slice SLOT_19_00,
   Array.to_slice SLOT_19_01,
   Array.to_slice SLOT_19_02,
   Array.to_slice SLOT_19_03,
   Array.to_slice SLOT_19_04,
   Array.to_slice SLOT_19_05,
   Array.to_slice SLOT_19_06,
   Array.to_slice SLOT_19_07,
   Array.to_slice SLOT_19_08,
   Array.to_slice SLOT_19_09,
   Array.to_slice SLOT_19_10,
   Array.to_slice SLOT_19_11,
   Array.to_slice SLOT_19_12,
   Array.to_slice SLOT_19_13,
   Array.to_slice SLOT_19_14,
   Array.to_slice SLOT_19_15,
   Array.to_slice SLOT_19_16,
   Array.to_slice SLOT_19_17]

theorem exact_words_19 (chunks : List (Slice U64))
    (read : readProgram 19#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 19#usize 0 32 = ok (some words19) := by
    simp [readProgram, slot_chunk, slot_19, words19, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words19 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words19
  unfold SLOT_19_00 SLOT_19_01 SLOT_19_02 SLOT_19_03 SLOT_19_04 SLOT_19_05 SLOT_19_06 SLOT_19_07 SLOT_19_08 SLOT_19_09 SLOT_19_10 SLOT_19_11 SLOT_19_12 SLOT_19_13 SLOT_19_14 SLOT_19_15 SLOT_19_16 SLOT_19_17
  decide +kernel

private def words20 : List (Slice U64) :=
  [Array.to_slice SLOT_20_00]

theorem exact_words_20 (chunks : List (Slice U64))
    (read : readProgram 20#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 20#usize 0 32 = ok (some words20) := by
    simp [readProgram, slot_chunk, slot_20, words20, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words20 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words20
  unfold SLOT_20_00
  decide +kernel

private def words21 : List (Slice U64) :=
  [Array.to_slice SLOT_21_00,
   Array.to_slice SLOT_21_01]

theorem exact_words_21 (chunks : List (Slice U64))
    (read : readProgram 21#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 21#usize 0 32 = ok (some words21) := by
    simp [readProgram, slot_chunk, slot_21, words21, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words21 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words21
  unfold SLOT_21_00 SLOT_21_01
  decide +kernel

private def words22 : List (Slice U64) :=
  [Array.to_slice SLOT_22_00,
   Array.to_slice SLOT_22_01]

theorem exact_words_22 (chunks : List (Slice U64))
    (read : readProgram 22#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 22#usize 0 32 = ok (some words22) := by
    simp [readProgram, slot_chunk, slot_22, words22, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words22 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words22
  unfold SLOT_22_00 SLOT_22_01
  decide +kernel

end SlotVerify.TableBuilder.Native
