import SlotConstAgreement
import SlotConstEvalRead

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_const_pilot

private def words00 : List (Slice U64) :=
  [Array.to_slice SLOT_00_00]

theorem exact_words_00 (chunks : List (Slice U64))
    (read : readProgram 0#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 0#usize 0 32 = ok (some words00) := by
    simp [readProgram, slot_chunk, slot_00, words00, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words00 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words00
  unfold SLOT_00_00
  decide +kernel

private def words01 : List (Slice U64) :=
  [Array.to_slice SLOT_01_00]

theorem exact_words_01 (chunks : List (Slice U64))
    (read : readProgram 1#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 1#usize 0 32 = ok (some words01) := by
    simp [readProgram, slot_chunk, slot_01, words01, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words01 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words01
  unfold SLOT_01_00
  decide +kernel

private def words02 : List (Slice U64) :=
  [Array.to_slice SLOT_02_00,
   Array.to_slice SLOT_02_01,
   Array.to_slice SLOT_02_02,
   Array.to_slice SLOT_02_03,
   Array.to_slice SLOT_02_04,
   Array.to_slice SLOT_02_05,
   Array.to_slice SLOT_02_06,
   Array.to_slice SLOT_02_07]

theorem exact_words_02 (chunks : List (Slice U64))
    (read : readProgram 2#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 2#usize 0 32 = ok (some words02) := by
    simp [readProgram, slot_chunk, slot_02, words02, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words02 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words02
  unfold SLOT_02_00 SLOT_02_01 SLOT_02_02 SLOT_02_03 SLOT_02_04 SLOT_02_05 SLOT_02_06 SLOT_02_07
  decide +kernel

private def words03 : List (Slice U64) :=
  [Array.to_slice SLOT_03_00,
   Array.to_slice SLOT_03_01,
   Array.to_slice SLOT_03_02]

theorem exact_words_03 (chunks : List (Slice U64))
    (read : readProgram 3#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 3#usize 0 32 = ok (some words03) := by
    simp [readProgram, slot_chunk, slot_03, words03, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words03 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words03
  unfold SLOT_03_00 SLOT_03_01 SLOT_03_02
  decide +kernel

private def words04 : List (Slice U64) :=
  [Array.to_slice SLOT_04_00,
   Array.to_slice SLOT_04_01]

theorem exact_words_04 (chunks : List (Slice U64))
    (read : readProgram 4#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 4#usize 0 32 = ok (some words04) := by
    simp [readProgram, slot_chunk, slot_04, words04, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words04 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words04
  unfold SLOT_04_00 SLOT_04_01
  decide +kernel

private def words05 : List (Slice U64) :=
  [Array.to_slice SLOT_05_00]

theorem exact_words_05 (chunks : List (Slice U64))
    (read : readProgram 5#usize 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  have exactRead : readProgram 5#usize 0 32 = ok (some words05) := by
    simp [readProgram, slot_chunk, slot_05, words05, lift, bind_ok, UScalar.ofNatCore_val_eq]
  have agrees := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (exactRead.symm.trans read)
  have equals : words05 = chunks := by simpa using agrees
  subst chunks
  unfold flatWords words05
  unfold SLOT_05_00
  decide +kernel

end SlotVerify.TableBuilder.Native
