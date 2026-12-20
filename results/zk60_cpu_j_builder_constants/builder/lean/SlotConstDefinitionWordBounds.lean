import SlotConstDefinitionWordPart0
import SlotConstDefinitionWordPart1
import SlotConstDefinitionWordPart2
import SlotConstDefinitionWordPart3

set_option autoImplicit false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result

private theorem shippedWords_check (ordinal : Usize) (scheduled : ordinal.val < 23)
    (chunks : List (Slice U64)) (read : readProgram ordinal 0 32 = ok (some chunks)) :
    (flatWords chunks).all (fun value => decide (value < 2 ^ 32)) = true ∧
      (flatWords chunks).length ≤ 32 * 128 := by
  interval_cases h : ordinal.val
  · have ordinalEq : ordinal = 0#usize := UScalar.eq_of_val_eq h
    exact exact_words_00 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 1#usize := UScalar.eq_of_val_eq h
    exact exact_words_01 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 2#usize := UScalar.eq_of_val_eq h
    exact exact_words_02 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 3#usize := UScalar.eq_of_val_eq h
    exact exact_words_03 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 4#usize := UScalar.eq_of_val_eq h
    exact exact_words_04 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 5#usize := UScalar.eq_of_val_eq h
    exact exact_words_05 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 6#usize := UScalar.eq_of_val_eq h
    exact exact_words_06 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 7#usize := UScalar.eq_of_val_eq h
    exact exact_words_07 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 8#usize := UScalar.eq_of_val_eq h
    exact exact_words_08 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 9#usize := UScalar.eq_of_val_eq h
    exact exact_words_09 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 10#usize := UScalar.eq_of_val_eq h
    exact exact_words_10 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 11#usize := UScalar.eq_of_val_eq h
    exact exact_words_11 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 12#usize := UScalar.eq_of_val_eq h
    exact exact_words_12 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 13#usize := UScalar.eq_of_val_eq h
    exact exact_words_13 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 14#usize := UScalar.eq_of_val_eq h
    exact exact_words_14 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 15#usize := UScalar.eq_of_val_eq h
    exact exact_words_15 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 16#usize := UScalar.eq_of_val_eq h
    exact exact_words_16 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 17#usize := UScalar.eq_of_val_eq h
    exact exact_words_17 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 18#usize := UScalar.eq_of_val_eq h
    exact exact_words_18 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 19#usize := UScalar.eq_of_val_eq h
    exact exact_words_19 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 20#usize := UScalar.eq_of_val_eq h
    exact exact_words_20 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 21#usize := UScalar.eq_of_val_eq h
    exact exact_words_21 chunks (ordinalEq ▸ read)
  · have ordinalEq : ordinal = 22#usize := UScalar.eq_of_val_eq h
    exact exact_words_22 chunks (ordinalEq ▸ read)

/-- Every word in the shipped structural program fits a native index on
both supported word widths. The result is on the exact Rust chunk getter. -/
theorem shippedWords_fit (ordinal : Usize) (scheduled : ordinal.val < 23)
    (chunks : List (Slice U64)) (read : readProgram ordinal 0 32 = ok (some chunks)) :
    ∀ value ∈ flatWords chunks, value ≤ Usize.max := by
  intro value member
  have below : value < 2 ^ 32 := of_decide_eq_true
    ((List.all_eq_true.mp (shippedWords_check ordinal scheduled chunks read).1) value member)
  rw [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega

theorem shippedWords_length (ordinal : Usize) (scheduled : ordinal.val < 23)
    (chunks : List (Slice U64)) (read : readProgram ordinal 0 32 = ok (some chunks)) :
    (chunks.flatMap (·.val)).length ≤ Usize.max := by
  have width := (shippedWords_check ordinal scheduled chunks read).2
  have flattened : (chunks.flatMap (·.val)).length = (flatWords chunks).length := by
    induction chunks <;> simp [flatWords, *]
  rw [flattened]
  have limit : 32 * 128 ≤ Usize.max := by scalar_tac
  exact width.trans limit

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.shippedWords_fit
#print axioms SlotVerify.TableBuilder.Native.shippedWords_length
