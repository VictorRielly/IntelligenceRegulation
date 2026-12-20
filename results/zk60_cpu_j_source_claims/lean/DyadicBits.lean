import Aeneas
import ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

set_option autoImplicit false

namespace ClaimSource

open ZK60.Exec (Fp2)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open private boundedTz splitDyadic from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

private theorem boundedTz_zero (cap : Nat) : boundedTz cap 0 = cap := by
  induction cap with
  | zero => rfl
  | succ cap ih => simp [boundedTz, ih, Nat.add_comm]

/-- A known first set bit determines the model's capped trailing zero count. -/
private theorem boundedTz_of_first_bit (cap n first : Nat)
    (before : ∀ i, i < first → n.testBit i = false) (atFirst : n.testBit first = true) :
    boundedTz cap n = min cap first := by
  induction cap generalizing n first with
  | zero => rfl
  | succ cap ih =>
    cases first with
    | zero =>
      have odd := Nat.mod_two_eq_one_iff_testBit_zero.mpr atFirst
      simp [boundedTz, odd]
    | succ first =>
      have even := Nat.mod_two_eq_zero_iff_testBit_zero.mpr (before 0 (by omega))
      have lower : ∀ i, i < first → (n / 2).testBit i = false := by
        intro i hi
        rw [Nat.testBit_div_two]
        apply before
        omega
      have atReduced : (n / 2).testBit first = true := by
        rw [Nat.testBit_div_two]
        exact atFirst
      rw [boundedTz, ite_eq_left even, ih _ _ lower atReduced]
      omega

/-- Native count-trailing-zeros and the capped count in `splitDyadic`. -/
theorem boundedTz_eq_ctz {width : Nat} (word : BitVec width) (cap : Nat) (fit : cap ≤ width) :
    boundedTz cap word.toNat = min cap word.ctz.toNat := by
  by_cases h : word = 0#width
  · subst word
    have reversed : (0#width).reverse = 0#width := BitVec.reverse_eq_zero_iff.mpr rfl
    have count : (0#width).reverse.clz = (width : BitVec width) := BitVec.clz_eq_iff_eq_zero.mpr reversed
    rw [BitVec.toNat_zero, boundedTz_zero, BitVec.ctz, count]
    simpa using (Nat.min_eq_left fit).symm
  · exact boundedTz_of_first_bit cap word.toNat word.ctz.toNat
      (fun i hi => BitVec.getLsbD_false_of_lt_ctz (x := word) hi)
      (BitVec.getLsbD_true_ctz_of_ne_zero h)

/-- `BITS - leading_zeros - 1` at a positive remaining cube length. -/
theorem remaining_log_eq_log2 {width : Nat} (word : BitVec width)
    (positive : 0 < word.toNat) :
    width - Aeneas.Std.BitVec.leadingZeros word - 1 = word.toNat.log2 := by
  have nonzero : word ≠ 0#width := by
    intro zero
    simp [zero] at positive
  have lower := ((Nat.log2_eq_iff (n := word.toNat) (k := word.toNat.log2) (by omega)).mp rfl).1
  have bits : word.toNat.log2 < width := by
    by_contra! overflow
    have large := (Nat.pow_le_pow_right (by decide : 0 < 2) overflow).trans lower
    exact (Nat.not_lt_of_ge large) word.isLt
  have zeroWord : word ≠ (0 : BitVec width) := by simpa using nonzero
  simp only [Aeneas.Std.BitVec.leadingZeros, zeroWord, ↓reduceIte, ← Nat.log2_eq_log_two]
  omega

/-- The splitter emits at most one physical term per unit of remaining fuel. -/
theorem split_length_le (layout : SourceLayout) (offset log : Nat) (coefficient : Fp2)
    (point : Option (List Fp2)) : ∀ (fuel start : Nat),
    (splitDyadic layout offset log coefficient point fuel start).length ≤ fuel
  | 0, _ => by simp [splitDyadic]
  | fuel + 1, start => by
    rw [splitDyadic]
    split
    · cases point <;> simp only [List.length_cons] <;>
        apply Nat.succ_le_succ <;> apply split_length_le
    · simp

end ClaimSource
