import ZK60Formal.ThirdParty.FlashProve.Code.Half
import Mathlib.Tactic.Ring

namespace Sol.B6aFoldSoundness

open Code Prob

variable {E R : Type} [Field E]

def affineFold {I : Type} (left right : R → I → E) (challenge : E) : R → I → E :=
  fun row => left row + challenge • (right row - left row)

theorem half_radius (length width : Nat) (positive : 0 < width) (fits : width ≤ length) :
    2 * ((length - width) / 2) + (width - 1) + 1 ≤ length ∧
      2 * ((length - width) / 2) < length - (width - 1) := by
  omega

/-- The actual fold uses endpoints at `0` and `1`. Both endpoints
agree on a set exactly when the first endpoint and the difference do. -/
theorem endpoints_iff_difference {I : Type} [Fintype I] (code : Submodule E (I → E))
    (S : Finset I) (left right : R → I → E) :
    ((∀ row, left row ∈ agreeOn code S) ∧ ∀ row, right row ∈ agreeOn code S) ↔
      ((∀ row, left row ∈ agreeOn code S) ∧ ∀ row, right row - left row ∈ agreeOn code S) := by
  constructor
  · rintro ⟨hLeft, hRight⟩
    exact ⟨hLeft, fun row => (agreeOn code S).sub_mem (hRight row) (hLeft row)⟩
  · rintro ⟨hLeft, hDifference⟩
    refine ⟨hLeft, fun row => ?_⟩
    have together := (agreeOn code S).add_mem (hDifference row) (hLeft row)
    simpa only [sub_add_cancel] using together

/-- At the unique-decoding radius, the interleaved native affine fold has
at most N exceptional extension-field challenges. The number of rows and
the actual positions of the distinct evaluation points are unrestricted. -/
theorem exceptional_affine_folds {length width : Nat} (points : Fin length ↪ E)
    [Finite E] [Finite R] (positive : 0 < width) (fits : width ≤ length) (left right : R → Fin length → E) :
    let code := rsCode points (width - 1)
    let radius := (length - width) / 2
    cnt (fun r : E => ∃ S : Finset (Fin length), length ≤ S.card + radius ∧
      (∀ row, affineFold left right r row ∈ agreeOn code S) ∧
      ¬ ((∀ row, left row ∈ agreeOn code S) ∧ ∀ row, right row ∈ agreeOn code S)) ≤ length := by
  let code := rsCode points (width - 1)
  let radius := (length - width) / 2
  have bound : 2 * radius + (width - 1) + 1 ≤ Fintype.card (Fin length) := by
    simpa [radius] using (half_radius length width positive fits).1
  have lines := mca_rsCode points bound R left (fun row => right row - left row)
  rw [Fintype.card_fin] at lines
  dsimp only
  apply le_trans (cnt_mono ?_) lines
  intro r bad
  obtain ⟨S, large, folded, fails⟩ := bad
  exact ⟨S, by simpa using large, folded,
    fun both => fails ((endpoints_iff_difference code S left right).mpr both)⟩

theorem unique_successor {length width : Nat} (points : Fin length ↪ E)
    (positive : 0 < width) (fits : width ≤ length)
    (word candidate other : Fin length → E) (S T : Finset (Fin length))
    (hc : candidate ∈ rsCode points (width - 1)) (ho : other ∈ rsCode points (width - 1))
    (sizeS : length ≤ S.card + (length - width) / 2) (sizeT : length ≤ T.card + (length - width) / 2)
    (sameS : ∀ i ∈ S, word i = candidate i) (sameT : ∀ i ∈ T, word i = other i) : candidate = other := by
  have strict : 2 * ((length - width) / 2) < Fintype.card (Fin length) - (width - 1) := by
    simpa using (half_radius length width positive fits).2
  exact (minDist_rsCode points (width - 1)).decode_unique strict hc ho
    (by simpa using sizeS) (by simpa using sizeT) sameS sameT

def determinant (a b : E × E) : E := a.1 * b.2 - a.2 * b.1

/-- Two source claims with independent row and column weights on a minor
cannot be represented by a single native row combination. BAT keeps the
two coefficient rows in W and checks their combined claim. -/
theorem mixed_columns_need_two_folds (a b u v x y : E × E)
    (independentRows : determinant a b ≠ 0) (independentColumns : determinant u v ≠ 0) :
    ¬ ((a.1 * u.1 + b.1 * v.1 = x.1 * y.1) ∧ (a.1 * u.2 + b.1 * v.2 = x.1 * y.2) ∧
       (a.2 * u.1 + b.2 * v.1 = x.2 * y.1) ∧ (a.2 * u.2 + b.2 * v.2 = x.2 * y.2)) := by
  rintro ⟨e11, e12, e21, e22⟩
  apply mul_ne_zero independentRows independentColumns
  calc
    determinant a b * determinant u v =
        (a.1 * u.1 + b.1 * v.1) * (a.2 * u.2 + b.2 * v.2) -
          (a.1 * u.2 + b.1 * v.2) * (a.2 * u.1 + b.2 * v.1) := by
      unfold determinant
      ring
    _ = 0 := by rw [e11, e12, e21, e22]; ring

#print axioms half_radius
#print axioms endpoints_iff_difference
#print axioms exceptional_affine_folds
#print axioms unique_successor
#print axioms mixed_columns_need_two_folds

end Sol.B6aFoldSoundness
