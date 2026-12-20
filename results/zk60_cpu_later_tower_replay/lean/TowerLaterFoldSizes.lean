import TowerLaterFold
import TowerLaterPairModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 125000
set_option maxRecDepth 128

namespace TowerLater

open ZK60.Exec (Dig HIn Tr Fp2)
open ZK60.B6b.TowerExec (Shp advance foldRounds shrink padded)

private theorem shrink_count (words : List Fp2) (x : Fp2) :
    (shrink words x).length = words.length / 2 := by
  simp only [shrink, List.length_zipWith, List.length_take, List.length_drop]
  omega

theorem folded_sizes (H : HIn → Dig) (rounds : List (Fp2 × Fp2)) (point : List Fp2)
    (target : Fp2) (t : Tr) (words : List Fp2) (out : List Fp2 × Fp2 × Tr × List Fp2)
    (ok : foldRounds H rounds point target t words = some out) :
    out.1.length = point.length + rounds.length ∧ out.2.2.2.length = words.length / (2 ^ rounds.length) := by
  induction rounds generalizing point target t words out with
  | nil =>
    have equal : (point, target, t, words) = out := Option.some.inj ok
    rw [← equal]
    simp
  | cons round tail ih =>
    rw [foldRounds] at ok
    cases ran : advance H round target t with
    | none => simp [ran] at ok
    | some got =>
      obtain ⟨x, aim, next⟩ := got
      rw [ran] at ok
      obtain ⟨points, cells⟩ := ih (point ++ [x]) aim next (shrink words x) out ok
      rw [shrink_count, Nat.div_div_eq_div_mul] at cells
      refine ⟨?_, ?_⟩
      · simpa [points, Nat.add_assoc, Nat.add_comm 1]
      · simpa only [List.length_cons, pow_succ, Nat.mul_comm (2 : Nat)] using cells

theorem padded_count (s : Shp) (words : List Fp2)
    (size : words.length = s.rows * s.width) (rows : s.rows ≤ 2 ^ s.rowVars) :
    (padded s words).length = 2 ^ s.rowVars * s.width := by
  have fits := Nat.mul_le_mul_right s.width rows
  simp only [padded, List.length_append, List.length_replicate, size]
  omega

theorem installed_folded_sizes (H : HIn → Dig) (s : Shp) (rounds : List (Fp2 × Fp2))
    (target : Fp2) (t : Tr) (words : List Fp2) (out : List Fp2 × Fp2 × Tr × List Fp2)
    (roundCount : rounds.length = s.rowVars)
    (size : words.length = s.rows * s.width) (rows : s.rows ≤ 2 ^ s.rowVars)
    (ok : foldRounds H rounds [] target t (padded s words) = some out) :
    out.1.length = s.rowVars ∧ out.2.2.2.length = s.width := by
  obtain ⟨points, cells⟩ := folded_sizes H rounds [] target t (padded s words) out ok
  rw [roundCount, padded_count s words size rows, Nat.mul_div_cancel_left] at cells
  · simpa only [List.length_nil, Nat.zero_add, roundCount] using And.intro points cells
  · exact pow_pos (by decide : 0 < (2 : Nat)) _

#print axioms folded_sizes
#print axioms installed_folded_sizes

end TowerLater
