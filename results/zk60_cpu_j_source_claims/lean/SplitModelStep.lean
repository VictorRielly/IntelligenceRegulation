import ZK60Formal.Lib.SegmentRun.JTowerSound.DySplit

set_option autoImplicit false
set_option maxHeartbeats 100000

namespace ClaimSource

open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (TermJ eqW)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open private termOf boundedTz splitDyadic from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

def chunkExponent (packed remaining logical physical : Nat) : Nat :=
  min packed (min remaining.log2 (min (boundedTz packed logical) (boundedTz packed physical)))

def partTerm (layout : SourceLayout) (physical log i c : Nat) (scale : Fp2) (point : Option (List Fp2)) : TermJ :=
  match point with
  | none => termOf layout physical c scale none
  | some coords =>
    termOf layout physical c (scale.mul (eqW (coords.take (log - c)) (i >>> c))) (some (coords.drop (log - c)))

theorem split_model_step (layout : SourceLayout) (offset log : Nat) (coefficient : Fp2)
    (point : Option (List Fp2)) (fuel i : Nat) (live : i < 2 ^ log) :
    let chunk := chunkExponent layout.packedLog (2 ^ log - i) i (offset + i)
    splitDyadic layout offset log coefficient point (fuel + 1) i =
      partTerm layout (offset + i) log i chunk coefficient point ::
        splitDyadic layout offset log coefficient point fuel (i + 2 ^ chunk) := by
  rw [splitDyadic, ite_eq_left live]
  cases point <;> rfl

theorem split_model_done (layout : SourceLayout) (offset log : Nat) (coefficient : Fp2)
    (point : Option (List Fp2)) (fuel i : Nat) (done : 2 ^ log ≤ i) :
    splitDyadic layout offset log coefficient point fuel i = [] := by
  cases fuel with
  | zero => rfl
  | succ fuel => rw [splitDyadic, ite_eq_right (Nat.not_lt.mpr done)]

end ClaimSource

#print axioms ClaimSource.split_model_step
#print axioms ClaimSource.split_model_done
