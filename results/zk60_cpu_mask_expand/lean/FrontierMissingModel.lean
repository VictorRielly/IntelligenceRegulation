import FrontierPositionModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPositions

open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (sibling_eq_xor)
open private missingSiblings sibling from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

def missingStep (selected : List Nat) (front : List Nat) (i : Nat) : List Nat :=
  if selected.contains (i ^^^ 1) then front else front ++ [i ^^^ 1]

theorem missing_fold (selected xs front : List Nat) :
    xs.foldl (missingStep selected) front =
      front ++ ((xs.filter (fun i => !(selected.contains (i ^^^ 1)))).map (fun i => i ^^^ 1)) := by
  induction xs generalizing front with
  | nil => simp
  | cons i xs ih =>
    by_cases found : i ^^^ 1 ∈ selected <;>
      simp [missingStep, List.foldl_cons, List.filter_cons, found, ih, List.append_assoc]

theorem missing_model (selected : List Nat) :
    modelMissing selected = selected.foldl (missingStep selected) [] := by
  rw [missing_fold]
  simp only [List.nil_append, modelMissing, missingSiblings, sibling_eq_xor]
  apply List.map_congr_left
  intro i _
  exact sibling_eq_xor i

end SlotVerify.FrontierPositions

#print axioms SlotVerify.FrontierPositions.missing_fold
#print axioms SlotVerify.FrontierPositions.missing_model
