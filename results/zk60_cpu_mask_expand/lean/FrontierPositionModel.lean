import SlotIrEval.Loop
import ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPositions

open private insertPosition sortedUnique missingSiblings sibling
  from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

def modelInsert (key : Nat) (positions : List Nat) : List Nat := insertPosition key positions
def modelSelected (positions : List Nat) : List Nat := sortedUnique positions
def modelMissing (positions : List Nat) : List Nat := missingSiblings positions

def insertStep (key : Nat) (state : List Nat × Bool) (current : Nat) : List Nat × Bool :=
  if state.2 then (state.1 ++ [current], true)
  else if key < current then (state.1 ++ [key, current], true)
  else if key = current then (state.1 ++ [current], true)
  else (state.1 ++ [current], false)

def finishInsert (key : Nat) (state : List Nat × Bool) : List Nat :=
  if state.2 then state.1 else state.1 ++ [key]

theorem insert_fold (key : Nat) (positions : List Nat) (front : List Nat) (inserted : Bool) :
    finishInsert key (positions.foldl (insertStep key) (front, inserted)) =
      front ++ (if inserted then positions else modelInsert key positions) := by
  induction positions generalizing front inserted with
  | nil => cases inserted <;> simp [finishInsert, modelInsert, insertPosition]
  | cons x xs ih =>
    cases inserted with
    | true => simp [insertStep, List.foldl_cons, ih, List.append_assoc]
    | false =>
      by_cases smaller : key < x
      · simp [insertStep, List.foldl_cons, ih, modelInsert, insertPosition, smaller, List.append_assoc]
      · by_cases same : key = x
        · subst x
          simp [insertStep, List.foldl_cons, ih, modelInsert, insertPosition, List.append_assoc]
        · simp [insertStep, List.foldl_cons, ih, modelInsert, insertPosition, smaller, same, List.append_assoc]

theorem insert_length (key : Nat) (positions : List Nat) :
    (modelInsert key positions).length ≤ positions.length + 1 := by
  unfold modelInsert
  induction positions with
  | nil => simp [insertPosition]
  | cons x xs ih =>
    simp only [insertPosition]
    split_ifs <;> simp_all only [List.length_cons] <;> omega

theorem selected_fold (positions : List Nat) :
    modelSelected positions = positions.foldl (fun acc key => modelInsert key acc) [] := rfl

end SlotVerify.FrontierPositions

#print axioms SlotVerify.FrontierPositions.insert_fold
#print axioms SlotVerify.FrontierPositions.insert_length
#print axioms SlotVerify.FrontierPositions.selected_fold
