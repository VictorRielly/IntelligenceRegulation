import FrontierPathModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierRestore

open ZK60.Exec (le64 Dig)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open private Nodes Records readRestored node sibling from
  ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

def restoreStep (D : Columns) (records : Records) (tree : Nodes)
    (bytes : List UInt8) (position : Nat) : Except String (List UInt8) := do
  let record ← readRestored D records tree position
  .ok (bytes ++ record)

theorem restoreStep_missing (D : Columns) (records : Records) (tree : Nodes)
    (bytes : List UInt8) (position : Nat) (missing : records.get? position = none) :
    restoreStep D records tree bytes position = .error "missing compact column" := by
  unfold restoreStep readRestored
  rw [missing]
  rfl

theorem restoreStep_present (D : Columns) (records : Records) (tree : Nodes)
    (bytes payload : List UInt8) (position : Nat) (found : records.get? position = some payload) :
    restoreStep D records tree bytes position =
      (List.range D.depth).foldlM (pathStep tree position)
        (bytes ++ le64 (UInt64.ofNat position) ++ payload) := by
  rw [path_fold_model]
  unfold restoreStep readRestored
  rw [found]
  simp only [Bind.bind, Except.bind]
  cases path : (List.range D.depth).mapM (fun level => node tree level (sibling (position / 2^level))) with
  | error e => rfl
  | ok values => simp only [pure, Except.pure, List.append_assoc]

theorem append_list_fold (read : Nat → Except String (List UInt8)) (positions : List Nat) (bytes : List UInt8) :
    positions.foldlM (fun acc position => do let record ← read position; .ok (acc ++ record)) bytes =
      (do let records ← positions.mapM read; .ok (bytes ++ records.flatten)) := by
  induction positions generalizing bytes with
  | nil => simp [pure, Except.pure, Bind.bind, Except.bind]
  | cons position positions ih =>
    simp only [List.foldlM_cons, List.mapM_cons]
    cases first : read position with
    | error e => rfl
    | ok record =>
      simp only [Bind.bind, Except.bind]
      simp only [Bind.bind, Except.bind] at ih
      rw [ih]
      cases rest : positions.mapM read with
      | error e => rfl
      | ok records => simp only [pure, Except.pure, List.flatten_cons, List.append_assoc]

theorem restoration_fold (D : Columns) (records : Records) (tree : Nodes) (positions : List Nat) :
    positions.foldlM (restoreStep D records tree) [] =
      (do let restored ← positions.mapM (readRestored D records tree); .ok restored.flatten) := by
  unfold restoreStep
  simpa only [List.nil_append] using append_list_fold (readRestored D records tree) positions []

end SlotVerify.FrontierRestore

#print axioms SlotVerify.FrontierRestore.restoreStep_missing
#print axioms SlotVerify.FrontierRestore.restoreStep_present
#print axioms SlotVerify.FrontierRestore.append_list_fold
#print axioms SlotVerify.FrontierRestore.restoration_fold
