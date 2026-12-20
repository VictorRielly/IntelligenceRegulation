import FrontierLevelsLoop
import FrontierRestoreModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierRestore

open ZK60.Exec (Dig)
open private Nodes node sibling from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

def pathStep (tree : Nodes) (position : Nat) (bytes : List UInt8) (level : Nat) : Except String (List UInt8) := do
  let digest ← node tree level (sibling (position / 2^level))
  .ok (bytes ++ digest.toList)

theorem append_digest_fold (read : Nat → Except String Dig) (levels : List Nat) (bytes : List UInt8) :
    levels.foldlM (fun acc level => do let digest ← read level; .ok (acc ++ digest.toList)) bytes =
      (do let path ← levels.mapM read; .ok (bytes ++ path.flatMap (fun d => d.toList))) := by
  induction levels generalizing bytes with
  | nil => simp [pure, Except.pure, Bind.bind, Except.bind]
  | cons level levels ih =>
    simp only [List.foldlM_cons, List.mapM_cons]
    cases first : read level with
    | error e => rfl
    | ok digest =>
      simp only [Bind.bind, Except.bind]
      simp only [Bind.bind, Except.bind] at ih
      rw [ih]
      cases rest : levels.mapM read with
      | error e => rfl
      | ok path =>
        simp only [pure, Except.pure, List.flatMap_cons, List.append_assoc]

theorem path_fold_model (tree : Nodes) (position depth : Nat) (bytes : List UInt8) :
    (List.range depth).foldlM (pathStep tree position) bytes =
      (do let path ← (List.range depth).mapM (fun level => node tree level (sibling (position / 2^level)))
          .ok (bytes ++ path.flatMap (fun d => d.toList))) :=
  append_digest_fold (fun level => node tree level (sibling (position / 2^level))) (List.range depth) bytes

end SlotVerify.FrontierRestore

#print axioms SlotVerify.FrontierRestore.append_digest_fold
#print axioms SlotVerify.FrontierRestore.path_fold_model
