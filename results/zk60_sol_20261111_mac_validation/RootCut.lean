import ZK60Formal.BlockLookBase

set_option autoImplicit false

namespace ZK60.Sol.RootCut

open ZK60
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Block.Join.W16.Look

/-- The bytes in a fixed prover's next question, reconstructed from a log
prefix. This does not inspect the prover's final output and is therefore
usable for an interior block of a complete run. -/
def nextAbs {I O α : Type} (absOf : I → Option (List UInt8))
    (A : OC I O α) (prefix : List (I × O)) : Option (List UInt8) :=
  match ocNext A prefix with
  | some (.inl question) => absOf question
  | _ => none

/-- An actually absorbed root is determined by its cut alone, for a fixed
oracle computation of any output type. The absorption premise is explicit;
there is no fallback to an unrelated final block root. -/
theorem nextAbs_cutAt {I O α : Type} (absOf : I → Option (List UInt8))
    (A : OC I O α) (G : I → O) (root : List UInt8)
    (habs : ∃ event ∈ (A.runLog G).2, absOf event.1 = some root) :
    nextAbs absOf A (cutAt absOf root (A.runLog G).2) = some root := by
  set log := (A.runLog G).2 with hlog
  have hlt : log.findIdx (isAbsAt absOf root) < log.length := by
    obtain ⟨event, he, ha⟩ := habs
    exact List.findIdx_lt_length_of_exists ⟨event, he, by simp [isAbsAt, ha]⟩
  have hsplit : log = log.take (log.findIdx (isAbsAt absOf root)) ++
      log.drop (log.findIdx (isAbsAt absOf root)) := (List.take_append_drop _ _).symm
  have hn := ocNext_runLog G A _ _ hsplit
  unfold nextAbs cutAt
  rw [hn, List.drop_eq_getElem_cons hlt]
  have hp : isAbsAt absOf root (log[log.findIdx (isAbsAt absOf root)]'hlt) = true :=
    List.findIdx_getElem (w := hlt)
  exact of_decide_eq_true hp

#print axioms nextAbs_cutAt

end ZK60.Sol.RootCut
