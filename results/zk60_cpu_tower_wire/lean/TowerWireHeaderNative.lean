import TowerWireHeaderFacts
import TowerWireMany
import TowerWireGeometry

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes)
open ZK60.B6b.TowerExec

theorem positions_refines (shape : tower_read.Columns) (supported : shape.depth.val ≤ 30)
    (wire : Slice U8) :
    ∃ out, tower_read.many indexReader ⟨shape.depth⟩ wire shape.count = ok out ∧
      readView (fun values : alloc.vec.Vec Usize => values.val.map UScalar.val) out =
        rdMany (rdIndex (colsOf shape)) shape.count.val (toExecBytes wire.val) := by
  apply many_refines indexReader ⟨shape.depth⟩ UScalar.val (rdIndex (colsOf shape))
  intro bytes
  exact index_refines bytes shape.depth supported shape.count.val shape.rows.val

theorem positions_run_facts (shape : tower_read.Columns) (supported : shape.depth.val ≤ 30)
    (wire : Slice U8) (positions : alloc.vec.Vec Usize) (rest : Slice U8)
    (ran : tower_read.many indexReader ⟨shape.depth⟩ wire shape.count = ok (.Ok (positions, rest))) :
    positions.val.length = shape.count.val ∧
      ∀ value ∈ positions.val, value.val < 2 ^ shape.depth.val := by
  obtain ⟨out, run, same⟩ := positions_refines shape supported wire
  have outEq : out = .Ok (positions, rest) := Result.ok_injective (run.symm.trans ran)
  subst out
  have facts := index_header_facts (colsOf shape) (toExecBytes wire.val) (toExecBytes rest.val)
    (positions.val.map UScalar.val) same.symm
  refine ⟨?_, ?_⟩
  · simpa only [List.length_map, colsOf] using facts.1
  · intro value member
    exact facts.2 value.val (List.mem_map_of_mem member)

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.positions_refines
#print axioms SlotVerify.TowerWire.positions_run_facts
