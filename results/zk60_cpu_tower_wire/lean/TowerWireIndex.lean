import TowerWireReadBase
import FrontierPositionNative

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes)
open ZK60.B6b.TowerExec
open private rdPosition from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem observe_toOption {A B : Type} (f : A → B)
    (result : core.result.Result A frontier_read.Refusal) :
    observe f result = (FrontierRead.observe f result).toOption := by
  cases result <;> rfl

theorem position_model_eq (count rows depth : Nat) (wire : List UInt8) :
    (rdPosition ⟨count, rows, depth⟩ wire).toOption =
      rdIndex ⟨count, rows, depth⟩ wire := by
  rw [FrontierPositionRead.position_model]
  by_cases present : 8 ≤ wire.length
  · by_cases outside : 2 ^ depth ≤ ZK60.Exec.leNat (wire.take 8)
    · have notInside : ¬ ZK60.Exec.leNat (wire.take 8) < 2 ^ depth := by omega
      simp only [present, ↓reduceIte, outside, Except.toOption, rdIndex, rdU64, rdTake,
        Option.map_some, notInside]
    · have inside : ZK60.Exec.leNat (wire.take 8) < 2 ^ depth := by omega
      simp only [present, ↓reduceIte, outside, Except.toOption, rdIndex, rdU64, rdTake,
        Option.map_some, inside]
  · simp only [present, ↓reduceIte, Except.toOption, rdIndex, rdU64, rdTake, Option.map_none]

theorem index_refines (wire : Slice U8) (depth : Usize) (supported : depth.val ≤ 30)
    (count rows : Nat) :
    ∃ out, frontier_position_read.position wire depth = ok out ∧
      readView UScalar.val out = rdIndex ⟨count, rows, depth.val⟩ (toExecBytes wire.val) := by
  obtain ⟨out, ran, same⟩ := FrontierPositionRead.position_refines wire depth supported count rows
  refine ⟨out, ran, ?_⟩
  rw [readView, observe_toOption, same, position_model_eq]

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.observe_toOption
#print axioms SlotVerify.TowerWire.position_model_eq
#print axioms SlotVerify.TowerWire.index_refines
