import TowerBaseColumnValues

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord fromWord)
open D102.FieldBridge (toExecFp)
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (generatorAt)

theorem column_tail_refines (shape : base_check.Shape) (proof : base_check.Proof)
    (lambda : field.Fp2) (wanted : Usize) (column : base_check.Opened)
    (dataLength : column.data.words.length = 2) (maskLength : column.mask.words.length = 2)
    (bits : System.Platform.numBits = 64) (supported : shape.code_log.val ≤ 32) : ∃ out,
      columnTail shape proof lambda wanted column = ok out ∧
      observe id out = columnValueModel shape proof lambda wanted column := by
  obtain ⟨result, run, model⟩ := generator_refines proof.message.deref proof.pads.deref
    shape.code_log wanted bits supported
  simp only [MaskDirect.deref_values] at model
  refine ⟨columnResult (pairOf column.data.words) (pairOf column.mask.words) lambda result, ?_, ?_⟩
  · rw [column_tail_normalized shape proof lambda wanted column dataLength maskLength, run, bind_ok]
  · rw [column_result_model, columnValueModel, ← model]

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.column_tail_refines
