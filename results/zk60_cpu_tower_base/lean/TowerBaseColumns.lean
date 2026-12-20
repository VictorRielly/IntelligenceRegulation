import TowerBaseColumn
import TowerBaseColumnLoop

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open CpuMerkleAuthenticate (RustDigest)
open ZK60.Exec (HIn Dig MTag)
open ZK60.B6b.TowerExec (Role)

def columnsModel (H : HIn → Dig) (tags : Role → MTag) (shape : base_check.Shape)
    (root : RustDigest) (proof : base_check.Proof) (lambda : field.Fp2) (positions : Slice Usize) :
    Option Unit := do
  guard (positions.length = proof.columns.length)
  let _ ← ((positions.val.map UScalar.val).zip (proof.columns.val.map openedOf)).mapM
    (fun (wanted, column) => columnModel H tags (shapeOf shape) (toExecDig root) (proofOf proof)
      (toWord lambda) wanted column)
  pure ()

theorem check_columns_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tags : Role → MTag)
    (dataKeys maskKeys : base_check.Keys) (shape : base_check.Shape)
    (dataLeaf : (tags (roleOf shape.role)).leaf = some (toExecDig dataKeys.leaf))
    (dataNode : (tags (roleOf shape.role)).node = dataKeys.node.map toExecDig)
    (maskLeaf : (tags .baseMask).leaf = some (toExecDig maskKeys.leaf))
    (maskNode : (tags .baseMask).node = maskKeys.node.map toExecDig)
    (baseRole : roleOf shape.role = .w4) (rows : shape.rows.val = 1)
    (domain : Usize) (domainValue : domain.val = (shapeOf shape).domain)
    (root : RustDigest) (proof : base_check.Proof) (lambda : field.Fp2) (positions : Slice Usize)
    (bits : System.Platform.numBits = 64) (supported : shape.code_log.val ≤ 32) : ∃ out,
      base_check.check_columns step hash dataKeys maskKeys shape domain root proof lambda positions = ok out ∧
      observe id out = columnsModel H tags shape root proof lambda positions := by
  have lengths : positions.len = proof.columns.len ↔ positions.length = proof.columns.length := by
    constructor
    · intro same; exact congrArg UScalar.val same
    · intro same; exact UScalar.eq_of_val_eq same
  by_cases sameLength : positions.length = proof.columns.length
  · let model := fun p : Usize × base_check.Opened => columnModel H tags (shapeOf shape)
      (toExecDig root) (proofOf proof) (toWord lambda) p.1.val (openedOf p.2)
    have oneColumn : ∀ wanted column, ∃ out,
        base_check.check_column step hash dataKeys maskKeys shape domain root proof lambda wanted column = ok out ∧
        observe id out = model (wanted, column) := by
      intro wanted column
      exact column_refines step hash H agrees tags dataKeys maskKeys shape dataLeaf dataNode
        maskLeaf maskNode baseRole rows domain domainValue root proof lambda wanted column bits supported
    obtain ⟨out, run, view⟩ := columns_loop_refines step hash dataKeys maskKeys shape domain root
      proof lambda positions sameLength model oneColumn positions.length 0#usize (by simp)
    refine ⟨out, ?_, ?_⟩
    · simp only [base_check.check_columns, lengths.mpr sameLength, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte]
      exact run
    · simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at view
      rw [view, checkList_mapM]
      simp only [columnsModel, sameLength, guard, ↓reduceIte, Pure.pure, Bind.bind, Option.bind,
        List.zip_map, List.mapM_map, Prod.map, Function.comp_def, model, Option.map_eq_bind]
  · refine ⟨.Err .Geometry, ?_, ?_⟩
    · simp [base_check.check_columns, lengths, sameLength]
    · simp [observe, columnsModel, sameLength]

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.check_columns_refines
