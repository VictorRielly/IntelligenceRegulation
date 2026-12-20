import TowerBaseColumnRefinement
import TowerBaseGuards

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open CpuMerkleAuthenticate (RustDigest)
open ZK60.Exec (HIn Dig MTag)
open ZK60.B6b.TowerExec (Shp Role)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 authenticateR)

theorem authenticated_pair_length (H : HIn → Dig) (tags : Role → MTag) (shape : Shp)
    (root : Dig) (position : Nat) (column : base_check.Column) (lanes : shape.lanes = 2)
    (accepted : authenticateR lrV2 H tags shape root position (columnOf column) = true) :
    column.words.length = 2 := by
  simp only [authenticateR, Bool.and_eq_true, decide_eq_true_eq] at accepted
  have length := accepted.1.1.1.2
  simpa only [columnOf, List.length_map, lanes] using length

theorem depth_cast (codeLog : U32) (bits : System.Platform.numBits = 64) :
    (UScalar.cast .Usize codeLog).val = codeLog.val := by
  exact UScalar.cast_val_mod_pow_greater_numBits_eq .Usize codeLog (by
    simp [UScalarTy.numBits, bits])

theorem column_model_split (H : HIn → Dig) (tags : Role → MTag) (shape : base_check.Shape)
    (root : RustDigest) (proof : base_check.Proof) (lambda : field.Fp2)
    (wanted : Usize) (column : base_check.Opened) :
    columnModel H tags (shapeOf shape) (toExecDig root) (proofOf proof)
      (toWord lambda) wanted.val (openedOf column) = (do
        guard (wanted.val = column.position.val)
        guard (authenticateR lrV2 H tags (shapeOf shape) (toExecDig root) wanted.val (columnOf column.data) = true)
        guard (authenticateR lrV2 H tags ((shapeOf shape).withRole .baseMask)
          (toExecDig proof.mask_root) wanted.val (columnOf column.mask) = true)
        columnValueModel shape proof lambda wanted column) := by
  dsimp only [columnModel, columnValueModel, shapeOf, proofOf, openedOf, columnOf, pairOf]
  congr 1

theorem column_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tags : Role → MTag)
    (dataKeys maskKeys : base_check.Keys) (shape : base_check.Shape)
    (dataLeaf : (tags (roleOf shape.role)).leaf = some (toExecDig dataKeys.leaf))
    (dataNode : (tags (roleOf shape.role)).node = dataKeys.node.map toExecDig)
    (maskLeaf : (tags .baseMask).leaf = some (toExecDig maskKeys.leaf))
    (maskNode : (tags .baseMask).node = maskKeys.node.map toExecDig)
    (baseRole : roleOf shape.role = .w4) (rows : shape.rows.val = 1)
    (domain : Usize) (domainValue : domain.val = (shapeOf shape).domain)
    (root : RustDigest) (proof : base_check.Proof) (lambda : field.Fp2)
    (wanted : Usize) (column : base_check.Opened)
    (bits : System.Platform.numBits = 64) (supported : shape.code_log.val ≤ 32) : ∃ out,
      base_check.check_column step hash dataKeys maskKeys shape domain root proof lambda wanted column = ok out ∧
      observe id out = columnModel H tags (shapeOf shape) (toExecDig root) (proofOf proof)
        (toWord lambda) wanted.val (openedOf column) := by
  by_cases position : wanted.val = column.position.val
  · have same : wanted = column.position := UScalar.eq_of_val_eq position
    have equalTest : (wanted != column.position) = false := by simp [same]
    have positionModel : wanted.val = (openedOf column).pos := position
    let depth := UScalar.cast .Usize shape.code_log
    have depthValue : depth.val = (shapeOf shape).codeLog := depth_cast shape.code_log bits
    have dataLanes : (shapeOf shape).lanes = 2 := by simp [shapeOf, Shp.lanes, baseRole, rows]
    have maskLanes : ((shapeOf shape).withRole .baseMask).lanes = 2 := by
      simp [shapeOf, Shp.withRole, Shp.lanes, rows]
    obtain ⟨dataOut, dataRun, dataModel⟩ := authenticate_pair_refines step hash H agrees tags
      (shapeOf shape) dataKeys dataLeaf dataNode domain depth domainValue dataLanes depthValue
      root wanted column.data
    dsimp only [depth] at dataRun
    cases dataOut with
    | Err reason =>
      have refused : authenticateR lrV2 H tags (shapeOf shape) (toExecDig root) wanted.val
          (columnOf column.data) ≠ true := by simpa using dataModel.symm
      refine ⟨.Err reason, ?_, ?_⟩
      · simp [base_check.check_column, equalTest, lift, dataRun,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · rw [column_model_split, guard_accept _ position, guard_refuse _ refused]
        simp only [observe, Bind.bind, Option.bind]

    | Ok acceptedUnit =>
      cases acceptedUnit
      have dataAccepted := dataModel.mp rfl
      have dataView : authenticateR lrV2 H tags (shapeOf shape) (toExecDig root) wanted.val
          (openedOf column).data = true := dataAccepted
      obtain ⟨maskOut, maskRun, maskModel⟩ := authenticate_pair_refines step hash H agrees tags
        ((shapeOf shape).withRole .baseMask) maskKeys maskLeaf maskNode domain depth domainValue
        maskLanes depthValue proof.mask_root wanted column.mask
      dsimp only [depth] at maskRun
      cases maskOut with
      | Err reason =>
        have refused : authenticateR lrV2 H tags ((shapeOf shape).withRole .baseMask)
            (toExecDig proof.mask_root) wanted.val (columnOf column.mask) ≠ true := by
          simpa using maskModel.symm
        refine ⟨.Err reason, ?_, ?_⟩
        · simp [base_check.check_column, equalTest, lift, dataRun, maskRun,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        · rw [column_model_split, guard_accept _ position, guard_accept _ dataAccepted, guard_refuse _ refused]
          simp only [observe, Bind.bind, Option.bind]

      | Ok acceptedUnit =>
        cases acceptedUnit
        have maskAccepted := maskModel.mp rfl
        have dataLength := authenticated_pair_length H tags (shapeOf shape) (toExecDig root)
          wanted.val column.data dataLanes dataAccepted
        have maskLength := authenticated_pair_length H tags ((shapeOf shape).withRole .baseMask)
          (toExecDig proof.mask_root) wanted.val column.mask maskLanes maskAccepted
        obtain ⟨out, tailRun, tailModel⟩ := column_tail_refines shape proof lambda wanted column
          dataLength maskLength bits supported
        refine ⟨out, ?_, ?_⟩
        · simp only [base_check.check_column, equalTest, Bool.false_eq_true,
            ↓reduceIte, lift, bind_ok, dataRun, maskRun,
            core.result.Result.Insts.CoreOpsTry.branch]
          trans columnTail shape proof lambda wanted column
          · simp only [columnTail, Aeneas.Std.bind_assoc]
            congr 1
          · exact tailRun
        · rw [column_model_split, guard_accept _ position, guard_accept _ dataAccepted, guard_accept _ maskAccepted]
          simpa only [Bind.bind, Option.bind] using tailModel

  · have different : wanted ≠ column.position := fun h => position (congrArg UScalar.val h)
    refine ⟨.Err .Authentication, ?_, ?_⟩
    · simp [base_check.check_column, different]
    · simp [observe, columnModel, openedOf, position]

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.authenticated_pair_length
#print axioms SlotVerify.TowerBase.depth_cast
#print axioms SlotVerify.TowerBase.column_model_split
#print axioms SlotVerify.TowerBase.column_refines
