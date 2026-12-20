import TowerBaseFinishArithmetic
import TowerBaseColumns

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open CpuMerkleAuthenticate (RustDigest)
open ZK60.Exec (HIn Dig Tr MTag)
open ZK60.B6b.TowerExec (Role)

def finishModel (H : HIn → Dig) (tags : Role → MTag) (shape : base_check.Shape) (root : RustDigest)
    (batch : base_check.Batch) (proof : base_check.Proof) (lambda : field.Fp2)
    (indices : alloc.vec.Vec Usize) (ending : Transcript) : Option Tr := do
  guard (indices.length = proof.columns.length)
  guard (terminalEquality batch proof lambda)
  let _ ← columnsModel H tags shape root proof lambda indices.deref
  pure (modelTr ending)

theorem finish_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tags : Role → MTag)
    (dataKeys maskKeys : base_check.Keys) (shape : base_check.Shape)
    (dataLeaf : (tags (roleOf shape.role)).leaf = some (toExecDig dataKeys.leaf))
    (dataNode : (tags (roleOf shape.role)).node = dataKeys.node.map toExecDig)
    (maskLeaf : (tags .baseMask).leaf = some (toExecDig maskKeys.leaf))
    (maskNode : (tags .baseMask).node = maskKeys.node.map toExecDig)
    (baseRole : roleOf shape.role = .w4) (rows : shape.rows.val = 1)
    (root : RustDigest) (batch : base_check.Batch) (proof : base_check.Proof) (lambda : field.Fp2)
    (indices : alloc.vec.Vec Usize) (ending : Transcript)
    (bits : System.Platform.numBits = 64) (supported : shape.code_log.val ≤ 32) : ∃ out,
      finishNative step hash dataKeys maskKeys shape root batch proof lambda indices ending = ok out ∧
      observe modelTr out = finishModel H tags shape root batch proof lambda indices ending := by
  obtain ⟨domain, domainRun, domainValue⟩ := domain_refines shape.code_log bits (by omega)
  rw [finish_arithmetic_normalized step hash dataKeys maskKeys shape root batch proof lambda indices ending domain domainRun]
  by_cases size : indices.length = proof.columns.length
  · rw [ite_eq_left size]
    by_cases terminal : terminalEquality batch proof lambda
    · rw [ite_eq_left terminal]
      obtain ⟨checked, run, view⟩ := check_columns_refines step hash H agrees tags dataKeys maskKeys
        shape dataLeaf dataNode maskLeaf maskNode baseRole rows domain domainValue root proof lambda
        indices.deref bits supported
      rw [run, bind_ok]
      cases checked with
      | Ok acceptedUnit =>
        cases acceptedUnit
        refine ⟨.Ok ending, rfl, ?_⟩
        rw [finishModel, guard_accept _ size, guard_accept _ terminal, ← view]
        simp only [Pure.pure, Bind.bind, Option.bind, observe]
      | Err reason =>
        refine ⟨.Err reason, rfl, ?_⟩
        rw [finishModel, guard_accept _ size, guard_accept _ terminal, ← view]
        simp only [Pure.pure, Bind.bind, Option.bind, observe]
    · refine ⟨.Err .Terminal, by simp only [terminal, ↓reduceIte], ?_⟩
      rw [finishModel, guard_accept _ size, guard_refuse _ terminal]
      simp only [observe, Bind.bind, Option.bind]
  · refine ⟨.Err .Geometry, by simp only [size, ↓reduceIte], ?_⟩
    rw [finishModel, guard_refuse _ size]
    simp only [observe, Bind.bind, Option.bind]

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.finish_refines
