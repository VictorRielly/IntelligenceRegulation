import TowerBaseVerifyControl

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open CpuMerkleAuthenticate (RustDigest)
open ZK60.B6b.TowerExec (dot)

def terminalEquality (batch : base_check.Batch) (proof : base_check.Proof) (lambda : field.Fp2) : Prop :=
  (toWord proof.mask_target).add ((toWord batch.target).mul (toWord lambda)) =
    dot (batch.weights.val.map toWord) (proof.message.val.map toWord)

instance (batch : base_check.Batch) (proof : base_check.Proof) (lambda : field.Fp2) :
    Decidable (terminalEquality batch proof lambda) := inferInstanceAs (Decidable (_ = _))

theorem finish_arithmetic_normalized {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (dataKeys maskKeys : base_check.Keys) (shape : base_check.Shape) (root : RustDigest)
    (batch : base_check.Batch) (proof : base_check.Proof) (lambda : field.Fp2)
    (indices : alloc.vec.Vec Usize) (ending : Transcript) (domain : Usize)
    (domainRun : base_arith.domain shape.code_log = ok (some domain)) :
    finishNative step hash dataKeys maskKeys shape root batch proof lambda indices ending =
      if indices.length = proof.columns.length then
        if terminalEquality batch proof lambda then (do
          let checked ← base_check.check_columns step hash dataKeys maskKeys shape domain root proof lambda indices.deref
          thenResult checked (fun _ => ok (.Ok ending)))
        else ok (.Err .Terminal)
      else ok (.Err .Geometry) := by
  have lengths : indices.len = proof.columns.len ↔ indices.length = proof.columns.length := by
    constructor
    · intro same; exact congrArg UScalar.val same
    · intro same; exact UScalar.eq_of_val_eq same
  by_cases size : indices.length = proof.columns.length
  · simp only [finishNative, lengths.mpr size, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      SlotIrEval.mul_run, SlotIrEval.add_run, dot_refines, bind_ok, ne_refines,
      SlotIrEval.toWord_fromWord, MaskDirect.deref_values, domainRun]
    by_cases terminal : terminalEquality batch proof lambda
    · have exactValue := terminal
      unfold terminalEquality at exactValue
      simp only [terminal, exactValue, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, size]
    · have different := terminal
      unfold terminalEquality at different
      simp only [terminal, ne_eq, different, not_false_eq_true, decide_true, ↓reduceIte, size]
  · simp [finishNative, lengths, size]

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.finish_arithmetic_normalized
