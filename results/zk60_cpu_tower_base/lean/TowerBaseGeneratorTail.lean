import TowerBasePoint

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord fromWord)
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open ZK60.B6b.TowerExec
open private cast_usize from SlotVerifyBytes

def response (message pads : List ZK60.Exec.Fp2) (codeLog index : Nat) : ZK60.Exec.Fp2 :=
  let z := evalPt codeLog index
  let h := fun v : List ZK60.Exec.Fp2 =>
    v.foldr (fun c x => (x.mulBase z).add c) ZK60.Exec.Fp2.zero
  (h message).add ((h pads).mulBase ((z.pow (UInt64.ofNat message.length)).sub ZK60.Exec.Fp.one))

def observeGenerator : core.result.Result field.Fp2 base_arith.Refusal → Option ZK60.Exec.Fp2
  | .Ok value => some (toWord value)
  | .Err _ => none

/-- The unchanged arithmetic suffix after the native geometry guards. -/
def generatorTail (message pads : Slice field.Fp2) (codeLog : U32) (index : Usize) :
    Result (core.result.Result field.Fp2 base_arith.Refusal) := do
  let messageOk ← base_arith.canonical message
  if messageOk then
    let padsOk ← base_arith.canonical pads
    if padsOk then
      let z ← base_arith.point codeLog index
      let m ← base_arith.horner message z
      let p ← base_arith.horner pads z
      let n ← lift (UScalar.cast .U64 message.len)
      let power ← field.Fp.pow z n
      let factor ← field.Fp.sub power field.Fp.ONE
      let masked ← field.Fp2.mul_base p factor
      let result ← field.Fp2.add m masked
      ok (.Ok result)
    else ok (.Err .NonCanonical)
  else ok (.Err .NonCanonical)

theorem generator_tail_refines (message pads : Slice field.Fp2) (codeLog : U32) (index : Usize)
    (supported : codeLog.val ≤ 32) : ∃ out,
      generatorTail message pads codeLog index = ok out ∧
      observeGenerator out =
        if ((message.val.map toWord) ++ (pads.val.map toWord)).all canon then
          some (response (message.val.map toWord) (pads.val.map toWord) codeLog.val index.val)
        else none := by
  cases messageOk : (message.val.map toWord).all canon with
  | false =>
    refine ⟨.Err .NonCanonical, ?_, ?_⟩
    · simp only [generatorTail, canonical_refines, messageOk, bind_ok, Bool.false_eq_true,
        ↓reduceIte]
    · simp only [observeGenerator, List.all_append, messageOk, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
  | true =>
    cases padsOk : (pads.val.map toWord).all canon with
    | false =>
      refine ⟨.Err .NonCanonical, ?_, ?_⟩
      · simp only [generatorTail, canonical_refines, messageOk, padsOk, bind_ok,
          Bool.false_eq_true, ↓reduceIte]
      · simp only [observeGenerator, List.all_append, messageOk, padsOk, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte]
    | true =>
      refine ⟨.Ok (fromWord (response (message.val.map toWord) (pads.val.map toWord)
        codeLog.val index.val)), ?_, ?_⟩
      · simp only [generatorTail, canonical_refines, messageOk, padsOk, bind_ok, ↓reduceIte,
          point_refines codeLog index supported, horner_refines, lift, MaskDirect.fp_pow,
          MaskDirect.fp_sub, SlotVerify.mul_base_run, SlotIrEval.add_run,
          toExecFp_ofExecFp, SlotIrEval.toWord_fromWord, MaskDirect.word_one]
        rw [cast_usize]
        simp only [response, List.length_map, show message.len.val = message.val.length from rfl]
      · simp only [observeGenerator, SlotIrEval.toWord_fromWord, List.all_append,
          messageOk, padsOk, Bool.true_and, ↓reduceIte]

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.generator_tail_refines
