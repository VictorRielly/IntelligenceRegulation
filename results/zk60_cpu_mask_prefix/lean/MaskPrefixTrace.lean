import MaskPrefixModel
import MaskWeightCombined
import OpeningIndexMask
import SlotVerifyField

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskPrefix

open Aeneas.Std slot_ir_eval
open ZK60.Exec

def refusal (r : mask_prefix.Refusal) : MErr :=
  match r with
  | .QLength => .qLen
  | .Sum => .sum
  | .ProxLength => .proxLen
  | .ColumnCount => .nCols

def observed (r : core.result.Result mask_prefix.Prefix mask_prefix.Refusal × Transcript) :
    Except (MErr × Tr) CheckedPrefix :=
  match r.1 with
  | .Err e => .error (refusal e, modelTr r.2)
  | .Ok p => .ok ⟨p.base_columns.val, MaskWeights.modelRows p.weights.val,
      p.proximity_draws.val.map SlotIrEval.toWord, p.indices.val.map UScalar.val, modelTr r.2⟩

/-- Keep the transcript at each rejection in the original verifier order. -/
def tracePrefix (H : HIn → Dig) (S : Nat) (fs : List MaskFunctional)
    (op : MaskOpening) (t : Tr) : Except (MErr × Tr) CheckedPrefix :=
  let r0 := t.challengeFp2 H
  let cw := combinedWeights S fs r0.1
  if op.q.length ≠ 2 * mMsg then .error (.qLen, r0.2)
  else if ((op.q.getD 0 Fp2.zero).add (op.q.getD mMsg Fp2.zero)).mulBase (Fp.new (UInt64.ofNat mMsg)) ≠ cw.2
    then .error (.sum, r0.2)
  else
    let r1 := (r0.2.absorbFp2 H maskQLabel op.q).challengeFp2Vec H (2 * S + 2)
    if op.prox.length ≠ 2 * mMsg then .error (.proxLen, r1.2)
    else
      let t4 := r1.2.absorbFp2 H maskProxLabel op.prox
      match t4.challengeIndices H mQ mDom with
      | none => .error (.indices, t4)
      | some (idx, t5) =>
        if op.columns.length ≠ idx.length then .error (.nCols, t5)
        else .ok ⟨2 * S + 4, cw.1, r1.1, idx, t5⟩

def eraseTrace (r : Except (MErr × Tr) CheckedPrefix) : Except MErr CheckedPrefix :=
  match r with
  | .error e => .error e.1
  | .ok p => .ok p

theorem trace_erases (H : HIn → Dig) (S : Nat) (fs : List MaskFunctional)
    (op : MaskOpening) (t : Tr) :
    eraseTrace (tracePrefix H S fs op t) = modelPrefix H S fs op t := by
  unfold tracePrefix modelPrefix
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rename_i heq
          simp only [heq, eraseTrace]
        · rename_i idx ending heq
          simp only [heq]
          split <;> rfl

end SlotVerify.MaskPrefix

#print axioms SlotVerify.MaskPrefix.trace_erases
