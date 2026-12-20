import PositionTag
import FixedInterface

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.Position

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig)
open ZK60.Exec.Block (posTag ZClaim)
open BlockChecks.Native (DigestRep finish_for_block)
open D102.TranscriptBridge (toExecDig_toList toExecBytes)

theorem digest_rep_self (actual : Array U8 32#usize) : DigestRep actual (toExecDig actual) := by
  unfold DigestRep
  rw [toExecDig_toList]
  simp only [toExecBytes, List.map_map, Function.comp_def, UInt8.toNat_ofBitVec]
  rfl

/-- Composition of the extracted tag computation with the published native final checks. -/
def finishWithTag {Backend : Type} (step : StepHash Backend) (hash : Backend) (t : Transcript)
    (ni no : Usize) (expected : Array U8 32#usize) :=
  Std.bind (position.tag step hash t) (fun actual => block_fixed_checks.finish ni no actual expected)

/-- The actual digest is computed; only the decoded expected trailer is supplied. -/
theorem finish_computed_for_block {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (room : t.counter.val + 2 ≤ U64.max)
    (ic oc : List ZClaim) (ni no : Usize) (niRep : ni.val = ic.length) (noRep : no.val = oc.length)
    (expected : Array U8 32#usize) (fin : Dig) (expectedRep : DigestRep expected fin) :
    finishWithTag step hash t ni no expected = ok (.Ok ()) ↔
      ic.isEmpty = true ∧ oc.isEmpty = true ∧ posTag H (modelTr t) = fin := by
  obtain ⟨actual, run, represented⟩ := tag_refines step hash H agrees t room
  rw [finishWithTag, run, bind_ok]
  apply finish_for_block ic oc ni no niRep noRep actual expected (posTag H (modelTr t)) fin
  · rw [← represented]
    exact digest_rep_self actual
  · exact expectedRep

end SlotVerify.Position

#print axioms SlotVerify.Position.digest_rep_self
#print axioms SlotVerify.Position.finish_computed_for_block
