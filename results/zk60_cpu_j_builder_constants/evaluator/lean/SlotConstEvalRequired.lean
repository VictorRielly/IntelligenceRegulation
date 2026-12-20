import SlotConstEvalValidated

set_option autoImplicit false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec ZK60.Exec.Block

theorem evaluate_required_checked (words : Slice U64) (inputs : Inputs) (buffer : Slice field.Fp2)
    (calibration : Calibration) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (fields : InputFieldsMatch inputs calibration hist)
    (layout : DrawBufferMatches buffer hist slot draws) (canonical : HistCanon hist draws)
    (result : Sym) (accepts : checkedProgram calibration words.length (words.val.map UScalar.val) [] = some result) :
    evaluate_required words inputs buffer =
      ok (.Ok (fromWord (result.eval hist slot draws))) := by
  simp only [evaluate_required, evaluate_checked words inputs buffer calibration hist slot draws
    fields layout canonical result accepts, bind_ok]

theorem evaluate_required_refusal (words : Slice U64) (inputs : Inputs) (buffer : Slice field.Fp2)
    (malformed : evaluate words inputs buffer = ok none) :
    evaluate_required words inputs buffer = ok (.Err EvaluationError.MalformedTable) := by
  simp only [evaluate_required, malformed, bind_ok]

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.evaluate_required_checked
#print axioms SlotVerify.TableBuilder.Native.evaluate_required_refusal
