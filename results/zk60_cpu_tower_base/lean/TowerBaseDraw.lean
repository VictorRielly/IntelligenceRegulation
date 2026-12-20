import TowerBaseModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord fromWord)
open ZK60.Exec (HIn Dig)
open ZK60.B6b.TowerExec (drawField)

theorem draw_field_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript) (allowZero : Bool)
    (room : t.counter.val < U64.max) : ∃ out,
      base_check.draw_field step hash t allowZero =
        ok (out, nativeTr ((modelTr t).challengeFp2 H).2) ∧
      observe (fun value => (toWord value, ((modelTr t).challengeFp2 H).2)) out =
        drawField H (modelTr t) allowZero := by
  cases allowZero with
  | true =>
    refine ⟨.Ok (fromWord ((modelTr t).challengeFp2 H).1), ?_, ?_⟩
    · simp only [base_check.draw_field, challenge_refines step hash H agrees t room,
        bind_ok, uncurry_apply_pair, ↓reduceIte]
    · simp only [observe, SlotIrEval.toWord_fromWord, drawField, Bool.not_true,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | false =>
    cases zero : ((modelTr t).challengeFp2 H).1.isZero with
    | false =>
      refine ⟨.Ok (fromWord ((modelTr t).challengeFp2 H).1), ?_, ?_⟩
      · simp only [base_check.draw_field, challenge_refines step hash H agrees t room,
          bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, is_zero_run, SlotIrEval.toWord_fromWord, zero]
      · simp only [observe, SlotIrEval.toWord_fromWord, drawField, Bool.not_false,
          Bool.true_and, zero, Bool.false_eq_true, ↓reduceIte]
    | true =>
      refine ⟨.Err .DegenerateChallenge, ?_, ?_⟩
      · simp only [base_check.draw_field, challenge_refines step hash H agrees t room,
          bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, is_zero_run, SlotIrEval.toWord_fromWord, zero]
      · simp only [observe, drawField, Bool.not_false, Bool.true_and, zero, ↓reduceIte]

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.draw_field_refines
