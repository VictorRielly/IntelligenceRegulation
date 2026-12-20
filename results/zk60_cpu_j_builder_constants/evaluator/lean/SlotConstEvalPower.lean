import SlotConstEvalRead
import SlotConstEvalSpec
import SlotIrEval.Loop

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result ControlFlow slot_table_eval
open ZK60.Exec ZK60.Exec.Block
open SlotIrEval (indexed_loop next_index)

theorem power_run (value : field.Fp2) (exponent : Usize) :
    power value exponent = ok (fromWord (zpowW (toWord value) exponent.val)) := by
  let body := fun (acc, i) => power_loop.body value exponent acc i
  let words := List.range exponent.val
  let step := fun (acc : Fp2) (_ : Nat) => acc.mul (toWord value)
  have stop (acc : field.Fp2) (i : Usize) (doneAt : i.val = words.length) :
      body (acc, i) = ok (done acc) := by
    have stopNow : ¬ i < exponent := by
      change ¬ i.val < exponent.val
      change i.val = (List.range exponent.val).length at doneAt
      rw [List.length_range] at doneAt
      omega
    simp only [body, power_loop.body, stopNow, ↓reduceIte]
  have go (acc : field.Fp2) (i : Usize) (model : Fp2) (before : i.val < words.length)
      (same : toWord acc = model) :
      ∃ next j, body (acc, i) = ok (cont (next, j)) ∧ j.val = i.val + 1 ∧
        toWord next = step model words[i.val] := by
    have more : i < exponent := by
      change i.val < exponent.val
      change i.val < (List.range exponent.val).length at before
      simpa only [List.length_range] using before
    have limit : exponent.val ≤ Usize.max := usizeFits exponent
    obtain ⟨j, advance, jval⟩ := next_index i exponent.val more limit
    refine ⟨fromWord ((toWord acc).mul (toWord value)), j, ?_, jval, ?_⟩
    · simp only [body, power_loop.body, more, ↓reduceIte, mul_run, bind_ok, advance]
    · simp only [toWord_fromWord, step, same]
  obtain ⟨result, run, valueEq⟩ := indexed_loop words step body (fun _ acc model => toWord acc = model)
    stop go exponent.val field.Fp2.ONE 0#usize Fp2.one (by simp [words]) word_one
  have model : toWord result = zpowW (toWord value) exponent.val := by
    simpa only [words, step, UScalar.ofNatCore_val_eq, List.drop_zero, zpowW] using valueEq
  change loop body (field.Fp2.ONE, 0#usize) = _
  rw [run, ← model, fromWord_toWord]

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.power_run
