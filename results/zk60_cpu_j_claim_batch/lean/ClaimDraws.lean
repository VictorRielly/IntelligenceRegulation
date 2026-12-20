import SlotVerifyChallenge
import SlotVerifyField
import ClaimBindModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace ClaimBind

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2)
open ZK60.B6b.TowerExec (drawField drawFields)
open SlotVerify (HashAgrees modelTr nativeTr)
open SlotIrEval (toWord fromWord toWord_fromWord)
open alloc.vec (Vec)

def drawView (r : core.result.Result (Vec field.Fp2) batch_claims.ClaimRefusal)
    (ending : Transcript) : Option (List Fp2 × Tr) :=
  match r with
  | .Ok ws => some (ws.val.map toWord, modelTr ending)
  | .Err _ => none

private theorem next_draw_counter (H : HIn → Dig) (tr : Transcript)
    (room : tr.counter.val < U64.max) :
    (nativeTr ((modelTr tr).challengeFp2 H).2).counter.val = tr.counter.val + 1 := by
  change (tr.counter.val + 1) % 2 ^ 64 = tr.counter.val + 1
  rw [Nat.mod_eq_of_lt]
  scalar_tac

theorem native_draw_weights {E : Type} (ops : StepHash E) (hash : E)
    (H : HIn → Dig) (agrees : HashAgrees ops hash H)
    (start : Transcript) (count : Usize) (allowZero : Bool)
    (room : start.counter.val + count.val ≤ U64.max) :
    ∃ r ending, batch_claims.draw_weights ops hash start count allowZero = ok (r, ending) ∧
      ending.counter.val ≤ start.counter.val + count.val ∧
      drawView r ending = drawFields H (modelTr start) count.val allowZero := by
  have go (left : Nat) :
      ∀ (tr : Transcript) (old : Vec field.Fp2) (i : Usize), i.val + left = count.val →
        old.length = i.val → tr.counter.val + left ≤ U64.max →
        ∃ r ending, batch_claims.draw_weights_loop ops hash tr count allowZero old i = ok (r, ending) ∧
          ending.counter.val ≤ tr.counter.val + left ∧
          drawView r ending =
            (drawFields H (modelTr tr) left allowZero).map (fun (ws, finish) => (old.val.map toWord ++ ws, finish)) := by
    induction left with
    | zero =>
      intro tr old i done _ _
      have stop : ¬ i < count := by change ¬ i.val < count.val; omega
      refine ⟨.Ok old, tr, ?_, by omega, ?_⟩
      · unfold batch_claims.draw_weights_loop
        rw [loop]
        simp [batch_claims.draw_weights_loop.body, stop]
      · simp [drawView, drawFields]
    | succ left ih =>
      intro tr old i live length space
      have active : i < count := by change i.val < count.val; omega
      have before : tr.counter.val < U64.max := by omega
      let drawn := (modelTr tr).challengeFp2 H
      let next := nativeTr drawn.2
      have ran : Transcript.challenge_fp2 ops tr hash = ok (fromWord drawn.1, next) :=
        SlotVerify.challenge_refines ops hash H agrees tr before
      have inc : next.counter.val = tr.counter.val + 1 := next_draw_counter H tr before
      have isZero : field.Fp2.is_zero (fromWord drawn.1) = ok drawn.1.isZero := by
        simpa only [toWord_fromWord] using SlotVerify.is_zero_run (fromWord drawn.1)
      by_cases reject : (!allowZero && drawn.1.isZero) = true
      · obtain ⟨disallow, zero⟩ : allowZero = false ∧ drawn.1.isZero = true := by
          cases allowZero <;> simp_all
        refine ⟨.Err .DegenerateChallenge, next, ?_, by omega, ?_⟩
        · unfold batch_claims.draw_weights_loop
          rw [loop]
          simp [batch_claims.draw_weights_loop.body, active, ran, disallow, isZero, zero]
        · have draw : drawField H (modelTr tr) allowZero = none := by
            simp [drawField, ← show drawn = (modelTr tr).challengeFp2 H from rfl, reject]
          simp [drawView, drawFields, draw]
      · have enough : old.length < Usize.max := by
          have limit : count.val ≤ Usize.max := by scalar_tac
          omega
        obtain ⟨updated, pushed, pushedVal⟩ :=
          SlotVerify.spec_success (Vec.push_spec old (fromWord drawn.1) enough)
        have roomIndex : i.val + (1#usize).val ≤ Usize.max := by
          have limit : count.val ≤ Usize.max := by scalar_tac
          change i.val + 1 ≤ Usize.max
          omega
        obtain ⟨j, step, stepVal⟩ := SlotVerify.spec_success (Usize.add_spec roomIndex)
        have jVal : j.val = i.val + 1 := stepVal
        have updatedLength : updated.length = j.val := by simp [Vec.length, pushedVal, length, jVal]
        obtain ⟨r, ending, runRest, endBound, modeled⟩ :=
          ih next updated j (by omega) updatedLength (by omega)
        have goNext : batch_claims.draw_weights_loop.body ops hash count allowZero tr old i =
            ok (cont (next, updated, j)) := by
          cases canUse : allowZero with
          | true => simp [batch_claims.draw_weights_loop.body, active, ran, pushed, step]
          | false =>
            have nonzero : drawn.1.isZero = false := by
              simp only [canUse, Bool.not_false, Bool.true_and] at reject
              cases eq : drawn.1.isZero <;> simp_all
            simp [batch_claims.draw_weights_loop.body, active, ran, isZero, nonzero, pushed, step]
        refine ⟨r, ending, ?_, by omega, ?_⟩
        · unfold batch_claims.draw_weights_loop
          rw [loop]
          simp only [goNext, bind_ok]
          exact runRest
        · have draw : drawField H (modelTr tr) allowZero = some drawn := by
            simp [drawField, ← show drawn = (modelTr tr).challengeFp2 H from rfl, reject]
          rw [modeled, drawFields, draw]
          rw [show modelTr next = drawn.2 from SlotVerify.modelTr_nativeTr _]
          simp only [pushedVal, List.map_append, List.map_singleton, toWord_fromWord]
          cases draws : drawFields H drawn.2 left allowZero with
          | none => rfl
          | some pair => cases pair; simp [List.append_assoc]
  let empty := Vec.with_capacity field.Fp2 count
  obtain ⟨r, ending, ran, bound, modeled⟩ := go count.val start empty 0#usize (by simp) rfl room
  refine ⟨r, ending, ?_, bound, ?_⟩
  · simpa only [batch_claims.draw_weights, empty] using ran
  · rw [modeled]
    cases drawFields H (modelTr start) count.val allowZero with
    | none => rfl
    | some pair => cases pair; rfl

end ClaimBind

#print axioms ClaimBind.native_draw_weights
