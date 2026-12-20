import FrontierCanonicalModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPayload

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (next_index)
open FrontierRead (observe message word_success word_refused)
open D102.TranscriptBridge (toExecBytes toExecBytes_length)
open ZK60.Exec (leNat)
open ZK60.Circuit (gP)

theorem field_prime_value : field.P.val = gP := by
  rw [field.P]
  rfl

theorem canonical_loop_refines (rows : Usize) (remaining : Nat) (wire : Slice U8) (i : Usize)
    (distance : i.val + remaining = rows.val) :
    ∃ out, frontier_payload.canonical_words_loop wire rows i = ok out ∧
      observe (fun rest => toExecBytes rest.val) out = canonicalRest remaining (toExecBytes wire.val) := by
  let body := fun state : Slice U8 × Usize =>
    frontier_payload.canonical_words_loop.body rows state.1 state.2
  induction remaining generalizing wire i with
  | zero =>
    have stop : ¬ i < rows := by change ¬ i.val < rows.val; omega
    refine ⟨.Ok wire, ?_, rfl⟩
    change loop body (wire, i) = _
    have step : body (wire, i) = ok (done (.Ok wire)) := by
      simp only [body, frontier_payload.canonical_words_loop.body, stop, ↓reduceIte]
    rw [loop, step, bind_ok]
  | succ remaining ih =>
    have inside : i.val < rows.val := by omega
    have more : i < rows := inside
    by_cases present : 8 ≤ wire.length
    · obtain ⟨value, rest, wordRun, valueEq, restValues⟩ := word_success wire present
      have enoughModel : 8 ≤ (toExecBytes wire.val).length := by
        simpa only [toExecBytes_length] using present
      have wordModel : leNat ((toExecBytes wire.val).take 8) = value.val := by
        rw [valueEq]
        simp only [toExecBytes, List.map_take]
      have restModel : toExecBytes rest.val = (toExecBytes wire.val).drop 8 := by
        simp only [restValues, toExecBytes, List.map_drop]
      by_cases canonical : value.val < gP
      · have allowed : ¬ value >= field.P := by
          change ¬ field.P.val ≤ value.val
          rw [field_prime_value]
          omega
        obtain ⟨j, inc, moved⟩ := next_index i rows.val inside (by scalar_tac)
        obtain ⟨out, ran, same⟩ := ih rest j (by omega)
        refine ⟨out, ?_, ?_⟩
        · change loop body (wire, i) = _
          have step : body (wire, i) = ok (cont (rest, j)) := by
            simp only [body, frontier_payload.canonical_words_loop.body, more, ↓reduceIte,
              wordRun, bind_ok, uncurry_apply_pair, allowed, inc]
          rw [loop, step, bind_ok]
          exact ran
        · rw [canonicalRest, ite_eq_left enoughModel, wordModel, ite_eq_left canonical, ← restModel]
          exact same
      · have refused : value >= field.P := by
          change field.P.val ≤ value.val
          rw [field_prime_value]
          omega
        refine ⟨.Err .Noncanonical, ?_, ?_⟩
        · change loop body (wire, i) = _
          have step : body (wire, i) = ok (done (.Err .Noncanonical)) := by
            simp only [body, frontier_payload.canonical_words_loop.body, more, ↓reduceIte,
              wordRun, bind_ok, uncurry_apply_pair, refused]
          rw [loop, step, bind_ok]
        · rw [canonicalRest, ite_eq_left enoughModel, wordModel, ite_eq_right canonical]
          rfl
    · have absent : wire.length < 8 := by omega
      refine ⟨.Err .WireTruncated, ?_, ?_⟩
      · change loop body (wire, i) = _
        have step : body (wire, i) = ok (done (.Err .WireTruncated)) := by
          simp only [body, frontier_payload.canonical_words_loop.body, more, ↓reduceIte,
            word_refused wire absent, bind_ok]
        rw [loop, step, bind_ok]
      · have short : ¬ 8 ≤ (toExecBytes wire.val).length := by
          simpa only [toExecBytes_length] using present
        rw [canonicalRest, ite_eq_right short]
        rfl

theorem canonical_words_refines (wire : Slice U8) (rows : Usize) :
    ∃ out, frontier_payload.canonical_words wire rows = ok out ∧
      observe (fun rest => toExecBytes rest.val) out = readerTail
        ((ZK60.Exec.Block.rdMany ZK60.Exec.Block.rdFp rows.val) (toExecBytes wire.val)) := by
  simpa only [frontier_payload.canonical_words, canonicalRest_rdMany] using
    canonical_loop_refines rows rows.val wire 0#usize (by simp)

theorem canonical_words_consumes (wire rest : Slice U8) (rows : Usize)
    (accepted : frontier_payload.canonical_words wire rows = ok (.Ok rest)) :
    toExecBytes rest.val = (toExecBytes wire.val).drop (8 * rows.val) ∧
      8 * rows.val ≤ wire.length := by
  obtain ⟨out, ran, same⟩ := canonical_loop_refines rows rows.val wire 0#usize (by simp)
  have original : out = .Ok rest := Result.ok_injective (ran.symm.trans accepted)
  rw [original] at same
  have consumption := canonicalRest_consumes rows.val (toExecBytes wire.val) (toExecBytes rest.val) same.symm
  simpa only [toExecBytes_length] using consumption

end SlotVerify.FrontierPayload

#print axioms SlotVerify.FrontierPayload.field_prime_value
#print axioms SlotVerify.FrontierPayload.canonical_loop_refines
#print axioms SlotVerify.FrontierPayload.canonical_words_refines
#print axioms SlotVerify.FrontierPayload.canonical_words_consumes
