import MaskDrawModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskPrefix

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (toWord fromWord spec_success next_index)
open ZK60.Exec (HIn Dig Tr)

theorem draw_loop_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (count : Usize) (remaining : Nat) :
    ∀ (t : Transcript) (values : alloc.vec.Vec field.Fp2) (i : Usize),
      i.val + remaining = count.val → values.val.length + remaining ≤ Usize.max →
      t.counter.val + remaining ≤ U64.max →
      ∃ out, mask_prefix.challenge_vec_loop step t hash count values i =
        ok (out, nativeTr ((modelTr t).challengeFp2Vec H remaining).2) ∧
        out.val.map toWord = values.val.map toWord ++ ((modelTr t).challengeFp2Vec H remaining).1 := by
  induction remaining with
  | zero =>
    intro t values i length _ _
    have stop : ¬ i < count := by change ¬ i.val < count.val; omega
    refine ⟨values, ?_, ?_⟩
    · unfold mask_prefix.challenge_vec_loop
      rw [loop]
      simp only [mask_prefix.challenge_vec_loop.body, stop, ↓reduceIte, bind_ok,
        Tr.challengeFp2Vec, nativeTr_modelTr]
    · simp only [Tr.challengeFp2Vec, List.append_nil]
  | succ remaining ih =>
    intro t values i length fits room
    have more : i < count := by change i.val < count.val; omega
    let draw := (modelTr t).challengeFp2 H
    have drawn := challenge_refines step hash H agrees t (by omega)
    change Transcript.challenge_fp2 step t hash = ok (fromWord draw.1, nativeTr draw.2) at drawn
    have nextCount : (nativeTr draw.2).counter.val = t.counter.val + 1 := by
      simpa only [draw, Header.native_counter, Header.model_counter] using
        Header.next_counter H (modelTr t) (by simpa using (show t.counter.val < U64.max by omega))
    obtain ⟨appended, pushed, appendedEq⟩ := spec_success
      (alloc.vec.Vec.push_spec values (fromWord draw.1) (by omega))
    have appendedLength : appended.val.length = values.val.length + 1 := by
      simp only [appendedEq, List.length_append, List.length_singleton]
    obtain ⟨next, inc, nextIndex⟩ := next_index i count.val more (by scalar_tac)
    obtain ⟨out, rest, view⟩ := ih (nativeTr draw.2) appended next (by omega) (by omega) (by omega)
    simp only [modelTr_nativeTr] at rest view
    refine ⟨out, ?_, ?_⟩
    · unfold mask_prefix.challenge_vec_loop
      rw [loop]
      simp only [mask_prefix.challenge_vec_loop.body, more, ↓reduceIte, drawn, bind_ok,
        uncurry_apply_pair, pushed, inc]
      exact rest
    · rw [view, appendedEq, List.map_append]
      simp only [List.map_cons, List.map_nil, SlotIrEval.toWord_fromWord, Tr.challengeFp2Vec,
        List.append_assoc, List.singleton_append, draw]

theorem challenge_vec_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript) (count : Usize)
    (room : t.counter.val + count.val ≤ U64.max) :
    ∃ out, mask_prefix.challenge_vec step t hash count =
      ok (out, nativeTr ((modelTr t).challengeFp2Vec H count.val).2) ∧
      out.val.map toWord = ((modelTr t).challengeFp2Vec H count.val).1 ∧
      out.val.length = count.val := by
  obtain ⟨out, ran, view⟩ := draw_loop_refines step hash H agrees count count.val t
    (alloc.vec.Vec.with_capacity field.Fp2 count) 0#usize (by simp) (by
      change 0 + count.val ≤ Usize.max
      scalar_tac) room
  have mapped : out.val.map toWord = ((modelTr t).challengeFp2Vec H count.val).1 := by
    simpa only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
      List.map_nil, List.nil_append] using view
  refine ⟨out, ran, mapped, ?_⟩
  have size := congrArg List.length mapped
  simpa only [List.length_map, draws_length] using size

end SlotVerify.MaskPrefix

#print axioms SlotVerify.MaskPrefix.draw_loop_refines
#print axioms SlotVerify.MaskPrefix.challenge_vec_refines
