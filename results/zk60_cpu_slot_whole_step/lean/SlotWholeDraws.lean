import SlotVerifySumcheck

set_option autoImplicit false

namespace SlotVerify.Whole

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (HIn Dig Tr)
open SlotIrEval (fromWord toWord toWord_fromWord next_index)

private theorem nextCounter (H : HIn → Dig) (t : Tr) (room : t.counter.toNat < U64.max) :
    (nativeTr (t.challengeFp2 H).2).counter.val = t.counter.toNat + 1 := by
  rw [U64.max_eq] at room
  simp only [Tr.challengeFp2, Tr.squeeze, nativeTr, UScalar.val, UInt64.toNat_toBitVec, UInt64.toNat_add]
  change (t.counter.toNat + 1) % 2 ^ 64 = t.counter.toNat + 1
  exact Nat.mod_eq_of_lt (by omega)

private theorem drawLoop {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees hashFn hash H) (count : Usize) :
    ∀ (remaining : Nat) (t : Transcript) (draws : WordsVec) (i : Usize),
      i.val + remaining = count.val → draws.length = i.val → t.counter.val + remaining ≤ U64.max →
      ∃ out, slot_step.definition_draws_loop hashFn t hash count draws i = ok out ∧
        out.1.val.map toWord = draws.val.map toWord ++ ((modelTr t).challengeFp2Vec H remaining).1 ∧
        modelTr out.2 = ((modelTr t).challengeFp2Vec H remaining).2 ∧
        out.2.counter.val = t.counter.val + remaining := by
  intro remaining
  induction remaining with
  | zero =>
    intro t draws i length _ _
    have finished : ¬ i < count := by change ¬ i.val < count.val; omega
    refine ⟨(draws, t), ?_, by simp [Tr.challengeFp2Vec]⟩
    unfold slot_step.definition_draws_loop
    rw [loop]
    simp [slot_step.definition_draws_loop.body, finished]
  | succ remaining ih =>
    intro t draws i length drawn room
    have more : i < count := by change i.val < count.val; omega
    have ctr : t.counter.val < U64.max := by omega
    let reply := (modelTr t).challengeFp2 H
    have challenged : slot_ir_eval.Transcript.challenge_fp2 hashFn t hash = ok (fromWord reply.1, nativeTr reply.2) :=
      challenge_refines hashFn hash H agrees t ctr
    have countFits : count.val ≤ Usize.max := by scalar_tac
    obtain ⟨index, increment, indexVal⟩ := next_index i count.val more countFits
    have size : draws.val.length < Usize.max := by change draws.length < Usize.max; omega
    obtain ⟨collected, pushed, pushVal⟩ := spec_success (alloc.vec.Vec.push_spec draws (fromWord reply.1) size)
    have collectedLen : collected.length = index.val := by
      change collected.val.length = index.val
      simp [pushVal, indexVal, ← drawn]
    have progressed : (nativeTr reply.2).counter.val = t.counter.val + 1 := by
      have ctrModel : (modelTr t).counter.toNat < U64.max := by
        simpa only [modelTr, UInt64.toNat_ofBitVec, UScalar.val] using ctr
      simpa only [reply, modelTr, UInt64.toNat_ofBitVec, UScalar.val] using nextCounter H (modelTr t) ctrModel
    obtain ⟨out, tailRun, tailWords, tailTr, tailCounter⟩ := ih (nativeTr reply.2) collected index (by omega)
      collectedLen (by omega)
    refine ⟨out, ?_, ?_, ?_, by omega⟩
    · have body : slot_step.definition_draws_loop.body hashFn hash count t draws i =
          ok (cont (nativeTr reply.2, collected, index)) := by
        simp only [slot_step.definition_draws_loop.body, more, ↓reduceIte, challenged, increment, bind_ok]
        change Aeneas.Std.bind (alloc.vec.Vec.push draws (fromWord reply.1)) (fun next =>
          ok (cont (nativeTr reply.2, next, index))) = _
        rw [pushed, bind_ok]
      unfold slot_step.definition_draws_loop
      rw [loop]
      simp only [body, bind_ok]
      exact tailRun
    · rw [tailWords]
      simp only [pushVal, List.map_append, List.map_singleton, toWord_fromWord, modelTr_nativeTr,
        Tr.challengeFp2Vec, List.append_assoc, List.singleton_append, reply]
    · simpa only [modelTr_nativeTr, Tr.challengeFp2Vec, reply] using tailTr

theorem definition_draws_refines {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees hashFn hash H) (t : Transcript) (count : Usize)
    (room : t.counter.val + count.val ≤ U64.max) :
    ∃ out, slot_step.definition_draws hashFn t hash count = ok out ∧
      out.1.val.map toWord = ((modelTr t).challengeFp2Vec H count.val).1 ∧
      modelTr out.2 = ((modelTr t).challengeFp2Vec H count.val).2 ∧
      out.2.counter.val = t.counter.val + count.val := by
  obtain ⟨out, run, draws, ending, counter⟩ := drawLoop hashFn hash H agrees count count.val t (alloc.vec.Vec.new field.Fp2)
    0#usize (by simp) (by simp [alloc.vec.Vec.new]) room
  exact ⟨out, run, by simpa [alloc.vec.Vec.new] using draws, ending, counter⟩

end SlotVerify.Whole

#print axioms SlotVerify.Whole.definition_draws_refines
