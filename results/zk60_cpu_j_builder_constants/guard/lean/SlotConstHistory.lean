import SlotLoopRefinement
import ZK60Formal.BlockDefineSym

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace SlotVerify.Ordered

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp Fp2)
open ZK60.Exec.Block
open SlotIrEval (toWord next_index)
open SlotVerify.Accumulate (copy_tail_refines)
open D102.FieldBridge (toExecFp ofExecFp)

private theorem bind_return {α β : Type} {input : Result α} {continuation : α → Result β} {output : β}
    (run : Aeneas.Std.bind input continuation = ok output) :
    ∃ value, input = ok value ∧ continuation value = ok output := by
  cases input with
  | ret value => exact ⟨value, rfl, by simpa only [bind_ok] using run⟩
  | vis effect next => simp only [bind_vis, vis_not_ok] at run
  | div => simp only [bind_div, div_not_ok] at run

private theorem finish_routed_draws (acc after : accumulator.Accumulator) (schedule : accumulator.Schedule)
    (entry : slot_step.Entry) (definition : slot_step.DefinitionData) (route : Option routed_step.Lane)
    (proof : Proof) (draws : alloc.vec.Vec field.Fp2) (verified : Verified)
    (accepted : slot_step.Accepted) (records : alloc.vec.Vec (routed_step.Lane × routed_step.TermClaim))
    (run : routed_step.finish_routed acc schedule entry definition route proof draws verified =
      ok (.Ok (accepted, records), after)) : accepted.draws = draws := by
  unfold routed_step.finish_routed at run
  obtain ⟨shape, _, run⟩ := bind_return run
  obtain ⟨first, _, run⟩ := bind_return run
  obtain ⟨last, _, run⟩ := bind_return run
  obtain ⟨⟨out, claims⟩, _, run⟩ := bind_return run
  cases out with
  | Err reason => simp at run
  | Ok made =>
    obtain ⟨state, _, run⟩ := bind_return run
    obtain ⟨challenges, _, run⟩ := bind_return run
    obtain ⟨scalars, _, run⟩ := bind_return run
    have equal := congrArg Prod.fst (Result.ok_injective run)
    injection equal with exactPair
    exact (congrArg (fun pair => pair.1.draws) exactPair).symm

private theorem checked_routed_draws {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (tr ending : Transcript) (acc after : accumulator.Accumulator) (schedule : accumulator.Schedule)
    (entry : slot_step.Entry) (definition : slot_step.DefinitionData) (route : Option routed_step.Lane)
    (proof : Proof) (draws : alloc.vec.Vec field.Fp2)
    (accepted : slot_step.Accepted) (records : alloc.vec.Vec (routed_step.Lane × routed_step.TermClaim))
    (run : routed_step.checked_routed hashFn tr hash acc schedule entry definition route proof draws =
      ok (.Ok (accepted, records), ending, after)) : accepted.draws = draws := by
  unfold routed_step.checked_routed at run
  obtain ⟨checked, _, run⟩ := bind_return run
  cases checked with
  | Err reason => simp at run
  | Ok _ =>
    obtain ⟨⟨verified, next⟩, _, run⟩ := bind_return run
    cases verified with
    | Err reason => simp at run
    | Ok value =>
      obtain ⟨⟨out, newAcc⟩, finished, run⟩ := bind_return run
      have exactOut := congrArg Prod.fst (Result.ok_injective run)
      have exactAcc := congrArg (fun t => t.2.2) (Result.ok_injective run)
      change out = .Ok (accepted, records) at exactOut
      change newAcc = after at exactAcc
      rw [exactOut, exactAcc] at finished
      exact finish_routed_draws acc after schedule entry definition route proof draws value accepted records finished

theorem routed_draws_retained {Backend Builder : Type} (program : Program Backend Builder)
    (t ending : Transcript) (acc after : accumulator.Accumulator) (history : slots_loop.History)
    (entry : slot_step.Entry) (proof : Proof) (accepted : slot_step.Accepted)
    (records : alloc.vec.Vec (routed_step.Lane × routed_step.TermClaim))
    (run : atSlot program t acc history entry proof = ok (.Ok (accepted, records), ending, after)) :
    ∃ afterDraws, slot_step.definition_draws program.hashFn t program.hash entry.draw_count =
      ok (accepted.draws, afterDraws) := by
  unfold atSlot routed_step.step at run
  obtain ⟨⟨draws, afterDraws⟩, drawn, run⟩ := bind_return run
  obtain ⟨built, _, run⟩ := bind_return run
  cases built with
  | Err reason => simp at run
  | Ok data =>
    obtain ⟨lane, _, run⟩ := bind_return run
    obtain ⟨allowed, _, run⟩ := bind_return run
    split at run
    · have exactDraws := checked_routed_draws program.hashFn program.hash afterDraws ending acc after
        program.schedule entry data lane proof draws accepted records run
      exact ⟨afterDraws, by rw [exactDraws]; exact drawn⟩
    · simp at run

private theorem push_returned {α : Type} (previous next : alloc.vec.Vec α) (value : α)
    (run : alloc.vec.Vec.push previous value = ok next) : next.val = previous.val ++ [value] := by
  simp only [alloc.vec.Vec.push] at run
  split at run
  · simpa using (congrArg alloc.vec.Vec.val (Result.ok_injective run)).symm
  · simp at run

private theorem from_u128_canonical (word : U128) (value : field.Fp)
    (run : field.Fp.from_u128 word = ok value) : (toExecFp value).Canon := by
  have sameP : field.P = field_spike.field.P := by rw [field.P, field_spike.field.P]
  have sameEps : field.EPSILON = field_spike.field.EPSILON := by
    rw [field.EPSILON, field_spike.field.EPSILON]
  have sameNew (x : U64) : field.Fp.new x = field_spike.field.Fp.new x := by
    simp only [field.Fp.new, field_spike.field.Fp.new, sameP]
  have sameReduce : field.reduce128 word = field_spike.field.reduce128 word := by
    simp only [field.reduce128, field_spike.field.reduce128, sameEps, sameNew]
  have reduced : field.Fp.from_u128 word = ok (ofExecFp (Fp.fromU128 word.val)) := by
    simpa only [field.Fp.from_u128, field_spike.field.Fp.from_u128, sameReduce] using
      D102.FieldBridge.Fp.from_u128_eq word
  rw [reduced] at run
  rw [← Result.ok_injective run, D102.FieldBridge.toExecFp_ofExecFp]
  exact Fp.reduce128_canon _

private theorem native_challenge_canonical {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (tr ending : Transcript) (word : field.Fp2)
    (run : Transcript.challenge_fp2 hashFn tr hash = ok (word, ending)) : (toWord word).Canon := by
  simp only [Transcript.challenge_fp2, lift, bind_ok] at run
  obtain ⟨bytes, _, run⟩ := bind_return run
  obtain ⟨tagged, _, run⟩ := bind_return run
  obtain ⟨counterBytes, _, run⟩ := bind_return run
  obtain ⟨counter, _, run⟩ := bind_return run
  obtain ⟨digest, _, run⟩ := bind_return run
  obtain ⟨⟨low, high⟩, _, run⟩ := bind_return run
  obtain ⟨lo, readLo, run⟩ := bind_return run
  obtain ⟨hi, readHi, run⟩ := bind_return run
  simp only [field.Fp2.new, bind_ok] at run
  have equal : ({c0 := lo, c1 := hi} : field.Fp2) = word :=
    congrArg Prod.fst (Result.ok_injective run)
  rw [← equal]
  exact ⟨from_u128_canonical _ lo readLo, from_u128_canonical _ hi readHi⟩

private theorem draw_loop_canonical {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (count : Usize) (remaining : Nat) (t after : Transcript) (initial final : alloc.vec.Vec field.Fp2)
    (i : Usize) (length : i.val + remaining = count.val)
    (canon : ∀ word ∈ initial.val.map toWord, word.Canon)
    (run : slot_step.definition_draws_loop hashFn t hash count initial i = ok (final, after)) :
    ∀ word ∈ final.val.map toWord, word.Canon := by
  let body := fun (state : Transcript × alloc.vec.Vec field.Fp2 × Usize) =>
    slot_step.definition_draws_loop.body hashFn hash count state.1 state.2.1 state.2.2
  change loop body (t, initial, i) = _ at run
  induction remaining generalizing t initial i with
  | zero =>
    have doneNow : ¬ i < count := by
      change ¬ i.val < count.val
      omega
    have stepped : body (t, initial, i) = ok (done (initial, t)) := by
      simp only [body, slot_step.definition_draws_loop.body, doneNow, ↓reduceIte]
    rw [loop] at run
    simp only [stepped, bind_ok] at run
    have exactVector : initial = final := congrArg Prod.fst (Result.ok_injective run)
    rw [← exactVector]
    exact canon
  | succ remaining ih =>
    have more : i < count := by
      change i.val < count.val
      omega
    rw [loop] at run
    obtain ⟨step, ran, remainder⟩ := bind_return run
    simp only [body, slot_step.definition_draws_loop.body, more, ↓reduceIte] at ran
    obtain ⟨⟨fresh, t'⟩, challenged, ran⟩ := bind_return ran
    obtain ⟨next, pushed, ran⟩ := bind_return ran
    obtain ⟨index, moved, ran⟩ := bind_return ran
    have exactStep := Result.ok_injective ran
    subst step
    have fit : count.val ≤ Usize.max := by
      rw [Usize.max, Usize.numBits]
      exact Nat.le_pred_of_lt count.hBounds
    obtain ⟨nextIndex, increment, nextVal⟩ := next_index i count.val more fit
    rw [moved] at increment
    have indexVal : index.val = i.val + 1 := congrArg UScalar.val (Result.ok_injective increment) |>.trans nextVal
    have vector := push_returned initial next fresh pushed
    have canonical : ∀ word ∈ next.val.map toWord, word.Canon := by
      intro word member
      rw [vector, List.map_append, List.map_singleton] at member
      rcases List.mem_append.mp member with old | new
      · exact canon word old
      · rcases List.mem_singleton.mp new with rfl
        exact native_challenge_canonical hashFn hash t t' fresh challenged
    exact ih t' next index (by omega) canonical remainder

theorem definition_draws_canonical {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (t : Transcript) (count : Usize) (words : alloc.vec.Vec field.Fp2) (after : Transcript)
    (drawn : slot_step.definition_draws hashFn t hash count = ok (words, after)) :
    ∀ word ∈ words.val.map toWord, word.Canon := by
  exact draw_loop_canonical hashFn hash count count.val t after (alloc.vec.Vec.new _) words
    0#usize (by simp) (by simp [alloc.vec.Vec.new]) drawn

private theorem copied_at_zero (draws saved : alloc.vec.Vec field.Fp2)
    (copied : accumulator.copy_tail draws.deref 0#usize = ok saved) : saved.val = draws.val := by
  obtain ⟨result, run, same⟩ := copy_tail_refines draws.deref 0#usize (by simp)
  rw [copied] at run
  rw [Result.ok_injective run]
  simpa only [UScalar.ofNatCore_val_eq, List.drop_zero, alloc.vec.Vec.deref, Slice.from_val] using same

theorem accepted_history {Backend Builder : Type} (program : Program Backend Builder)
    (t t' : Transcript) (acc after : accumulator.Accumulator) (history past : slots_loop.History)
    (completed prior : Completed) (i next : Usize)
    (run : bodyAt program t acc history completed i = ok (cont (t', after, past, prior, none, next))) :
    ∃ entry draws afterDraws,
      Slice.index_usize program.entries i = ok entry ∧
      slot_step.definition_draws program.hashFn t program.hash entry.draw_count = ok (draws, afterDraws) ∧
      modelHistory past = { (modelHistory history) with
        draws := (modelHistory history).draws ++ [draws.val.map toWord] } := by
  by_cases more : i < program.proofs.len
  · simp only [bodyAt, slots_loop.run_loop.body, more, core.option.Option.is_none, Option.isNone,
      ↓reduceIte] at run
    obtain ⟨entry, readEntry, run⟩ := bind_return run
    obtain ⟨proof, _, run⟩ := bind_return run
    obtain ⟨⟨decision, ending, state⟩, step, run⟩ := bind_return run
    cases decision with
    | Err reason =>
      obtain ⟨afterIndex, _, run⟩ := bind_return run
      have impossible := Result.ok_injective run
      simp at impossible
    | Ok acceptedWithClaims =>
      obtain ⟨accepted, records⟩ := acceptedWithClaims
      have atStep : atSlot program t acc history entry proof =
          ok (.Ok (accepted, records), ending, state) := step
      obtain ⟨afterDraws, drawn⟩ :=
        routed_draws_retained program t ending acc state history entry proof accepted records atStep
      obtain ⟨saved, copied, run⟩ := bind_return run
      obtain ⟨newRows, added, run⟩ := bind_return run
      obtain ⟨newDone, _, run⟩ := bind_return run
      obtain ⟨afterIndex, _, run⟩ := bind_return run
      have eq := Result.ok_injective run
      injection eq with eq
      have exactHistory : {history with draws := newRows} = past := congrArg (fun state => state.2.2.1) eq
      have savedDraws := copied_at_zero accepted.draws saved copied
      have append := push_returned history.draws newRows saved added
      refine ⟨entry, accepted.draws, afterDraws, readEntry, drawn, ?_⟩
      rw [← exactHistory]
      simp [modelHistory, append, savedDraws, List.map_append]
  · simp only [bodyAt, slots_loop.run_loop.body, more, ↓reduceIte] at run
    have impossible := Result.ok_injective run
    simp at impossible

/-- Initial block challenges are supplied by the block-start code. All three
must be canonical before the builder reads the history. -/
def HeaderCanonical (seed : slots_loop.History) : Prop :=
  (toWord seed.alpha).Canon ∧ (toWord seed.beta).Canon ∧ (toWord seed.gamma).Canon

def HistoryCanonical (history : slots_loop.History) : Prop :=
  HeaderCanonical history ∧ ∀ row ∈ (modelHistory history).draws, ∀ word ∈ row, word.Canon

theorem initial_history_canonical (seed : slots_loop.History) (header : HeaderCanonical seed)
    (empty : seed.draws.val = []) : HistoryCanonical seed := by
  refine ⟨header, ?_⟩
  simp [modelHistory, empty]

theorem reached_history_canonical {Backend Builder : Type} (program : Program Backend Builder)
    (initial : Transcript) (start : accumulator.Accumulator) (seed : slots_loop.History)
    (header : HeaderCanonical seed) (empty : seed.draws.val = [])
    (i : Usize) (t : Transcript) (acc : accumulator.Accumulator) (history : slots_loop.History) (completed : Completed)
    (reached : Reached program initial start seed i t acc history completed) : HistoryCanonical history := by
  induction reached with
  | initial => exact initial_history_canonical seed header empty
  | @advance i next t t' acc after history past completed prior reached advanced ih =>
    obtain ⟨entry, draws, afterDraws, read, run, nextHistory⟩ :=
      accepted_history program t t' acc after history past completed prior i next advanced
    have canon := definition_draws_canonical program.hashFn program.hash t entry.draw_count draws afterDraws run
    obtain ⟨header, historyWords⟩ := ih
    have preserved (select : Hist → Fp2) :
        select (modelHistory past) = select { (modelHistory history) with
          draws := (modelHistory history).draws ++ [draws.val.map toWord] } :=
      congrArg select nextHistory
    have alpha : toWord past.alpha = toWord history.alpha := preserved Hist.alpha
    have beta : toWord past.beta = toWord history.beta := preserved Hist.beta
    have gamma : toWord past.gamma = toWord history.gamma := preserved Hist.gamma
    refine ⟨?_, ?_⟩
    · unfold HeaderCanonical at header ⊢
      rwa [alpha, beta, gamma]
    · intro row member word belongs
      rw [nextHistory] at member
      change row ∈ (modelHistory history).draws ++ [draws.val.map toWord] at member
      rcases List.mem_append.mp member with preceding | current
      · exact historyWords row preceding word belongs
      · rcases List.mem_singleton.mp current with rfl
        exact canon word belongs

theorem histCanon_of_draws (history : slots_loop.History) (draws : List Fp2)
    (historyCanonical : HistoryCanonical history) (drawsCanonical : ∀ word ∈ draws, word.Canon) :
    HistCanon (modelHistory history) draws :=
  ⟨historyCanonical.1.1, historyCanonical.1.2.1, historyCanonical.2, drawsCanonical⟩


end SlotVerify.Ordered

#print axioms SlotVerify.Ordered.definition_draws_canonical
#print axioms SlotVerify.Ordered.routed_draws_retained
#print axioms SlotVerify.Ordered.accepted_history
#print axioms SlotVerify.Ordered.reached_history_canonical
#print axioms SlotVerify.Ordered.histCanon_of_draws
