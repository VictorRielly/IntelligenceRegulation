import SlotConstDefinitionWordBounds
import SlotConstDefinitionReader
import SlotIrEval.Loop

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result ControlFlow slot_ir_eval slot_ir_eval.table_builder
open alloc.vec (Vec)
open SlotIrEval (spec_success next_index)

theorem append_chunk_runs (out : Vec U64) (chunk : Slice U64)
    (fits : out.val.length + chunk.length ≤ Usize.max) :
    ∃ result, table_adapter.append_chunk out chunk = ok result ∧ result.val = out.val ++ chunk.val := by
  have clones : ∀ value ∈ chunk.val, core.clone.CloneU64.clone value = ok value := by
    intro value _
    rfl
  obtain ⟨copy, ran, copied, _⟩ := spec_success (List.clone_spec clones)
  let result := alloc.vec.Vec.from (out.val ++ chunk.val) (by simpa [Slice.length] using fits)
  refine ⟨result, ?_, by simp [result]⟩
  simp only [table_adapter.append_chunk, alloc.vec.Vec.extend_from_slice, show out.length + chunk.length ≤ Usize.max from fits,
    ↓reduceDIte, ran, bind_tc_ok]
  apply congrArg ok
  apply alloc.vec.Vec.ext
  simp [result, copied]

private theorem slot_words_loop_ended (slot cursor : Usize) (out : Vec U64) :
    table_adapter.slot_words_loop slot out cursor true = ok (out, true) := by
  rw [table_adapter.slot_words_loop, loop]
  simp [table_adapter.slot_words_loop.body]

private theorem read_program_step (slot cursor : Usize) (remaining : Nat)
    (inside : cursor.val < 32) :
    readProgram slot cursor.val (remaining + 1) = (do
      let found ← slot_constants.slot_chunk slot cursor
      match found with
      | none => ok (some [])
      | some chunk =>
        let tail ← readProgram slot (cursor.val + 1) remaining
        ok (tail.map (chunk :: ·))) := by
  have asIndex (fits : cursor.val ≤ UScalar.cMax .Usize) : Usize.ofNat cursor.val fits = cursor :=
    UScalar.ofNat_self_val cursor fits
  simp only [readProgram, inside, ↓reduceDIte, asIndex]
  unfold_generated_matches
  rfl

theorem slot_words_loop_runs (slot cursor : Usize) (out : Vec U64) (remaining : Nat)
    (limit : cursor.val + remaining = 32) (chunks : List (Slice U64))
    (reads : readProgram slot cursor.val remaining = ok (some chunks))
    (capacity : out.val.length + (chunks.flatMap (·.val)).length ≤ Usize.max) :
    ∃ words, table_adapter.slot_words_loop slot out cursor false = ok (words, true) ∧
      words.val = out.val ++ chunks.flatMap (·.val) := by
  induction remaining generalizing cursor out chunks with
  | zero => simp [readProgram] at reads
  | succ remaining ih =>
    have within : cursor.val < 32 := by omega
    obtain ⟨next, increment, progressed⟩ := next_index cursor 32 within (by scalar_tac)
    have openAt : cursor < 32#usize := by
      change cursor.val < (32#usize).val
      simpa using within
    rw [read_program_step slot cursor remaining within] at reads
    cases called : slot_constants.slot_chunk slot cursor with
    | div => simp [called] at reads
    | vis event thenNext => simp [called] at reads
    | ret found =>
      cases found with
      | none =>
        have empty : chunks = [] := by simpa [called, eq_comm] using reads
        subst chunks
        have step : table_adapter.slot_words_loop.body slot out cursor false =
            ok (cont (out, next, true)) := by
          simp [table_adapter.slot_words_loop.body, openAt, called, increment]
        refine ⟨out, ?_, by simp⟩
        rw [table_adapter.slot_words_loop, loop]
        simpa only [step, bind_ok, table_adapter.slot_words_loop] using slot_words_loop_ended slot next out
      | some chunk =>
        cases tailRead : readProgram slot (cursor.val + 1) remaining with
        | div => simp [called, tailRead] at reads
        | vis event thenNext => simp [called, tailRead] at reads
        | ret tailResult =>
          cases tailResult with
          | none => simp [called, tailRead] at reads
          | some tail =>
            have same : chunks = chunk :: tail := by simpa [called, tailRead, eq_comm] using reads
            subst chunks
            have fits : out.val.length + chunk.length ≤ Usize.max := by
              have measure : chunk.length = chunk.val.length := rfl
              simp only [List.flatMap_cons, List.length_append] at capacity
              omega
            obtain ⟨added, appended, exactWords⟩ := append_chunk_runs out chunk fits
            have bound : added.val.length + (tail.flatMap (·.val)).length ≤ Usize.max := by
              simpa [exactWords, Nat.add_assoc] using capacity
            obtain ⟨final, ran, view⟩ :=
              ih next added (by omega) tail (by simpa only [progressed] using tailRead) bound
            have step : table_adapter.slot_words_loop.body slot out cursor false =
                ok (cont (added, next, false)) := by
              simp [table_adapter.slot_words_loop.body, openAt, called, appended, increment]
            refine ⟨final, ?_, by simp [view, exactWords, List.append_assoc]⟩
            rw [table_adapter.slot_words_loop, loop]
            simpa only [step, bind_ok, table_adapter.slot_words_loop] using ran

theorem shipped_slot_words (slot : Usize) (scheduled : slot.val < 23)
    (chunks : List (Slice U64)) (reads : readProgram slot 0 32 = ok (some chunks)) :
    ∃ words, table_adapter.slot_words slot = ok (.Ok words) ∧
      words.val = chunks.flatMap (·.val) := by
  have fit := shippedWords_length slot scheduled chunks reads
  obtain ⟨words, ran, loaded⟩ := slot_words_loop_runs slot 0#usize (alloc.vec.Vec.new U64) 32
    (by simp) chunks (by simpa using reads) (by simpa [alloc.vec.Vec.new] using fit)
  refine ⟨words, ?_, by simpa [alloc.vec.Vec.new] using loaded⟩
  have valid : ¬ slot ≥ 23#usize := by
    change ¬ (23#usize).val ≤ slot.val
    simpa using Nat.not_le.mpr scheduled
  simp [table_adapter.slot_words, valid, ran]

theorem slot_words_out_of_range (slot : Usize) (outside : 23 ≤ slot.val) :
    table_adapter.slot_words slot = ok (.Err definition.BuildError.MalformedTable) := by
  have stop : slot ≥ 23#usize := by change (23#usize).val ≤ slot.val; simpa using outside
  simp [table_adapter.slot_words, stop]

private theorem slot_words_loop_without_end (slot cursor : Usize) (out : Vec U64) (remaining : Nat)
    (limit : cursor.val + remaining = 32) (space : out.val.length + remaining * 128 ≤ Usize.max)
    (chunksContinue : ∀ next : Usize, cursor.val ≤ next.val → next.val < 32 →
      ∃ chunk, slot_constants.slot_chunk slot next = ok (some chunk) ∧ chunk.length ≤ 128) :
    ∃ result, table_adapter.slot_words_loop slot out cursor false = ok (result, false) := by
  induction remaining generalizing cursor out with
  | zero =>
    have finished : ¬ cursor < 32#usize := by
      change ¬ cursor.val < (32#usize).val
      simp at limit ⊢
      omega
    refine ⟨out, ?_⟩
    rw [table_adapter.slot_words_loop, loop]
    simp [table_adapter.slot_words_loop.body, finished]
  | succ remaining ih =>
    have within : cursor.val < 32 := by omega
    obtain ⟨chunk, read, size⟩ := chunksContinue cursor (Nat.le_refl _) within
    obtain ⟨next, increment, moved⟩ := next_index cursor 32 within (by scalar_tac)
    have openAt : cursor < 32#usize := by
      change cursor.val < (32#usize).val
      simpa using within
    have room : out.val.length + chunk.length ≤ Usize.max := by omega
    obtain ⟨words, appended, values⟩ := append_chunk_runs out chunk room
    have fits : words.val.length + remaining * 128 ≤ Usize.max := by
      have chunkSize : chunk.val.length = chunk.length := rfl
      rw [values, List.length_append, chunkSize]
      omega
    have keepsGoing : ∀ next' : Usize, next.val ≤ next'.val → next'.val < 32 →
        ∃ chunk, slot_constants.slot_chunk slot next' = ok (some chunk) ∧ chunk.length ≤ 128 := by
      intro next' later inside
      exact chunksContinue next' (by omega) inside
    obtain ⟨result, completed⟩ := ih next words (by omega) fits keepsGoing
    have step : table_adapter.slot_words_loop.body slot out cursor false = ok (cont (words, next, false)) := by
      simp [table_adapter.slot_words_loop.body, openAt, read, appended, increment]
    exact ⟨result, by rw [table_adapter.slot_words_loop, loop]; simpa only [step, bind_ok, table_adapter.slot_words_loop] using completed⟩

theorem slot_words_unterminated (slot : Usize) (scheduled : slot.val < 23)
    (chunksContinue : ∀ next : Usize, next.val < 32 →
      ∃ chunk, slot_constants.slot_chunk slot next = ok (some chunk) ∧ chunk.length ≤ 128) :
    table_adapter.slot_words slot = ok (.Err definition.BuildError.MalformedTable) := by
  have space : (alloc.vec.Vec.new U64).val.length + 32 * 128 ≤ Usize.max := by
    simp [alloc.vec.Vec.new]
    scalar_tac
  obtain ⟨result, exhausted⟩ := slot_words_loop_without_end slot 0#usize (alloc.vec.Vec.new U64)
    32 (by simp) space (fun index _ inside => chunksContinue index inside)
  have valid : ¬ slot ≥ 23#usize := by
    change ¬ (23#usize).val ≤ slot.val
    simpa using Nat.not_le.mpr scheduled
  simp [table_adapter.slot_words, valid, exhausted]

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.shipped_slot_words
#print axioms SlotVerify.TableBuilder.Native.slot_words_out_of_range
#print axioms SlotVerify.TableBuilder.Native.slot_words_unterminated
