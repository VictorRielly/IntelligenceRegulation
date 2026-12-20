import SlotConstAdapterFinal

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.Exec.Block (drawAt)
open SlotIrEval (next_index slice_read spec_success)
open alloc.vec (Vec)

private def padRow (words : List field.Fp2) : List field.Fp2 :=
  words ++ List.replicate (64 - words.length) field.Fp2.ZERO

private theorem padRow_length (words : List field.Fp2) (fits : words.length ≤ 64) :
    (padRow words).length = 64 := by
  simp only [padRow, List.length_append, List.length_replicate]
  omega

private theorem append_zeros (buffer : Vec field.Fp2) (column : Usize) (remaining : Nat)
    (count : column.val + remaining = 64)
    (room : buffer.val.length + remaining ≤ Usize.max) :
    ∃ out, block_definition.append_draw_row_loop buffer column = ok out ∧
      out.val = buffer.val ++ List.replicate remaining field.Fp2.ZERO := by
  induction remaining generalizing buffer column with
  | zero =>
    have endRow : ¬ column < block_definition.ROW_WIDTH := by
      change ¬ column.val < block_definition.ROW_WIDTH.val
      simp only [block_definition.ROW_WIDTH, UScalar.ofNatCore_val_eq] at count ⊢
      omega
    refine ⟨buffer, ?_, by simp⟩
    rw [block_definition.append_draw_row_loop, loop]
    simp [block_definition.append_draw_row_loop.body, endRow]
  | succ remaining ih =>
    have within : column.val < 64 := by omega
    have more : column < block_definition.ROW_WIDTH := by
      change column.val < block_definition.ROW_WIDTH.val
      simpa only [block_definition.ROW_WIDTH, UScalar.ofNatCore_val_eq] using within
    obtain ⟨next, increment, moved⟩ := next_index column 64 within (by scalar_tac)
    obtain ⟨added, pushed, exactWords⟩ := spec_success
      (alloc.vec.Vec.push_spec buffer field.Fp2.ZERO (by omega))
    have fits : added.val.length + remaining ≤ Usize.max := by
      rw [exactWords, List.length_append]
      simp only [List.length_cons, List.length_nil]
      omega
    obtain ⟨final, ran, words⟩ := ih added next (by omega) fits
    have step : block_definition.append_draw_row_loop.body buffer column = ok (cont (added, next)) := by
      simp [block_definition.append_draw_row_loop.body, more, pushed, increment]
    refine ⟨final, ?_, by simp [words, exactWords, List.replicate_succ, List.append_assoc]⟩
    rw [block_definition.append_draw_row_loop, loop]
    simpa only [step, bind_ok, block_definition.append_draw_row_loop] using ran

private theorem append_row (buffer : Vec field.Fp2) (row : Slice field.Fp2)
    (fits : row.val.length ≤ 64) (room : buffer.val.length + 64 ≤ Usize.max) :
    ∃ out, block_definition.append_draw_row buffer row = ok out ∧ out.val = buffer.val ++ padRow row.val := by
  have clones : ∀ word ∈ row.val, field.Fp2.Insts.CoreCloneClone.clone word = ok word := by
    intro word _
    rfl
  obtain ⟨copy, ran, copied, _⟩ := spec_success (List.clone_spec clones)
  have extendFits : buffer.val.length + row.val.length ≤ Usize.max := by omega
  let added := alloc.vec.Vec.from (buffer.val ++ row.val) (by simpa only [List.length_append] using extendFits)
  have extended : alloc.vec.Vec.extend_from_slice field.Fp2.Insts.CoreCloneClone buffer row = ok added := by
    simp only [alloc.vec.Vec.extend_from_slice, show buffer.length + row.length ≤ Usize.max from extendFits,
      ↓reduceDIte, ran, bind_tc_ok]
    apply congrArg ok
    apply alloc.vec.Vec.ext
    simp [added, copied]
  have columnLength : (Slice.len row).val = row.val.length := Slice.len_val _
  have count : (Slice.len row).val + (64 - row.val.length) = 64 := by omega
  have leftover : added.val.length + (64 - row.val.length) ≤ Usize.max := by
    simp only [added, alloc.vec.Vec.from_val, List.length_append]
    omega
  obtain ⟨out, padded, words⟩ := append_zeros added (Slice.len row) (64 - row.val.length) count leftover
  exact ⟨out, by simp only [block_definition.append_draw_row, extended, bind_ok]; exact padded,
    by simp [words, added, padRow, List.append_assoc]⟩

private def rowAt (slot : Nat) (prior : List (Vec field.Fp2)) (draws : List field.Fp2)
    (source : Nat) : List field.Fp2 :=
  if source = slot then draws else (prior[source]?.map Vec.val).getD []

private def rowsFrom {α : Type} (row : Nat → List α) (source : Nat) : Nat → List α
  | 0 => []
  | left + 1 => row source ++ rowsFrom row (source + 1) left

private theorem rowsFrom_index {α : Type} (row : Nat → List α) (rowSize : ∀ i, (row i).length = 64)
    (source left relative offset : Nat) (included : relative < left) (inRow : offset < 64) :
    (rowsFrom row source left)[64 * relative + offset]? = (row (source + relative))[offset]? := by
  induction relative generalizing left source with
  | zero =>
    cases left with
    | zero => omega
    | succ left =>
      simpa only [rowsFrom, Nat.mul_zero, Nat.zero_add, Nat.add_zero] using
        List.getElem?_append_left (l₂ := rowsFrom row (source + 1) left)
          (show offset < (row source).length by simpa [rowSize] using inRow)
  | succ relative ih =>
    cases left with
    | zero => omega
    | succ left =>
      have moves : 64 * (relative + 1) + offset - (row source).length = 64 * relative + offset := by
        rw [rowSize]
        omega
      rw [rowsFrom, List.getElem?_append_right (by rw [rowSize]; omega), moves]
      simpa only [Nat.add_assoc, Nat.add_comm 1] using ih (source + 1) left (by omega)

private theorem rowsFrom_length {α : Type} (row : Nat → List α) (rowSize : ∀ i, (row i).length = 64)
    (source left : Nat) : (rowsFrom row source left).length = 64 * left := by
  induction left generalizing source with
  | zero => rfl
  | succ left ih => simp [rowsFrom, rowSize, ih, Nat.mul_succ, Nat.add_comm]

private theorem row_at_size (slot : Usize) (prior : Slice (Vec field.Fp2)) (draws : Slice field.Fp2)
    (past : ∀ row ∈ prior.val, row.val.length ≤ 64) (current : draws.val.length ≤ 64) (source : Nat) :
    (rowAt slot.val prior.val draws.val source).length ≤ 64 := by
  unfold rowAt
  split
  · exact current
  · cases selected : prior.val[source]? with
    | none => simp
    | some row => simpa using past row (List.mem_of_getElem? selected)

private theorem draw_rows (slot : Usize) (prior : Slice (Vec field.Fp2)) (draws : Slice field.Fp2)
    (past : ∀ row ∈ prior.val, row.val.length ≤ 64) (current : draws.val.length ≤ 64)
    (buffer : Vec field.Fp2) (source : Usize) (left : Nat)
    (count : source.val + left = 23) (prefixSize : buffer.val.length = 64 * source.val) :
    ∃ out, block_definition.draw_buffer_loop slot prior draws buffer source = ok (.Ok out) ∧
      out.val = buffer.val ++ rowsFrom (fun row => padRow (rowAt slot.val prior.val draws.val row)) source.val left := by
  induction left generalizing source buffer with
  | zero =>
    have stopped : ¬ source < block_definition.SLOT_COUNT := by
      change ¬ source.val < block_definition.SLOT_COUNT.val
      rw [block_definition.SLOT_COUNT, UScalar.ofNatCore_val_eq]
      omega
    refine ⟨buffer, ?_, by simp [rowsFrom]⟩
    rw [block_definition.draw_buffer_loop, loop]
    simp [block_definition.draw_buffer_loop.body, stopped]
  | succ left ih =>
    have inside : source.val < 23 := by omega
    have openRow : source < block_definition.SLOT_COUNT := by
      change source.val < block_definition.SLOT_COUNT.val
      simpa only [block_definition.SLOT_COUNT, UScalar.ofNatCore_val_eq] using inside
    obtain ⟨next, moved, nextVal⟩ := next_index source 23 inside (by scalar_tac)
    let getRow : Result (Slice field.Fp2) :=
      if source = slot then ok draws
      else if source < Slice.len prior then do
        let row ← Slice.index_usize prior source
        ok row.deref
      else ok (Array.to_slice (Std.Array.empty field.Fp2))
    have selected : ∃ row, getRow = ok row ∧ row.val = rowAt slot.val prior.val draws.val source.val := by
      by_cases atSlot : source = slot
      · exact ⟨draws, by simp [getRow, atSlot], by simp [rowAt, atSlot]⟩
      · have other : source.val ≠ slot.val := fun same => atSlot (UScalar.eq_of_val_eq same)
        by_cases old : source < Slice.len prior
        · have within : source.val < prior.val.length := by
            change source.val < (Slice.len prior).val at old
            simpa only [Slice.len_val] using old
          refine ⟨prior.val[source.val].deref, ?_, ?_⟩
          · simp [getRow, atSlot, old, slice_read prior source within]
          · simp [rowAt, other, List.getElem?_eq_getElem within, alloc.vec.Vec.deref]
        · have outside : prior.val.length ≤ source.val := by
            apply Nat.le_of_not_gt
            intro within
            apply old
            change source.val < (Slice.len prior).val
            simpa only [Slice.len_val] using within
          refine ⟨Array.to_slice (Std.Array.empty field.Fp2), by simp [getRow, atSlot, old], ?_⟩
          simp [rowAt, other, List.getElem?_eq_none_iff.mpr outside, Array.to_slice, Std.Array.empty]
    obtain ⟨row, found, contents⟩ := selected
    have rowFits : row.val.length ≤ 64 := contents ▸ row_at_size slot prior draws past current source.val
    have reads : ¬ Slice.len row > block_definition.ROW_WIDTH := by
      change ¬ block_definition.ROW_WIDTH.val < (Slice.len row).val
      rw [block_definition.ROW_WIDTH, UScalar.ofNatCore_val_eq, Slice.len_val]
      exact Nat.not_lt.mpr rowFits
    have capacity : 23 * 64 ≤ Usize.max := by scalar_tac
    obtain ⟨added, appended, words⟩ := append_row buffer row rowFits (by omega)
    have size : added.val.length = 64 * next.val := by
      rw [words, List.length_append, prefixSize, padRow_length _ rowFits, nextVal]
      omega
    obtain ⟨out, ran, exactWords⟩ := ih added next (by omega) size
    have step : block_definition.draw_buffer_loop.body slot prior draws buffer source =
        ok (cont (added, next)) := by
      simp only [block_definition.draw_buffer_loop.body, openRow, ↓reduceIte]
      change Aeneas.Std.bind getRow _ = _
      simp only [found, bind_ok, reads, ↓reduceIte, appended, moved]
    refine ⟨out, ?_, by simp [exactWords, nextVal, words, contents, rowsFrom, List.append_assoc]⟩
    rw [block_definition.draw_buffer_loop, loop]
    simpa only [step, bind_ok, block_definition.draw_buffer_loop] using ran

private theorem draw_buffer_runs (slot : Usize) (prior : Slice (Vec field.Fp2)) (draws : Slice field.Fp2)
    (scheduled : slot.val < 23) (pastCount : prior.val.length ≤ slot.val)
    (past : ∀ row ∈ prior.val, row.val.length ≤ 64) (current : draws.val.length ≤ 64) :
    ∃ out, block_definition.draw_buffer slot prior draws = ok (.Ok out) ∧
      out.val = rowsFrom (fun row => padRow (rowAt slot.val prior.val draws.val row)) 0 23 := by
  let empty := alloc.vec.Vec.with_capacity field.Fp2 1472#usize
  obtain ⟨out, ran, contents⟩ := draw_rows slot prior draws past current empty 0#usize 23
    (by simp) (by simp [empty, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  have valid : ¬ slot ≥ block_definition.SLOT_COUNT := by
    change ¬ block_definition.SLOT_COUNT.val ≤ slot.val
    simpa only [block_definition.SLOT_COUNT, UScalar.ofNatCore_val_eq] using Nat.not_le.mpr scheduled
  have ready : ¬ Slice.len prior > slot := by
    change ¬ slot.val < (Slice.len prior).val
    simpa only [Slice.len_val] using Nat.not_lt.mpr pastCount
  have size : block_definition.SLOT_COUNT * block_definition.ROW_WIDTH = ok 1472#usize := by
    rw [block_definition.SLOT_COUNT, block_definition.ROW_WIDTH]
    have fits : (23#usize).val * (64#usize).val ≤ UScalar.max .Usize := by scalar_tac
    obtain ⟨product, ran, asVal⟩ := spec_success (UScalar.mul_spec fits)
    have exactProduct : product = 1472#usize := by
      apply UScalar.eq_of_val_eq
      simpa using asVal
    exact exactProduct ▸ ran
  exact ⟨out, by simp [block_definition.draw_buffer, valid, ready, size, empty, ran],
    by simpa [empty, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using contents⟩

private theorem padRow_word (words : List field.Fp2) (offset : Nat) (within : offset < 64) :
    (padRow words)[offset]?.map SlotIrEval.toWord =
      some ((words.map SlotIrEval.toWord).getD offset Fp2.zero) := by
  rw [padRow, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases supplied : offset < words.length
  · simp [List.getElem?_append_left supplied, List.getElem?_eq_getElem supplied]
  · have beyond : words.length ≤ offset := Nat.le_of_not_gt supplied
    have padding : offset - words.length < 64 - words.length := by omega
    simp [List.getElem?_append_right beyond, List.getElem?_eq_none_iff.mpr beyond,
      List.getElem?_replicate_of_lt padding, SlotIrEval.toWord_zero]

private theorem model_draw_row (slot : Usize) (history : slots_loop.History) (draws : Slice field.Fp2)
    (source offset : Nat) :
    ((rowAt slot.val history.draws.val draws.val source).map SlotIrEval.toWord).getD offset Fp2.zero =
      drawAt (SlotVerify.Ordered.modelHistory history) slot.val (draws.val.map SlotIrEval.toWord) source offset := by
  unfold rowAt drawAt SlotVerify.Ordered.modelHistory
  by_cases current : source = slot.val
  · simp [current]
  · cases selected : history.draws.val[source]? <;>
      simp [current, List.getD_eq_getElem?_getD, List.getElem?_map, selected]

theorem native_draw_buffer_matches (slot : Usize) (history : slots_loop.History) (draws : Slice field.Fp2)
    (scheduled : slot.val < 23) (pastCount : history.draws.val.length ≤ slot.val)
    (past : ∀ row ∈ history.draws.val, row.val.length ≤ 64) (current : draws.val.length ≤ 64) :
    ∃ out, block_definition.draw_buffer slot history.draws.deref draws = ok (.Ok out) ∧
      DrawBufferMatches out.deref (SlotVerify.Ordered.modelHistory history) slot.val
        (draws.val.map SlotIrEval.toWord) := by
  have priorView : history.draws.deref.val = history.draws.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨out, ran, contents⟩ := draw_buffer_runs slot history.draws.deref draws scheduled
    (by simpa only [priorView] using pastCount) (by simpa only [priorView] using past) current
  rw [priorView] at contents
  let row := fun source => padRow (rowAt slot.val history.draws.val draws.val source)
  have sized : ∀ source, (row source).length = 64 := by
    intro source
    apply padRow_length
    have fits := row_at_size slot history.draws.deref draws (by simpa only [priorView] using past) current source
    simpa only [priorView] using fits
  have exactWords : out.deref.val = rowsFrom row 0 23 := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using contents
  refine ⟨out, ran, ⟨?_, ?_⟩⟩
  · rw [Slice.length, exactWords, rowsFrom_length row sized]
  · intro source offset included within
    rw [exactWords, rowsFrom_index row sized 0 23 source offset included within, Nat.zero_add]
    change ((padRow (rowAt slot.val history.draws.val draws.val source))[offset]?).map SlotIrEval.toWord = _
    simpa only [model_draw_row] using
      padRow_word (rowAt slot.val history.draws.val draws.val source) offset within

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.native_draw_buffer_matches
