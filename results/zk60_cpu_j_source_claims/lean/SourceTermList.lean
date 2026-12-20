import SourcePartBridge
import SourceExtern

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace ClaimSource

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.B6b.TowerExec (TermJ)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open SlotVerify.Accumulate (modelPart)
open private dataPart from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

structure LayoutView (model : SourceLayout) (layout : batch_claims.ClaimLayout) : Prop where
  widthLog : layout.width_log.val = model.packedLog
  message : layout.message_words.val = model.messageWords
  widthFits : layout.width_log.val < Usize.numBits

def collectModel (g : SourceLayout) (evaluation : Bool) (parts : List accumulator.Part) : Option (List TermJ) :=
  (parts.mapM (fun part => dataPart g (modelPart part) evaluation)).map List.flatten

private theorem collect_model_cons (g : SourceLayout) (evaluation : Bool) (head : accumulator.Part)
    (tail : List accumulator.Part) :
    collectModel g evaluation (head :: tail) = (dataPart g (modelPart head) evaluation).bind
      (fun first => (collectModel g evaluation tail).map (first ++ ·)) := by
  unfold collectModel
  cases headResult : dataPart g (modelPart head) evaluation <;>
    cases rest : tail.mapM (fun part => dataPart g (modelPart part) evaluation) <;>
      simp [List.mapM_cons, headResult, rest, Option.bind_eq_bind]

private theorem append_run {T : Type} (left right : alloc.vec.Vec T)
    (space : (left.val ++ right.val).length ≤ Usize.max) :
    alloc.vec.Vec.append alloc.alloc.Global left right =
      ok (alloc.vec.Vec.from (left.val ++ right.val) space, alloc.vec.Vec.new T) := by
  rw [alloc.vec.Vec.append, dite_eq_left space]

private theorem collect_loop (g : SourceLayout) (layout : batch_claims.ClaimLayout) (geometry : LayoutView g layout)
    (parts : Slice accumulator.Part) (count : Usize) (evaluation : Bool) (readable : count.val ≤ parts.val.length) :
    ∀ remaining i (out : alloc.vec.Vec batch_claims.ClaimTerm), i.val + remaining = count.val →
      out.val.length + remaining * g.messageWords ≤ Usize.max →
      ∃ result, source_prepare.collect_terms_loop layout parts count evaluation out i = ok result ∧
        observeDataPart result =
          (collectModel g evaluation ((parts.val.take count.val).drop i.val)).map (out.val.map ClaimBind.sourceTerm ++ ·) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i out finished _
    have atEnd : i.val = count.val := by omega
    have inactive : ¬ i < count := by change ¬ i.val < count.val; omega
    have doneAt : source_prepare.collect_terms_loop.body layout parts count evaluation out i = ok (done (.Ok out)) := by
      simp [source_prepare.collect_terms_loop.body, inactive]
    refine ⟨.Ok out, ?_, ?_⟩
    · unfold source_prepare.collect_terms_loop
      rw [loop]
      dsimp only
      rw [doneAt, bind_ok]
    · simp [observeDataPart, atEnd, collectModel]
  | succ remaining ih =>
    intro i out total capacity
    have live : i.val < count.val := by omega
    have active : i < count := live
    have readableIndex := Nat.lt_of_lt_of_le live readable
    let cur := parts.val[i.val]
    have read : Slice.index_usize parts i = ok cur := SlotIrEval.slice_read parts i readableIndex
    have activeList : i.val < (parts.val.take count.val).length := by
      simpa only [List.length_take, Nat.min_eq_left readable] using live
    have tail : (parts.val.take count.val).drop i.val = cur :: (parts.val.take count.val).drop (i.val + 1) := by
      simpa only [List.getElem_take, cur] using List.drop_eq_getElem_cons activeList
    obtain ⟨piece, pieceRun, pieceView⟩ := native_data_part_result g layout cur evaluation
      geometry.widthLog geometry.message geometry.widthFits
    cases piece with
    | Err reason =>
      have failed : dataPart g (modelPart cur) evaluation = none := by simpa [observeDataPart] using pieceView.symm
      have stops : source_prepare.collect_terms_loop.body layout parts count evaluation out i = ok (done (.Err reason)) := by
        simp [source_prepare.collect_terms_loop.body, active, read, pieceRun,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok]
      refine ⟨.Err reason, ?_, ?_⟩
      · unfold source_prepare.collect_terms_loop
        rw [loop]
        dsimp only
        rw [stops, bind_ok]
      · rw [tail, collect_model_cons, failed]
        rfl
    | Ok terms =>
      have admitted : dataPart g (modelPart cur) evaluation = some (terms.val.map ClaimBind.sourceTerm) := pieceView.symm
      have small := model_part_length g cur evaluation _ admitted
      rw [List.length_map] at small
      have room : (out.val ++ terms.val).length ≤ Usize.max := by
        rw [List.length_append]
        rw [Nat.succ_mul] at capacity
        omega
      let appended := alloc.vec.Vec.from (out.val ++ terms.val) room
      have roomAfter : appended.val.length + remaining * g.messageWords ≤ Usize.max := by
        simp only [appended, alloc.vec.Vec.from_val, List.length_append]
        rw [Nat.succ_mul] at capacity
        omega
      have countFits : count.val ≤ Usize.max := by
        simpa only [UScalar.rMax_eq_max, UScalar.max, Usize.max, Usize.numBits] using count.hrBounds
      obtain ⟨next, indexRun, indexValue⟩ := SlotIrEval.next_index i count.val live countFits
      have step : source_prepare.collect_terms_loop.body layout parts count evaluation out i = ok (cont (appended, next)) := by
        simp [source_prepare.collect_terms_loop.body, active, read, pieceRun,
          core.result.Result.Insts.CoreOpsTry.branch, append_run out terms room, indexRun, appended, bind_ok]
      obtain ⟨result, ran, view⟩ := ih next appended (by omega) roomAfter
      refine ⟨result, ?_, ?_⟩
      · unfold source_prepare.collect_terms_loop
        rw [loop]
        dsimp only
        rw [step, bind_ok]
        exact ran
      · rw [view, tail, collect_model_cons, admitted, indexValue]
        simp [appended, List.map_append, Option.map_map, Function.comp_def, List.append_assoc]

/-- The native collector preserves part order, and refuses an empty list as Rust does. -/
theorem native_collect_terms (g : SourceLayout) (layout : batch_claims.ClaimLayout) (geometry : LayoutView g layout)
    (parts : Slice accumulator.Part) (count : Usize) (evaluation : Bool) (readable : count.val ≤ parts.val.length)
    (space : count.val * g.messageWords ≤ Usize.max) :
    (do let result ← source_prepare.collect_terms layout parts count evaluation
        ok (observeDataPart result)) =
      ok (if count.val = 0 then none else collectModel g evaluation (parts.val.take count.val)) := by
  by_cases empty : count = 0#usize
  · simp [source_prepare.collect_terms, empty, observeDataPart]
  · have nonzero : count.val ≠ 0 := fun zero => empty (UScalar.eq_of_val_eq zero)
    let vacant := alloc.vec.Vec.new batch_claims.ClaimTerm
    have vacantRoom : vacant.val.length + count.val * g.messageWords ≤ Usize.max := by simpa [vacant, alloc.vec.Vec.new] using space
    obtain ⟨result, run, view⟩ := collect_loop g layout geometry parts count evaluation readable count.val 0#usize
      vacant (by simp) vacantRoom
    simp [source_prepare.collect_terms, empty, nonzero, run, view, vacant, alloc.vec.Vec.new]


/-- The total number of accepted data terms is bounded before either mask term is appended. -/
theorem collect_model_length (g : SourceLayout) (evaluation : Bool) (parts : List accumulator.Part) :
    ∀ terms, collectModel g evaluation parts = some terms → terms.length ≤ parts.length * g.messageWords := by
  induction parts with
  | nil =>
    intro terms ran
    simp [collectModel] at ran
    subst terms
    simp
  | cons head tail ih =>
    intro terms ran
    rw [collect_model_cons] at ran
    obtain ⟨first, firstRun, restRun⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨rest, tailRun, combined⟩ := Option.map_eq_some_iff.mp restRun
    rw [← combined, List.length_append, List.length_cons, Nat.succ_mul]
    calc
      first.length + rest.length ≤ g.messageWords + tail.length * g.messageWords :=
        Nat.add_le_add (model_part_length g head evaluation first firstRun) (ih rest tailRun)
      _ = tail.length * g.messageWords + g.messageWords := Nat.add_comm _ _

/-- The observed collector result witnesses a native return, including on a model refusal. -/
theorem native_collect_terms_result (g : SourceLayout) (layout : batch_claims.ClaimLayout)
    (geometry : LayoutView g layout) (parts : Slice accumulator.Part) (count : Usize) (evaluation : Bool)
    (readable : count.val ≤ parts.val.length) (space : count.val * g.messageWords ≤ Usize.max) :
    ∃ result, source_prepare.collect_terms layout parts count evaluation = ok result ∧
      observeDataPart result = (if count.val = 0 then none else collectModel g evaluation (parts.val.take count.val)) := by
  have observed := native_collect_terms g layout geometry parts count evaluation readable space
  cases run : source_prepare.collect_terms layout parts count evaluation with
  | ret result =>
    exact ⟨result, rfl, by simpa only [run, bind_ok, Result.ok.injEq] using observed⟩
  | vis effect continuation => simp [run] at observed
  | div => simp [run] at observed

end ClaimSource

#print axioms ClaimSource.native_collect_terms

#print axioms ClaimSource.collect_model_length
#print axioms ClaimSource.native_collect_terms_result
