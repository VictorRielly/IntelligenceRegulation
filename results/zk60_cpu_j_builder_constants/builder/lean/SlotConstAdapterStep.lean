import SlotConstAdapterValues
import SlotConstAdapterChecks

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval slot_ir_eval.table_builder
open alloc.vec (Vec)
open SlotIrEval (spec_success)

private theorem vecMap_same {α : Type} (source : Vec α) (convert : α → α)
    (pointwise : ∀ value, convert value = value) : vecMap convert source = source := by
  have identity : convert = id := funext pointwise
  apply alloc.vec.Vec.ext
  simp [vecMap, identity]

@[simp] private theorem verifierWords_identity (source : Vec field.Fp2) :
    vecMap verifierWord source = source := vecMap_same source verifierWord verifierWord_identity

private def tableStep (prior : List Table × List accumulator.PrivateTable) (table : definition.ResolvedTable) :
    List Table × List accumulator.PrivateTable :=
  (prior.1 ++ [verifierTerminal table], prior.2 ++ (verifierClaim table).toList)

theorem adapter_tables_run (source : Vec definition.ResolvedTable) :
    table_adapter.adapt_loop0 source (alloc.vec.Vec.with_capacity Table (alloc.vec.Vec.len source))
      (alloc.vec.Vec.new accumulator.PrivateTable) =
      ok (vecMap verifierTerminal source, vecFilterMap verifierClaim source) := by
  let view := fun (remaining : List definition.ResolvedTable) (out : Vec Table × Vec accumulator.PrivateTable)
      (model : List Table × List accumulator.PrivateTable) =>
    out.1.val = model.1 ∧ out.2.val = model.2 ∧
      out.1.val.length + remaining.length = source.val.length ∧ out.2.val.length ≤ out.1.val.length
  let body := fun (state : Vec definition.ResolvedTable × (Vec Table × Vec accumulator.PrivateTable)) =>
    table_adapter.adapt_loop0.body state.1 state.2.1 state.2.2
  have atEnd : ∀ iter state, iter.val = [] → body (iter, state) = ok (done state) := by
    intro iter state finished
    rcases state with ⟨tables, privateTables⟩
    simp only [body, table_adapter.adapt_loop0.body, owned_next_empty iter finished, bind_ok]
    unfold_generated_matches
    rfl
  have advances : ∀ iter state expected first rest, iter.val = first :: rest →
      view (first :: rest) state expected →
      ∃ iter' state', body (iter, state) = ok (cont (iter', state')) ∧ iter'.val = rest ∧
        view rest state' (tableStep expected first) := by
    intro iter state expected first rest contents ready
    rcases state with ⟨tables, claims⟩
    obtain ⟨exactTables, exactClaims, size, claimSize⟩ := ready
    dsimp only [Prod.fst, Prod.snd] at exactTables exactClaims size claimSize
    have room : tables.val.length < Usize.max := by
      have limit := source.property
      simp only [List.length_cons] at size
      omega
    have claimRoom : claims.val.length < Usize.max := by omega
    obtain ⟨iter', read, restView⟩ := owned_next_cons iter first rest contents
    obtain ⟨tables', pushed, tableList⟩ := spec_success
      (alloc.vec.Vec.push_spec tables (verifierTerminal first) room)
    have tableSize : tables'.val.length = tables.val.length + 1 := by simp [tableList]
    change tables.val.length + rest.length + 1 = source.val.length at size
    cases first with
    | Eq start point =>
      refine ⟨iter', (tables', claims), ?_, restView, ?_, ?_, by dsimp only [Prod.fst]; omega, by dsimp only [Prod.fst, Prod.snd]; omega⟩
      · simp only [verifierTerminal, verifierWords_identity] at pushed
        simp only [body, table_adapter.adapt_loop0.body, read, bind_ok]
        unfold_generated_matches
        change Aeneas.Std.bind (alloc.vec.Vec.push tables (Table.Eq start point)) _ = _
        rw [pushed, bind_ok]
      · simpa only [tableStep, Prod.fst, ← exactTables] using tableList
      · simpa [tableStep, verifierClaim] using exactClaims
    | Public values =>
      refine ⟨iter', (tables', claims), ?_, restView, ?_, ?_, by dsimp only [Prod.fst]; omega, by dsimp only [Prod.fst, Prod.snd]; omega⟩
      · simp only [verifierTerminal, verifierWords_identity] at pushed
        simp only [body, table_adapter.adapt_loop0.body, read, bind_ok]
        unfold_generated_matches
        change Aeneas.Std.bind (alloc.vec.Vec.push tables (Table.Public values)) _ = _
        rw [pushed, bind_ok]
      · simpa only [tableStep, Prod.fst, ← exactTables] using tableList
      · simpa [tableStep, verifierClaim] using exactClaims
    | Private table =>
      obtain ⟨claims', pushedClaim, claimList⟩ := spec_success
        (alloc.vec.Vec.push_spec claims (verifierPrivate table) claimRoom)
      have claimSize' : claims'.val.length = claims.val.length + 1 := by simp [claimList]
      refine ⟨iter', (tables', claims'), ?_, restView, ?_, ?_, by dsimp only [Prod.fst]; omega, by dsimp only [Prod.fst, Prod.snd]; omega⟩
      · simp only [verifierTerminal] at pushed
        simp only [body, table_adapter.adapt_loop0.body, read, bind_ok]
        unfold_generated_matches
        change Aeneas.Std.bind (alloc.vec.Vec.push tables Table.Private) _ = _
        rw [pushed, bind_ok, convert_private_runs, bind_ok, pushedClaim, bind_ok]
      · simpa only [tableStep, Prod.fst, ← exactTables] using tableList
      · simp [tableStep, verifierClaim, claimList, exactClaims]
  obtain ⟨out, ran, listTables, listClaims, _, _⟩ := owned_fold tableStep body view atEnd advances source.val
    source (alloc.vec.Vec.with_capacity Table (alloc.vec.Vec.len source), alloc.vec.Vec.new accumulator.PrivateTable)
    ([], []) rfl (by simp [view, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  have fold (tables : List definition.ResolvedTable) (start : List Table × List accumulator.PrivateTable) :
      tables.foldl tableStep start =
        (start.1 ++ tables.map verifierTerminal, start.2 ++ tables.filterMap verifierClaim) := by
    induction tables generalizing start with
    | nil => simp
    | cons head tail ih =>
      cases head <;> simp [tableStep, List.filterMap_cons, verifierClaim, ih, List.append_assoc]
  have terminalEq : out.1 = vecMap verifierTerminal source := by
    apply alloc.vec.Vec.ext
    simpa [fold, vecMap] using listTables
  have claimEq : out.2 = vecFilterMap verifierClaim source := by
    apply alloc.vec.Vec.ext
    simpa [fold, vecFilterMap] using listClaims
  have actual : table_adapter.adapt_loop0 source
      (alloc.vec.Vec.with_capacity Table (alloc.vec.Vec.len source))
      (alloc.vec.Vec.new accumulator.PrivateTable) = ok out := ran
  rw [actual, ← terminalEq, ← claimEq]

theorem adapter_runs (result : definition.Definition) (layout : table_adapter.StepLayout)
    (valid : DefinitionIndicesFit result) :
    table_adapter.adapt result layout =
      ok (.Ok (definitionData layout.ordinal layout.shape layout.kind result)) := by
  have nodes : table_adapter.adapt_loop1 result.nodes
      (alloc.vec.Vec.with_capacity NodeBody (alloc.vec.Vec.len result.nodes)) =
      ok (vecMap verifierNode result.nodes) := by
    unfold table_adapter.adapt_loop1
    apply owned_map_loop result.nodes table_adapter.convert_node verifierNode
    · intro node _
      exact convert_node_runs node
    · expose_owned_map table_adapter.adapt_loop1.body with node => rfl
  have terms : table_adapter.adapt_loop2 result.terms
      (alloc.vec.Vec.with_capacity SlotTerm (alloc.vec.Vec.len result.terms)) =
      ok (vecMap verifierTerm result.terms) := by
    unfold table_adapter.adapt_loop2
    apply owned_map_loop result.terms table_adapter.convert_term verifierTerm
    · intro term _
      exact convert_term_runs term
    · expose_owned_map table_adapter.adapt_loop2.body with term => rfl
  have hosted : vecMap (fun value => value) result.hosted = result.hosted := vecMap_same result.hosted id (fun _ => rfl)
  simp [table_adapter.adapt, definition_fits_true result valid, adapter_tables_run, nodes, terms,
    bind_into_iter, definitionData, hosted, bind_ok]

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.adapter_tables_run
#print axioms SlotVerify.TableBuilder.Native.adapter_runs
