import SlotConstDefinitionIrReader
import SlotConstDefinitionTableReader

set_option autoImplicit false
set_option Elab.async false
set_option linter.auxLemma false
set_option maxHeartbeats 900000

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec.Block ZK60.Exec.Slot

structure TemplateModels (calibration : Calibration) (words : Slice U64)
    (runtime : definition.Template) (model : SlotS) : Prop where
  tables : List.Forall₂ (TableModels calibration words) runtime.body.tables.val model.tabs
  nodes : List.Forall₂ (NodeModels calibration words) runtime.body.nodes.val model.ir.nodes
  terms : List.Forall₂ (TermModels calibration words) runtime.body.terms.val model.ir.terms
  hosted : List.Forall₂
    (fun native symbolic => native.1.val = symbolic.1 ∧ ExpressionModels calibration words native.2 symbolic.2)
    runtime.body.hosted.val model.hosted
  nonzero : List.Forall₂ (ExpressionModels calibration words) runtime.nonzero.val model.nonzero

theorem decode_template_view (stage : StageInputs) (words : Slice U64) (small : ReaderWordsFit words)
    (layout : definition.Layout) (rows : LayoutModels layout stage) (program : SlotS)
    (parsed : decodeCheckedSlot stage (words.val.map UScalar.val) = some program) :
    ∃ decoded, definition.decode words layout = ok (some decoded) ∧
      TemplateModels stage.calibration words decoded program := by
  let expr := readCheckedSym stage.calibration
  have equation : (do
    let (slot, tail) ← readSlotWith stage expr (codeSuffix words 0#usize)
    if tail.isEmpty then some slot else none) = some program := parsed
  obtain ⟨⟨slot, tail⟩, opened, output⟩ := Option.bind_eq_some_iff.mp equation
  cases tail with
  | cons head rest => simp at output
  | nil =>
    have same : slot = program := by simpa using output
    subst program
    have fields : (do
      let (tables, afterTables) ← readList (readTabWith stage expr) (codeSuffix words 0#usize)
      let (nodes, afterNodes) ← readList (readBodyWith expr) afterTables
      let (terms, afterTerms) ← readList (readTermWith expr) afterNodes
      let (hosted, afterHosted) ← readList (readIndexedModel stage.calibration) afterTerms
      let (nonzero, after) ← readList expr afterHosted
      pure (⟨tables, ⟨nodes, terms⟩, hosted, nonzero⟩, after)) = some (slot, []) := opened
    obtain ⟨⟨tables, afterTables⟩, parseTables, next⟩ := Option.bind_eq_some_iff.mp fields
    obtain ⟨⟨nodes, afterNodes⟩, parseNodes, next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨⟨terms, afterTerms⟩, parseTerms, next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨⟨hosted, afterHosted⟩, parseHosted, next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨⟨nonzero, after⟩, parseNonzero, result⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨sameSlot, sameRest⟩ := Prod.mk.inj (Option.some.inj result)
    subst slot after
    obtain ⟨nativeTables, atNodes, tableCursor, tableCount, tableSpace, countTables, subtractTables,
      fitsTables, ranTables, relatedTables, _, _, sourceNodes⟩ :=
      read_vector_trace words small (fun cursor => definition.read_table words cursor layout)
        (readTabWith stage expr) (TableModels stage.calibration words) (read_table_view stage words small layout rows)
        0#usize tables afterTables parseTables
    obtain ⟨nativeNodes, atTerms, nodeCursor, nodeCount, nodeSpace, countNodes, subtractNodes,
      fitsNodes, ranNodes, relatedNodes, _, _, sourceTerms⟩ :=
      read_vector_trace words small (definition.read_node words) (readBodyWith expr)
        (NodeModels stage.calibration words) (read_node_view stage.calibration words small) atNodes nodes
        afterNodes (sourceNodes.symm ▸ parseNodes)
    obtain ⟨nativeTerms, atHosted, termCursor, termCount, termSpace, countTerms, subtractTerms,
      fitsTerms, ranTerms, relatedTerms, _, _, sourceHosted⟩ :=
      read_vector_trace words small (definition.read_term words) (readTermWith expr)
        (TermModels stage.calibration words) (read_term_view stage.calibration words small) atTerms terms
        afterTerms (sourceTerms.symm ▸ parseTerms)
    obtain ⟨nativeHosted, atNonzero, hostedCursor, hostedCount, hostedSpace, countHosted, subtractHosted,
      fitsHosted, ranHosted, relatedHosted, _, _, sourceNonzero⟩ :=
      read_vector_trace words small (definition.read_indexed_expression words) (readIndexedModel stage.calibration)
        (fun native model => native.1.val = model.1 ∧ ExpressionModels stage.calibration words native.2 model.2)
        (read_indexed_expression_view stage.calibration words small) atHosted hosted afterHosted
        (sourceHosted.symm ▸ parseHosted)
    obtain ⟨nativeNonzero, finish, nonzeroCursor, nonzeroCount, nonzeroSpace, countNonzero, subtractNonzero,
      fitsNonzero, ranNonzero, relatedNonzero, _, within, sourceEnd⟩ :=
      read_vector_trace words small (definition.read_expression words) expr
        (ExpressionModels stage.calibration words) (expression_reader stage.calibration words) atNonzero
        nonzero [] (sourceNonzero.symm ▸ parseNonzero)
    have cursorEnds : finish = Slice.len words := by
      apply UScalar.eq_of_val_eq
      rw [Slice.len_val]
      have empty : words.val.drop finish.val = [] := by simpa [codeSuffix] using sourceEnd
      have passed : words.length ≤ finish.val := List.drop_eq_nil_iff.mp empty
      omega
    have readsTables : definition.decode_loop0 words layout tableCursor tableCount
        (alloc.vec.Vec.with_capacity (definition.TableEntry definition.Expression) tableCount)
        0#usize true = ok (atNodes, nativeTables, true) := by
      use_native_read_loop definition.decode_loop0 definition.decode_loop0.body from ranTables
    have readsNodes : definition.decode_loop1 words nodeCursor nodeCount
        (alloc.vec.Vec.with_capacity (definition.Node definition.Expression) nodeCount)
        0#usize true = ok (atTerms, nativeNodes, true) := by
      use_native_read_loop definition.decode_loop1 definition.decode_loop1.body from ranNodes
    have readsTerms : definition.decode_loop2 words termCursor termCount
        (alloc.vec.Vec.with_capacity (definition.Term definition.Expression) termCount)
        0#usize true = ok (atHosted, nativeTerms, true) := by
      use_native_read_loop definition.decode_loop2 definition.decode_loop2.body from ranTerms
    have readsHosted : definition.decode_loop3 words hostedCursor hostedCount
        (alloc.vec.Vec.with_capacity (Usize × definition.Expression) hostedCount)
        0#usize true = ok (atNonzero, nativeHosted, true) := by
      use_native_read_loop definition.decode_loop3 definition.decode_loop3.body from ranHosted
    have readsNonzero : definition.decode_loop4 words nonzeroCursor nonzeroCount
        (alloc.vec.Vec.with_capacity definition.Expression nonzeroCount)
        0#usize true = ok (finish, nativeNonzero, true) := by
      use_native_read_loop definition.decode_loop4 definition.decode_loop4.body from ranNonzero
    refine ⟨⟨⟨nativeTables, nativeNodes, nativeTerms, nativeHosted⟩, nativeNonzero⟩, ?_,
      ⟨relatedTables, relatedNodes, relatedTerms, relatedHosted, relatedNonzero⟩⟩
    simp [definition.decode, countTables, subtractTables, Nat.not_lt_of_ge fitsTables, readsTables,
      countNodes, subtractNodes, Nat.not_lt_of_ge fitsNodes, readsNodes,
      countTerms, subtractTerms, Nat.not_lt_of_ge fitsTerms, readsTerms,
      countHosted, subtractHosted, Nat.not_lt_of_ge fitsHosted, readsHosted,
      countNonzero, subtractNonzero, Nat.not_lt_of_ge fitsNonzero, readsNonzero, cursorEnds]

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.decode_template_view
