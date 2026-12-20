import SlotConstDefinitionTableLeaves

set_option autoImplicit false
set_option Elab.async false
set_option linter.auxLemma false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec.Block ZK60.Exec.Slot

def SummandModels (calibration : Calibration) (words : Slice U64)
    (runtime : definition.Summand definition.Expression) (model : SubTerm Sym) : Prop :=
  ExpressionModels calibration words runtime.coefficient model.coef ∧
    List.Forall₂ FactorModels runtime.factors.val model.factors

def TermModels (calibration : Calibration) (words : Slice U64)
    (runtime : definition.Term definition.Expression) (model : Term Sym) : Prop :=
  ExpressionModels calibration words runtime.coefficient model.coef ∧
    List.Forall₂ (fun actual expected => actual.val = expected) runtime.wrapper.val model.wrapper ∧
    List.Forall₂ FactorModels runtime.factors.val model.inner

theorem read_summand_view (calibration : Calibration) (words : Slice U64)
    (small : ReaderWordsFit words) :
    ReaderImplements words (definition.read_summand words) (readSubWith (readCheckedSym calibration))
      (SummandModels calibration words) := by
  intro start item tail parsed
  have equation : (do
    let (value, rest) ← readCheckedSym calibration (codeSuffix words start)
    let (factors, after) ← readList readFactor rest
    pure (⟨value, factors⟩, after)) = some (item, tail) := parsed
  obtain ⟨⟨value, rest⟩, readValue, following⟩ := Option.bind_eq_some_iff.mp equation
  obtain ⟨⟨factors, after⟩, readFactors, output⟩ := Option.bind_eq_some_iff.mp following
  obtain ⟨sameItem, sameTail⟩ := Prod.mk.inj (Option.some.inj output)
  subst item tail
  obtain ⟨expr, middle, evalRead, coef, started, _, view⟩ :=
    expression_reader calibration words start value rest readValue
  obtain ⟨nativeFactors, finish, cursor, count, space, countRead, subtraction, fits, ran,
    related, progressed, safe, remaining⟩ :=
    read_vector_trace words small (definition.read_factor words) readFactor FactorModels
      (read_factor_view words small) middle factors after (view.symm ▸ readFactors)
  have reads : definition.read_summand_loop words cursor count
      (alloc.vec.Vec.with_capacity definition.FactorRef count) 0#usize true =
      ok (finish, nativeFactors, true) := by
    use_native_read_loop definition.read_summand_loop definition.read_summand_loop.body from ran
  exact ⟨⟨expr, nativeFactors⟩, finish,
    by simp [definition.read_summand, evalRead, countRead, subtraction, Nat.not_lt_of_ge fits, reads],
    ⟨coef, related⟩, by omega, safe, remaining⟩

theorem read_term_view (calibration : Calibration) (words : Slice U64)
    (small : ReaderWordsFit words) :
    ReaderImplements words (definition.read_term words) (readTermWith (readCheckedSym calibration))
      (TermModels calibration words) := by
  intro start item tail parsed
  have equation : (do
    let (value, rest) ← readCheckedSym calibration (codeSuffix words start)
    let (wrapper, more) ← readList word rest
    let (factors, after) ← readList readFactor more
    pure (⟨value, wrapper, factors⟩, after)) = some (item, tail) := parsed
  obtain ⟨⟨value, rest⟩, readValue, following⟩ := Option.bind_eq_some_iff.mp equation
  obtain ⟨⟨wrapper, more⟩, parsedWrapper, next⟩ := Option.bind_eq_some_iff.mp following
  obtain ⟨⟨factors, after⟩, parsedFactors, output⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨sameItem, sameTail⟩ := Prod.mk.inj (Option.some.inj output)
  subst item tail
  obtain ⟨expr, middle, evalRead, coef, started, _, source⟩ :=
    expression_reader calibration words start value rest readValue
  obtain ⟨nativeWrapper, afterWrapper, wrapperCursor, wrapperCount, wrapperSpace, countWrapper,
    subtractWrapper, fitsWrapper, ranWrapper, relatedWrapper, throughWrapper, _, newSource⟩ :=
    read_vector_trace words small (definition.take_index words) word (fun actual expected => actual.val = expected)
      (take_index_view words small) middle wrapper more (source.symm ▸ parsedWrapper)
  obtain ⟨nativeFactors, finish, factorCursor, factorCount, factorSpace, countFactors,
    subtractFactors, fitsFactors, ranFactors, relatedFactors, progressed, safe, remaining⟩ :=
    read_vector_trace words small (definition.read_factor words) readFactor FactorModels
      (read_factor_view words small) afterWrapper factors after (newSource.symm ▸ parsedFactors)
  have readsWrapper : definition.read_term_loop0 words wrapperCursor wrapperCount
      (alloc.vec.Vec.with_capacity Usize wrapperCount) 0#usize true =
      ok (afterWrapper, nativeWrapper, true) := by
    use_native_read_loop definition.read_term_loop0 definition.read_term_loop0.body from ranWrapper
  have readsFactors : definition.read_term_loop1 words factorCursor factorCount
      (alloc.vec.Vec.with_capacity definition.FactorRef factorCount) 0#usize true =
      ok (finish, nativeFactors, true) := by
    use_native_read_loop definition.read_term_loop1 definition.read_term_loop1.body from ranFactors
  exact ⟨⟨expr, nativeWrapper, nativeFactors⟩, finish, by
    simp [definition.read_term, evalRead, countWrapper, subtractWrapper, Nat.not_lt_of_ge fitsWrapper, readsWrapper,
      countFactors, subtractFactors, Nat.not_lt_of_ge fitsFactors, readsFactors],
    ⟨coef, relatedWrapper, relatedFactors⟩, by omega, safe, remaining⟩

def NodeModels (calibration : Calibration) (words : Slice U64) :
    definition.Node definition.Expression → Body Sym → Prop
  | .Affine nativeConstant nativeEntries, .affine constant entries =>
    ExpressionModels calibration words nativeConstant constant ∧
      List.Forall₂ (fun runtime model =>
        ExpressionModels calibration words runtime.1 model.1 ∧ runtime.2.val = model.2)
        nativeEntries.val entries
  | .Sum nativeTerms, .sum terms => List.Forall₂ (SummandModels calibration words) nativeTerms.val terms
  | _, _ => False

private theorem affineEntryModel_matches (calibration : Calibration) :
    readAffineEntryModel calibration = (do
      let index ← word
      pure (← readCheckedSym calibration, index)) := by
  funext bytes
  cases bytes with
  | nil => rfl
  | cons first rest =>
    cases view : readCheckedSym calibration rest with
    | none => simp [readAffineEntryModel, readIndexedModel, word, Bind.bind, Pure.pure, view]
    | some result =>
      rcases result with ⟨value, tail⟩
      simp [readAffineEntryModel, readIndexedModel, word, Bind.bind, Pure.pure, view]

theorem read_node_view (calibration : Calibration) (words : Slice U64)
    (small : ReaderWordsFit words) :
    ReaderImplements words (definition.read_node words) (readBodyWith (readCheckedSym calibration))
      (NodeModels calibration words) := by
  intro start item tail parsed
  cases source : codeSuffix words start with
  | nil => simp [readBodyWith, source, word, Bind.bind] at parsed
  | cons tag body =>
    have head : word (codeSuffix words start) = some (tag, body) := by simp [source, word]
    obtain ⟨opcode, middle, tagRead, value, advanced, _, rest⟩ := take_word_view words start tag body head
    rw [source] at parsed
    rcases tag with _ | _ | tag
    · have byte : opcode = (0#uscalar : U64) := by
        apply UScalar.eq_of_val_eq
        rw [value]
        decide +kernel
      have equation : (do
        let (value, rest) ← readCheckedSym calibration body
        let (entries, more) ← readList (readAffineEntryModel calibration) rest
        pure (Body.affine value entries, more)) = some (item, tail) := by
        rw [affineEntryModel_matches]
        exact parsed
      obtain ⟨⟨constant, operandTail⟩, readConstant, next⟩ := Option.bind_eq_some_iff.mp equation
      obtain ⟨⟨entries, after⟩, parsedEntries, output⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨sameItem, sameTail⟩ := Prod.mk.inj (Option.some.inj output)
      subst item tail
      obtain ⟨nativeConstant, operands, ranConstant, coef, opened, _, operandsView⟩ :=
        expression_reader calibration words middle constant operandTail (rest.symm ▸ readConstant)
      obtain ⟨nativeEntries, finish, cursor, count, space, readCount, subtraction, fits, ran,
        related, progressed, safe, remaining⟩ :=
        read_vector_trace words small (definition.read_affine_entry words) (readAffineEntryModel calibration)
          (fun runtime model => ExpressionModels calibration words runtime.1 model.1 ∧ runtime.2.val = model.2)
          (read_affine_entry_view calibration words small) operands entries after (operandsView.symm ▸ parsedEntries)
      have reads : definition.read_node_loop0 words cursor count
          (alloc.vec.Vec.with_capacity (definition.Expression × Usize) count) 0#usize true =
          ok (finish, nativeEntries, true) := by
        use_native_read_loop definition.read_node_loop0 definition.read_node_loop0.body from ran
      exact ⟨.Affine nativeConstant nativeEntries, finish, by
        simp [definition.read_node, tagRead, byte, ranConstant, readCount, subtraction, Nat.not_lt_of_ge fits,
          reads],
        ⟨coef, related⟩, by omega, safe, remaining⟩
    · have byte : opcode = (1#uscalar : U64) := by
        apply UScalar.eq_of_val_eq
        rw [value]
        decide +kernel
      have equation : (do
        let (terms, more) ← readList (readSubWith (readCheckedSym calibration)) body
        pure (Body.sum terms, more)) = some (item, tail) := parsed
      obtain ⟨⟨terms, after⟩, readTerms, output⟩ := Option.bind_eq_some_iff.mp equation
      obtain ⟨sameItem, sameTail⟩ := Prod.mk.inj (Option.some.inj output)
      subst item tail
      obtain ⟨nativeTerms, finish, cursor, count, space, readCount, subtraction, fits, ran,
        related, progressed, safe, remaining⟩ :=
        read_vector_trace words small (definition.read_summand words) (readSubWith (readCheckedSym calibration))
          (SummandModels calibration words) (read_summand_view calibration words small) middle terms after
          (rest.symm ▸ readTerms)
      have reads : definition.read_node_loop1 words cursor count
          (alloc.vec.Vec.with_capacity (definition.Summand definition.Expression) count) 0#usize true =
          ok (finish, nativeTerms, true) := by
        use_native_read_loop definition.read_node_loop1 definition.read_node_loop1.body from ran
      exact ⟨.Sum nativeTerms, finish, by
        simp [definition.read_node, tagRead, byte, readCount, subtraction, Nat.not_lt_of_ge fits, reads],
        related, by omega, safe, remaining⟩
    · simp [readBodyWith, word, reject, Bind.bind] at parsed

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.read_summand_view
#print axioms SlotVerify.TableBuilder.Native.read_term_view

#print axioms SlotVerify.TableBuilder.Native.read_node_view
