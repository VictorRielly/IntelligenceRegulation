import SlotConstDefinitionTableLeaves
import SlotConstNativeDefinition

set_option autoImplicit false
set_option Elab.async false
set_option linter.auxLemma false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec.Block

def CoordinateModels (calibration : Calibration) (words : Slice U64) :
    definition.TableCoordinate definition.Expression → CoordS → Prop
  | .Challenge actual, .rho expected | .Complement actual, .flip expected => actual.val = expected
  | .Fixed actual, .fixed expected => ExpressionModels calibration words actual expected
  | _, _ => False

structure LayoutModels (layout : definition.Layout) (stage : StageInputs) : Prop where
  incoming : layout.incoming_row.val = stage.ioIn
  outgoing : layout.outgoing_row.val = stage.ioOut

def maskRowModel (stage : StageInputs) (source : Cm) : Reader Nat :=
  match source with
  | .inp => pure stage.ioIn
  | .out => pure stage.ioOut
  | _ => word

theorem read_coordinate_view (calibration : Calibration) (words : Slice U64)
    (small : ReaderWordsFit words) :
    ReaderImplements words (definition.read_coordinate words) (readCoordWith (readCheckedSym calibration))
      (CoordinateModels calibration words) := by
  intro start item tail parsed
  cases source : codeSuffix words start with
  | nil => simp [readCoordWith, source, word, Bind.bind] at parsed
  | cons tag body =>
    have head : word (codeSuffix words start) = some (tag, body) := by simp [source, word]
    obtain ⟨opcode, middle, tagRead, value, advanced, _, rest⟩ := take_word_view words start tag body head
    rw [source] at parsed
    rcases tag with _ | _ | _ | tag
    · have byte : opcode = (0#uscalar : U64) := by
        apply UScalar.eq_of_val_eq
        rw [value]
        decide +kernel
      have equation : (do
        let (index, remaining) ← word body
        pure (CoordS.rho index, remaining)) = some (item, tail) := parsed
      obtain ⟨⟨index, remaining⟩, readIndex, output⟩ := Option.bind_eq_some_iff.mp equation
      obtain ⟨sameItem, sameTail⟩ := Prod.mk.inj (Option.some.inj output)
      subst item tail
      obtain ⟨nativeIndex, finish, ran, related, progressed, safe, more⟩ :=
        take_index_view words small middle index remaining (rest.symm ▸ readIndex)
      exact ⟨.Challenge nativeIndex, finish,
        by simp [definition.read_coordinate, tagRead, byte, ran],
        related, by omega, safe, more⟩
    · have byte : opcode = (1#uscalar : U64) := by
        apply UScalar.eq_of_val_eq
        rw [value]
        decide +kernel
      have equation : (do
        let (index, remaining) ← word body
        pure (CoordS.flip index, remaining)) = some (item, tail) := parsed
      obtain ⟨⟨index, remaining⟩, readIndex, output⟩ := Option.bind_eq_some_iff.mp equation
      obtain ⟨sameItem, sameTail⟩ := Prod.mk.inj (Option.some.inj output)
      subst item tail
      obtain ⟨nativeIndex, finish, ran, related, progressed, safe, more⟩ :=
        take_index_view words small middle index remaining (rest.symm ▸ readIndex)
      exact ⟨.Complement nativeIndex, finish,
        by simp [definition.read_coordinate, tagRead, byte, ran],
        related, by omega, safe, more⟩
    · have byte : opcode = (2#uscalar : U64) := by
        apply UScalar.eq_of_val_eq
        rw [value]
        decide +kernel
      have equation : (do
        let (symbol, remaining) ← readCheckedSym calibration body
        pure (CoordS.fixed symbol, remaining)) = some (item, tail) := parsed
      obtain ⟨⟨symbol, remaining⟩, readSymbol, output⟩ := Option.bind_eq_some_iff.mp equation
      obtain ⟨sameItem, sameTail⟩ := Prod.mk.inj (Option.some.inj output)
      subst item tail
      obtain ⟨nativeExpr, finish, ran, related, progressed, safe, more⟩ :=
        expression_reader calibration words middle symbol remaining (rest.symm ▸ readSymbol)
      exact ⟨.Fixed nativeExpr, finish,
        by simp [definition.read_coordinate, tagRead, byte, ran],
        related, by omega, safe, more⟩
    · simp [readCoordWith, word, reject, Bind.bind] at parsed

theorem read_commitment_view (words : Slice U64) :
    ReaderImplements words (definition.read_commitment words) readCm
      (fun native model => modelCommitment native = model) := by
  intro start item tail parsed
  cases source : codeSuffix words start with
  | nil => simp [readCm, source, word, Bind.bind] at parsed
  | cons tag body =>
    have head : word (codeSuffix words start) = some (tag, body) := by simp [source, word]
    obtain ⟨opcode, middle, tagRead, value, advanced, safe, rest⟩ := take_word_view words start tag body head
    rw [source] at parsed
    rcases tag with _ | _ | _ | _ | tag
    · have result : (Cm.a, body) = (item, tail) := parsed |> Option.some.inj
      have byte : opcode = (0#uscalar : U64) := by
        apply UScalar.eq_of_val_eq
        rw [value]
        decide +kernel
      exact ⟨.Activation, middle, by simp [definition.read_commitment, tagRead, byte],
        congrArg Prod.fst result, advanced, safe, rest.trans (congrArg Prod.snd result)⟩
    · have result : (Cm.h, body) = (item, tail) := parsed |> Option.some.inj
      have byte : opcode = (1#uscalar : U64) := by
        apply UScalar.eq_of_val_eq
        rw [value]
        decide +kernel
      exact ⟨.Helper, middle, by simp [definition.read_commitment, tagRead, byte],
        congrArg Prod.fst result, advanced, safe, rest.trans (congrArg Prod.snd result)⟩
    · have result : (Cm.inp, body) = (item, tail) := parsed |> Option.some.inj
      have byte : opcode = (2#uscalar : U64) := by
        apply UScalar.eq_of_val_eq
        rw [value]
        decide +kernel
      exact ⟨.Incoming, middle, by simp [definition.read_commitment, tagRead, byte],
        congrArg Prod.fst result, advanced, safe, rest.trans (congrArg Prod.snd result)⟩
    · have result : (Cm.out, body) = (item, tail) := parsed |> Option.some.inj
      have byte : opcode = (3#uscalar : U64) := by
        apply UScalar.eq_of_val_eq
        rw [value]
        decide +kernel
      exact ⟨.Outgoing, middle, by simp [definition.read_commitment, tagRead, byte],
        congrArg Prod.fst result, advanced, safe, rest.trans (congrArg Prod.snd result)⟩
    · simp [readCm, word, reject, Bind.bind] at parsed

theorem read_mask_view (stage : StageInputs) (words : Slice U64) (small : ReaderWordsFit words)
    (layout : definition.Layout) (rows : LayoutModels layout stage)
    (source : definition.CommitmentSource) (start : Usize) (within : start.val ≤ words.length)
    (row : Nat) (tail : List Nat)
    (parsed : maskRowModel stage (modelCommitment source) (codeSuffix words start) = some (row, tail)) :
    ∃ value finish, definition.read_mask_row words start source layout = ok (some value, finish) ∧
      value.val = row ∧ start.val ≤ finish.val ∧ finish.val ≤ words.length ∧ codeSuffix words finish = tail := by
  cases source with
  | Activation =>
    obtain ⟨value, finish, ran, related, moved, safe, rest⟩ := take_index_view words small start row tail parsed
    exact ⟨value, finish, by simpa [definition.read_mask_row] using ran, related, Nat.le_of_lt moved, safe, rest⟩
  | Helper =>
    obtain ⟨value, finish, ran, related, moved, safe, rest⟩ := take_index_view words small start row tail parsed
    exact ⟨value, finish, by simpa [definition.read_mask_row] using ran, related, Nat.le_of_lt moved, safe, rest⟩
  | Incoming =>
    have heads : (stage.ioIn, codeSuffix words start) = (row, tail) := Option.some.inj parsed
    exact ⟨layout.incoming_row, start, by simp [definition.read_mask_row],
      rows.incoming.trans (congrArg Prod.fst heads), Nat.le_refl _, within, congrArg Prod.snd heads⟩
  | Outgoing =>
    have heads : (stage.ioOut, codeSuffix words start) = (row, tail) := Option.some.inj parsed
    exact ⟨layout.outgoing_row, start, by simp [definition.read_mask_row],
      rows.outgoing.trans (congrArg Prod.fst heads), Nat.le_refl _, within, congrArg Prod.snd heads⟩

def PrivateModels (calibration : Calibration) (words : Slice U64)
    (runtime : definition.PrivateTable definition.Expression) (model : PrivS) : Prop :=
  modelCommitment runtime.commitment = model.cm ∧
    runtime.log_size.val = model.log ∧ runtime.mask_row.val = model.maskRow ∧
    runtime.extension_round.val = model.extRound ∧
    List.Forall₂ SliceModels runtime.slices.val model.slices ∧
    List.Forall₂ (CoordinateModels calibration words) runtime.point.val model.coords

def TableModels (calibration : Calibration) (words : Slice U64) :
    definition.TableEntry definition.Expression → TabS → Prop
  | .Eq start point, .eq modelPoint modelStart =>
    start.val = modelStart ∧ List.Forall₂ (ExpressionModels calibration words) point.val modelPoint
  | .Public index, .pub modelIndex => index.val = modelIndex
  | .Private table, .priv modelTable => PrivateModels calibration words table modelTable
  | _, _ => False

theorem read_table_view (stage : StageInputs) (words : Slice U64) (small : ReaderWordsFit words)
    (layout : definition.Layout) (rows : LayoutModels layout stage) :
    ReaderImplements words (fun cursor => definition.read_table words cursor layout)
      (readTabWith stage (readCheckedSym stage.calibration)) (TableModels stage.calibration words) := by
  intro start item tail parsed
  cases source : codeSuffix words start with
  | nil => simp [readTabWith, source, word, Bind.bind] at parsed
  | cons tag body =>
    have head : word (codeSuffix words start) = some (tag, body) := by simp [source, word]
    obtain ⟨opcode, middle, tagRead, value, advanced, _, view⟩ := take_word_view words start tag body head
    rw [source] at parsed
    rcases tag with _ | _ | _ | tag
    · have byte : opcode = (0#uscalar : U64) := by
        apply UScalar.eq_of_val_eq
        rw [value]
        decide +kernel
      have equation : (do
        let (index, rest) ← word body
        let (point, after) ← readList (readCheckedSym stage.calibration) rest
        pure (TabS.eq point index, after)) = some (item, tail) := parsed
      obtain ⟨⟨offset, rest⟩, readOffset, next⟩ := Option.bind_eq_some_iff.mp equation
      obtain ⟨⟨point, after⟩, readPoint, result⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨sameItem, sameTail⟩ := Prod.mk.inj (Option.some.inj result)
      subst item tail
      obtain ⟨nativeOffset, afterOffset, ranOffset, exactOffset, moved, _, sourcePoint⟩ :=
        take_index_view words small middle offset rest (view.symm ▸ readOffset)
      obtain ⟨nativePoint, finish, cursor, count, space, readCount, subtraction, fits, ran,
        related, progressed, safe, remaining⟩ :=
        read_vector_trace words small (definition.read_expression words) (readCheckedSym stage.calibration)
          (ExpressionModels stage.calibration words) (expression_reader stage.calibration words) afterOffset
          point after (sourcePoint.symm ▸ readPoint)
      have reads : definition.read_table_loop0 words cursor count
          (alloc.vec.Vec.with_capacity definition.Expression count) 0#usize true =
          ok (finish, nativePoint, true) := by
        use_native_read_loop definition.read_table_loop0 definition.read_table_loop0.body from ran
      exact ⟨.Eq nativeOffset nativePoint, finish,
        by simp [definition.read_table, tagRead, byte, ranOffset, readCount, subtraction,
          Nat.not_lt_of_ge fits, reads],
        ⟨exactOffset, related⟩, by omega, safe, remaining⟩
    · have byte : opcode = (1#uscalar : U64) := by
        apply UScalar.eq_of_val_eq
        rw [value]
        decide +kernel
      have equation : (do
        let (index, remaining) ← word body
        pure (TabS.pub index, remaining)) = some (item, tail) := parsed
      obtain ⟨⟨index, remaining⟩, readIndex, output⟩ := Option.bind_eq_some_iff.mp equation
      obtain ⟨sameItem, sameTail⟩ := Prod.mk.inj (Option.some.inj output)
      subst item tail
      obtain ⟨nativeIndex, finish, ran, related, progressed, safe, more⟩ :=
        take_index_view words small middle index remaining (view.symm ▸ readIndex)
      exact ⟨.Public nativeIndex, finish,
        by simp [definition.read_table, tagRead, byte, ran],
        related, by omega, safe, more⟩
    · have byte : opcode = (2#uscalar : U64) := by
        apply UScalar.eq_of_val_eq
        rw [value]
        decide +kernel
      have equation : (do
        let (cm, rest) ← readCm body
        let (size, more) ← word rest
        let (mask, afterMask) ← maskRowModel stage cm more
        let (extension, afterExtension) ← word afterMask
        let (slices, afterSlices) ← readList readSliceModel afterExtension
        let (point, after) ← readList (readCoordWith (readCheckedSym stage.calibration)) afterSlices
        pure (TabS.priv ⟨cm, slices, size, point, mask, extension⟩, after)) = some (item, tail) := by
        refine Eq.trans ?_ parsed
        simp [readTabWith, maskRowModel, readSliceModel, word, Bind.bind, Pure.pure]
        cases selected : readCm body with
        | none => simp
        | some pair =>
          rcases pair with ⟨cm, remaining⟩
          cases cm <;> simp [word]
      obtain ⟨⟨cm, rest⟩, readCm, next⟩ := Option.bind_eq_some_iff.mp equation
      obtain ⟨⟨size, more⟩, readSize, next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨⟨mask, afterMask⟩, readMask, next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨⟨extension, afterExtension⟩, readExtension, next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨⟨slices, afterSlices⟩, readSlices, next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨⟨point, after⟩, readPoint, result⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨sameItem, sameTail⟩ := Prod.mk.inj (Option.some.inj result)
      subst item tail
      obtain ⟨nativeCm, afterCm, ranCm, exactCm, movedCm, _, sourceAfterCm⟩ :=
        read_commitment_view words middle cm rest (view.symm ▸ readCm)
      obtain ⟨nativeSize, atMask, ranSize, exactSize, movedSize, sizeSafe, sourceMask⟩ :=
        take_index_view words small afterCm size more (sourceAfterCm.symm ▸ readSize)
      have parsedMask : maskRowModel stage (modelCommitment nativeCm) (codeSuffix words atMask) =
          some (mask, afterMask) := by rwa [exactCm, sourceMask]
      obtain ⟨nativeMask, atExtension, ranMask, exactMask, movedMask, _, sourceExtension⟩ :=
        read_mask_view stage words small layout rows nativeCm atMask sizeSafe mask afterMask parsedMask
      obtain ⟨nativeExtension, atSlices, ranExtension, exactExtension, movedExtension, _, sourceSlices⟩ :=
        take_index_view words small atExtension extension afterExtension (sourceExtension.symm ▸ readExtension)
      obtain ⟨nativeSlices, atPoint, sliceCursor, sliceCount, sliceSpace, countSlices, subtractSlices,
        fitsSlices, ranSlices, relatedSlices, movedSlices, _, sourcePoint⟩ :=
        read_vector_trace words small (definition.read_private_slice words) readSliceModel SliceModels
          (read_private_slice_view words small) atSlices slices afterSlices (sourceSlices.symm ▸ readSlices)
      obtain ⟨nativePoint, finish, pointCursor, pointCount, pointSpace, countPoint, subtractPoint,
        fitsPoint, ranPoint, relatedPoint, movedPoint, safe, remaining⟩ :=
        read_vector_trace words small (definition.read_coordinate words)
          (readCoordWith (readCheckedSym stage.calibration)) (CoordinateModels stage.calibration words)
          (read_coordinate_view stage.calibration words small) atPoint point after (sourcePoint.symm ▸ readPoint)
      have readsSlices : definition.read_table_loop1 words sliceCursor sliceCount
          (alloc.vec.Vec.with_capacity (Usize × Bool) sliceCount) 0#usize true =
          ok (atPoint, nativeSlices, true) := by
        use_native_read_loop definition.read_table_loop1 definition.read_table_loop1.body from ranSlices
      have readsPoint : definition.read_table_loop2 words pointCursor pointCount
          (alloc.vec.Vec.with_capacity (definition.TableCoordinate definition.Expression) pointCount)
          0#usize true = ok (finish, nativePoint, true) := by
        use_native_read_loop definition.read_table_loop2 definition.read_table_loop2.body from ranPoint
      exact ⟨.Private ⟨nativeCm, nativeSlices, nativeSize, nativePoint, nativeMask, nativeExtension⟩,
        finish, by
          simp [definition.read_table, tagRead, byte, ranCm, ranSize, ranMask, ranExtension,
            countSlices, subtractSlices, Nat.not_lt_of_ge fitsSlices, readsSlices, countPoint, subtractPoint,
            Nat.not_lt_of_ge fitsPoint, readsPoint],
        ⟨exactCm, exactSize, exactMask, exactExtension, relatedSlices, relatedPoint⟩,
        by omega, safe, remaining⟩
    · simp [readTabWith, word, reject, Bind.bind] at parsed

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.read_coordinate_view
#print axioms SlotVerify.TableBuilder.Native.read_commitment_view
#print axioms SlotVerify.TableBuilder.Native.read_mask_view

#print axioms SlotVerify.TableBuilder.Native.read_table_view
