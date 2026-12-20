import FrameReads

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

namespace JointFrame

open Aeneas Aeneas.Std Result wire_field_reader
open ZK60.Exec.Block
open private WireFieldReader.spec_success WireFieldReader.proposed_fp2_vec_result WireFieldReader.readManyLoop
  WireFieldReader.readManyLoop_result WireFieldReader.readManyBody WireFieldReader.observeResult WireFieldReader.modelFp2
  from WireFieldReaderBridge
open alloc.vec (Vec)

private def pairVectorSpec (width : Usize) (bytes : Slice U8) (pos : Nat) :
    Except String (List ZK60.Exec.Fp2) × Nat :=
  WireFieldReader.readManySpec WireFieldReader.fp2Spec bytes width.val [] pos

private theorem pair_vector_bound (width : Usize) (bytes : Slice U8) (pos : Nat) (inside : pos ≤ bytes.length) :
    (pairVectorSpec width bytes pos).2 ≤ bytes.length :=
  many_step_bounded WireFieldReader.fp2Spec fp2_step_bounded bytes width.val pos inside []

private theorem empty_list_prefix {α β : Type} (result : Except String (List α × β)) :
    result.map (fun value => ([] ++ value.1, value.2)) = result := by
  cases result with
  | error err => rfl
  | ok value => cases value; rfl

private theorem pair_vector_cursor (width : Usize) (bytes : Slice U8) (pos : Nat)
    (inside : pos ≤ bytes.length) :
    observeAt id bytes (pairVectorSpec width bytes pos) =
      rdMany rdFp2 width.val (remainingBytes bytes pos) := by
  unfold pairVectorSpec
  rw [read_many_current WireFieldReader.fp2Spec rdFp2 fp2_step_bounded fp2_current bytes width.val pos inside [],
    empty_list_prefix]

private theorem frame_rounds_loop_eq (reader : Reader) (count width : Usize)
    (rounds : Vec (Vec Fp2)) (index : Usize) :
    Reader.frame_rounds_loop reader count width rounds index =
      WireFieldReader.readManyLoop (fun r => Reader.proposed_fp2_vec r width) count reader rounds index := by
  unfold Reader.frame_rounds_loop WireFieldReader.readManyLoop
  congr 1
  funext state
  rcases state with ⟨r, out, i⟩
  unfold Reader.frame_rounds_loop.body WireFieldReader.readManyBody
  by_cases active : i < count
  · simp only [active, ↓reduceIte]
    congr 1
    funext step
    rcases step with ⟨result, after⟩
    cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch]
  · simp [active]

theorem native_rounds_view (bytes : Slice U8) (pos count width : Usize) (inside : pos.val ≤ bytes.length) :
    ∃ r next, Reader.frame_rounds ⟨bytes, pos⟩ count width = ok (r, ⟨bytes, next⟩) ∧
      next.val ≤ bytes.length ∧
      readView (fun out => out.val.map modelPairs) bytes r next.val =
        rdMany (rdMany rdFp2 width.val) count.val (remainingBytes bytes pos.val) := by
  let empty := Vec.with_capacity (Vec Fp2) count
  have oneRead (input : Slice U8) (atPos : Usize) :
      ∃ r next, Reader.proposed_fp2_vec ⟨input, atPos⟩ width = ok (r, ⟨input, next⟩) ∧
        (WireFieldReader.observeResult modelPairs r, next.val) = pairVectorSpec width input atPos.val :=
    WireFieldReader.proposed_fp2_vec_result input atPos width
  obtain ⟨r, next, ran, modeled⟩ := WireFieldReader.readManyLoop_result
    (fun r => Reader.proposed_fp2_vec r width) (pairVectorSpec width) modelPairs oneRead bytes count count.val
    pos 0#usize empty (by simp) rfl
  have run : Reader.frame_rounds ⟨bytes, pos⟩ count width = ok (r, ⟨bytes, next⟩) := by
    simpa only [Reader.frame_rounds, frame_rounds_loop_eq, empty] using ran
  have bound := many_step_bounded (pairVectorSpec width) (pair_vector_bound width) bytes count.val pos.val inside []
  change (WireFieldReader.observeResult (fun out => out.val.map modelPairs) r, next.val) =
      WireFieldReader.readManySpec (pairVectorSpec width) bytes count.val [] pos.val at modeled
  rw [← modeled] at bound
  refine ⟨r, next, run, bound, ?_⟩
  have law := congrArg (observeAt id bytes) modeled
  rw [read_many_current (pairVectorSpec width) (rdMany rdFp2 width.val) (pair_vector_bound width)
    (pair_vector_cursor width) bytes count.val pos.val inside [], empty_list_prefix] at law
  cases r <;> exact law

abbrev ShapeModel := (Nat × Nat × Nat) × Nat

def slotShapeOf (shape : SlotWireShape) : ShapeModel :=
  ((shape.main_rounds.val, shape.extension_rounds.val, shape.degree.val), shape.term_count.val)

def SlotShapeFits (shape : SlotWireShape) : Prop :=
  shape.main_rounds.val + shape.extension_rounds.val ≤ Usize.max ∧ shape.degree.val + 1 ≤ Usize.max

def slotProofOf (slot : FrameSlotProof) : SlotProof :=
  ⟨modelPair slot.scalar, slot.rounds.val.map modelPairs, modelPairs slot.terms⟩

theorem native_slot_view (bytes : Slice U8) (pos : Usize) (inside : pos.val ≤ bytes.length)
    (shape : SlotWireShape) (fit : SlotShapeFits shape) :
    ∃ r next, Reader.frame_slot ⟨bytes, pos⟩ shape = ok (r, ⟨bytes, next⟩) ∧ next.val ≤ bytes.length ∧
      readView slotProofOf bytes r next.val = rdSlot (slotShapeOf shape) (remainingBytes bytes pos.val) := by
  obtain ⟨scalar, afterScalar, scalarRan, scalarFits, scalarModel⟩ := native_pair_view bytes pos inside
  cases scalar with
  | Err err =>
    refine ⟨.Err err, afterScalar, ?_, scalarFits, ?_⟩
    · simp [Reader.frame_slot, scalarRan, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rw [rdSlot, Rd.bnd, ← scalarModel]
      rfl
  | Ok s =>
    obtain ⟨count, countRan, countValue⟩ := WireFieldReader.spec_success (Usize.add_spec fit.1)
    have degreeFit : shape.degree.val + (1#usize).val ≤ Usize.max := by simpa using fit.2
    obtain ⟨width, widthRan, widthValue⟩ := WireFieldReader.spec_success (Usize.add_spec degreeFit)
    obtain ⟨rounds, afterRounds, roundsRan, roundsFit, roundsModel⟩ :=
      native_rounds_view bytes afterScalar count width scalarFits
    have modelCount : count.val = shape.main_rounds.val + shape.extension_rounds.val := countValue
    have modelWidth : width.val = shape.degree.val + 1 := by simpa using widthValue
    rw [modelCount, modelWidth] at roundsModel
    cases rounds with
    | Err err =>
      refine ⟨.Err err, afterRounds, ?_, roundsFit, ?_⟩
      · simp [Reader.frame_slot, scalarRan, countRan, widthRan, roundsRan, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · unfold rdSlot slotShapeOf
        rw [Rd.bnd, ← scalarModel]
        change _ = Rd.bnd (rdMany (rdMany rdFp2 (shape.degree.val + 1))
          (shape.main_rounds.val + shape.extension_rounds.val)) _ _
        rw [Rd.bnd, ← roundsModel]
        rfl
    | Ok rs =>
      obtain ⟨terms, afterTerms, termsRan, termsFit, termsModel⟩ :=
        native_pairs_view bytes afterRounds shape.term_count roundsFit
      cases terms with
      | Err err =>
        refine ⟨.Err err, afterTerms, ?_, termsFit, ?_⟩
        · simp [Reader.frame_slot, scalarRan, countRan, widthRan, roundsRan, termsRan,
            core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        · unfold rdSlot slotShapeOf
          rw [Rd.bnd, ← scalarModel]
          change _ = Rd.bnd (rdMany (rdMany rdFp2 (shape.degree.val + 1))
            (shape.main_rounds.val + shape.extension_rounds.val)) _ _
          rw [Rd.bnd, ← roundsModel]
          change _ = Rd.bnd (rdMany rdFp2 shape.term_count.val) _ _
          rw [Rd.bnd, ← termsModel]
          rfl
      | Ok ts =>
        refine ⟨.Ok ⟨s, rs, ts⟩, afterTerms, ?_, termsFit, ?_⟩
        · simp [Reader.frame_slot, scalarRan, countRan, widthRan, roundsRan, termsRan,
            core.result.Result.Insts.CoreOpsTry.branch]
        · unfold rdSlot slotShapeOf
          rw [Rd.bnd, ← scalarModel]
          change _ = Rd.bnd (rdMany (rdMany rdFp2 (shape.degree.val + 1))
            (shape.main_rounds.val + shape.extension_rounds.val)) _ _
          rw [Rd.bnd, ← roundsModel]
          change _ = Rd.bnd (rdMany rdFp2 shape.term_count.val) _ _
          rw [Rd.bnd, ← termsModel]
          rfl

set_option maxRecDepth 4000 in
theorem native_slots_view (bytes : Slice U8) (pos : Usize) (inside : pos.val ≤ bytes.length)
    (shapes : Slice SlotWireShape) (fit : ∀ shape ∈ shapes.val, SlotShapeFits shape) :
    ∃ r next, Reader.frame_slots ⟨bytes, pos⟩ shapes = ok (r, ⟨bytes, next⟩) ∧ next.val ≤ bytes.length ∧
      readView (fun out => out.val.map slotProofOf) bytes r next.val =
        rdSlots (shapes.val.map slotShapeOf) (remainingBytes bytes pos.val) := by
  have go (left : Nat) :
      ∀ (atPos i : Usize) (out : Vec FrameSlotProof), atPos.val ≤ bytes.length →
        i.val + left = shapes.length → out.val.length = i.val →
        ∃ r next, Reader.frame_slots_loop ⟨bytes, atPos⟩ shapes out i = ok (r, ⟨bytes, next⟩) ∧
          next.val ≤ bytes.length ∧
          readView (fun rows => rows.val.map slotProofOf) bytes r next.val =
            (rdSlots ((shapes.val.drop i.val).map slotShapeOf) (remainingBytes bytes atPos.val)).map
              (fun result => (out.val.map slotProofOf ++ result.1, result.2)) := by
    induction left with
    | zero =>
      intro atPos i out valid last count
      have ending : i.val = shapes.length := by omega
      have stop : ¬ i < shapes.len := by change ¬ i.val < shapes.length; omega
      refine ⟨.Ok out, atPos, ?_, valid, ?_⟩
      · unfold Reader.frame_slots_loop
        rw [Aeneas.Std.loop]
        simp [Reader.frame_slots_loop.body, stop]
      · simp [readView, observeAt, WireFieldReader.observeResult, ending, rdSlots, Rd.ret, Except.map]
    | succ left ih =>
      intro atPos i out valid live count
      have scheduled : i.val < shapes.length := by omega
      have active : i < shapes.len := scheduled
      obtain ⟨shape, readShape, actual⟩ :=
        WireFieldReader.spec_success (Slice.index_usize_spec shapes i scheduled)
      have member : shape ∈ shapes.val := by rw [actual]; exact List.getElem_mem _
      obtain ⟨slot, after, slotRan, slotFits, modelSlot⟩ := native_slot_view bytes atPos valid shape (fit shape member)
      have remaining := List.drop_eq_getElem_cons scheduled
      rw [← actual] at remaining
      cases slot with
      | Err message =>
        refine ⟨.Err message, after, ?_, slotFits, ?_⟩
        · unfold Reader.frame_slots_loop
          rw [Aeneas.Std.loop]
          simp [Reader.frame_slots_loop.body, active, readShape, slotRan, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        · rw [remaining, List.map_cons, rdSlots, Rd.bnd, ← modelSlot]
          rfl
      | Ok proof =>
        have room : out.val.length < Usize.max := by
          have lengthFit : shapes.length ≤ Usize.max := shapes.length_ineq
          omega
        obtain ⟨updated, appended, values⟩ := WireFieldReader.spec_success (Vec.push_spec out proof room)
        have indexRoom : i.val + (1#usize).val ≤ Usize.max := by
          have lengthFit : shapes.length ≤ Usize.max := shapes.length_ineq
          change i.val + 1 ≤ Usize.max
          omega
        obtain ⟨index, advanced, indexVal⟩ := WireFieldReader.spec_success (Usize.add_spec indexRoom)
        have ordinal : index.val = i.val + 1 := indexVal
        have copied : updated.val.length = index.val := by simp [values, count, ordinal]
        obtain ⟨r, finish, finished, finishFits, modeled⟩ :=
          ih after index updated slotFits (by omega) copied
        have body : rdSlot (slotShapeOf shape) (remainingBytes bytes atPos.val) =
            .ok (slotProofOf proof, remainingBytes bytes after.val) := modelSlot.symm
        refine ⟨r, finish, ?_, finishFits, ?_⟩
        · unfold Reader.frame_slots_loop
          rw [Aeneas.Std.loop]
          simp [Reader.frame_slots_loop.body, active, readShape, slotRan, core.result.Result.Insts.CoreOpsTry.branch,
            appended, advanced]
          exact finished
        · rw [modeled, remaining, List.map_cons, rdSlots, Rd.bnd_of_ok body]
          simp only [values, List.map_append, List.map_singleton, ordinal]
          unfold Rd.bnd
          cases rdSlots ((shapes.val.drop (i.val + 1)).map slotShapeOf) (remainingBytes bytes after.val) <;>
            simp [Except.map, Rd.ret, List.append_assoc]
  let empty := Vec.with_capacity FrameSlotProof shapes.len
  obtain ⟨r, next, ran, valid, modeled⟩ := go shapes.length pos 0#usize empty inside (by simp) rfl
  refine ⟨r, next, by simpa only [Reader.frame_slots, empty] using ran, valid, ?_⟩
  simpa only [show (0#usize).val = 0 by scalar_tac, List.drop_zero, show empty.val = [] from rfl,
    List.map_nil, empty_list_prefix] using modeled

end JointFrame

#print axioms JointFrame.native_rounds_view
#print axioms JointFrame.native_slot_view
#print axioms JointFrame.native_slots_view
