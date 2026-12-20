import FrameSlots

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000

namespace JointFrame

open Aeneas Aeneas.Std Result ControlFlow wire_field_reader
open ZK60.Exec.Block
open ZK60.J.Blk (jLimit runHeader runTrailer)
open private WireFieldReader.spec_success WireFieldReader.observeResult from WireFieldReaderBridge

private abbrev slotWireExtent (shape : SlotWireShape) : Nat := slotLen (slotShapeOf shape)

private theorem wire_slot_extent_loop (shapes : Slice SlotWireShape)
    (fits : ∀ shape ∈ shapes.val, SlotShapeFits shape) (remaining : Nat) :
    ∀ (i total : Usize), i.val + remaining = shapes.length →
      total.val + ((shapes.val.drop i.val).map slotWireExtent).sum ≤ Usize.max →
      ∃ final, slot_wire_bytes_loop shapes i total = ok final ∧
        final.val = total.val + ((shapes.val.drop i.val).map slotWireExtent).sum := by
  induction remaining with
  | zero =>
    intro i total ended _
    have last : i.val = shapes.length := by omega
    have inactive : ¬ i < shapes.len := by change ¬ i.val < shapes.length; omega
    refine ⟨total, ?_, ?_⟩
    · unfold slot_wire_bytes_loop
      rw [loop]
      simp [slot_wire_bytes_loop.body, inactive]
    · simp only [last, List.drop_length, List.map_nil, List.sum_nil, Nat.add_zero]
  | succ left ih =>
    intro i total live full
    have inside : i.val < shapes.length := by omega
    have active : i < shapes.len := by change i.val < shapes.length; exact inside
    obtain ⟨shape, read, together⟩ := WireFieldReader.spec_success (Slice.index_usize_spec shapes i inside)
    have member : shape ∈ shapes.val := by rw [together]; exact List.getElem_mem _
    have tail := List.drop_eq_getElem_cons inside
    rw [← together] at tail
    rw [tail, List.map_cons, List.sum_cons] at full
    have shapeFit := fits shape member
    have small : slotWireExtent shape ≤ Usize.max := by omega
    let count := shape.main_rounds.val + shape.extension_rounds.val
    let width := shape.degree.val + 1
    let coeffs := count * width
    let words := 1 + coeffs + shape.term_count.val
    have exactLength : slotWireExtent shape = words * 16 := rfl
    have wordsFit : words ≤ Usize.max := by rw [exactLength] at small; omega
    have countFit : shape.main_rounds.val + shape.extension_rounds.val ≤ Usize.max := shapeFit.1
    have widthFit : shape.degree.val + (1#usize).val ≤ Usize.max := by simpa using shapeFit.2
    obtain ⟨n, nRun, nVal⟩ := WireFieldReader.spec_success (Usize.add_spec countFit)
    obtain ⟨w, wRun, wVal⟩ := WireFieldReader.spec_success (Usize.add_spec widthFit)
    have nWidth : n.val * w.val ≤ Usize.max := by
      rw [nVal, wVal]
      change coeffs ≤ Usize.max
      unfold words at wordsFit
      omega
    obtain ⟨terms, termsRun, termsVal⟩ := WireFieldReader.spec_success (Usize.mul_spec nWidth)
    have termEq : terms.val = coeffs := by rw [termsVal, nVal, wVal]; rfl
    have oneFit : (1#usize).val + terms.val ≤ Usize.max := by
      rw [termEq]
      change 1 + coeffs ≤ Usize.max
      unfold words at wordsFit
      omega
    obtain ⟨withOne, oneRun, oneVal⟩ := WireFieldReader.spec_success (Usize.add_spec oneFit)
    have allFit : withOne.val + shape.term_count.val ≤ Usize.max := by simpa [oneVal, termEq, words] using wordsFit
    obtain ⟨all, allRun, allVal⟩ := WireFieldReader.spec_success (Usize.add_spec allFit)
    have countWords : all.val = words := by rw [allVal, oneVal, termEq]; rfl
    have lengthFit : all.val * (16#usize).val ≤ Usize.max := by
      change all.val * 16 ≤ Usize.max
      rw [countWords, ← exactLength]
      exact small
    obtain ⟨length, lengthRun, lengthVal⟩ := WireFieldReader.spec_success (Usize.mul_spec lengthFit)
    have perSlot : length.val = slotWireExtent shape := by rw [lengthVal, countWords, exactLength]; rfl
    have updatedFit : total.val + length.val ≤ Usize.max := by rw [perSlot]; omega
    obtain ⟨updated, updatedRun, updatedValue⟩ := WireFieldReader.spec_success (Usize.add_spec updatedFit)
    have stepFit : i.val + (1#usize).val ≤ Usize.max := by
      have lengthFit : shapes.length ≤ Usize.max := shapes.length_ineq
      change i.val + 1 ≤ Usize.max
      omega
    obtain ⟨next, nextRun, nextVal⟩ := WireFieldReader.spec_success (Usize.add_spec stepFit)
    have nextIndex : next.val = i.val + 1 := nextVal
    have room : updated.val + ((shapes.val.drop next.val).map slotWireExtent).sum ≤ Usize.max := by
      simpa only [updatedValue, perSlot, nextIndex, Nat.add_assoc] using full
    obtain ⟨final, continued, value⟩ := ih next updated (by omega) room
    refine ⟨final, ?_, ?_⟩
    · unfold slot_wire_bytes_loop
      rw [loop]
      simp only [slot_wire_bytes_loop.body, active, ↓reduceIte, read, nRun, wRun, termsRun, oneRun, allRun,
        lengthRun, updatedRun, nextRun, bind_ok]
      exact continued
    · rw [value, updatedValue, perSlot, nextIndex, tail, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem native_slot_wire_extent (shapes : Slice SlotWireShape)
    (fits : ∀ shape ∈ shapes.val, SlotShapeFits shape)
    (totalFits : (shapes.val.map slotWireExtent).sum ≤ Usize.max) :
    ∃ total, slot_wire_bytes shapes = ok total ∧ total.val = (shapes.val.map slotWireExtent).sum := by
  obtain ⟨out, ran, value⟩ := wire_slot_extent_loop shapes fits shapes.length 0#usize 0#usize
    (by simp) (by simpa using totalFits)
  exact ⟨out, ran, by simpa using value⟩

/-- Trusted metadata from the installed block layout. The decoded contents have their own shape check. -/
structure FrameLayoutModels (layout : FrameLayout) (g : Geom) : Prop where
  shapes : layout.slots.val.map slotShapeOf = g.slots.zip g.terms
  maskRows : layout.mask_rows.val = g.mRows
  wireCeiling : layout.ceiling.val = g.ceiling
  vectors : g.maskVec = 1024
  count : g.maskChecks = 256
  domain : g.maskDom = 4096
  depth : g.maskPath = 12
  fits : ∀ shape ∈ layout.slots.val, SlotShapeFits shape
  lengthFits : runHeader + 3 * 32 + g.slotsLen + g.maskLen + 1048576 + 8 + runTrailer ≤ Usize.max

private theorem checked_add (left right : Usize) (room : left.val + right.val ≤ Usize.max) :
    left + right = ok (Usize.ofNatCore (left.val + right.val) (by scalar_tac)) := by
  obtain ⟨sum, ran, equal⟩ := WireFieldReader.spec_success (Usize.add_spec room)
  have value : sum = Usize.ofNatCore (left.val + right.val) (by scalar_tac) := UScalar.eq_of_val_eq (by simpa using equal)
  simpa only [value] using ran

private theorem checked_mul (left right : Usize) (room : left.val * right.val ≤ Usize.max) :
    left * right = ok (Usize.ofNatCore (left.val * right.val) (by scalar_tac)) := by
  obtain ⟨product, ran, equal⟩ := WireFieldReader.spec_success (Usize.mul_spec room)
  have value : product = Usize.ofNatCore (left.val * right.val) (by scalar_tac) := UScalar.eq_of_val_eq (by simpa using equal)
  simpa only [value] using ran

theorem native_run_header : RUN_HEADER = ok 88#usize := by
  simp (disch := scalar_tac) only [RUN_HEADER, checked_add, bind_ok]
  congr 1

theorem native_tower_bound : MAX_TOWER = ok 1048576#usize := by
  rw [MAX_TOWER]
  have shift : (20#i32).val = 20 := by scalar_tac
  have high : (20#i32).val < (System.Platform.numBits : Int) := by
    rw [shift]
    rcases System.Platform.numBits_eq with h | h <;> omega
  obtain ⟨bound, ran, value, _⟩ := WireFieldReader.spec_success
    (Usize.ShiftLeft_IScalar_spec 1#usize 20#i32 (by scalar_tac) high)
  have exactBound : bound = 1048576#usize := UScalar.eq_of_val_eq (by
    rw [value]
    change 1048576 % Usize.size = 1048576
    exact Nat.mod_eq_of_lt (by scalar_tac))
  rw [exactBound] at ran
  exact ran

private theorem convert_block_geometry :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "joint classifier block geometry") =
      ok "joint classifier block geometry" := by
  have text : String.fromUTF8? (wireStrBytes (toStr "joint classifier block geometry")) =
      some "joint classifier block geometry" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, text]

private theorem convert_wire_ceiling :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "joint classifier block exceeds wire ceiling") =
      ok "joint classifier block exceeds wire ceiling" := by
  have text : String.fromUTF8? (wireStrBytes (toStr "joint classifier block exceeds wire ceiling")) =
      some "joint classifier block exceeds wire ceiling" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, text]

theorem native_frame_limit (layout : FrameLayout) (g : Geom) (model : FrameLayoutModels layout g)
    (index : Usize) :
    (do
      let result ← frame_limit layout index
      ok (WireFieldReader.observeResult UScalar.val result)) =
    ok (jLimit g 26 index.val layout.revision2 1048576) := by
  let footprint := runHeader + 3 * 32 + g.slotsLen + g.maskLen + 1048576 + 8 + runTrailer
  have actual : (layout.slots.val.map slotWireExtent).sum = g.slotsLen := by
    unfold Geom.slotsLen
    rw [← model.shapes, List.map_map]
    rfl
  have masks : g.maskLen = 32768 + 256 * (8 + layout.mask_rows.val * 8 + 32 + 12 * 32) := by
    simp [Geom.maskLen, model.vectors, model.count, model.depth, model.maskRows]
  have slotRoom : (layout.slots.val.map slotWireExtent).sum ≤ Usize.max := by
    rw [actual]
    have := model.lengthFits
    omega
  obtain ⟨slots, slotsRun, slotsCount⟩ := native_slot_wire_extent layout.slots model.fits slotRoom
  have slotSize : slots.val = g.slotsLen := slotsCount.trans actual
  have maskRoom : 32768 + 256 * (8 + layout.mask_rows.val * 8 + 32 + 12 * 32) ≤ Usize.max := by
    rw [← masks]
    have := model.lengthFits
    omega
  have footprintRoom : footprint ≤ Usize.max := model.lengthFits
  have reducedRoom : 88 + 3 * 32 + slots.val +
      (32768 + 256 * (8 + layout.mask_rows.val * 8 + 32 + 12 * 32)) + 1048576 + 8 + 32 ≤ Usize.max := by
    simpa only [footprint, runHeader, runTrailer, slotSize, ← masks] using footprintRoom
  have firstVal : (1#usize).val = 1 := by scalar_tac
  have lastVal : (26#usize).val = 26 := by scalar_tac
  by_cases first : index.val < 1
  · have rejected : index < 1#usize := by change index.val < (1#usize).val; rwa [firstVal]
    simp [frame_limit, jLimit, rejected, Nat.not_le.mpr first, convert_block_geometry,
      WireFieldReader.observeResult]
  · have initial : ¬ index < 1#usize := by change ¬ index.val < (1#usize).val; rwa [firstVal]
    by_cases last : 26 < index.val
    · have rejected : index > 26#usize := by change (26#usize).val < index.val; rwa [lastVal]
      simp [frame_limit, jLimit, initial, BLOCKS, rejected, Nat.not_le.mpr last, convert_block_geometry,
        WireFieldReader.observeResult]
    · have within : 1 ≤ index.val ∧ index.val ≤ 26 := ⟨Nat.le_of_not_gt first, Nat.le_of_not_gt last⟩
      have indexOK : ¬ index > 26#usize := by change ¬ (26#usize).val < index.val; rwa [lastVal]
      by_cases revision : layout.revision2 = true
      · have rightRevision : layout.revision2 ≠ false := by rw [revision]; decide
        simp only [frame_limit, jLimit, initial, BLOCKS, indexOK, revision, within, rightRevision,
          not_true_eq_false, or_self, ↓reduceIte]
        simp (disch := first | scalar_tac | omega) only [slotsRun, native_run_header, native_tower_bound,
          MASK_VEC, MASK_CHECKS, MASK_PATH, RUN_TRAILER, checked_add, checked_mul, bind_ok,
          UScalar.ofNatCore_val_eq]
        have exactSize :
            runHeader + 96 + g.slotsLen + g.maskLen + 1048576 + 8 + runTrailer =
              184 + slots.val + (32768 + 256 * (8 + layout.mask_rows.val * 8 + 32 + 384)) + 1048576 + 8 + 32 := by
          rw [← slotSize, masks]
          rfl
        simp only [exactSize]
        by_cases oversize : g.ceiling < 184 + slots.val +
            (32768 + 256 * (8 + layout.mask_rows.val * 8 + 32 + 384)) + 1048576 + 8 + 32 <;>
          simp [model.wireCeiling, oversize, WireFieldReader.observeResult, convert_wire_ceiling,
            UScalar.ofNatCore_val_eq]
      · have old : layout.revision2 = false := Bool.eq_false_of_not_eq_true revision
        simp [frame_limit, jLimit, initial, BLOCKS, indexOK, old, convert_block_geometry,
          WireFieldReader.observeResult]

end JointFrame

#print axioms JointFrame.native_slot_wire_extent
#print axioms JointFrame.native_frame_limit
