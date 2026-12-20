import FrameMaskNative
import FrameTower

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

namespace JointFrame

open Aeneas Aeneas.Std Result ControlFlow wire_field_reader
open ZK60.Exec.Block
open ZK60.J.Blk (JFrame jValidates)
open D102.TranscriptBridge (toExecBytes)
open alloc.vec (Vec)
open private WireFieldReader.spec_success from WireFieldReaderBridge

def frameModel (f : JointBlockFrame) : JFrame :=
  ⟨frameDigest f.a_root, frameDigest f.h_root, frameDigest f.mask_root,
    f.slots.val.map slotProofOf, frameMask f.mask_open, toExecBytes f.tower.val⟩

private theorem vec_slice_data {α : Type} (v : Vec α) : v.deref.val = v.val := by simp [Vec.deref]

private theorem vec_slice_length {α : Type} (v : Vec α) : v.deref.length = v.length := by
  simp [Slice.length, vec_slice_data]

private theorem scan_checked (n : Nat) (room : n ≤ Usize.max)
    (action : Usize × Bool → Result (ControlFlow (Usize × Bool) Bool))
    (stop : ∀ i : Usize, i.val = n → action (i, true) = ok (done true))
    (advance : ∀ i j : Usize, i.val < n → i + 1#usize = ok j →
      action (i, true) = ok (cont (j, true))) :
    loop action (0#usize, true) = ok true := by
  have go (left : Nat) : ∀ i : Usize, i.val + left = n → loop action (i, true) = ok true := by
    induction left with
    | zero =>
      intro i finished
      rw [loop, stop i (by omega), bind_ok]
    | succ left ih =>
      intro i live
      have checked : i.val + (1#usize).val ≤ Usize.max := by
        change i.val + 1 ≤ Usize.max
        omega
      obtain ⟨j, ran, exactValue⟩ := WireFieldReader.spec_success (Usize.add_spec checked)
      have step : j.val = i.val + 1 := exactValue
      rw [loop, advance i j (by omega) ran, bind_ok]
      exact ih j (by omega)
  exact go n 0#usize (by simp)

private theorem verified_round_lengths (rounds : Slice (Vec Fp2)) (width : Usize)
    (shapes : ∀ round ∈ rounds.val, round.length = width.val) :
    round_lengths_match rounds width = ok true := by
  unfold round_lengths_match round_lengths_match_loop
  apply scan_checked rounds.length rounds.length_ineq
  · intro i done
    have stop : ¬i < rounds.len := by change ¬i.val < rounds.length; omega
    simp [round_lengths_match_loop.body, stop]
  · intro i j live ran
    obtain ⟨row, rowRun, rowData⟩ := WireFieldReader.spec_success (Slice.index_usize_spec rounds i live)
    have equal : Vec.len row = width := UScalar.eq_of_val_eq (by
      have member : row ∈ rounds.val := by rw [rowData]; exact List.getElem_mem _
      simpa only [Vec.len_val] using shapes row member)
    have active : i < rounds.len := live
    simp [round_lengths_match_loop.body, active, rowRun, ran, equal]

private theorem verified_slot_shape (p : FrameSlotProof) (s : SlotWireShape) (fit : SlotShapeFits s)
    (shape : (slotProofOf p).rounds.length = s.main_rounds.val + s.extension_rounds.val ∧
      (∀ row ∈ (slotProofOf p).rounds, row.length = s.degree.val + 1) ∧
      (slotProofOf p).terms.length = s.term_count.val) :
    frame_slot_shape_matches p s = ok true := by
  obtain ⟨count, countRun, countVal⟩ := WireFieldReader.spec_success (Usize.add_spec fit.1)
  have stepFit : s.degree.val + (1#usize).val ≤ Usize.max := by simpa using fit.2
  obtain ⟨width, widthRun, widthVal⟩ := WireFieldReader.spec_success (Usize.add_spec stepFit)
  have correctRounds : Vec.len p.rounds = count := UScalar.eq_of_val_eq (by
    rw [Vec.len_val, countVal]
    simpa [slotProofOf] using shape.1)
  have allRounds : ∀ v ∈ p.rounds.deref.val, v.length = width.val := by
    intro v hv
    rw [vec_slice_data] at hv
    have row := shape.2.1 (modelPairs v) (List.mem_map_of_mem (f := modelPairs) hv)
    rw [widthVal]
    simpa [modelPairs] using row
  have correctTerms : Vec.len p.terms = s.term_count := UScalar.eq_of_val_eq (by
    rw [Vec.len_val]
    simpa [slotProofOf, modelPairs] using shape.2.2)
  simp [frame_slot_shape_matches, countRun, widthRun, correctRounds,
    verified_round_lengths p.rounds.deref width allRounds, correctTerms]

private theorem verified_slot_shapes (proofs : Slice FrameSlotProof) (shapes : Slice SlotWireShape)
    (same : proofs.length = shapes.length) (fits : ∀ s ∈ shapes.val, SlotShapeFits s)
    (pieces : ∀ (i : Nat) (p : FrameSlotProof) (s : SlotWireShape), proofs.val[i]? = some p → shapes.val[i]? = some s →
      (slotProofOf p).rounds.length = s.main_rounds.val + s.extension_rounds.val ∧
      (∀ row ∈ (slotProofOf p).rounds, row.length = s.degree.val + 1) ∧
      (slotProofOf p).terms.length = s.term_count.val) :
    frame_slot_shapes_match proofs shapes = ok true := by
  unfold frame_slot_shapes_match frame_slot_shapes_match_loop
  apply scan_checked proofs.length proofs.length_ineq
  · intro i done
    have stop : ¬i < proofs.len := by change ¬i.val < proofs.length; omega
    simp [frame_slot_shapes_match_loop.body, stop]
  · intro i j live ran
    have inShapes : i.val < shapes.length := by rwa [← same]
    obtain ⟨p, pRun, pData⟩ := WireFieldReader.spec_success (Slice.index_usize_spec proofs i live)
    obtain ⟨s, sRun, sData⟩ := WireFieldReader.spec_success (Slice.index_usize_spec shapes i inShapes)
    have mem : s ∈ shapes.val := by rw [sData]; exact List.getElem_mem _
    have pr : proofs.val[i.val]? = some p := by rw [pData, List.getElem?_eq_getElem live]
    have sh : shapes.val[i.val]? = some s := by rw [sData, List.getElem?_eq_getElem inShapes]
    have one := verified_slot_shape p s (fits s mem) (pieces i.val p s pr sh)
    have active : i < proofs.len := live
    simp [frame_slot_shapes_match_loop.body, active, pRun, sRun, one, ran]

private theorem verified_mask_shapes (columns : Slice NativeColumn) (rows : Usize)
    (pieces : ∀ c ∈ columns.val,
      c.1.val < MASK_DOM.val ∧ c.2.1.length = rows.val ∧ c.2.2.2.length = MASK_PATH.val) :
    frame_mask_shapes_match columns rows = ok true := by
  unfold frame_mask_shapes_match frame_mask_shapes_match_loop
  apply scan_checked columns.length columns.length_ineq
  · intro i done
    have stop : ¬i < columns.len := by change ¬i.val < columns.length; omega
    simp [frame_mask_shapes_match_loop.body, stop]
  · intro i j live ran
    obtain ⟨c, cRun, cData⟩ := WireFieldReader.spec_success (Slice.index_usize_spec columns i live)
    have mem : c ∈ columns.val := by rw [cData]; exact List.getElem_mem _
    obtain ⟨domain, count, depth⟩ := pieces c mem
    have active : i < columns.len := live
    rcases c with ⟨index, column, nonce, path⟩
    have indexOk : index.val < MASK_DOM.val := domain
    have rowsOk : Vec.len column = rows := UScalar.eq_of_val_eq (by simpa only [Vec.len_val] using count)
    have depthOk : Vec.len path = MASK_PATH := UScalar.eq_of_val_eq (by simpa only [Vec.len_val] using depth)
    simp [frame_mask_shapes_match_loop.body, active, cRun, indexOk, rowsOk, depthOk, ran]

theorem native_validates_read_frame (f : JointBlockFrame) (layout : FrameLayout) (g : Geom)
    (placed : FrameLayoutModels layout g)
    {sb sr mb : List UInt8}
    (slots : rdSlots (g.slots.zip g.terms) sb = .ok ((frameModel f).slots, sr))
    (mask : rdMask g mb = .ok ((frameModel f).maskOpen, []))
    (tower : (frameModel f).tower ≠ [] ∧ (frameModel f).tower.length ≤ 1048576) :
    frame_validates f layout = ok (.Ok ()) := by
  rw [← placed.shapes] at slots
  obtain ⟨_, slotCount, _, slotShapes⟩ := rdSlots_ok _ slots
  have slotLength : f.slots.length = layout.slots.length := by simpa [frameModel, Slice.length] using slotCount
  have nativeCount : Vec.len f.slots = layout.slots.len := UScalar.eq_of_val_eq (by
    simpa only [Vec.len_val, Slice.len_val] using slotLength)
  have slotRun := verified_slot_shapes f.slots.deref layout.slots
    (by rw [vec_slice_length]; exact slotLength) placed.fits (by
      intro i p s pRead sRead
      rw [vec_slice_data] at pRead
      have hp : (frameModel f).slots[i]? = some (slotProofOf p) := by
        simp [frameModel, List.getElem?_map, pRead]
      have hs : (layout.slots.val.map slotShapeOf)[i]? = some (slotShapeOf s) := by
        simp [List.getElem?_map, sRead]
      exact slotShapes i _ _ hp hs)
  obtain ⟨_, _, qCount, proxCount, colCount, colShapes⟩ := rdMask_ok mask
  have qLength : Vec.len f.mask_open.q = MASK_VEC := UScalar.eq_of_val_eq (by
    simpa [frameModel, frameMask, modelPairs, MASK_VEC, placed.vectors] using qCount)
  have proxLength : Vec.len f.mask_open.prox = MASK_VEC := UScalar.eq_of_val_eq (by
    simpa [frameModel, frameMask, modelPairs, MASK_VEC, placed.vectors] using proxCount)
  have colsLength : Vec.len f.mask_open.columns = MASK_CHECKS := UScalar.eq_of_val_eq (by
    simpa [frameModel, frameMask, MASK_CHECKS, placed.count] using colCount)
  have maskRun := verified_mask_shapes f.mask_open.columns.deref layout.mask_rows (by
    intro col hcol
    rw [vec_slice_data] at hcol
    have included : frameColumn col ∈ (frameModel f).maskOpen.columns :=
      List.mem_map_of_mem (f := frameColumn) hcol
    have shape := colShapes _ included
    simpa [frameColumn, MASK_DOM, MASK_PATH, placed.domain, ← placed.maskRows, placed.depth] using shape)
  have towerExists : f.tower.val ≠ [] := fun h => tower.1 (by simp [frameModel, toExecBytes, h])
  have towerBound : ¬ 1048576 < f.tower.val.length := by
    have h : f.tower.val.length ≤ 1048576 := by simpa [frameModel, toExecBytes] using tower.2
    exact Nat.not_lt.mpr h
  have nonempty : Vec.is_empty f.tower = ok false := by
    simp [Vec.is_empty, towerExists]
  simp [frame_validates, nativeCount, slotRun, qLength, proxLength, colsLength, maskRun,
    nonempty, native_tower_bound, towerBound]

theorem model_validates_read_frame (f : JFrame) (g : Geom) (aligned : g.slots.length = g.terms.length)
    {sb sr mb : List UInt8} (slots : rdSlots (g.slots.zip g.terms) sb = .ok (f.slots, sr))
    (mask : rdMask g mb = .ok (f.maskOpen, []))
    (tower : f.tower ≠ [] ∧ f.tower.length ≤ 1048576) :
    jValidates g 1048576 f = true := by
  obtain ⟨_, slotCount, _, slotShapes⟩ := rdSlots_ok _ slots
  have slotLength : f.slots.length = g.slots.length := by
    simpa only [List.length_zip, ← aligned, Nat.min_self] using slotCount
  have paired : (f.slots.zip (g.slots.zip g.terms)).all (fun x =>
      decide (x.1.rounds.length = x.2.1.1 + x.2.1.2.1) &&
      x.1.rounds.all (fun r => decide (r.length = x.2.1.2.2 + 1)) &&
      decide (x.1.terms.length = x.2.2)) = true := by
    rw [List.all_eq_true]
    intro pair hp
    obtain ⟨i, hi, read⟩ := List.mem_iff_getElem.mp hp
    have hslot : i < f.slots.length := by rw [List.length_zip] at hi; omega
    have hgeom : i < (g.slots.zip g.terms).length := by rw [List.length_zip] at hi; omega
    rw [List.getElem_zip] at read
    have parts : f.slots[i]? = some pair.1 ∧ (g.slots.zip g.terms)[i]? = some pair.2 := by
      rw [List.getElem?_eq_getElem hslot, List.getElem?_eq_getElem hgeom]
      exact ⟨congrArg (fun p => some p.1) read, congrArg (fun p => some p.2) read⟩
    obtain ⟨rounds, width, terms⟩ := slotShapes i pair.1 pair.2 parts.1 parts.2
    simpa [rounds, terms, List.all_eq_true] using width
  obtain ⟨_, _, qCount, proxCount, colCount, colShapes⟩ := rdMask_ok mask
  have allColumns : f.maskOpen.columns.all (fun c =>
      decide (c.j < g.maskDom) && decide (c.col.length = g.mRows) && decide (c.path.length = g.maskPath)) = true := by
    rw [List.all_eq_true]
    intro c mem
    obtain ⟨index, count, depth⟩ := colShapes c mem
    simp [index, count, depth]
  simp [jValidates, slotLength, paired, qCount, proxCount, colCount, allColumns, tower.1, tower.2]

end JointFrame

#print axioms JointFrame.native_validates_read_frame
#print axioms JointFrame.model_validates_read_frame
