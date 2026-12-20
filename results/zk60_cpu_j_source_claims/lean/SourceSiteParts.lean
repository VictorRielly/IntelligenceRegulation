import SiteListCut
import SourcePartCheck
import SlotAccModel

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotVerify.Accumulate (modelClaim modelPart)

structure SiteParts (claim : accumulator.Claim) where
  dataCount : Usize
  imagIndex : Usize
  main : accumulator.Part
  realMask : accumulator.Part
  imagMask : accumulator.Part
  countRun : alloc.vec.Vec.len claim.parts - 2#usize = ok dataCount
  countValue : dataCount.val = claim.parts.val.length - 2
  imagRun : dataCount + 1#usize = ok imagIndex
  mainRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice accumulator.Part)
    claim.parts 0#usize = ok main
  realRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice accumulator.Part)
    claim.parts dataCount = ok realMask
  imagRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice accumulator.Part)
    claim.parts imagIndex = ok imagMask
  rawHead : claim.parts.val.head? = some main
  modelHead : ((modelClaim claim).parts.take ((modelClaim claim).parts.length - 2)).head? =
    some (modelPart main)
  modelTail : (modelClaim claim).parts.drop ((modelClaim claim).parts.length - 2) =
    [modelPart realMask, modelPart imagMask]

/-- The native reads locate the model's first data part and both masks. -/
theorem checked_site_parts (claim : accumulator.Claim) (enough : 2 < claim.parts.val.length) :
    Nonempty (SiteParts claim) := by
  have minLength : (2#usize).val ≤ (alloc.vec.Vec.len claim.parts).val := by
    change 2 ≤ claim.parts.val.length
    omega
  obtain ⟨count, countRun, countValue, _⟩ := SlotIrEval.spec_success
    (Usize.sub_spec (x := alloc.vec.Vec.len claim.parts) (y := 2#usize) minLength)
  change count.val = claim.parts.val.length - 2 at countValue
  have validAddition : count.val + (1#usize).val ≤ Usize.max := by
    have sizeBound := claim.parts.property
    change count.val + 1 ≤ Usize.max
    omega
  obtain ⟨imagIdx, imagRun, imagValue⟩ := SlotIrEval.spec_success
    (Usize.add_spec (x := count) (y := 1#usize) validAddition)
  change imagIdx.val = count.val + 1 at imagValue
  have firstInside : (0#usize).val < claim.parts.val.length := by change 0 < _; omega
  have realInside : count.val < claim.parts.val.length := by omega
  have imagInside : imagIdx.val < claim.parts.val.length := by omega
  obtain ⟨main, mainRun, readMain⟩ := SlotVerify.spec_success
    (alloc.vec.Vec.index_usize_spec claim.parts 0#usize firstInside)
  obtain ⟨realMask, realRun, readReal⟩ := SlotVerify.spec_success
    (alloc.vec.Vec.index_usize_spec claim.parts count realInside)
  obtain ⟨imagMask, imagRead, readImag⟩ := SlotVerify.spec_success
    (alloc.vec.Vec.index_usize_spec claim.parts imagIdx imagInside)
  change main = claim.parts.val[0]'(by omega) at readMain
  have realAt : realMask = claim.parts.val[claim.parts.val.length - 2]'(by omega) := by
    simpa only [countValue] using readReal
  have imagAt : imagMask = claim.parts.val[claim.parts.val.length - 2 + 1]'(by omega) := by
    simpa only [imagValue, countValue] using readImag
  have headRaw : claim.parts.val.head? = some main := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (show 0 < claim.parts.val.length by omega), ← readMain]
  have headData : (claim.parts.val.take (claim.parts.val.length - 2)).head? = some main :=
    (head_data_prefix claim.parts.val enough).trans (congrArg some readMain.symm)
  have tailMasks : claim.parts.val.drop (claim.parts.val.length - 2) = [realMask, imagMask] := by
    simpa only [← realAt, ← imagAt] using drop_two_parts claim.parts.val (by omega)
  refine ⟨⟨count, imagIdx, main, realMask, imagMask, countRun, countValue, imagRun,
    mainRun, realRun, imagRead, headRaw, ?_, ?_⟩⟩
  · simp only [modelClaim, List.length_map, ← List.map_take, List.head?_map, headData, Option.map_some]
  · simp only [modelClaim, List.length_map, ← List.map_drop, tailMasks, List.map_cons, List.map_nil]

end ClaimSource

#print axioms ClaimSource.checked_site_parts
