import SlotConstDefinitionFinal
import SlotConstDefinitionWordBounds
import SlotConstValidated0
import SlotConstValidated6
import SlotConstValidated12
import SlotConstValidated18

set_option autoImplicit false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec ZK60.Exec.Block
open alloc.vec (Vec)

theorem shippedRead_available (stage : StageInputs) (slot : Usize) (scheduled : slot.val < 23) :
    ∃ chunks, readProgram slot 0 32 = ok (some chunks) ∧
      decodeCheckedSlot stage (flatWords chunks) = some (shieldSlot stage slot.val) := by
  have identify {n : Usize} (same : slot = n) (checked : ∃ observed,
      readProgram n 0 32 = ok (some observed) ∧
        decodeCheckedSlot stage (flatWords observed) = some (shieldSlot stage n.val)) :
      ∃ chunks, readProgram slot 0 32 = ok (some chunks) ∧
        decodeCheckedSlot stage (flatWords chunks) = some (shieldSlot stage slot.val) := by
    rwa [same]
  interval_cases h : slot.val
  · have same : slot = 0#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_00 stage)
  · have same : slot = 1#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_01 stage)
  · have same : slot = 2#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_02 stage)
  · have same : slot = 3#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_03 stage)
  · have same : slot = 4#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_04 stage)
  · have same : slot = 5#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_05 stage)
  · have same : slot = 6#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_06 stage)
  · have same : slot = 7#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_07 stage)
  · have same : slot = 8#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_08 stage)
  · have same : slot = 9#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_09 stage)
  · have same : slot = 10#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_10 stage)
  · have same : slot = 11#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_11 stage)
  · have same : slot = 12#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_12 stage)
  · have same : slot = 13#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_13 stage)
  · have same : slot = 14#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_14 stage)
  · have same : slot = 15#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_15 stage)
  · have same : slot = 16#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_16 stage)
  · have same : slot = 17#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_17 stage)
  · have same : slot = 18#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_18 stage)
  · have same : slot = 19#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_19 stage)
  · have same : slot = 20#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_20 stage)
  · have same : slot = 21#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_21 stage)
  · have same : slot = 22#usize := UScalar.eq_of_val_eq h
    exact identify same (validated_22 stage)

private theorem shippedRead_checked (stage : StageInputs) (slot : Usize) (scheduled : slot.val < 23)
    (chunks : List (Slice U64)) (read : readProgram slot 0 32 = ok (some chunks)) :
    decodeCheckedSlot stage (flatWords chunks) = some (shieldSlot stage slot.val) := by
  obtain ⟨observed, received, valid⟩ := shippedRead_available stage slot scheduled
  have agree := congrArg (fun result : Result (Option (List (Slice U64))) => result.match)
    (read.symm.trans received)
  have equals : chunks = observed := by simpa using agree
  rwa [equals]

theorem shippedDefine_models (ctx : EvaluationContext) (layout : definition.Layout)
    (rows : LayoutModels layout ctx.stage) (ordinal : Usize) (slotView : ordinal.val = ctx.slot)
    (scheduled : ctx.slot < 23) (chunks : List (Slice U64))
    (read : readProgram ordinal 0 32 = ok (some chunks))
    (loaded : ctx.words.val = chunks.flatMap (·.val))
    (provider : Vec (Option (Vec field.Fp2))) (expected : Nat → List Fp2)
    (supplied : ProviderMatches provider.slice expected (shieldSlot ctx.stage ctx.slot).tabs) :
    ∃ result, definition.define ctx.words layout ctx.inputs ctx.buffer provider = ok result ∧
      DefineModels ctx expected (shieldSlot ctx.stage ctx.slot) result := by
  have words : ctx.words.val.map UScalar.val = flatWords chunks := by
    simp [loaded, flatWords, List.map_flatMap]
  have safe : ReaderWordsFit ctx.words := by
    intro value belongs
    apply shippedWords_fit ordinal (slotView.symm ▸ scheduled) chunks read value.val
    rw [← words]
    exact List.mem_map.mpr ⟨value, belongs, rfl⟩
  have parsed := shippedRead_checked ctx.stage ordinal (slotView.symm ▸ scheduled) chunks read
  rw [slotView, ← words] at parsed
  obtain ⟨count, range⟩ := shieldPublicIndices ctx.stage ctx.slot scheduled
  have noDuplicates : (publicIndices (shieldSlot ctx.stage ctx.slot).tabs).Nodup := by
    rw [range]
    exact List.nodup_range'
  exact define_models ctx layout rows _ safe parsed provider expected supplied noDuplicates

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.shippedRead_available
#print axioms SlotVerify.TableBuilder.Native.shippedDefine_models
