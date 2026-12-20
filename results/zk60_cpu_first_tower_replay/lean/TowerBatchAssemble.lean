import TowerBatchGeneratorModel
import SourceTermList

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000

namespace TowerBatch

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open SlotIrEval (toWord)
open SlotVerify (spec_success)
open alloc.vec (Vec)
open private append_run from SourceTermList

private theorem checked_add (a b : Usize) (fits : a.val + b.val ≤ Usize.max) :
    ∃ out, Usize.checked_add a b = some out ∧ out.val = a.val + b.val := by
  have spec := Usize.checked_add_bv_spec a b
  cases run : Usize.checked_add a b with
  | none => rw [run] at spec; omega
  | some found =>
    rw [run] at spec
    exact ⟨found, rfl, spec.2.1⟩

private theorem concatenate (a b : Vec field.Fp2) (fits : a.length + b.length ≤ Usize.max) :
    ∃ out, alloc.vec.Vec.append alloc.alloc.Global a b = ok (out, Vec.new field.Fp2) ∧
      out.length = a.length + b.length ∧ out.val = a.val ++ b.val := by
  have within : (a.val ++ b.val).length ≤ Usize.max := by
    simpa only [List.length_append, Vec.length] using fits
  let out := Vec.from (a.val ++ b.val) within
  have view : out.val = a.val ++ b.val := by exact Vec.from_val _ _
  refine ⟨out, append_run a b within, ?_, view⟩
  simp [Vec.length, view]

/-- A successful capacity check reserves exactly the message, pad, U, pad, and zero-tail layout. -/
theorem append_sections_refines (message : Vec field.Fp2) (sections : first_batch.DirectSections)
    (cells : Usize)
    (fits : message.length + sections.source_pad.length + sections.mask_words.length + sections.mask_pad.length ≤
      cells.val) :
    ∃ out, first_batch.append_sections message sections cells = ok (.Ok out) ∧
      out.length = cells.val ∧
      out.val.map toWord = message.val.map toWord ++ sections.source_pad.val.map toWord ++
        sections.mask_words.val.map toWord ++ sections.mask_pad.val.map toWord ++
        List.replicate
          (cells.val - (message.length + sections.source_pad.length + sections.mask_words.length +
            sections.mask_pad.length)) Fp2.zero := by
  have limit : cells.val ≤ Usize.max := by scalar_tac
  obtain ⟨first, firstRan, firstVal⟩ := checked_add message.len sections.source_pad.len (by
    change message.length + sections.source_pad.length ≤ Usize.max
    omega)
  change first.val = message.length + sections.source_pad.length at firstVal
  obtain ⟨second, secondRan, secondVal⟩ := checked_add first sections.mask_words.len (by
    change first.val + sections.mask_words.length ≤ Usize.max
    omega)
  change second.val = first.val + sections.mask_words.length at secondVal
  obtain ⟨used, usedRan, usedVal⟩ := checked_add second sections.mask_pad.len (by
    change second.val + sections.mask_pad.length ≤ Usize.max
    omega)
  have total : used.val = message.length + sections.source_pad.length + sections.mask_words.length +
      sections.mask_pad.length := by
    change used.val = second.val + sections.mask_pad.length at usedVal
    omega
  have inside : used.val ≤ cells.val := by omega
  obtain ⟨unused, subRan, gap, _⟩ := spec_success (Usize.sub_spec (x := cells) (y := used) (by omega))
  obtain ⟨zeros, initialized, zeroVal, zeroLen⟩ :=
    spec_success (alloc.vec.from_elem_global_spec field.Fp2.Insts.CoreCloneClone field.Fp2.ZERO unused rfl)
  obtain ⟨withSourcePad, appendSource, sizeA, valueA⟩ :=
    concatenate message sections.source_pad (by omega)
  obtain ⟨withMask, appendMask, sizeB, valueB⟩ :=
    concatenate withSourcePad sections.mask_words (by omega)
  obtain ⟨withMaskPad, appendPad, sizeC, valueC⟩ :=
    concatenate withMask sections.mask_pad (by omega)
  obtain ⟨out, appendZero, finalSize, valueD⟩ := concatenate withMaskPad zeros (by omega)
  refine ⟨out, ?_, by omega, ?_⟩
  · simp [first_batch.append_sections, lift, bind_ok, firstRan, secondRan, usedRan,
      core.option.Option.ok_or_some, core.result.Result.Insts.CoreOpsTry.branch,
      inside, subRan, initialized, appendSource, appendMask, appendPad, appendZero]
  · simp only [valueD, valueC, valueB, valueA, zeroVal, List.map_append, List.map_replicate,
      SlotIrEval.toWord_zero, gap, total]

#print axioms append_sections_refines

end TowerBatch
