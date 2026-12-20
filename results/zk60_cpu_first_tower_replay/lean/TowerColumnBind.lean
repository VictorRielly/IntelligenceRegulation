import TowerFoldPacking
import SlotVerifyWords
import ZK60Formal.B6bFirstExec

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

namespace TowerColumn

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2 ascii)
open ZK60.B6b.TowerExec (blockT3)
open SlotVerify (HashAgrees modelTr nativeTr)
open SlotIrEval (toWord next_index slice_read)
open D102.TranscriptBridge (toExecBytes)
open TowerFold (countBytes count_bytes)

private def indexLabel : Array U8 16#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 119#u8, 50#u8, 45#u8, 111#u8, 108#u8, 100#u8, 45#u8,
  105#u8, 110#u8, 100#u8, 101#u8, 120#u8]

private def targetsLabel : Array U8 18#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 119#u8, 50#u8, 45#u8, 111#u8, 108#u8, 100#u8, 45#u8,
  116#u8, 97#u8, 114#u8, 103#u8, 101#u8, 116#u8, 115#u8]

private def scalarLabel : Array U8 20#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 119#u8, 50#u8, 45#u8, 115#u8, 99#u8, 97#u8, 108#u8,
  97#u8, 114#u8, 45#u8, 116#u8, 97#u8, 114#u8, 103#u8, 101#u8, 116#u8]

def modelGenerator (g : first_column.Generator) : Nat × Fp2 × Fp2 :=
  (g.at.val, toWord g.folded_source, toWord g.mask)

private def absorbTarget (H : HIn → Dig) (t : Tr) (g : Nat × Fp2 × Fp2) : Tr :=
  (t.absorbU64 H (ascii "b6b-w2-old-index") (UInt64.ofNat g.1)).absorbFp2 H
    (ascii "b6b-w2-old-targets") [g.2.1, g.2.2]

/-- The ordered bind absorbs the actual opened targets and retains the model transcript. -/
theorem bind_generators_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (start : Transcript)
    (target : field.Fp2) (generators : Slice first_column.Generator) :
    first_column.bind_generators step hash start target generators =
      ok (nativeTr (blockT3 H (modelTr start) (toWord target) (generators.val.map modelGenerator))) := by
  have indexBytes : toExecBytes indexLabel.val = ascii "b6b-w2-old-index" := by decide +kernel
  have targetsBytes : toExecBytes targetsLabel.val = ascii "b6b-w2-old-targets" := by decide +kernel
  have run (remaining : Nat) : ∀ (tr : Transcript) (i : Usize), i.val + remaining = generators.length →
      first_column.bind_generators_loop step hash tr generators i =
        ok (nativeTr (((generators.val.drop i.val).map modelGenerator).foldl (absorbTarget H) (modelTr tr))) := by
    induction remaining with
    | zero =>
      intro tr i finished
      have stop : ¬ i < generators.len := by
        change ¬ i.val < generators.length
        omega
      have empty : generators.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using finished.ge)
      unfold first_column.bind_generators_loop
      rw [loop]
      simp [first_column.bind_generators_loop.body, stop, empty]
    | succ remaining ih =>
      intro tr i count
      have active : i.val < generators.length := by omega
      have live : i < generators.len := active
      let item := generators.val[i.val]
      have read : Slice.index_usize generators i = ok item := slice_read generators i active
      let indexed := (modelTr tr).absorbU64 H (ascii "b6b-w2-old-index") (UInt64.ofNat item.at.val)
      let bound := nativeTr (absorbTarget H (modelTr tr) (modelGenerator item))
      have indexRan : Transcript.absorb step tr hash indexLabel.to_slice (countBytes item.at) =
          ok (nativeTr indexed) := by
        simpa only [indexed, Array.val_to_slice, indexBytes, Tr.absorbU64, count_bytes] using
          SlotVerify.absorb_refines step hash H agrees tr indexLabel.to_slice (countBytes item.at)
            (by simp [countBytes]; scalar_tac)
      have pairRan : Transcript.absorb_fp2 step (nativeTr indexed) hash targetsLabel.to_slice
          (Array.make 2#usize [item.folded_source, item.mask]).to_slice = ok bound := by
        simpa [bound, indexed, absorbTarget, modelGenerator, Array.val_to_slice, targetsBytes, Array.make] using
          SlotVerify.absorb_fp2_refines step hash H agrees (nativeTr indexed) targetsLabel.to_slice
            (Array.make 2#usize [item.folded_source, item.mask]).to_slice (by simp; scalar_tac)
      obtain ⟨j, inc, jVal⟩ := next_index i generators.length active generators.length_ineq
      have body : first_column.bind_generators_loop.body step hash generators tr i = ok (cont (bound, j)) := by
        unfold indexLabel at indexRan
        unfold targetsLabel at pairRan
        unfold first_column.bind_generators_loop.body
        simp only [live, ↓reduceIte, read, lift, bind_ok]
        change (do
          let t ← Transcript.absorb step tr hash indexLabel.to_slice (countBytes item.at)
          let t ← Transcript.absorb_fp2 step t hash targetsLabel.to_slice
            (Array.make 2#usize [item.folded_source, item.mask]).to_slice
          let j' ← i + 1#usize
          ok (cont (t, j'))) = _
        simp only [indexRan, pairRan, inc, bind_tc_ok, indexLabel, targetsLabel]
      unfold first_column.bind_generators_loop
      rw [loop]
      simp only [body, bind_ok]
      change first_column.bind_generators_loop step hash bound generators j = _
      have peel : generators.val.drop i.val = item :: generators.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons active
      rw [ih bound j (by omega), jVal, peel, List.map_cons, List.foldl_cons]
      simp only [bound, SlotVerify.modelTr_nativeTr]
  let init := (modelTr start).absorbFp2 H (ascii "b6b-w2-scalar-target") [toWord target]
  have scalarBytes : toExecBytes scalarLabel.val = ascii "b6b-w2-scalar-target" := by decide +kernel
  have begun : Transcript.absorb_fp2 step start hash scalarLabel.to_slice (Array.make 1#usize [target]).to_slice =
      ok (nativeTr init) := by
    simpa [init, Array.val_to_slice, scalarBytes, Array.make] using
      SlotVerify.absorb_fp2_refines step hash H agrees start scalarLabel.to_slice (Array.make 1#usize [target]).to_slice
        (by simp; scalar_tac)
  unfold scalarLabel at begun
  unfold first_column.bind_generators
  simp only [lift, bind_ok, begun]
  have startCount : (0#usize).val + generators.length = generators.length := by
    change 0 + generators.length = generators.length
    exact Nat.zero_add _
  have foldStep : absorbTarget H = fun t g =>
      (t.absorbU64 H (ascii "b6b-w2-old-index") (UInt64.ofNat g.1)).absorbFp2 H
        (ascii "b6b-w2-old-targets") [g.2.1, g.2.2] := rfl
  rw [blockT3, ← foldStep]
  simpa only [init, SlotVerify.modelTr_nativeTr, show (0#usize).val = 0 from rfl, List.drop_zero]
    using run generators.length (nativeTr init) 0#usize startCount

#print axioms bind_generators_refines

end TowerColumn
