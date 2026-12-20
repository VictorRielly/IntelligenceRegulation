import TowerColumnBind
import TowerBatBind
import SlotVerifyWords
import ZK60Formal.B6bFirstExec

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 175000

namespace TowerLater

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2 ascii)
open ZK60.B6b.TowerExec (laterT3 draws)
open SlotVerify (HashAgrees modelTr nativeTr)
open SlotIrEval (toWord next_index slice_read)
open D102.TranscriptBridge (toExecBytes)
open TowerFold (countBytes count_bytes)

open TowerColumn (modelGenerator)
open TowerBatch (drawsView modelGen draw_targets_refines generator_targets_refines)
open alloc.vec (Vec)

def indexLabel : Array U8 19#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 108#u8, 97#u8, 116#u8, 101#u8, 114#u8, 45#u8,
  111#u8, 108#u8, 100#u8, 45#u8, 105#u8, 110#u8, 100#u8, 101#u8, 120#u8]

def targetsLabel : Array U8 21#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 108#u8, 97#u8, 116#u8, 101#u8, 114#u8, 45#u8,
  111#u8, 108#u8, 100#u8, 45#u8, 116#u8, 97#u8, 114#u8, 103#u8, 101#u8, 116#u8,
  115#u8]

def scalarLabel : Array U8 23#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 108#u8, 97#u8, 116#u8, 101#u8, 114#u8, 45#u8,
  115#u8, 99#u8, 97#u8, 108#u8, 97#u8, 114#u8, 45#u8, 116#u8, 97#u8, 114#u8,
  103#u8, 101#u8, 116#u8]

def laterBatLabel : Array U8 21#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 108#u8, 97#u8, 116#u8, 101#u8, 114#u8, 45#u8,
  98#u8, 97#u8, 116#u8, 45#u8, 119#u8, 101#u8, 105#u8, 103#u8, 104#u8, 116#u8,
  115#u8]

private def absorbTarget (H : HIn → Dig) (t : Tr) (g : Nat × Fp2 × Fp2) : Tr :=
  (t.absorbU64 H (ascii "b6b-later-old-index") (UInt64.ofNat g.1)).absorbFp2 H
    (ascii "b6b-later-old-targets") [g.2.1, g.2.2]

/-- The ordered bind absorbs the actual opened targets and retains the model transcript. -/
theorem bind_generators_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (start : Transcript)
    (target : field.Fp2) (generators : Slice first_column.Generator) :
    later_rung.bind_generators step hash start target generators =
      ok (nativeTr (laterT3 H (modelTr start) (toWord target) (generators.val.map modelGenerator))) := by
  have indexBytes : toExecBytes indexLabel.val = ascii "b6b-later-old-index" := by decide +kernel
  have targetsBytes : toExecBytes targetsLabel.val = ascii "b6b-later-old-targets" := by decide +kernel
  have run (remaining : Nat) : ∀ (tr : Transcript) (i : Usize), i.val + remaining = generators.length →
      later_rung.bind_generators_loop step hash tr generators i =
        ok (nativeTr (((generators.val.drop i.val).map modelGenerator).foldl (absorbTarget H) (modelTr tr))) := by
    induction remaining with
    | zero =>
      intro tr i finished
      have stop : ¬ i < generators.len := by
        change ¬ i.val < generators.length
        omega
      have empty : generators.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using finished.ge)
      unfold later_rung.bind_generators_loop
      rw [loop]
      simp [later_rung.bind_generators_loop.body, stop, empty]
    | succ remaining ih =>
      intro tr i count
      have active : i.val < generators.length := by omega
      have live : i < generators.len := active
      let item := generators.val[i.val]
      have read : Slice.index_usize generators i = ok item := slice_read generators i active
      let indexed := (modelTr tr).absorbU64 H (ascii "b6b-later-old-index") (UInt64.ofNat item.at.val)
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
      have body : later_rung.bind_generators_loop.body step hash generators tr i = ok (cont (bound, j)) := by
        unfold indexLabel at indexRan
        unfold targetsLabel at pairRan
        unfold later_rung.bind_generators_loop.body
        simp only [live, ↓reduceIte, read, lift, bind_ok]
        change (do
          let t ← Transcript.absorb step tr hash indexLabel.to_slice (countBytes item.at)
          let t ← Transcript.absorb_fp2 step t hash targetsLabel.to_slice
            (Array.make 2#usize [item.folded_source, item.mask]).to_slice
          let j' ← i + 1#usize
          ok (cont (t, j'))) = _
        simp only [indexRan, pairRan, inc, bind_tc_ok, indexLabel, targetsLabel]
      unfold later_rung.bind_generators_loop
      rw [loop]
      simp only [body, bind_ok]
      change later_rung.bind_generators_loop step hash bound generators j = _
      have peel : generators.val.drop i.val = item :: generators.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons active
      rw [ih bound j (by omega), jVal, peel, List.map_cons, List.foldl_cons]
      simp only [bound, SlotVerify.modelTr_nativeTr]
  let init := (modelTr start).absorbFp2 H (ascii "b6b-later-scalar-target") [toWord target]
  have scalarBytes : toExecBytes scalarLabel.val = ascii "b6b-later-scalar-target" := by decide +kernel
  have begun : Transcript.absorb_fp2 step start hash scalarLabel.to_slice (Array.make 1#usize [target]).to_slice =
      ok (nativeTr init) := by
    simpa [init, Array.val_to_slice, scalarBytes, Array.make] using
      SlotVerify.absorb_fp2_refines step hash H agrees start scalarLabel.to_slice (Array.make 1#usize [target]).to_slice
        (by simp; scalar_tac)
  unfold scalarLabel at begun
  unfold later_rung.bind_generators
  simp only [lift, bind_ok, begun]
  have startCount : (0#usize).val + generators.length = generators.length := by
    change 0 + generators.length = generators.length
    exact Nat.zero_add _
  have foldStep : absorbTarget H = fun t g =>
      (t.absorbU64 H (ascii "b6b-later-old-index") (UInt64.ofNat g.1)).absorbFp2 H
        (ascii "b6b-later-old-targets") [g.2.1, g.2.2] := rfl
  rw [laterT3, ← foldStep]
  simpa only [init, SlotVerify.modelTr_nativeTr, show (0#usize).val = 0 from rfl, List.drop_zero]
    using run generators.length (nativeTr init) 0#usize startCount

#print axioms bind_generators_refines

theorem bind_and_draw_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (start : Transcript) (target : field.Fp2)
    (generators : Slice first_column.Generator) (allow : Bool)
    (room : start.counter.val + 1 + 2 * generators.length ≤ U64.max) :
    ∃ bound goals out ending,
      later_rung.bind_generators step hash start target generators = ok bound ∧
      first_bat.generator_targets generators = ok goals ∧
      first_batch.draw_targets step hash bound laterBatLabel.to_slice target goals.deref allow = ok (out, ending) ∧
      ending.counter.val ≤ start.counter.val + 1 + 2 * generators.length ∧
      drawsView out ending =
        draws H (laterT3 H (modelTr start) (toWord target) (generators.val.map TowerColumn.modelGenerator))
          (ascii "b6b-later-bat-weights") (toWord target) (generators.val.map TowerColumn.modelGenerator) allow := by
  let t := laterT3 H (modelTr start) (toWord target) (generators.val.map TowerColumn.modelGenerator)
  let bound := nativeTr t
  have bindRan : later_rung.bind_generators step hash start target generators = ok bound :=
    bind_generators_refines step hash H agrees start target generators
  have preserved (base : Tr) (items : List (Nat × Fp2 × Fp2)) :
      (laterT3 H base (toWord target) items).counter = base.counter := by
    let step := fun (tr : Tr) (g : Nat × Fp2 × Fp2) =>
      (tr.absorbU64 H (ascii "b6b-later-old-index") (UInt64.ofNat g.1)).absorbFp2 H
        (ascii "b6b-later-old-targets") [g.2.1, g.2.2]
    have loop (items : List (Nat × Fp2 × Fp2)) (s : Tr) : (items.foldl step s).counter = s.counter := by
      induction items generalizing s with
      | nil => rfl
      | cons head tail ih => rw [List.foldl_cons, ih]; rfl
    exact loop items (base.absorbFp2 H (ascii "b6b-later-scalar-target") [toWord target])
  have boundCounter : bound.counter.val = start.counter.val := by
    change t.counter.toNat = start.counter.val
    rw [show t.counter = (modelTr start).counter from preserved _ _]
    rfl
  obtain ⟨goals, copy, exactGoals⟩ := generator_targets_refines generators
  have nativeLength : goals.deref.length = generators.length := by
    simp only [Vec.deref, Slice.length, Slice.from_val, exactGoals, List.length_map]
  obtain ⟨out, ending, ran, consumed, view⟩ :=
    draw_targets_refines step hash H agrees bound laterBatLabel.to_slice goals.deref target allow
      (by simp; scalar_tac) (by simpa only [boundCounter, nativeLength] using room)
  have label : toExecBytes laterBatLabel.val = ascii "b6b-later-bat-weights" := by decide +kernel
  have projection : (goals.deref.val.map modelGen) = generators.val.map TowerColumn.modelGenerator := by
    simp only [Vec.deref, Slice.from_val, exactGoals, List.map_map]
    rfl
  refine ⟨bound, goals, out, ending, bindRan, copy, ran, ?_, ?_⟩
  · simpa only [boundCounter, nativeLength] using consumed
  · simpa only [bound, t, SlotVerify.modelTr_nativeTr, Array.val_to_slice, label, projection] using view

#print axioms bind_and_draw_refines

end TowerLater
