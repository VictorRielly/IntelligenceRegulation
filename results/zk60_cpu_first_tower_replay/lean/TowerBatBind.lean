import TowerBatchLoop
import TowerColumnBind

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 660000

namespace TowerBatch

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2 ascii)
open ZK60.B6b.TowerExec (blockT3 draws)
open D102.TranscriptBridge (toExecBytes)
open SlotVerify (HashAgrees modelTr nativeTr spec_success)
open SlotIrEval (toWord next_index slice_read)
open alloc.vec (Vec)

private def copyGenerator (g : first_column.Generator) : first_batch.GeneratorTarget :=
  ⟨g.at, g.folded_source, g.mask⟩

theorem generator_targets_refines (generators : Slice first_column.Generator) :
    ∃ out, first_bat.generator_targets generators = ok out ∧ out.val = generators.val.map copyGenerator := by
  have copy (rem : Nat) : ∀ (out : Vec first_batch.GeneratorTarget) (i : Usize), i.val + rem = generators.length →
      out.val = (generators.val.take i.val).map copyGenerator →
      ∃ result, first_bat.generator_targets_loop generators out i = ok result ∧
        result.val = generators.val.map copyGenerator := by
    induction rem with
    | zero =>
      intro out i count view
      have stop : ¬ i < generators.len := by change ¬ i.val < generators.length; omega
      have all : generators.val.length ≤ i.val := by change generators.length ≤ _; omega
      refine ⟨out, ?_, by simpa only [List.take_of_length_le all] using view⟩
      unfold first_bat.generator_targets_loop
      rw [loop]
      simp [first_bat.generator_targets_loop.body, stop]
    | succ rem ih =>
      intro out i count view
      have active : i.val < generators.length := by omega
      have live : i < generators.len := active
      let g := generators.val[i.val]
      have read : Slice.index_usize generators i = ok g := slice_read generators i active
      have outLen : out.length = i.val := by
        simp only [Vec.length, view, List.length_map, List.length_take, Nat.min_eq_left active.le]
      have room : out.length < Usize.max := by
        have limit : generators.length ≤ Usize.max := generators.length_ineq
        omega
      obtain ⟨extended, pushed, pushedView⟩ := spec_success (Vec.push_spec out (copyGenerator g) room)
      obtain ⟨j, inc, jVal⟩ := next_index i generators.length active generators.length_ineq
      have prefixView : extended.val = (generators.val.take j.val).map copyGenerator := by
        rw [pushedView, view, jVal, List.take_succ_eq_append_getElem active, List.map_append, List.map_singleton]
        rfl
      obtain ⟨result, ran, looking⟩ := ih extended j (by omega) prefixView
      refine ⟨result, ?_, looking⟩
      have step : first_bat.generator_targets_loop.body generators out i = ok (cont (extended, j)) := by
        simp only [first_bat.generator_targets_loop.body, live, ↓reduceIte, read, bind_ok, inc]
        change (do let next ← Vec.push out (copyGenerator g); ok (cont (next, j))) = _
        simp only [pushed, bind_tc_ok]
      unfold first_bat.generator_targets_loop
      rw [loop]
      simp only [step, bind_ok]
      exact ran
  exact copy generators.length (Vec.with_capacity first_batch.GeneratorTarget generators.len) 0#usize (by simp) rfl

def batLabel : Array U8 18#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 119#u8, 50#u8, 45#u8, 98#u8, 97#u8,
  116#u8, 45#u8, 119#u8, 101#u8, 105#u8, 103#u8, 104#u8, 116#u8, 115#u8]

theorem bind_and_draw_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (start : Transcript) (target : field.Fp2)
    (generators : Slice first_column.Generator) (allow : Bool)
    (room : start.counter.val + 1 + 2 * generators.length ≤ U64.max) :
    ∃ bound goals out ending,
      first_column.bind_generators step hash start target generators = ok bound ∧
      first_bat.generator_targets generators = ok goals ∧
      first_batch.draw_targets step hash bound batLabel.to_slice target goals.deref allow = ok (out, ending) ∧
      drawsView out ending =
        draws H (blockT3 H (modelTr start) (toWord target) (generators.val.map TowerColumn.modelGenerator))
          (ascii "b6b-w2-bat-weights") (toWord target) (generators.val.map TowerColumn.modelGenerator) allow := by
  let t := blockT3 H (modelTr start) (toWord target) (generators.val.map TowerColumn.modelGenerator)
  let bound := nativeTr t
  have bindRan : first_column.bind_generators step hash start target generators = ok bound :=
    TowerColumn.bind_generators_refines step hash H agrees start target generators
  have preserved (base : Tr) (items : List (Nat × Fp2 × Fp2)) :
      (blockT3 H base (toWord target) items).counter = base.counter := by
    let step := fun (tr : Tr) (g : Nat × Fp2 × Fp2) =>
      (tr.absorbU64 H (ascii "b6b-w2-old-index") (UInt64.ofNat g.1)).absorbFp2 H
        (ascii "b6b-w2-old-targets") [g.2.1, g.2.2]
    have loop (items : List (Nat × Fp2 × Fp2)) (s : Tr) : (items.foldl step s).counter = s.counter := by
      induction items generalizing s with
      | nil => rfl
      | cons head tail ih => rw [List.foldl_cons, ih]; rfl
    exact loop items (base.absorbFp2 H (ascii "b6b-w2-scalar-target") [toWord target])
  have boundCounter : bound.counter.val = start.counter.val := by
    change t.counter.toNat = start.counter.val
    rw [show t.counter = (modelTr start).counter from preserved _ _]
    rfl
  obtain ⟨goals, copy, exactGoals⟩ := generator_targets_refines generators
  have nativeLength : goals.deref.length = generators.length := by
    simp only [Vec.deref, Slice.length, Slice.from_val, exactGoals, List.length_map]
  obtain ⟨out, ending, ran, _, view⟩ :=
    draw_targets_refines step hash H agrees bound batLabel.to_slice goals.deref target allow
      (by simp; scalar_tac) (by simpa only [boundCounter, nativeLength] using room)
  have label : toExecBytes batLabel.val = ascii "b6b-w2-bat-weights" := by decide +kernel
  have projection : (goals.deref.val.map modelGen) = generators.val.map TowerColumn.modelGenerator := by
    simp only [Vec.deref, Slice.from_val, exactGoals, List.map_map]
    rfl
  refine ⟨bound, goals, out, ending, bindRan, copy, ran, ?_⟩
  simpa only [bound, t, SlotVerify.modelTr_nativeTr, Array.val_to_slice, label, projection] using view

#print axioms bind_and_draw_refines

end TowerBatch
