import SlotRoutedPrivate

set_option autoImplicit false

namespace SlotVerify.Routed

open Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.J (Lane Stage)
open ZK60.J.Blk (ioLane)
open SlotIrEval (next_index slice_read)
open SlotVerify.Accumulate (modelPrivate)

def modelLane : routed_step.Lane → Lane
  | .Input => .input
  | .Output => .output

def nativeLane : Lane → routed_step.Lane
  | .input => .Input
  | .output => .Output

structure RoutesMatch (routes : routed_step.Routes) (block : Nat) : Prop where
  input : routes.input = ((Stage.block block).site .input).isSome
  output : routes.output = ((Stage.block block).site .output).isSome

theorem select_refines (routes : routed_step.Routes) (slot : Usize) (block : Nat)
    (agrees : RoutesMatch routes block) :
    routed_step.selected routes slot = ok ((ZK60.J.Blk.selected block slot.val).map nativeLane) := by
  unfold routed_step.selected ZK60.J.Blk.selected ZK60.J.Blk.scIoIn ZK60.J.Blk.scIoOut
  split
  · simp only [agrees.input]
    split <;> simp_all [nativeLane]
  · simp only [agrees.output]
    split <;> simp_all [nativeLane]
  · simp_all

private theorem update_refines (lane : routed_step.Lane) (table : accumulator.PrivateTable)
    (hits : Usize) (other : Bool) (bound : hits.val < Usize.max) :
    ∃ out, routed_step.count_route lane table.commitment hits other = ok out ∧
      out.1.val = hits.val + (if wanted (modelLane lane) (modelPrivate table) then 1 else 0) ∧
      out.2 = (other || wrongLane (modelLane lane) (modelPrivate table)) := by
  obtain ⟨more, add, count⟩ := next_index hits Usize.max bound (Nat.le_refl _)
  cases lane <;> cases tc : table.commitment <;>
    simp only [routed_step.count_route, tc, routed_step.lane_of, bind_ok, routed_step.same_lane,
      Bool.false_eq_true, ↓reduceIte, modelLane, wanted, wrongLane, modelPrivate,
      SlotVerify.Accumulate.modelCommitment, ioLane]
  all_goals first
    | exact ⟨(hits, other), rfl, rfl, by simp⟩
    | exact ⟨(hits, true), rfl, rfl, by simp⟩
    | exact ⟨(more, other), by simp [add], by simpa using count, by simp⟩

private theorem route_count (lane : routed_step.Lane) (tables : Slice accumulator.PrivateTable) :
    ∀ (left : Nat) (i hits : Usize) (other : Bool),
      i.val + left = tables.length → hits.val + left ≤ tables.length →
      ∃ out, routed_step.route_ok_loop lane tables hits other i = ok out ∧
        out.1.val = hits.val + (((tables.val.drop i.val).map modelPrivate).filter (wanted (modelLane lane))).length ∧
        out.2 = (other || ((tables.val.drop i.val).map modelPrivate).any (wrongLane (modelLane lane))) := by
  intro left
  induction left with
  | zero =>
    intro i hits other used _
    have stop : ¬ i < tables.len := by change ¬ i.val < tables.length; omega
    have empty : tables.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using used.ge)
    refine ⟨(hits, other), ?_, by simp [empty], by simp [empty]⟩
    unfold routed_step.route_ok_loop
    rw [loop]
    simp only [routed_step.route_ok_loop.body, stop, ↓reduceIte, bind_ok]
  | succ left ih =>
    intro i hits other used total
    have active : i.val < tables.length := by omega
    have safe : hits.val < Usize.max := by
      have cap : tables.length ≤ Usize.max := tables.length_ineq
      omega
    let table := tables.val[i.val]
    obtain ⟨updates, counted, newCount, newOther⟩ := update_refines lane table hits other safe
    obtain ⟨next, nextRun, nextVal⟩ := next_index i tables.length active tables.length_ineq
    have room : updates.1.val + left ≤ tables.length := by
      rw [newCount]
      split <;> omega
    obtain ⟨out, rest, resultCount, resultOther⟩ := ih next updates.1 updates.2 (by omega) room
    have step :
        routed_step.route_ok_loop.body lane tables hits other i = ok (cont (updates.1, updates.2, next)) := by
      have takeStep : i < tables.len := active
      simp only [routed_step.route_ok_loop.body, takeStep, ↓reduceIte, slice_read tables i active, bind_ok]
      change (do
        let (hits', other') ← routed_step.count_route lane table.commitment hits other
        let i' ← i + 1#usize
        ok (cont (hits', other', i'))) = _
      simp only [counted, nextRun, bind_tc_ok]
    refine ⟨out, ?_, ?_, ?_⟩
    · unfold routed_step.route_ok_loop
      rw [loop]
      simp only [step, bind_ok]
      exact rest
    · rw [resultCount, newCount, nextVal, List.drop_eq_getElem_cons active, List.map_cons, List.filter_cons]
      split <;> simp_all <;> omega
    · rw [resultOther, newOther, nextVal, List.drop_eq_getElem_cons active, List.map_cons, List.any_cons, Bool.or_assoc]

theorem routes_refine (lane : routed_step.Lane) (tables : Slice accumulator.PrivateTable) :
    routed_step.route_ok lane tables = ok (privateRouteOk (modelLane lane) (tables.val.map modelPrivate)) := by
  obtain ⟨⟨hits, other⟩, ran, count, others⟩ := route_count lane tables tables.length 0#usize 0#usize false
    (by simp) (by simp)
  simp only [UScalar.ofNatCore_val_eq, Nat.zero_add, List.drop_zero, Bool.false_or] at count others
  unfold routed_step.route_ok privateRouteOk
  rw [ran]
  simp only [bind_ok]
  by_cases present : hits.val = 1
  · have exactHits : hits = 1#usize := UScalar.eq_of_val_eq (by simpa using present)
    simp [exactHits, ← count, ← others]
  · have notExact : hits ≠ 1#usize := by intro h; apply present; simp [h]
    simp [notExact, ← count, present]

end SlotVerify.Routed

#print axioms SlotVerify.Routed.select_refines
#print axioms SlotVerify.Routed.routes_refine
