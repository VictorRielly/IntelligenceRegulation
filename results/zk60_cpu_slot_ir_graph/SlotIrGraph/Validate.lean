import SlotIrGraph.Funs
import SlotIrGraph.Ordered
import SlotIrEvalBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace SlotIrGraph

open Aeneas Aeneas.Std Result ControlFlow slot_ir_graph
open SlotIrEval (WellFormed factorFits bodyFits termFits)

/-- The error returned for the first failed table or node bound. -/
def errorAt : Reference → Option Refusal
  | .Table k bound => if k.val < bound.val then none else some (.Table k)
  | .Node k bound => if k.val < bound.val then none else some (.Node k)

private theorem check_eq (r : Reference) : check r = ok (errorAt r) := by
  cases r with
  | Table k bound =>
    obtain ⟨i, castEq, idx⟩ := SlotIrEval.u16_index k
    by_cases h : k.val < bound.val
    · simp [check, lift, castEq, idx, errorAt, h]
    · simp [check, lift, castEq, idx, errorAt, h, Nat.le_of_not_gt h]
  | Node k bound =>
    obtain ⟨i, castEq, idx⟩ := SlotIrEval.u16_index k
    by_cases h : k.val < bound.val
    · simp [check, lift, castEq, idx, errorAt, h]
    · simp [check, lift, castEq, idx, errorAt, h, Nat.le_of_not_gt h]

abbrev State := Std.Usize × Option Refusal

def advanceCheck (cursor : Nat) (r : Reference) : Nat × Option Refusal := (cursor + 1, errorAt r)

/-- The returned cursor counts the references inspected, including the one
    that failed. Later references cannot replace the first refusal. -/
theorem validate_refines (references : Slice Reference) :
    ∃ out, validate_references references = ok out ∧
      out.1.val = (runOrdered advanceCheck references.val 0).1 ∧
      out.2 = (runOrdered advanceCheck references.val 0).2 := by
  let body := fun (s : State) => validate_references_loop.body references s.1 s.2
  let cursor := fun (s : State) => s.1.val
  let rel := fun (s : State) (n : Nat) => s.1.val = n ∧ s.2 = none
  let outRel := fun (s : State) (n : Nat) (e : Option Refusal) => s.1.val = n ∧ s.2 = e
  have doneAt (s : State) n (doneHere : cursor s = references.val.length) (hs : rel s n) :
      ∃ out, body s = ok (done out) ∧ outRel out n none := by
    have stop : ¬ s.1 < references.len := by change ¬ s.1.val < references.length; exact Nat.not_lt_of_ge doneHere.ge
    exact ⟨s, by simp only [body, validate_references_loop.body, stop, ↓reduceIte], hs⟩
  have advance (s : State) n (bound : cursor s < references.val.length) (hs : rel s n) :
      follows body cursor rel outRel s (advanceCheck n references.val[cursor s]) := by
    have more : s.1 < references.len := bound
    obtain ⟨next, inc, idx⟩ := SlotIrEval.next_index s.1 references.length bound references.length_ineq
    let ref := references.val[s.1.val]
    have readRef : Slice.index_usize references s.1 = ok ref := SlotIrEval.slice_read references s.1 bound
    have nextModel : next.val = n + 1 := idx.trans (congrArg (· + 1) hs.1)
    change follows body cursor rel outRel s (n + 1, errorAt ref)
    cases found : errorAt ref with
    | none =>
      refine ⟨(next, none), idx, ?_, nextModel, rfl⟩
      simp only [body, validate_references_loop.body, more, ↓reduceIte, readRef, bind_ok, check_eq ref,
        found, inc, core.option.Option.is_some, Option.isSome, Bool.false_eq_true]
    | some error =>
      refine ⟨(next, some error), ?_, nextModel, rfl⟩
      simp only [body, validate_references_loop.body, more, ↓reduceIte, readRef, bind_ok, check_eq ref,
        found, inc, core.option.Option.is_some, Option.isSome]
  obtain ⟨out, run, returns⟩ := ordered_loop references.val advanceCheck body cursor rel outRel doneAt advance
      references.val.length (0#usize, none) 0 (by simp [cursor]) ⟨rfl, rfl⟩
  exact ⟨out, run, by simpa [outRel, cursor] using returns⟩

inductive Bound where
  | table (index limit : Nat)
  | node (index limit : Nat)

def boundOf : Reference → Bound
  | .Table k bound => .table k.val bound.val
  | .Node k bound => .node k.val bound.val

def Bound.valid : Bound → Prop
  | .table k lim => k < lim
  | .node k lim => k < lim

def factorBound (tables nodes : Nat) : slot_ir_eval.Factor → Bound
  | .Table k => .table k.val tables
  | .Node k => .node k.val nodes

def bodyBounds (tables nodes : Nat) : slot_ir_eval.NodeBody → List Bound
  | .Affine _ ts => ts.val.map fun p => .table p.2.val tables
  | .Sum ts => ts.val.flatMap fun t => t.factors.val.map (factorBound tables nodes)

def nodeBounds (tables : Nat) : Nat → List slot_ir_eval.NodeBody → List Bound
  | _, [] => []
  | nodes, b :: bs => bodyBounds tables nodes b ++ nodeBounds tables (nodes + 1) bs

def termBounds (tables nodes : Nat) (t : slot_ir_eval.SlotTerm) : List Bound :=
  (t.wrapper.val.map fun k => Bound.table k.val tables) ++ t.inner.val.map (factorBound tables nodes)

/-- Reference checks in the same order as the two reference passes of the
    native validator. Metadata ordinals are checked separately by its builder. -/
def graphBounds (ir : slot_ir_eval.SlotIr) (tables : Nat) : List Bound :=
  nodeBounds tables 0 ir.nodes.val ++ ir.terms.val.flatMap (termBounds tables ir.nodes.length)

private theorem factor_bound_valid (tables nodes : Nat) (f : slot_ir_eval.Factor) :
    (factorBound tables nodes f).valid ↔ factorFits tables nodes f := by
  cases f <;> rfl

private theorem all_map_bound {α : Type} (xs : List α) (f : α → Bound) :
    (∀ r ∈ xs.map f, r.valid) ↔ ∀ x ∈ xs, (f x).valid := by
  constructor
  · intro h x hx
    exact h _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro h r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact h x hx

private theorem body_bounds_valid (tables nodes : Nat) (b : slot_ir_eval.NodeBody) :
    (∀ r ∈ bodyBounds tables nodes b, r.valid) ↔ bodyFits tables nodes b := by
  cases b with
  | Affine k ts => rw [bodyBounds, bodyFits, all_map_bound]; rfl
  | Sum ts => simp only [bodyBounds, bodyFits, List.forall_mem_flatMap, all_map_bound, factor_bound_valid]

private theorem term_bounds_valid (tables nodes : Nat) (t : slot_ir_eval.SlotTerm) :
    (∀ r ∈ termBounds tables nodes t, r.valid) ↔ termFits tables nodes t := by
  simp only [termBounds, termFits, List.forall_mem_append, all_map_bound, factor_bound_valid]
  rfl

private theorem node_bounds_valid (tables n : Nat) (bs : List slot_ir_eval.NodeBody) :
    (∀ r ∈ nodeBounds tables n bs, r.valid) ↔
      ∀ (i : Nat) (h : i < bs.length), bodyFits tables (n + i) bs[i] := by
  induction bs generalizing n with
  | nil => simp [nodeBounds]
  | cons b bs ih =>
    rw [nodeBounds, List.forall_mem_append, body_bounds_valid, ih]
    constructor
    · intro ⟨first, rest⟩ i h
      cases i with
      | zero => simpa using first
      | succ i =>
        have hi : i < bs.length := by simpa using h
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using rest i hi
    · intro every
      have first := every 0 (by simp)
      change bodyFits tables n b at first
      refine ⟨first, ?_⟩
      intro i h
      have hs : i + 1 < (b :: bs).length := by simp [h]
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using every (i + 1) hs

private theorem graph_bounds_valid (ir : slot_ir_eval.SlotIr) (tables : Nat) :
    (∀ r ∈ graphBounds ir tables, r.valid) ↔ WellFormed ir tables := by
  simp only [graphBounds, WellFormed, List.forall_mem_append, node_bounds_valid, Nat.zero_add,
    List.forall_mem_flatMap, term_bounds_valid]

private theorem reference_bound_valid (r : Reference) : errorAt r = none ↔ (boundOf r).valid := by
  cases r <;> simp [errorAt, boundOf, Bound.valid]

private theorem run_bounds_valid (refs : List Reference) (n : Nat) :
    (runOrdered advanceCheck refs n).2 = none ↔ ∀ r ∈ refs.map boundOf, r.valid := by
  induction refs generalizing n with
  | nil => simp [runOrdered]
  | cons r refs ih =>
    cases h : errorAt r with
    | none => simp [runOrdered, advanceCheck, h, ih, (reference_bound_valid r).mp h]
    | some e =>
      have bad : ¬ (boundOf r).valid := by intro ok; simpa [h] using (reference_bound_valid r).mpr ok
      simp [runOrdered, advanceCheck, h, bad]

/-- With the ordered checks supplied by the graph, the extracted reference
    validator's acceptance establishes exactly the evaluator's index conditions. -/
theorem validates_graph (ir : slot_ir_eval.SlotIr) (tables : Nat) (refs : Slice Reference)
    (checks : refs.val.map boundOf = graphBounds ir tables) :
    ∃ out, validate_references refs = ok out ∧ (out.2 = none ↔ WellFormed ir tables) := by
  obtain ⟨out, run, _, acceptance⟩ := validate_refines refs
  exact ⟨out, run, by rw [acceptance, run_bounds_valid, checks, graph_bounds_valid]⟩

#print axioms validate_refines
#print axioms validates_graph

end SlotIrGraph
