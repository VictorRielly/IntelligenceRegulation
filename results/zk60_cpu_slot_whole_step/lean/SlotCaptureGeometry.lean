import SlotVerifyStep
import Mathlib.Data.List.Enum

set_option autoImplicit false

namespace SlotVerify.Capture

open Aeneas.Std slot_ir_eval

inductive TableExtent where
  | eq (start count : Nat)
  | publicTable (count : Nat)
  | privateTable
  deriving DecidableEq, Repr

abbrev Ref := ZK60.Exec.Slot.Factor

structure Geometry where
  main : Nat
  extension : Nat
  degree : Nat
  tables : List TableExtent
  hosts : List Nat
  nodes : List (List Ref)
  terms : List (List Ref)
  deriving DecidableEq, Repr

def extent : Table → TableExtent
  | .Eq start point => .eq start.val point.length
  | .Public values => .publicTable values.length
  | .Private => .privateTable

def nodeRefs : NodeBody → List Ref
  | .Affine _ entries => entries.val.map fun e => .tab e.2.val
  | .Sum subs => subs.val.flatMap fun s => s.factors.val.map SlotIrEval.modelFactor

def termRefs (t : SlotTerm) : List Ref :=
  (t.wrapper.val.map fun i => .tab i.val) ++ t.inner.val.map SlotIrEval.modelFactor

def snapshot (d : Slot) : Geometry :=
  ⟨d.main_rounds.val, d.extension_rounds.val, d.degree.val, d.tables.val.map extent,
    d.hosted.val.map fun e => e.1.val, d.ir.nodes.val.map nodeRefs, d.ir.terms.val.map termRefs⟩

def tableOk (main : Nat) : TableExtent → Prop
  | .eq start count => start + count ≤ main
  | .publicTable count => count = 2 ^ main
  | .privateTable => True

instance (main : Nat) (t : TableExtent) : Decidable (tableOk main t) := by
  cases t <;> unfold tableOk <;> infer_instance

def refOk (tables nodes : Nat) : Ref → Prop
  | .tab i => i < tables
  | .node i => i < nodes

instance (tables nodes : Nat) (r : Ref) : Decidable (refOk tables nodes r) := by
  cases r <;> unfold refOk <;> infer_instance

def privateCount (g : Geometry) : Nat := g.tables.count .privateTable

def sizeFloor : Nat := 2 ^ 32 - 1

theorem sizeFloor_le : sizeFloor ≤ Usize.max := by
  unfold sizeFloor
  scalar_tac

/-- The transcript capacity is supplied by the run that invokes this slot. -/
def Geometry.valid (g : Geometry) (priorCount : Nat) : Prop :=
  (1 ≤ g.degree ∧
   32 + 8 + 8 + 8 + 16 * (g.degree + 1) ≤ sizeFloor ∧
   ((g.degree + 1 : Nat) : Int) ≤ 2 ^ 63 - 1 ∧
   g.degree + 1 ≤ ZK60.Circuit.gP) ∧
  g.main + g.extension ≤ sizeFloor ∧
  32 + 8 + 7 + 8 + 16 * privateCount g ≤ sizeFloor ∧
  (∀ t ∈ g.tables, tableOk g.main t) ∧
  (∀ h ∈ g.hosts, h < priorCount) ∧
  (∀ node ∈ g.nodes.zipIdx, ∀ r ∈ node.1, refOk g.tables.length node.2 r) ∧
  (∀ term ∈ g.terms, ∀ r ∈ term, refOk g.tables.length g.nodes.length r)

instance (g : Geometry) (priorCount : Nat) : Decidable (g.valid priorCount) := by
  unfold Geometry.valid
  infer_instance

private theorem table_ok (n : Nat) (t : Table) (h : tableOk n (extent t)) :
    tableFits n (modelTable t) := by
  cases t <;> simp only [extent, tableOk, modelTable, tableFits, List.length_map,
    alloc.vec.Vec.length] at h ⊢ <;> exact h

private theorem ref_ok (tables nodes : Nat) (r : Factor)
    (h : refOk tables nodes (SlotIrEval.modelFactor r)) :
    SlotIrEval.factorFits tables nodes r := by
  cases r <;> exact h

private theorem node_ok (tables index : Nat) (body : NodeBody)
    (h : ∀ r ∈ nodeRefs body, refOk tables index r) :
    SlotIrEval.bodyFits tables index body := by
  cases body with
  | Affine constant entries =>
    intro e he
    exact h (.tab e.2.val) (List.mem_map.mpr ⟨e, he, rfl⟩)
  | Sum terms =>
    intro term ht ref hr
    exact ref_ok tables index ref (h _ (List.mem_flatMap.mpr ⟨term, ht, List.mem_map.mpr ⟨ref, hr, rfl⟩⟩))

private theorem term_ok (tables nodes : Nat) (term : SlotTerm)
    (h : ∀ r ∈ termRefs term, refOk tables nodes r) :
    SlotIrEval.termFits tables nodes term := by
  constructor
  · intro idx hi
    exact h (.tab idx.val) (List.mem_append_left _ (List.mem_map.mpr ⟨idx, hi, rfl⟩))
  · intro ref hr
    exact ref_ok tables nodes ref (h _ (List.mem_append_right _ (List.mem_map.mpr ⟨ref, hr, rfl⟩)))

private theorem count_extents (tabs : List Table) :
    (tabs.map extent).count .privateTable = ZK60.Exec.Slot.privCount (tabs.map modelTable) := by
  induction tabs with
  | nil => rfl
  | cons t ts ih =>
    simp only [ZK60.Exec.Slot.privCount] at ih
    cases t <;> simp [extent, modelTable, ZK60.Exec.Slot.privCount,
      ZK60.Exec.Slot.TabV.isPriv, List.filter_cons, ih]

theorem stepGeometry_of_capture (t : Transcript) (d : Slot) (prior : Slice field.Fp2)
    (g : Geometry) (captured : snapshot d = g) (priorCount : Nat) (priorLength : prior.length = priorCount)
    (valid : g.valid priorCount)
    (counter : t.counter.val + 1 + (d.main_rounds.val + d.extension_rounds.val) ≤ U64.max) :
    StepGeometry t d prior := by
  subst g
  subst priorCount
  obtain ⟨⟨positive, allocation, signed, field⟩, roundTotal, terminalCap, tables, hosts, nodes, terms⟩ := valid
  have signed' : ((d.degree.val + 1 : Nat) : Int) ≤ IScalar.max .I64 := by
    rw [IScalar.max, IScalarTy.I64_numBits_eq]
    exact signed
  refine ⟨⟨positive, allocation.trans sizeFloor_le, signed', field⟩, roundTotal.trans sizeFloor_le, counter, ?_, ?_, ?_, ?_⟩
  · simpa only [privateCount, snapshot, count_extents, modelSlot] using terminalCap.trans sizeFloor_le
  · intro tab htab
    exact table_ok _ tab (tables _ (List.mem_map.mpr ⟨tab, htab, rfl⟩))
  · intro entry hentry
    exact hosts _ (List.mem_map.mpr ⟨entry, hentry, rfl⟩)
  · constructor
    · intro i hi
      apply node_ok
      have h := List.forall_mem_zipIdx'.mp nodes i (by
        simpa only [snapshot, List.length_map] using hi)
      simpa only [snapshot, List.getElem_map, List.length_map, alloc.vec.Vec.length] using h
    · intro term ht
      apply term_ok
      simpa only [snapshot, List.length_map, alloc.vec.Vec.length] using
        terms (termRefs term) (List.mem_map.mpr ⟨term, ht, rfl⟩)

end SlotVerify.Capture

#print axioms SlotVerify.Capture.stepGeometry_of_capture
