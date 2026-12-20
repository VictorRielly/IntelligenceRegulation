import FrontierTableModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierTables

open ZK60.Exec (Dig)
open private Nodes compareNode from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

private instance pair_ord : Ord (Nat × Nat) := lexOrd

theorem node_compare (a b : Nat × Nat) : compareNode a b = compare a b := by
  rfl

private instance node_trans : Std.TransCmp compareNode := by
  change Std.TransCmp (compare : (Nat × Nat) → (Nat × Nat) → Ordering)
  infer_instance

def NodesMatch (entries : List ((Nat × Nat) × Dig)) (tree : Nodes) : Prop :=
  ∀ key, latest entries key = tree[key]?

theorem nodes_empty : NodesMatch [] (∅ : Nodes) := by
  intro key
  simp [latest]

theorem nodes_insert (entries : List ((Nat × Nat) × Dig)) (tree : Nodes)
    (same : NodesMatch entries tree) (key : Nat × Nat) (value : Dig) :
    NodesMatch (entries ++ [(key, value)]) (tree.insert key value) := by
  intro query
  rw [latest_append, Std.TreeMap.getElem?_insert, node_compare]
  by_cases eq : key = query <;> simp [eq, same query]

end SlotVerify.FrontierTables

#print axioms SlotVerify.FrontierTables.node_compare
#print axioms SlotVerify.FrontierTables.nodes_empty
#print axioms SlotVerify.FrontierTables.nodes_insert
