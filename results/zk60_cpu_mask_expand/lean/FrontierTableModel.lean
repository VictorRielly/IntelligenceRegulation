import SlotIrEval.Loop
import Std.Data.TreeMap.Lemmas
import ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierTables

def latest {K V : Type} [BEq K] (entries : List (K × V)) (key : K) : Option V :=
  (entries.reverse.find? (fun e => e.1 == key)).map Prod.snd

theorem latest_empty {K V : Type} [BEq K] (key : K) :
    latest ([] : List (K × V)) key = none := rfl

theorem latest_append {K V : Type} [DecidableEq K] [BEq K] [LawfulBEq K]
    (entries : List (K × V)) (key query : K) (value : V) :
    latest (entries ++ [(key, value)]) query = if key = query then some value else latest entries query := by
  simp only [latest, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.find?_cons]
  by_cases eq : key = query <;> simp [Bool.beq_eq_decide_eq, eq]

def RecordsMatch (entries : List (Nat × List UInt8)) (records : Std.TreeMap Nat (List UInt8)) : Prop :=
  ∀ key, latest entries key = records[key]?

theorem records_empty : RecordsMatch [] (∅ : Std.TreeMap Nat (List UInt8)) := by
  intro key
  simp [latest]

theorem records_insert (entries : List (Nat × List UInt8)) (records : Std.TreeMap Nat (List UInt8))
    (same : RecordsMatch entries records) (key : Nat) (value : List UInt8) :
    RecordsMatch (entries ++ [(key, value)]) (records.insert key value) := by
  intro query
  rw [latest_append, Std.TreeMap.getElem?_insert]
  by_cases eq : key = query <;> simp [eq, same query]

end SlotVerify.FrontierTables

#print axioms SlotVerify.FrontierTables.latest_empty
#print axioms SlotVerify.FrontierTables.latest_append
#print axioms SlotVerify.FrontierTables.records_empty
#print axioms SlotVerify.FrontierTables.records_insert
