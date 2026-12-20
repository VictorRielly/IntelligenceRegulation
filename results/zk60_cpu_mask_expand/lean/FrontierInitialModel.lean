import FrontierTableModel
import FrontierPayloadModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierInitial

open ZK60.Exec
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (payloadLeafR readInitialLevelR)
open private Records Nodes nativeTake from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

def RecordsSized (length : Nat) (records : Records) : Prop :=
  ∀ (key : Nat) (value : List UInt8), records[key]? = some value → value.length = length

theorem recordsSized_empty (length : Nat) : RecordsSized length ∅ := by
  intro key value impossible
  simp at impossible

theorem recordsSized_insert (length : Nat) (records : Records)
    (old : RecordsSized length records) (key : Nat) (payload : List UInt8)
    (size : payload.length = length) : RecordsSized length (records.insert key payload) := by
  intro query value found
  rw [Std.TreeMap.getElem?_insert] at found
  by_cases same : key = query
  · have values : payload = value := by simpa [same] using found
    simpa only [← values] using size
  · have previous : records[query]? = some value := by simpa [same] using found
    exact old query value previous

theorem nativeTake_size (n : Nat) (wire payload rest : List UInt8)
    (accepted : nativeTake n wire = .ok (payload, rest)) : payload.length = n := by
  rw [FrontierRead.nativeTake_eq] at accepted
  split at accepted
  · rename_i present
    have values := Except.ok.inj accepted
    have head : wire.take n = payload := congrArg Prod.fst values
    rw [← head, List.length_take_of_le present]
  · cases accepted

theorem foldlM_preserves {A S : Type} (step : S → A → Except String S) (inv : S → Prop)
    (advance : ∀ state value next, inv state → step state value = .ok next → inv next)
    (xs : List A) (state final : S) (initial : inv state)
    (accepted : xs.foldlM step state = .ok final) : inv final := by
  induction xs generalizing state with
  | nil =>
    have same : state = final := Except.ok.inj accepted
    simpa only [← same] using initial
  | cons value tail ih =>
    simp only [List.foldlM_cons] at accepted
    cases ran : step state value with
    | error e => simp [ran, Bind.bind, Except.bind] at accepted
    | ok next =>
      have rest : tail.foldlM step next = .ok final := by
        simpa only [ran, Bind.bind, Except.bind] using accepted
      exact ih next (advance state value next initial ran) rest

def initialStep (H : HIn → Dig) (tag : MTag) (D : Columns)
    (state : Records × Nodes × List UInt8) (position : Nat) :
    Except String (Records × Nodes × List UInt8) := do
  let (payload, rest) ← nativeTake (8 * D.rows + 32) state.2.2
  let digest ← payloadLeafR lrV2 H tag D payload
  .ok (state.1.insert position payload, state.2.1.insert (0, position) digest, rest)

theorem initialStep_sized (H : HIn → Dig) (tag : MTag) (D : Columns)
    (state next : Records × Nodes × List UInt8) (position : Nat)
    (old : RecordsSized (8 * D.rows + 32) state.1)
    (accepted : initialStep H tag D state position = .ok next) :
    RecordsSized (8 * D.rows + 32) next.1 := by
  unfold initialStep at accepted
  cases taken : nativeTake (8 * D.rows + 32) state.2.2 with
  | error e => simp [taken, Bind.bind, Except.bind] at accepted
  | ok pair =>
    rcases pair with ⟨payload, rest⟩
    simp only [taken, Bind.bind, Except.bind] at accepted
    cases hashed : payloadLeafR lrV2 H tag D payload with
    | error e => simp [hashed] at accepted
    | ok digest =>
      simp only [hashed, Except.ok.injEq] at accepted
      rw [← accepted]
      exact recordsSized_insert _ _ old position payload (nativeTake_size _ _ _ _ taken)

theorem initial_records_sized (H : HIn → Dig) (tag : MTag) (D : Columns)
    (selected : List Nat) (wire : List UInt8) (result : Records × Nodes × List UInt8)
    (accepted : readInitialLevelR lrV2 H tag D selected wire = .ok result) :
    RecordsSized (8 * D.rows + 32) result.1 := by
  exact foldlM_preserves (initialStep H tag D) (fun state => RecordsSized (8 * D.rows + 32) state.1)
    (fun state value next old ran => initialStep_sized H tag D state next value old ran)
    selected (∅, ∅, wire) result (recordsSized_empty _) accepted

end SlotVerify.FrontierInitial

#print axioms SlotVerify.FrontierInitial.recordsSized_empty
#print axioms SlotVerify.FrontierInitial.recordsSized_insert
#print axioms SlotVerify.FrontierInitial.nativeTake_size
#print axioms SlotVerify.FrontierInitial.foldlM_preserves
#print axioms SlotVerify.FrontierInitial.initialStep_sized
#print axioms SlotVerify.FrontierInitial.initial_records_sized
