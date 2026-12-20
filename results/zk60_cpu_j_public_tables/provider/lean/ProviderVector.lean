import SlotIrEval.Loop

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.InstalledPublic

open Aeneas.Std Result slot_ir_eval
open SlotIrEval (spec_success)
open alloc.vec (Vec)

abbrev TableValues := Vec field.Fp2
abbrev PublicVector := Vec (Option TableValues)

theorem vector_push (out : PublicVector) (value : Option TableValues) (small : out.val.length < 25) :
    ∃ next, Vec.push out value = ok next ∧ next.val = out.val ++ [value] := by
  have room : 25 ≤ Usize.max := by scalar_tac
  exact spec_success (Vec.push_spec out value (by omega))

theorem one_values (a : TableValues) :
    ∃ out, public_table_provider.one (some a) = ok out ∧ out.val = [some a] := by
  let empty : PublicVector := Vec.with_capacity (Option TableValues) 1#usize
  have nil : empty.val = [] := rfl
  obtain ⟨out, ran, values⟩ := vector_push empty (some a) (by rw [nil]; decide)
  exact ⟨out, ran, by simpa only [nil, List.nil_append] using values⟩

theorem two_values (a b : TableValues) :
    ∃ out, public_table_provider.two (some a) (some b) = ok out ∧ out.val = [some a, some b] := by
  let empty : PublicVector := Vec.with_capacity (Option TableValues) 2#usize
  have nil : empty.val = [] := rfl
  obtain ⟨first, inserted, one⟩ := vector_push empty (some a) (by rw [nil]; decide)
  obtain ⟨out, ran, values⟩ := vector_push first (some b) (by simp [one, nil])
  exact ⟨out, by
    change (do
      let x ← Vec.push empty (some a)
      Vec.push x (some b)) = ok out
    simp only [inserted, ran, bind_ok],
    by rw [values, one, nil]; rfl⟩

theorem three_values (a b c : TableValues) :
    ∃ out, public_table_provider.three (some a) (some b) (some c) = ok out ∧ out.val = [some a, some b, some c] := by
  let empty : PublicVector := Vec.with_capacity (Option TableValues) 3#usize
  have nil : empty.val = [] := rfl
  obtain ⟨first, inserted, one⟩ := vector_push empty (some a) (by rw [nil]; decide)
  obtain ⟨second, added, two⟩ := vector_push first (some b) (by simp [one, nil])
  obtain ⟨out, ran, values⟩ := vector_push second (some c) (by simp [two, one, nil])
  exact ⟨out, by
    change (do
      let x ← Vec.push empty (some a)
      let y ← Vec.push x (some b)
      Vec.push y (some c)) = ok out
    simp only [inserted, added, ran, bind_ok],
    by rw [values, two, one, nil]; rfl⟩

/-- An exact optional-vector index and equality of every word at that ordinal. -/
def TablesMatch (out : PublicVector) (count : Nat) (expected : Nat → List ZK60.Exec.Fp2) : Prop :=
  out.val.length = count ∧
  ∀ index < count, ∃ words, out.val[index]? = some (some words) ∧ words.val.map SlotIrEval.toWord = expected index

theorem no_table_match (expected : Nat → List ZK60.Exec.Fp2) :
    TablesMatch (Vec.new (Option TableValues)) 0 expected :=
  ⟨rfl, fun index inside => (Nat.not_lt_zero index inside).elim⟩

theorem one_table_match (out : PublicVector) (expected : Nat → List ZK60.Exec.Fp2)
    (a : TableValues) (values : out.val = [some a])
    (first : a.val.map SlotIrEval.toWord = expected 0) : TablesMatch out 1 expected := by
  refine ⟨by rw [values]; rfl, ?_⟩
  intro index inside
  have : index = 0 := by omega
  subst index
  exact ⟨a, by rw [values]; rfl, first⟩

theorem two_table_match (out : PublicVector) (expected : Nat → List ZK60.Exec.Fp2)
    (a b : TableValues) (values : out.val = [some a, some b])
    (first : a.val.map SlotIrEval.toWord = expected 0)
    (second : b.val.map SlotIrEval.toWord = expected 1) : TablesMatch out 2 expected := by
  refine ⟨by rw [values]; rfl, ?_⟩
  intro index inside
  interval_cases index
  · exact ⟨a, by rw [values]; rfl, first⟩
  · exact ⟨b, by rw [values]; rfl, second⟩

theorem three_table_match (out : PublicVector) (expected : Nat → List ZK60.Exec.Fp2)
    (a b c : TableValues) (values : out.val = [some a, some b, some c])
    (first : a.val.map SlotIrEval.toWord = expected 0) (second : b.val.map SlotIrEval.toWord = expected 1)
    (third : c.val.map SlotIrEval.toWord = expected 2) : TablesMatch out 3 expected := by
  refine ⟨by rw [values]; rfl, ?_⟩
  intro index inside
  interval_cases index
  · exact ⟨a, by rw [values]; rfl, first⟩
  · exact ⟨b, by rw [values]; rfl, second⟩
  · exact ⟨c, by rw [values]; rfl, third⟩

end SlotVerify.InstalledPublic
