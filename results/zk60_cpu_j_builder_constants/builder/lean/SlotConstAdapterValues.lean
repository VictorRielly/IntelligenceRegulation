import SlotConstAdapterOwnedLoop
import SlotConstDefinitionData
import SlotConstDefinitionReader

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result ControlFlow slot_ir_eval slot_ir_eval.table_builder
open ZK60.Exec ZK60.Exec.Block
open alloc.vec (Vec)
open alloc.vec.into_iter (IntoIter)

@[simp] theorem verifierWord_identity (word : field.Fp2) :
    verifierWord word = word := by cases word; rfl

theorem owned_map_loop {α β : Type} (source : Vec α) (convert : α → Result β) (expected : α → β)
    (body : Vec α × Vec β → Result (ControlFlow (Vec α × Vec β) (Vec β)))
    (runs : ∀ input ∈ source.val, convert input = ok (expected input))
    (bodyEq : ∀ iter out, body (iter, out) = ownedMapBody convert (iter, out)) :
    loop body (source, alloc.vec.Vec.with_capacity β (alloc.vec.Vec.len source)) =
      ok (vecMap expected source) := by
  obtain ⟨out, run, contents⟩ := owned_map source convert expected runs
  have bodyEq' : body = ownedMapBody convert := by
    funext state
    exact bodyEq state.1 state.2
  have outEq : out = vecMap expected source := by
    apply alloc.vec.Vec.ext
    simpa [vecMap] using contents
  rwa [bodyEq', ← outEq]

theorem bind_into_iter {α β : Type} (source : Vec α) (next : IntoIter α → Result β) :
    (do let iter ← alloc.vec.IntoIteratorVec.into_iter source; next iter) = next source := by
  exact @bind_tc_ok (IntoIter α) β source next

macro "expose_owned_map " nativeBody:ident " with " input:ident " => " proof:tacticSeq :
    tactic =>
  `(tactic| (
    intro iter out
    unfold $nativeBody ownedMapBody
    apply congrArg (Aeneas.Std.bind (alloc.vec.into_iter.IteratorIntoIter.next iter))
    funext packet
    rcases packet with ⟨item, tail⟩
    cases item with
    | none => rfl
    | some $input =>
      unfold_generated_matches
      ($proof:tacticSeq)))

theorem convert_factors_runs (factors : Vec definition.FactorRef) :
    table_adapter.convert_factors factors = ok (vecMap verifierFactor factors) := by
  simp only [table_adapter.convert_factors, bind_into_iter, table_adapter.convert_factors_loop]
  apply owned_map_loop factors (fun value => ok (verifierFactor value)) verifierFactor
  · intro value _
    rfl
  · expose_owned_map table_adapter.convert_factors_loop.body with input =>
      cases input <;> simp only [verifierFactor, slotIndex, lift, bind_ok] <;> rfl

theorem convert_node_runs (node : definition.Node field.Fp2) :
    table_adapter.convert_node node = ok (verifierNode node) := by
  cases node with
  | Affine constant entries =>
    let convert := fun entry : field.Fp2 × Usize => (verifierWord entry.1, slotIndex entry.2)
    have ran : table_adapter.convert_node_loop0 entries
        (alloc.vec.Vec.with_capacity (field.Fp2 × U16) (alloc.vec.Vec.len entries)) =
        ok (vecMap convert entries) := by
      unfold table_adapter.convert_node_loop0
      apply owned_map_loop entries (fun value => ok (convert value)) convert
      · intro value _
        rfl
      · expose_owned_map table_adapter.convert_node_loop0.body with input =>
          rcases input with ⟨coefficient, index⟩
          simp only [convert, verifierWord_identity, slotIndex, lift, bind_ok]
          rfl
    simp only [table_adapter.convert_node, verifierNode, bind_into_iter, ran, convert, verifierWord_identity, bind_ok]
  | Sum terms =>
    let convert := fun term : definition.Summand field.Fp2 =>
      (⟨verifierWord term.coefficient, vecMap verifierFactor term.factors⟩ : SubTerm)
    have ran : table_adapter.convert_node_loop1 terms
        (alloc.vec.Vec.with_capacity SubTerm (alloc.vec.Vec.len terms)) = ok (vecMap convert terms) := by
      unfold table_adapter.convert_node_loop1
      apply owned_map_loop terms (fun value => ok (convert value)) convert
      · intro value _
        rfl
      · expose_owned_map table_adapter.convert_node_loop1.body with input =>
          simp only [convert, verifierWord_identity, convert_factors_runs, bind_ok]
          rfl
    simp only [table_adapter.convert_node, verifierNode, bind_into_iter, ran, convert, verifierWord_identity, bind_ok]

theorem convert_term_runs (term : definition.Term field.Fp2) :
    table_adapter.convert_term term = ok (verifierTerm term) := by
  have ran : table_adapter.convert_term_loop term.wrapper
      (alloc.vec.Vec.with_capacity U16 (alloc.vec.Vec.len term.wrapper)) =
      ok (vecMap slotIndex term.wrapper) := by
    unfold table_adapter.convert_term_loop
    apply owned_map_loop term.wrapper (fun value => ok (slotIndex value)) slotIndex
    · intro value _
      rfl
    · expose_owned_map table_adapter.convert_term_loop.body with input =>
        simp only [slotIndex, lift, bind_ok]
        rfl
  simp only [table_adapter.convert_term, verifierTerm, bind_into_iter, ran, convert_factors_runs, verifierWord_identity, bind_ok]

private theorem from_one : SlotIrEval.fromWord Fp2.one = field.Fp2.ONE := by
  have same : SlotIrEval.toWord field.Fp2.ONE = Fp2.one := word_one
  rw [← same]
  exact fromWord_toWord _

private theorem from_imaginary : SlotIrEval.fromWord fp2U = field.Fp2.U := by
  rw [← SlotVerify.Accumulate.word_u]
  exact fromWord_toWord _

theorem convert_private_runs (table : definition.PrivateTable field.Fp2) :
    table_adapter.convert_private table = ok (verifierPrivate table) := by
  let convertSlice : Usize × Bool → Usize × field.Fp2 := fun (offset, imag) => (offset, SlotIrEval.fromWord (if imag then fp2U else Fp2.one))
  have slices : table_adapter.convert_private_loop0 table.slices
      (alloc.vec.Vec.with_capacity (Usize × field.Fp2) (alloc.vec.Vec.len table.slices)) =
      ok (vecMap convertSlice table.slices) := by
    unfold table_adapter.convert_private_loop0
    apply owned_map_loop table.slices (fun value => ok (convertSlice value)) convertSlice
    · intro value _
      rfl
    · expose_owned_map table_adapter.convert_private_loop0.body with input =>
        rcases input with ⟨offset, isImag⟩
        cases isImag <;> simp [convertSlice, from_one, from_imaginary] <;> rfl
  have points : table_adapter.convert_private_loop1 table.point
      (alloc.vec.Vec.with_capacity accumulator.Coordinate (alloc.vec.Vec.len table.point)) =
      ok (vecMap verifierCoordinate table.point) := by
    unfold table_adapter.convert_private_loop1
    apply owned_map_loop table.point (fun value => ok (verifierCoordinate value)) verifierCoordinate
    · intro value _
      rfl
    · expose_owned_map table_adapter.convert_private_loop1.body with input =>
        cases input <;> simp only [verifierCoordinate, verifierWord_identity, bind_ok] <;> rfl
  cases table with
  | mk commitment slices' logSize point maskRow extensionRound =>
    cases commitment <;>
      simp only [table_adapter.convert_private, verifierPrivate, verifierCommitment,
        bind_into_iter, bind_ok, slices, points, convertSlice]

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.convert_factors_runs
#print axioms SlotVerify.TableBuilder.Native.convert_node_runs
#print axioms SlotVerify.TableBuilder.Native.convert_term_runs
#print axioms SlotVerify.TableBuilder.Native.convert_private_runs
