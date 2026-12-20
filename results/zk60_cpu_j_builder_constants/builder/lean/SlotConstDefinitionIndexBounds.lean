import SlotConstDefinitionFinal
import SlotConstModel

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std slot_table_eval
open ZK60.Exec ZK60.Exec.Block ZK60.Exec.Slot

private def indexFits (index : Nat) : Bool := index ≤ 2 ^ 16 - 1

private def factorIndexFits : Factor → Bool
  | .tab index | .node index => indexFits index

private def nodeIndexesFit {α : Type} : Body α → Bool
  | .affine _ entries => entries.all (fun entry => indexFits entry.2)
  | .sum terms => terms.all (fun term => term.factors.all factorIndexFits)

private def termIndexesFit {α : Type} (term : Term α) : Bool :=
  term.wrapper.all indexFits && term.inner.all factorIndexFits

private def irIndexesFit {α : Type} (ir : Ir α) : Bool :=
  ir.nodes.all nodeIndexesFit && ir.terms.all termIndexesFit

private theorem factors_match_width (factor : definition.FactorRef)
    (fits : factorIndexFits (modelFactor factor) = true) : FactorIndicesFit factor := by
  cases factor <;> simpa [FactorIndicesFit, modelFactor, factorIndexFits, indexFits, U16.max, U16.numBits,
    UScalarTy.numBits] using fits

private theorem runtime_indexes_fit (result : definition.Definition)
    (fits : irIndexesFit (modelIr result) = true) : DefinitionIndicesFit result := by
  have lists : (modelIr result).nodes.all nodeIndexesFit = true ∧
      (modelIr result).terms.all termIndexesFit = true := by
    simpa [irIndexesFit] using fits
  obtain ⟨nodes, terms⟩ := lists
  refine ⟨?_, ?_⟩
  · intro node member
    have fitNode := List.all_eq_true.mp nodes (modelNode node) (List.mem_map.mpr ⟨_, member, rfl⟩)
    cases node with
    | Affine constant entries =>
      intro entry included
      have mapped : evaluatedAffineEntry entry ∈ entries.val.map evaluatedAffineEntry :=
        List.mem_map.mpr ⟨entry, included, rfl⟩
      have all : (entries.val.map (fun (c, i) => (toWord c, i.val))).all
          (fun pair => indexFits pair.2) = true := fitNode
      have fit := List.all_eq_true.mp all (evaluatedAffineEntry entry) mapped
      have bound : entry.2.val ≤ 2 ^ 16 - 1 := of_decide_eq_true fit
      simpa [U16.max, U16.numBits, UScalarTy.numBits] using bound
    | Sum terms =>
      intro summand itsMember factor thisFactor
      let modeled := fun term : definition.Summand field.Fp2 =>
        (⟨toWord term.coefficient, term.factors.val.map modelFactor⟩ : SubTerm Fp2)
      have all : (terms.val.map modeled).all (fun term => term.factors.all factorIndexFits) = true := fitNode
      have nested := List.all_eq_true.mp all _ (List.mem_map.mpr ⟨_, itsMember, rfl⟩)
      have valid := List.all_eq_true.mp nested (modelFactor factor) (List.mem_map.mpr ⟨_, thisFactor, rfl⟩)
      exact factors_match_width factor valid
  · intro term member
    have fitTerm := List.all_eq_true.mp terms (modelTerm term) (List.mem_map.mpr ⟨_, member, rfl⟩)
    have all : (term.wrapper.val.map UScalar.val).all indexFits = true ∧
        (term.factors.val.map modelFactor).all factorIndexFits = true := by
      simpa [termIndexesFit, modelTerm] using fitTerm
    refine ⟨?_, ?_⟩
    · intro index belongs
      have fits := List.all_eq_true.mp all.1 index.val (List.mem_map.mpr ⟨_, belongs, rfl⟩)
      simpa [indexFits, U16.max, U16.numBits, UScalarTy.numBits] using fits
    · intro factor belongs
      exact factors_match_width factor
        (List.all_eq_true.mp all.2 (modelFactor factor) (List.mem_map.mpr ⟨_, belongs, rfl⟩))

private theorem symbolic_indexes_fit (stage : StageInputs) (slot : Nat) (scheduled : slot < 23) :
    irIndexesFit (shieldSlot stage slot).ir = true := by
  interval_cases slot
  all_goals first
    | rw [shieldSlot_fixed stage _ (by decide) (by decide)]; rfl
    | rw [shieldSlot_numbered stage 14 (by decide), DefW16.rawSlot_shieldU1_14_eq]; rfl

private theorem map_indexes_fit {α β : Type} (interpret : α → β) (ir : Ir α) :
    irIndexesFit (ir.map interpret) = irIndexesFit ir := by
  have node (input : Body α) : nodeIndexesFit (input.map interpret) = nodeIndexesFit input := by
    cases input <;> simp [Body.map, nodeIndexesFit, List.all_map, Function.comp_def, SubTerm.map]
  have term (input : Term α) : termIndexesFit (input.map interpret) = termIndexesFit input := by
    simp [Term.map, termIndexesFit]
  simp [Ir.map, irIndexesFit, List.all_map, Function.comp_def, node, term]

theorem shippedDefinitionIndices_fit (ctx : EvaluationContext) (result : definition.Definition)
    (scheduled : ctx.slot < 23)
    (matchesModel : modelIr result = (shieldSlot ctx.stage ctx.slot).ir.map ctx.value) :
    DefinitionIndicesFit result := by
  apply runtime_indexes_fit
  rw [matchesModel, map_indexes_fit]
  exact symbolic_indexes_fit ctx.stage ctx.slot scheduled

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.shippedDefinitionIndices_fit
