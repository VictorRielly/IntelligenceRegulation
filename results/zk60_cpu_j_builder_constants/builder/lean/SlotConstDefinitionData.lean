import SlotConstNativeDefinition
import SlotWholeModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std
open ZK60.Exec ZK60.Exec.Block ZK60.Exec.Slot
open slot_table_eval
open SlotVerify.Whole (DefinitionData DefinitionDataMatches forgetClaim)
open SlotVerify.Accumulate (modelPrivate privateTables modelKind modelShape)
open alloc.vec (Vec)

private def vecMap {α β : Type} (f : α → β) (source : Vec α) : Vec β :=
  alloc.vec.Vec.from (source.val.map f) (by simp)

@[simp] private theorem vecMap_val {α β : Type} (f : α → β) (source : Vec α) :
    (vecMap f source).val = source.val.map f := by simp [vecMap]

private def vecFilterMap {α β : Type} (f : α → Option β) (source : Vec α) : Vec β :=
  alloc.vec.Vec.from (source.val.filterMap f)
    ((List.length_filterMap_le f source.val).trans source.property)

@[simp] private theorem vecFilterMap_val {α β : Type} (f : α → Option β) (source : Vec α) :
    (vecFilterMap f source).val = source.val.filterMap f := by simp [vecFilterMap]

private def verifierWord (word : field.Fp2) : slot_ir_eval.field.Fp2 :=
  SlotIrEval.fromWord (toWord word)

@[simp] private theorem verifierWord_view (word : field.Fp2) :
    SlotIrEval.toWord (verifierWord word) = toWord word := SlotIrEval.toWord_fromWord _

private def verifierCommitment : definition.CommitmentSource → slot_ir_eval.accumulator.Commitment
  | .Activation => .A
  | .Helper => .H
  | .Incoming => .Input
  | .Outgoing => .Output

private def verifierCoordinate : definition.TableCoordinate field.Fp2 → slot_ir_eval.accumulator.Coordinate
  | .Challenge index => .Challenge index
  | .Complement index => .Complement index
  | .Fixed word => .Fixed (verifierWord word)

private def verifierPrivate (table : definition.PrivateTable field.Fp2) : slot_ir_eval.accumulator.PrivateTable :=
  ⟨verifierCommitment table.commitment,
    vecMap (fun (offset, imag) => (offset, SlotIrEval.fromWord (if imag then fp2U else Fp2.one))) table.slices,
    table.log_size, vecMap verifierCoordinate table.point, table.mask_row, table.extension_round⟩

private def verifierTerminal : definition.ResolvedTable → slot_ir_eval.Table
  | .Eq start point => .Eq start (vecMap verifierWord point)
  | .Public values => .Public (vecMap verifierWord values)
  | .Private _ => .Private

private def verifierClaim : definition.ResolvedTable → Option slot_ir_eval.accumulator.PrivateTable
  | .Private table => some (verifierPrivate table)
  | _ => none

private def slotIndex (index : Usize) : U16 := UScalar.cast .U16 index

private theorem slotIndex_view (index : Usize) (fits : index.val ≤ U16.max) :
    (slotIndex index).val = index.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  simpa [U16.max, U16.numBits, UScalarTy.numBits] using
    (Nat.lt_succ_of_le fits)

private def verifierFactor : definition.FactorRef → slot_ir_eval.Factor
  | .Table index => .Table (slotIndex index)
  | .Node index => .Node (slotIndex index)

private def verifierNode : definition.Node field.Fp2 → slot_ir_eval.NodeBody
  | .Affine constant terms => .Affine (verifierWord constant)
      (vecMap (fun (coeff, table) => (verifierWord coeff, slotIndex table)) terms)
  | .Sum terms => .Sum (vecMap (fun term =>
      ⟨verifierWord term.coefficient, vecMap verifierFactor term.factors⟩) terms)

private def verifierTerm (term : definition.Term field.Fp2) : slot_ir_eval.SlotTerm :=
  ⟨verifierWord term.coefficient, vecMap slotIndex term.wrapper, vecMap verifierFactor term.factors⟩

def definitionData (ordinal : U64) (shape : slot_ir_eval.accumulator.SlotShape)
    (kind : slot_ir_eval.accumulator.Kind) (result : definition.Definition) : DefinitionData :=
  ⟨⟨ordinal, shape.main, shape.extension, shape.degree, vecMap verifierTerminal result.tables,
    vecMap (fun (i, c) => (i, verifierWord c)) result.hosted,
    ⟨vecMap verifierNode result.nodes, vecMap verifierTerm result.terms⟩⟩,
    vecFilterMap verifierClaim result.tables, kind⟩

def FactorIndicesFit : definition.FactorRef → Prop
  | .Table index | .Node index => index.val ≤ U16.max

def NodeIndicesFit : definition.Node field.Fp2 → Prop
  | .Affine _ terms => ∀ entry ∈ terms.val, entry.2.val ≤ U16.max
  | .Sum terms => ∀ term ∈ terms.val, ∀ factor ∈ term.factors.val, FactorIndicesFit factor

def TermIndicesFit (term : definition.Term field.Fp2) : Prop :=
  (∀ index ∈ term.wrapper.val, index.val ≤ U16.max) ∧
  (∀ factor ∈ term.factors.val, FactorIndicesFit factor)

structure DefinitionIndicesFit (result : definition.Definition) : Prop where
  nodes : ∀ node ∈ result.nodes.val, NodeIndicesFit node
  terms : ∀ term ∈ result.terms.val, TermIndicesFit term

private theorem verifierCommitment_view (cm : definition.CommitmentSource) :
    SlotVerify.Accumulate.modelCommitment (verifierCommitment cm) = modelCommitment cm := by
  cases cm <;> rfl

private theorem verifierCoordinate_view (coord : definition.TableCoordinate field.Fp2) :
    SlotVerify.Accumulate.modelCoordinate (verifierCoordinate coord) = modelCoordinate coord := by
  cases coord <;>
    simp [SlotVerify.Accumulate.modelCoordinate, verifierCoordinate, modelCoordinate]

private theorem verifierPrivate_view (table : definition.PrivateTable field.Fp2) :
    modelPrivate (verifierPrivate table) =
      ⟨modelCommitment table.commitment,
        table.slices.val.map (fun (i, imag) => (i.val, if imag then fp2U else Fp2.one)),
        table.log_size.val, table.point.val.map modelCoordinate, table.mask_row.val,
        table.extension_round.val⟩ := by
  simp [modelPrivate, verifierPrivate, List.map_map, Function.comp_def, verifierCommitment_view,
    verifierCoordinate_view, SlotIrEval.toWord_fromWord]

private theorem verifierTerminal_view (table : definition.ResolvedTable) :
    SlotVerify.modelTable (verifierTerminal table) = forgetClaim (modelTable table) := by
  cases table <;>
    simp [verifierTerminal, SlotVerify.modelTable, modelTable, forgetClaim, List.map_map, Function.comp_def]

private theorem verifierClaims_view (tables : List definition.ResolvedTable) :
    (tables.filterMap verifierClaim).map modelPrivate = privateTables (tables.map modelTable) := by
  induction tables with
  | nil => rfl
  | cons table remaining ih =>
    cases table <;> simp [verifierClaim, modelTable, privateTables, verifierPrivate_view] at ih ⊢ <;> exact ih

private theorem verifierFactor_view (factor : definition.FactorRef) (fits : FactorIndicesFit factor) :
    SlotIrEval.modelFactor (verifierFactor factor) = modelFactor factor := by
  cases factor <;> simp_all [SlotIrEval.modelFactor, verifierFactor, modelFactor, FactorIndicesFit, slotIndex_view]

private theorem verifierNode_view (node : definition.Node field.Fp2) (fits : NodeIndicesFit node) :
    SlotIrEval.modelBody (verifierNode node) = modelNode node := by
  cases node with
  | Affine constant terms =>
    simp only [SlotIrEval.modelBody, verifierNode, modelNode, verifierWord_view, vecMap_val,
      List.map_map, ZK60.Exec.Slot.Body.affine.injEq, true_and]
    apply List.map_congr_left
    intro entry member
    rcases entry with ⟨coeff, index⟩
    simp [SlotIrEval.modelAffine, slotIndex_view index (fits _ member)]
  | Sum terms =>
    simp only [SlotIrEval.modelBody, verifierNode, modelNode, vecMap_val, List.map_map,
      ZK60.Exec.Slot.Body.sum.injEq]
    apply List.map_congr_left
    intro term member
    simp only [Function.comp_apply, SlotIrEval.modelSub, verifierWord_view, vecMap_val, List.map_map,
      ZK60.Exec.Slot.SubTerm.mk.injEq, true_and]
    apply List.map_congr_left
    intro factor included
    exact verifierFactor_view factor (fits term member factor included)

private theorem verifierTerm_view (term : definition.Term field.Fp2) (fits : TermIndicesFit term) :
    SlotIrEval.modelTerm (verifierTerm term) = modelTerm term := by
  simp only [SlotIrEval.modelTerm, verifierTerm, modelTerm, verifierWord_view, vecMap_val, List.map_map,
    ZK60.Exec.Slot.Term.mk.injEq, true_and]
  constructor
  · apply List.map_congr_left
    intro index member
    exact slotIndex_view index (fits.1 index member)
  · apply List.map_congr_left
    intro factor member
    exact verifierFactor_view factor (fits.2 factor member)

/-- The conversion fills every field read by the existing slot step, with the
descriptor order and polynomial supplied by the evaluated definition. -/
theorem definitionData_matches (P : BlockParams) (slot : Nat) (ordinal : U64)
    (shape : slot_ir_eval.accumulator.SlotShape) (kind : slot_ir_eval.accumulator.Kind)
    (result : definition.Definition) (df : SlotDef) (fits : DefinitionIndicesFit result)
    (ordinalEq : ordinal.val = slot) (shapeEq : modelShape shape = slotShape P slot)
    (kindEq : modelKind kind = P.kind slot)
    (tablesEq : result.tables.val.map modelTable = df.tabs) (hostedEq : modelHosted result = df.hosted)
    (evalEq : ∀ values, irEvalW (modelIr result) values = df.poly values) :
    DefinitionDataMatches P slot (definitionData ordinal shape kind result) df := by
  have irEq : SlotIrEval.modelIr (definitionData ordinal shape kind result).core.ir = modelIr result := by
    simp only [definitionData, SlotIrEval.modelIr, modelIr, vecMap_val, List.map_map, Ir.mk.injEq]
    constructor
    · apply List.map_congr_left
      intro node member
      exact verifierNode_view node (fits.nodes node member)
    · apply List.map_congr_left
      intro term member
      exact verifierTerm_view term (fits.terms term member)
  refine ⟨ordinalEq, congrArg Prod.fst shapeEq, congrArg (fun x => x.2.1) shapeEq,
    congrArg (fun x => x.2.2) shapeEq, ?_, ?_, ?_, kindEq, ?_⟩
  · simp only [SlotVerify.modelSlot, definitionData, vecMap_val]
    rw [← tablesEq, List.map_map, List.map_map]
    apply List.map_congr_left
    intro table _
    exact verifierTerminal_view table
  · simp [definitionData, verifierClaims_view, tablesEq]
  · simpa [SlotVerify.modelSlot, definitionData, List.map_map, Function.comp_def, SlotVerify.modelHosted,
      modelHosted] using hostedEq
  · intro values
    change irEvalW (SlotIrEval.modelIr (definitionData ordinal shape kind result).core.ir) values = df.poly values
    rw [irEq, evalEq]

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.definitionData_matches
