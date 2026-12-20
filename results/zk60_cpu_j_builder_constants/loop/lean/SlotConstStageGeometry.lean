import SlotConstAdapterFinal
import SlotConstModel
import SlotCaptureAccGeometry
import SlotLoopLayer0

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 1800000

namespace SlotVerify.TableBuilder

open ZK60.Exec (Fp2)
open ZK60.Exec.Block DefW16
open ZK60.Exec.Slot (Body Ir Term Factor TabV)
open SlotVerify.Capture

private def termReferences {α : Type} (term : Term α) : List Factor :=
  term.wrapper.map Factor.tab ++ term.inner

private def nodeReferences {α : Type} : Body α → List Factor
  | .affine _ terms => terms.map (fun term => .tab term.2)
  | .sum terms => terms.flatMap (·.factors)

private def tableShape (main : Nat) : TabS → TableExtent
  | .eq point start => .eq start point.length
  | .pub _ => .publicTable (2 ^ main)
  | .priv _ => .privateTable

private def symbolicCoordinate : CoordS → Option Nat
  | .rho index | .flip index => some index
  | .fixed _ => none

private def concreteCoordinate : Coord → Option Nat
  | .rho index | .flip index => some index
  | .fixed _ => none

private def endpoint : Cm → Bool
  | .inp | .out => true
  | .a | .h => false

private def symbolicClaim (p : PrivS) : ClaimExtent :=
  ⟨endpoint p.cm, p.slices.map Prod.fst, p.log, p.coords.map symbolicCoordinate, p.maskRow, p.extRound⟩

private def concreteClaim (p : Priv) : ClaimExtent :=
  ⟨endpoint p.cm, p.slices.map Prod.fst, p.log, p.coords.map concreteCoordinate, p.maskRow, p.extRound⟩

private def symbolicTableClaim : TabS → Option ClaimExtent
  | .priv p => some (symbolicClaim p)
  | _ => none

def programClaims (slot : SlotS) : List ClaimExtent :=
  slot.tabs.filterMap symbolicTableClaim

def programGeometry (dimensions : Nat × Nat × Nat) (slot : SlotS) : Geometry :=
  ⟨dimensions.1, dimensions.2.1, dimensions.2.2, slot.tabs.map (tableShape dimensions.1),
    slot.hosted.map Prod.fst, slot.ir.nodes.map nodeReferences, slot.ir.terms.map termReferences⟩

private theorem program_geometry_matches_capture (stage : StageInputs) (slot : Nat) (scheduled : slot < 23) :
    programGeometry (W16R2.shieldSlots.getD slot (0, 0, 0)) (shieldSlot stage slot) =
      (SlotVerify.Ordered.layer0 ⟨slot, scheduled⟩).geometry := by
  interval_cases slot
  all_goals first
    | rw [shieldSlot_fixed stage _ (by decide) (by decide)]; rfl
    | rw [shieldSlot_numbered stage 14 (by decide), rawSlot_shieldU1_14_eq]; rfl

private theorem program_claims_match_capture (stage : StageInputs) (slot : Nat) (scheduled : slot < 23)
    (incoming : stage.ioIn = 128 ∨ stage.ioIn = 130) (outgoing : stage.ioOut = 128)
    (other : stage.ioIn = 128 ∨ slot ≠ 21) :
    programClaims (shieldSlot stage slot) = (SlotVerify.Ordered.layer0 ⟨slot, scheduled⟩).claims := by
  rcases stage with ⟨cal, inRow, outRow⟩
  change outRow = 128 at outgoing
  subst outRow
  change inRow = 128 ∨ inRow = 130 at incoming
  rcases incoming with rfl | rfl <;> interval_cases slot
  all_goals first
    | rw [shieldSlot_fixed _ _ (by decide) (by decide)]; rfl
    | rw [shieldSlot_numbered _ 14 (by decide), rawSlot_shieldU1_14_eq]; rfl
    | simp at other

theorem shipped_program_geometry (stage : StageInputs)
    (incoming : stage.ioIn = 128 ∨ stage.ioIn = 130) (outgoing : stage.ioOut = 128)
    (slot : Nat) (scheduled : slot < 23) :
    let g := programGeometry (W16R2.shieldSlots.getD slot (0, 0, 0)) (shieldSlot stage slot)
    g.main < 32 ∧ g.valid slot ∧
      AccBounds g (programClaims (shieldSlot stage slot)) 14 12 ∧
      privateCount g = W16R2.shieldTerms.getD slot 0 := by
  rw [program_geometry_matches_capture stage slot scheduled]
  let cert := SlotVerify.Ordered.layer0 ⟨slot, scheduled⟩
  refine ⟨cert.shift, cert.valid, ?_, cert.terms.symm⟩
  by_cases baseline : stage.ioIn = 128 ∨ slot ≠ 21
  · rw [program_claims_match_capture stage slot scheduled incoming outgoing baseline]
    exact cert.accum
  · have row : stage.ioIn = 130 := incoming.resolve_left (fun before => baseline (.inl before))
    have boundary : slot = 21 := Classical.byContradiction (fun other => baseline (.inr other))
    subst slot
    rcases stage with ⟨cal, inRow, outRow⟩
    change inRow = 130 at row
    change outRow = 128 at outgoing
    subst inRow
    subst outRow
    let adjusted := layer_0_slot_21_claims.map (fun claim =>
      if claim.endpoint then { claim with maskRow := 130 } else claim)
    have exactClaims : programClaims (shieldSlot ⟨cal, 130, 128⟩ 21) = adjusted := by
      rw [shieldSlot_fixed _ 21 (by decide) (by decide)]
      rfl
    rw [exactClaims]
    change AccBounds layer_0_slot_21 adjusted 14 12
    exact of_decide_eq_true rfl

private theorem covered_table_shapes (P : BlockParams) (idx : Nat) (acc : Acc) (df : SlotDef)
    (accepted : slotDefChecks P idx acc df = .ok ()) :
    ∀ tab ∈ df.tabs, ∀ values, tab = .pub values → values.length = 2 ^ (slotShape P idx).1 := by
  simp only [slotDefChecks] at accepted
  split at accepted
  · contradiction
  split at accepted
  · contradiction
  split at accepted
  · contradiction
  rename_i noBad
  intro tab member values eq
  subst tab
  by_contra difference
  apply noBad
  exact List.any_eq_true.mpr ⟨.pub values, member, by simp [difference]⟩

private theorem table_shape_eval (main : Nat) (interpret : Sym → Fp2) (publicValues : Nat → List Fp2)
    (table : TabS) (fits : ∀ values, table.eval interpret publicValues = .pub values → values.length = 2 ^ main) :
    (match SlotVerify.Whole.forgetClaim (table.eval interpret publicValues) with
      | .eq start point => TableExtent.eq start point.length
      | .pub values => .publicTable values.length
      | .priv => .privateTable) = tableShape main table := by
  cases table with
  | eq point start => simp [TabS.eval, SlotVerify.Whole.forgetClaim, tableShape]
  | pub index => simpa [TabS.eval, SlotVerify.Whole.forgetClaim, tableShape] using fits (publicValues index) rfl
  | priv p => rfl

private theorem model_claim_eval (p : PrivS) (interpret : Sym → Fp2) :
    concreteClaim (p.eval interpret) = symbolicClaim p := by
  have coords : (p.coords.map (CoordS.eval interpret)).map concreteCoordinate =
      p.coords.map symbolicCoordinate := by
    rw [List.map_map]
    apply List.map_congr_left
    intro coord _
    cases coord <;> rfl
  simp only [symbolicClaim, concreteClaim, PrivS.eval, coords]
  simp [List.map_map, Function.comp_def]

open Aeneas.Std slot_ir_eval
open SlotVerify.Accumulate (modelPrivate privateTables)
open SlotVerify.Whole (DefinitionData DefinitionDataMatches forgetClaim)

private theorem native_claim_extent (p : accumulator.PrivateTable) :
    claimExtent p = concreteClaim (modelPrivate p) := by
  have coords : p.point.val.map (fun coordinate => concreteCoordinate (SlotVerify.Accumulate.modelCoordinate coordinate)) =
      p.point.val.map (fun | .Challenge i | .Complement i => some i.val | .Fixed _ => none) := by
    apply List.map_congr_left
    intro coordinate _
    cases coordinate <;> rfl
  have cm : endpoint (SlotVerify.Accumulate.modelCommitment p.commitment) =
      (match p.commitment with | .Input | .Output => true | .A | .H => false) := by
    cases p.commitment <;> rfl
  simp [claimExtent, modelPrivate, concreteClaim, List.map_map, Function.comp_def, cm, coords]
  exact ⟨rfl, fun _ _ => rfl⟩

private theorem model_claims_eval (tabs : List TabS) (interpret : Sym → Fp2) (publicValues : Nat → List Fp2) :
    (privateTables (tabs.map (TabS.eval interpret publicValues))).map concreteClaim =
      programClaims ⟨tabs, ⟨[], []⟩, [], []⟩ := by
  simp only [privateTables, programClaims, List.filterMap_map, List.map_filterMap, Function.comp_def]
  apply List.filterMap_congr
  intro table _
  cases table <;> simp [TabS.eval, symbolicTableClaim, model_claim_eval]

private def concreteExtent : TabV → TableExtent
  | .eq start point => .eq start point.length
  | .pub values => .publicTable values.length
  | .priv => .privateTable

private theorem snapshot_view (data : Slot) :
    snapshot data =
      ⟨(SlotVerify.modelSlot data).n, (SlotVerify.modelSlot data).ext, (SlotVerify.modelSlot data).degree,
        (SlotVerify.modelSlot data).tabs.map concreteExtent, (SlotVerify.modelSlot data).hosted.map Prod.fst,
        (SlotIrEval.modelIr data.ir).nodes.map nodeReferences,
        (SlotIrEval.modelIr data.ir).terms.map termReferences⟩ := by
  have table (input : Table) : extent input = concreteExtent (SlotVerify.modelTable input) := by
    cases input <;> simp [extent, concreteExtent, SlotVerify.modelTable, alloc.vec.Vec.length]
  have node (input : NodeBody) : nodeRefs input = nodeReferences (SlotIrEval.modelBody input) := by
    cases input <;>
      simp [nodeRefs, nodeReferences, SlotIrEval.modelBody, SlotIrEval.modelAffine, SlotIrEval.modelSub,
        List.map_map, List.flatMap_map, Function.comp_def]
  have term (input : SlotTerm) : termRefs input = termReferences (SlotIrEval.modelTerm input) := by
    simp [termRefs, termReferences, SlotIrEval.modelTerm, List.map_map, Function.comp_def]
  simp [snapshot, SlotVerify.modelSlot, SlotIrEval.modelIr, SlotVerify.modelHosted,
    List.map_map, Function.comp_def, table, node, term]

private theorem node_map_references {α β : Type} (interpret : α → β) (node : Body α) :
    nodeReferences (node.map interpret) = nodeReferences node := by
  cases node <;> simp [nodeReferences, Body.map, ZK60.Exec.Slot.SubTerm.map,
    List.map_map, List.flatMap_map, Function.comp_def]

private theorem term_map_references {α β : Type} (interpret : α → β) (term : Term α) :
    termReferences (term.map interpret) = termReferences term := by
  rfl

theorem definition_program_geometry (P : BlockParams) (slot : Nat) (acc : Acc)
    (symbolic : SlotS) (interpret : Sym → Fp2) (publicValues : Nat → List Fp2)
    (data : DefinitionData) (df : SlotDef) (related : DefinitionDataMatches P slot data df)
    (tabs : df.tabs = symbolic.tabs.map (TabS.eval interpret publicValues))
    (hosts : df.hosted = symbolic.hosted.map (fun item => (item.1, interpret item.2)))
    (ir : SlotIrEval.modelIr data.core.ir = symbolic.ir.map interpret)
    (accepted : slotDefChecks P slot acc df = .ok ()) :
    snapshot data.core = programGeometry (slotShape P slot) symbolic ∧
      claimExtents data.private_tables.deref = programClaims symbolic := by
  constructor
  · have tableView : (df.tabs.map forgetClaim).map concreteExtent =
        symbolic.tabs.map (tableShape (slotShape P slot).1) := by
      rw [tabs, List.map_map, List.map_map]
      apply List.map_congr_left
      intro table member
      apply table_shape_eval
      intro values eq
      apply covered_table_shapes P slot acc df accepted _ _ values eq
      rw [tabs]
      exact List.mem_map.mpr ⟨table, member, rfl⟩
    rw [snapshot_view, related.main, related.extension, related.degree, related.terminalTables, related.hosted,
      tableView, hosts, ir]
    simp only [programGeometry, Ir.map, List.map_map, Function.comp_def, node_map_references, term_map_references]
  · have privateMatch := congrArg (List.map concreteClaim) related.claimTables
    rw [List.map_map, tabs, model_claims_eval] at privateMatch
    simpa [claimExtents, alloc.vec.Vec.deref, programClaims, Function.comp_def, ← native_claim_extent] using privateMatch

end SlotVerify.TableBuilder

#print axioms SlotVerify.TableBuilder.shipped_program_geometry
#print axioms SlotVerify.TableBuilder.definition_program_geometry
