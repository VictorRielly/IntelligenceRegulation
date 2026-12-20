import TowerFirstBatDef

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 45000
set_option maxRecDepth 128

namespace TowerBatch

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Tr Fp2)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (Shp WTerm Batch generatorWeights eqW addTerms addPrefix maskTargetAdd)
open SlotVerify (modelTr)
open SlotIrEval (toWord)
open alloc.vec (Vec)
open private TowerTerm.keyFits from TowerTermRun

private def scalePort (point : List Fp2) (scale : Fp2) (t : ClaimBind.WeightedTerm) : TowerTerm.WordKey × Fp2 :=
  ((t.2.1, t.2.2.1, t.2.2.2.1), (scale.mul t.2.2.2.2).mul (eqW point t.1))

private theorem native_scaled_port (point : List Fp2) (scale : Fp2)
    (item : batch_claims.WeightedClaimTerm) :
    TowerTerm.preparedModel point scale item = scalePort point scale (ClaimBind.nativeTermValue item) := rfl

private def scaleModel (point : List Fp2) (scale : Fp2) (item : WTerm) : WTerm :=
  (item.1, item.2.1, item.2.2.1, item.2.2.2.1, (scale.mul item.2.2.2.2).mul (eqW point item.1))

private theorem model_scaled_port (point : List Fp2) (scale : Fp2) (item : WTerm) :
    TowerTerm.weightedWord (scaleModel point scale item) =
      scalePort point scale (ClaimBind.weightedTermValue item) := by
  obtain ⟨row, col, log, pointAt, coefficient⟩ := item
  simp only [scaleModel, scalePort, ClaimBind.weightedTermValue, TowerTerm.weightedWord]

private theorem map_via {Native Model Port Out : Type}
    (native : Native → Port) (model : Model → Port) (observe : Port → Out)
    (fromNative : Native → Out) (fromModel : Model → Out)
    (nativeEq : ∀ x, fromNative x = observe (native x))
    (modelEq : ∀ x, fromModel x = observe (model x))
    (xs : List Native) (ys : List Model) (same : xs.map native = ys.map model) :
    xs.map fromNative = ys.map fromModel := by
  calc
    xs.map fromNative = (xs.map native).map observe := by
      rw [List.map_map]
      exact List.map_congr_left (fun x _ => nativeEq x)
    _ = (ys.map model).map observe := congrArg (List.map observe) same
    _ = ys.map fromModel := by
      rw [List.map_map]
      exact List.map_congr_left (fun x _ => (modelEq x).symm)

theorem sources_agree (point : List Fp2) (scale : Fp2) (terms : List batch_claims.WeightedClaimTerm)
    (weighted : List WTerm)
    (same : terms.map ClaimBind.nativeTermValue = weighted.map ClaimBind.weightedTermValue) :
    terms.map (TowerTerm.preparedModel point scale) = (scaledTerms point scale weighted).map TowerTerm.weightedWord := by
  change _ = (weighted.map (scaleModel point scale)).map TowerTerm.weightedWord
  rw [List.map_map]
  exact map_via ClaimBind.nativeTermValue ClaimBind.weightedTermValue (scalePort point scale)
    (TowerTerm.preparedModel point scale) (TowerTerm.weightedWord ∘ scaleModel point scale)
    (native_scaled_port point scale) (model_scaled_port point scale) terms weighted same

private theorem scaled_key (point : List Fp2) (scale : Fp2) (item : WTerm) :
    (TowerTerm.weightedWord (scaleModel point scale item)).1 = (TowerTerm.weightedWord item).1 := by
  obtain ⟨row, col, log, pointAt, coefficient⟩ := item
  simp only [scaleModel, TowerTerm.weightedWord]

private theorem scaled_canon (point : List Fp2) (scale : Fp2) (item : WTerm) :
    (TowerTerm.weightedWord (scaleModel point scale item)).2.Canon := by
  change ((scale.mul item.2.2.2.2).mul (eqW point item.1)).Canon
  exact Fp2.canon_mul _ _

theorem scaled_terms_facts (point : List Fp2) (scale : Fp2) (weighted : List WTerm) (width : Nat)
    (layout : ∀ t ∈ weighted, TowerTerm.keyFits width (TowerTerm.weightedWord t).1)
    (points : ∀ t ∈ weighted, TowerTerm.keyCanon (TowerTerm.weightedWord t).1) :
    (∀ t ∈ scaledTerms point scale weighted, TowerTerm.keyFits width (TowerTerm.weightedWord t).1) ∧
    (∀ t ∈ scaledTerms point scale weighted, TowerTerm.keyCanon (TowerTerm.weightedWord t).1) ∧
    (∀ t ∈ scaledTerms point scale weighted, (TowerTerm.weightedWord t).2.Canon) := by
  have preimage (t : WTerm) (present : t ∈ scaledTerms point scale weighted) :
      ∃ x ∈ weighted, scaleModel point scale x = t := by
    change t ∈ weighted.map (scaleModel point scale) at present
    exact List.mem_map.mp present
  refine ⟨?_, ?_, ?_⟩
  · intro t present
    obtain ⟨x, inList, equal⟩ := preimage t present
    rw [← equal, scaled_key]
    exact layout x inList
  · intro t present
    obtain ⟨x, inList, equal⟩ := preimage t present
    rw [← equal, scaled_key]
    exact points x inList
  · intro t present
    obtain ⟨x, _, equal⟩ := preimage t present
    rw [← equal]
    exact scaled_canon point scale x

#print axioms scaled_terms_facts
#print axioms native_scaled_port
#print axioms model_scaled_port
#print axioms sources_agree

end TowerBatch
