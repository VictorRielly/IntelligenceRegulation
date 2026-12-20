import TowerFirstBatPort

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 100000

namespace TowerBatch

open Aeneas Aeneas.Std slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (WTerm)
open SlotIrEval (toWord)
open alloc.vec (Vec)
open private TowerTerm.keyFits from TowerTermRun

private def portKey (t : ClaimBind.WeightedTerm) : TowerTerm.WordKey :=
  (t.2.1, t.2.2.1, t.2.2.2.1)

private theorem model_port_key (t : WTerm) :
    portKey (ClaimBind.weightedTermValue t) = (TowerTerm.weightedWord t).1 := by
  obtain ⟨row, col, log, point, coefficient⟩ := t
  simp only [portKey, ClaimBind.weightedTermValue, TowerTerm.weightedWord]

private theorem native_input_fits (width : Nat) (t : batch_claims.WeightedClaimTerm)
    (modelFits : TowerTerm.keyFits width (portKey (ClaimBind.nativeTermValue t))) :
    TowerTerm.inputFits width t := by
  refine ⟨modelFits.1, ?_⟩
  cases kind : t.point with
  | none => simp [kind]
  | some point =>
    have hLen : t.len.val = 2 ^ point.length := by
      simpa only [TowerTerm.keyFits, portKey, ClaimBind.nativeTermValue, kind, Option.map_some,
        List.length_map, Vec.length] using modelFits.2
    have cellBound : t.len.val < 2 ^ Usize.numBits := by scalar_tac
    have nBits : point.length < Usize.numBits := by
      by_contra! above
      have tooWide := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) above
      omega
    simp only [kind, nBits, hLen, true_and]

/-- The accepted term correspondence carries the same span and point arity to the Rust stage. -/
theorem native_term_fit_of_ports (width : Nat) (native : List batch_claims.WeightedClaimTerm)
    (weighted : List WTerm)
    (ports : native.map ClaimBind.nativeTermValue = weighted.map ClaimBind.weightedTermValue)
    (layout : ∀ t ∈ weighted, TowerTerm.keyFits width (TowerTerm.weightedWord t).1) :
    ∀ t ∈ native, TowerTerm.inputFits width t := by
  intro term found
  have carries : ClaimBind.nativeTermValue term ∈ weighted.map ClaimBind.weightedTermValue := by
    rw [← ports]
    exact List.mem_map_of_mem found
  obtain ⟨source, hSource, same⟩ := List.mem_map.mp carries
  apply native_input_fits
  rw [← same, model_port_key]
  exact layout source hSource

#print axioms native_term_fit_of_ports

end TowerBatch
