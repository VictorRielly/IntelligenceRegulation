import TowerBaseStart
import HeaderDraws

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr Fp2)
open ZK60.B6b.TowerExec (Shp Batch drawField canon)

theorem drawField_counter (H : HIn → Dig) (t : Tr) (allowZero : Bool)
    (lambda : Fp2) (ending : Tr) (accepted : drawField H t allowZero = some (lambda, ending)) :
    ending.counter = (t.challengeFp2 H).2.counter := by
  unfold drawField at accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  · exact congrArg (fun p : Fp2 × Tr => p.2.counter) (Option.some.inj accepted).symm

theorem startModel_accepted (H : HIn → Dig) (shape : Shp) (batch : Batch)
    (root maskRoot : Dig) (maskTarget : Fp2) (ending : Tr) (lambda : Fp2)
    (accepted : startModel H shape batch root maskRoot maskTarget = some (ending, lambda)) :
    shape.role = .w4 ∧ shape.rows = 1 ∧ batch.rows = 1 ∧ batch.width = shape.width ∧
    batch.weights.length = shape.width ∧
    ending.counter = ((startState H shape batch.tr root maskRoot batch.target maskTarget).challengeFp2 H).2.counter := by
  by_cases geometry : shape.role = .w4 ∧ shape.rows = 1 ∧ batch.rows = 1 ∧
      batch.width = shape.width ∧ batch.weights.length = shape.width
  · cases canonical : canon maskTarget with
    | false => simp [startModel, geometry, canonical] at accepted
    | true =>
      have normalized : startModel H shape batch root maskRoot maskTarget =
          (drawField H (startState H shape batch.tr root maskRoot batch.target maskTarget)
            batch.allowZero).map (fun p => (p.2, p.1)) := by
        simp [startModel, startState, geometry, canonical, Option.map_eq_bind]
      rw [normalized] at accepted
      cases drawn : drawField H (startState H shape batch.tr root maskRoot batch.target maskTarget)
          batch.allowZero with
      | none => simp [drawn] at accepted
      | some pair =>
        have pairEq : (pair.2, pair.1) = (ending, lambda) := by simpa [drawn] using accepted
        have count := drawField_counter H _ batch.allowZero pair.1 pair.2 drawn
        rcases geometry with ⟨role, rows, batchRows, width, weights⟩
        refine ⟨role, rows, batchRows, width, weights, ?_⟩
        simpa only [Prod.mk.injEq] using (congrArg (fun p : Tr × Fp2 => p.1.counter) pairEq).symm.trans count
  · simp [startModel, geometry] at accepted

theorem startModel_counter (H : HIn → Dig) (shape : Shp) (batch : Batch)
    (root maskRoot : Dig) (maskTarget : Fp2) (ending : Tr) (lambda : Fp2)
    (room : batch.tr.counter.toNat < U64.max)
    (accepted : startModel H shape batch root maskRoot maskTarget = some (ending, lambda)) :
    ending.counter.toNat = batch.tr.counter.toNat + 1 := by
  have facts := startModel_accepted H shape batch root maskRoot maskTarget ending lambda accepted
  have stateRoom : (startState H shape batch.tr root maskRoot batch.target maskTarget).counter.toNat < U64.max := room
  rw [facts.2.2.2.2.2, Header.next_counter H
    (startState H shape batch.tr root maskRoot batch.target maskTarget) stateRoom]
  rfl

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.drawField_counter
#print axioms SlotVerify.TowerBase.startModel_accepted
#print axioms SlotVerify.TowerBase.startModel_counter
