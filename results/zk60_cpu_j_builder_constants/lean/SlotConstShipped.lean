import SlotConstCodec

set_option autoImplicit false

namespace SlotVerify.TableBuilder

open ZK60.RunShape.Shield (ShieldLayer)
open ZK60.RunShape.ShieldU1 (shieldExportU1 shieldExportU1_length)

/-- The norm calibration fields of the same approved Shield layer used for the model block. -/
def Calibration.ofLayer (layer : ShieldLayer) : Calibration := ⟨layer.cnA, layer.cnM⟩

/-- The range checked by native `NormCalibration::derive_at_width`. -/
def Calibration.InRange (cal : Calibration) : Prop :=
  1 ≤ cal.cnA ∧ cal.cnA ≤ 2 ^ 20 ∧ 1 ≤ cal.cnM ∧ cal.cnM ≤ 2 ^ 20

theorem exportCalibration_range :
    ∀ layer ∈ shieldExportU1, (Calibration.ofLayer layer).InRange := by
  unfold Calibration.InRange
  decide +kernel

/-- Endpoint rows from the installed T128 shape and the native run schedule.
The boundary commitment uses 128 padded tokens and 4096 padded columns at log row width 12.
The external endpoint has 133 rows, including five reserved mask rows. -/
def shippedRows (block : Fin 26) : Nat × Nat :=
  let boundaryRows := (128 * 4096) / 2 ^ 12
  let externalRows := 133 - 5
  let incoming := if block.val = 0 then externalRows else boundaryRows + 2 * 1
  let outgoing := if block.val + 1 = 26 then externalRows else boundaryRows + 2 * 0
  (incoming, outgoing)

theorem shippedRows_eq (block : Fin 26) :
    shippedRows block = if block.val = 0 then (128, 128) else (130, 128) := by
  unfold shippedRows
  split_ifs <;> rfl

theorem shippedRows_cases (block : Fin 26) :
    shippedRows block = (128, 128) ∨ shippedRows block = (130, 128) := by
  rw [shippedRows_eq]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

def StageInputs.ofBlock (block : Fin 26) : StageInputs :=
  let layer := shieldExportU1[block.val]'(by rw [shieldExportU1_length]; exact block.isLt)
  let rows := shippedRows block
  ⟨Calibration.ofLayer layer, rows.1, rows.2⟩

end SlotVerify.TableBuilder

#print axioms SlotVerify.TableBuilder.exportCalibration_range
#print axioms SlotVerify.TableBuilder.shippedRows_eq
