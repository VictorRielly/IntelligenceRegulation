import FrontierReadModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPositionRead

open ZK60.Exec ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open private rdPosition from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem position_model (D : Columns) (wire : List UInt8) :
    rdPosition D wire = if 8 ≤ wire.length then
      if 2^D.depth ≤ leNat (wire.take 8) then .error "index outside committed domain"
      else .ok (leNat (wire.take 8), wire.drop 8)
    else .error "truncated column opening" := by
  simp only [rdPosition, Rd.bnd, FrontierRead.nativeTake_eq]
  by_cases present : 8 ≤ wire.length
  · simp only [present, ↓reduceIte, Rd.guard]
    by_cases outside : 2^D.depth ≤ leNat (wire.take 8) <;>
      simp only [outside, ↓reduceIte, Rd.ret]
  · simp only [present, ↓reduceIte]

end SlotVerify.FrontierPositionRead

#print axioms SlotVerify.FrontierPositionRead.position_model
