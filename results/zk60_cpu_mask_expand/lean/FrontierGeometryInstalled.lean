import FrontierGeometryNative

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierGeometry

open Aeneas Aeneas.Std Result slot_ir_eval
open FrontierRead (observe)

/-- The model specifies 64-bit checked extents. This is an architecture pin,
    not a validity or acceptance assumption about any input. -/
theorem platform_capacity (platform : System.Platform.numBits = 64) :
    Usize.max = 2^64 - 1 := by
  simp [Usize.max, Usize.numBits, UScalarTy.numBits, platform]

theorem geometry_refines_64 (platform : System.Platform.numBits = 64)
    (count rows depth : Usize) :
    ∃ out, frontier_read.geometry count rows depth = ok out ∧
      observe (fun p => p.2.val) out =
        ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit count.val rows.val depth.val := by
  obtain ⟨out, ran, same⟩ := geometry_refines count rows depth
  refine ⟨out, ran, ?_⟩
  have projected := congrArg (Except.map Prod.snd) same
  rw [platform_capacity platform, extent_64] at projected
  cases out <;> simpa only [observe, Except.map] using projected

end SlotVerify.FrontierGeometry

#print axioms SlotVerify.FrontierGeometry.platform_capacity
#print axioms SlotVerify.FrontierGeometry.geometry_refines_64
