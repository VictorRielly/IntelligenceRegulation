import SlotIrEval.Funs
import CpuNttDriver.Funs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 340000

namespace TowerWeights

open Aeneas Aeneas.Std Result

private theorem ntt_constants :
    slot_ir_eval.cpu_ntt_driver.P = cpu_ntt_driver.P ∧
    slot_ir_eval.cpu_ntt_driver.EPSILON = cpu_ntt_driver.EPSILON ∧
    slot_ir_eval.cpu_ntt_driver.Fp.ONE = cpu_ntt_driver.Fp.ONE ∧
    slot_ir_eval.cpu_ntt_driver.TWO_ADICITY = cpu_ntt_driver.TWO_ADICITY ∧
    slot_ir_eval.cpu_ntt_driver.GENERATOR = cpu_ntt_driver.GENERATOR := by
  unfold slot_ir_eval.cpu_ntt_driver.P cpu_ntt_driver.P
    slot_ir_eval.cpu_ntt_driver.EPSILON cpu_ntt_driver.EPSILON
    slot_ir_eval.cpu_ntt_driver.Fp.ONE cpu_ntt_driver.Fp.ONE
    slot_ir_eval.cpu_ntt_driver.TWO_ADICITY cpu_ntt_driver.TWO_ADICITY
    slot_ir_eval.cpu_ntt_driver.GENERATOR cpu_ntt_driver.GENERATOR
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem ntt_new (x : U64) :
    slot_ir_eval.cpu_ntt_driver.Fp.new x = cpu_ntt_driver.Fp.new x := by
  simp only [slot_ir_eval.cpu_ntt_driver.Fp.new, cpu_ntt_driver.Fp.new, ntt_constants.1]

private theorem ntt_reduce (x : U128) :
    slot_ir_eval.cpu_ntt_driver.reduce128 x = cpu_ntt_driver.reduce128 x := by
  simp only [slot_ir_eval.cpu_ntt_driver.reduce128, cpu_ntt_driver.reduce128,
    ntt_new, ntt_constants.2.1]

private theorem ntt_mul (a b : cpu_ntt_driver.Fp) :
    slot_ir_eval.cpu_ntt_driver.Fp.mul a b = cpu_ntt_driver.Fp.mul a b := by
  simp only [slot_ir_eval.cpu_ntt_driver.Fp.mul, cpu_ntt_driver.Fp.mul, ntt_reduce]

private theorem ntt_add (a b : cpu_ntt_driver.Fp) :
    slot_ir_eval.cpu_ntt_driver.Fp.add a b = cpu_ntt_driver.Fp.add a b := by
  simp only [slot_ir_eval.cpu_ntt_driver.Fp.add, cpu_ntt_driver.Fp.add, ntt_new, ntt_constants.2.1]

private theorem ntt_sub (a b : cpu_ntt_driver.Fp) :
    slot_ir_eval.cpu_ntt_driver.Fp.sub a b = cpu_ntt_driver.Fp.sub a b := by
  simp only [slot_ir_eval.cpu_ntt_driver.Fp.sub, cpu_ntt_driver.Fp.sub, ntt_constants.2.1]

private theorem ntt_pow (a : cpu_ntt_driver.Fp) (n : U64) :
    slot_ir_eval.cpu_ntt_driver.Fp.pow a n = cpu_ntt_driver.Fp.pow a n := by
  simp only [slot_ir_eval.cpu_ntt_driver.Fp.pow, cpu_ntt_driver.Fp.pow,
    slot_ir_eval.cpu_ntt_driver.Fp.pow_loop, cpu_ntt_driver.Fp.pow_loop,
    slot_ir_eval.cpu_ntt_driver.Fp.pow_loop.body, cpu_ntt_driver.Fp.pow_loop.body,
    slot_ir_eval.cpu_ntt_driver.Fp.square, cpu_ntt_driver.Fp.square, ntt_constants.2.2.1, ntt_mul]

private theorem ntt_root (n : U32) :
    slot_ir_eval.cpu_ntt_driver.Fp.two_adic_root n = cpu_ntt_driver.Fp.two_adic_root n := by
  simp only [slot_ir_eval.cpu_ntt_driver.Fp.two_adic_root, cpu_ntt_driver.Fp.two_adic_root,
    ntt_constants.1, ntt_pow, ntt_constants.2.2.2.1, ntt_constants.2.2.2.2]

private theorem ntt_twiddles (n : U32) :
    slot_ir_eval.cpu_ntt_driver.proposed_forward_twiddles n = cpu_ntt_driver.proposed_forward_twiddles n := by
  simp only [slot_ir_eval.cpu_ntt_driver.proposed_forward_twiddles, cpu_ntt_driver.proposed_forward_twiddles,
    slot_ir_eval.cpu_ntt_driver.proposed_forward_twiddles_loop,
    cpu_ntt_driver.proposed_forward_twiddles_loop,
    slot_ir_eval.cpu_ntt_driver.proposed_forward_twiddles_loop.body,
    cpu_ntt_driver.proposed_forward_twiddles_loop.body, ntt_constants.2.2.1, ntt_root, ntt_mul]

private theorem ntt_width_pass (lo hi tw : Slice cpu_ntt_driver.Fp) (stride offset : Usize) :
    slot_ir_eval.cpu_ntt_driver.proposed_forward_width_pass lo hi tw stride offset =
      cpu_ntt_driver.proposed_forward_width_pass lo hi tw stride offset := by
  simp only [slot_ir_eval.cpu_ntt_driver.proposed_forward_width_pass, cpu_ntt_driver.proposed_forward_width_pass,
    slot_ir_eval.cpu_ntt_driver.proposed_forward_width_pass_loop,
    cpu_ntt_driver.proposed_forward_width_pass_loop,
    slot_ir_eval.cpu_ntt_driver.proposed_forward_width_pass_loop.body,
    cpu_ntt_driver.proposed_forward_width_pass_loop.body, ntt_mul, ntt_add, ntt_sub]

private theorem ntt_merge (groups : Slice (alloc.vec.Vec cpu_ntt_driver.Fp))
    (tw : Slice cpu_ntt_driver.Fp) (stride : Usize) :
    slot_ir_eval.cpu_ntt_driver.merge_groups groups tw stride =
      cpu_ntt_driver.merge_groups groups tw stride := by
  simp only [slot_ir_eval.cpu_ntt_driver.merge_groups, cpu_ntt_driver.merge_groups,
    slot_ir_eval.cpu_ntt_driver.merge_groups_loop, cpu_ntt_driver.merge_groups_loop,
    slot_ir_eval.cpu_ntt_driver.merge_groups_loop.body, cpu_ntt_driver.merge_groups_loop.body, ntt_width_pass]
  rfl

private theorem ntt_initial (source : Slice cpu_ntt_driver.Fp) (n : U32) :
    slot_ir_eval.cpu_ntt_driver.initial_groups source n = cpu_ntt_driver.initial_groups source n := by
  rfl

/-- The forward driver linked by the extracted first BAT is the published native driver. -/
theorem extracted_forward_eq (source : Slice cpu_ntt_driver.Fp) (log maxLog : U32) :
    slot_ir_eval.cpu_ntt_driver.proposed_forward source log maxLog =
      cpu_ntt_driver.proposed_forward source log maxLog := by
  simp only [slot_ir_eval.cpu_ntt_driver.proposed_forward, cpu_ntt_driver.proposed_forward,
    slot_ir_eval.cpu_ntt_driver.proposed_forward_loop, cpu_ntt_driver.proposed_forward_loop,
    slot_ir_eval.cpu_ntt_driver.proposed_forward_loop.body, cpu_ntt_driver.proposed_forward_loop.body,
    ntt_twiddles, ntt_initial, ntt_merge]
  rfl

#print axioms extracted_forward_eq

end TowerWeights
