import CpuNttDriver.Funs
import CpuNttAllStages

namespace CpuNttDriver

open Aeneas Aeneas.Std Result ControlFlow cpu_ntt_driver
open D102.FieldBridge (toExecFp)
open private sameMul sameAdd sameSub from CpuNttWidthPassBridge
open private samePow from CpuNttTwiddlesBridge

namespace TwiddleField
open private sameMul from CpuNttTwiddlesBridge

private theorem mul_eq (a b : Fp) :
    cpu_ntt_twiddles.Fp.mul a b = field_spike.field.Fp.mul a b := sameMul a b

end TwiddleField

theorem spec_success {α : Type _} {r : Result α} {post : α → Prop}
    (h : WP.spec r post) : ∃ value, r = ok value ∧ post value := by
  cases r <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

private theorem driverP : P = field_spike.field.P := by rw [P, field_spike.field.P]
private theorem driverEpsilon : EPSILON = field_spike.field.EPSILON := by
  rw [EPSILON, field_spike.field.EPSILON]
private theorem driverOne : Fp.ONE = field_spike.field.Fp.ONE := by
  rw [Fp.ONE, field_spike.field.Fp.ONE]

private theorem driverNew (x : Std.U64) : Fp.new x = field_spike.field.Fp.new x := by
  simp only [Fp.new, field_spike.field.Fp.new, driverP]

private theorem driverReduce (x : Std.U128) : reduce128 x = field_spike.field.reduce128 x := by
  simp only [reduce128, field_spike.field.reduce128, driverEpsilon, driverNew]

private theorem driverMul (x y : Fp) : Fp.mul x y = field_spike.field.Fp.mul x y := by
  simp only [Fp.mul, field_spike.field.Fp.mul, driverReduce]

private theorem driverAdd (x y : Fp) : Fp.add x y = field_spike.field.Fp.add x y := by
  simp only [Fp.add, field_spike.field.Fp.add, driverEpsilon, driverNew]

private theorem driverSub (x y : Fp) : Fp.sub x y = field_spike.field.Fp.sub x y := by
  simp only [Fp.sub, field_spike.field.Fp.sub, driverEpsilon]

private theorem driverSquare (x : Fp) : Fp.square x = field_spike.field.Fp.square x := by
  simp only [Fp.square, field_spike.field.Fp.square, driverMul]

private theorem driverPow (x : Fp) (e : Std.U64) : Fp.pow x e = field_spike.field.Fp.pow x e := by
  simp only [Fp.pow, field_spike.field.Fp.pow, driverOne, Fp.pow_loop, field_spike.field.Fp.pow_loop,
    Fp.pow_loop.body, field_spike.field.Fp.pow_loop.body, driverMul, driverSquare]

private theorem root_eq (k : Std.U32) :
    Fp.two_adic_root k = cpu_ntt_twiddles.Fp.two_adic_root k := by
  have modulusEq : P = cpu_ntt_twiddles.P := by rw [P, cpu_ntt_twiddles.P]
  have adicityEq : TWO_ADICITY = cpu_ntt_twiddles.TWO_ADICITY := by
    rw [TWO_ADICITY, cpu_ntt_twiddles.TWO_ADICITY]
  have generatorEq : GENERATOR = cpu_ntt_twiddles.GENERATOR := by
    rw [GENERATOR, cpu_ntt_twiddles.GENERATOR]
  simp only [Fp.two_adic_root, cpu_ntt_twiddles.Fp.two_adic_root, modulusEq, adicityEq, generatorEq,
    driverPow, samePow]

private theorem twiddle_body (w : Fp) (count : Std.Usize) (out : alloc.vec.Vec Fp)
    (cur : Fp) (j : Std.Usize) :
    proposed_forward_twiddles_loop.body w count out cur j =
      cpu_ntt_twiddles.proposed_forward_twiddles_loop.body w count out cur j := by
  have mulEq (a b : Fp) : Fp.mul a b = cpu_ntt_twiddles.Fp.mul a b := by
    rw [driverMul, TwiddleField.mul_eq]
  simp only [proposed_forward_twiddles_loop.body,
    cpu_ntt_twiddles.proposed_forward_twiddles_loop.body, mulEq]

theorem twiddles_eq (k : Std.U32) :
    proposed_forward_twiddles k = cpu_ntt_twiddles.proposed_forward_twiddles k := by
  have oneEq : Fp.ONE = cpu_ntt_twiddles.Fp.ONE := by rw [Fp.ONE, cpu_ntt_twiddles.Fp.ONE]
  simp only [proposed_forward_twiddles, cpu_ntt_twiddles.proposed_forward_twiddles, root_eq,
    oneEq, proposed_forward_twiddles_loop, cpu_ntt_twiddles.proposed_forward_twiddles_loop, twiddle_body]

theorem slot_eq (position : Std.Usize) (log : Std.U32) :
    proposed_bit_reversed_slot position log = cpu_ntt_scatter.proposed_bit_reversed_slot position log := by
  rfl

private theorem width_body (lo hi tw : Slice Fp) (stride offset count : Std.Usize)
    (low high : alloc.vec.Vec Fp) (j : Std.Usize) :
    proposed_forward_width_pass_loop.body lo hi tw stride offset count low high j =
      cpu_ntt_width_pass.proposed_forward_width_pass_loop.body lo hi tw stride offset count low high j := by
  simp only [proposed_forward_width_pass_loop.body,
    cpu_ntt_width_pass.proposed_forward_width_pass_loop.body, driverMul, driverAdd, driverSub,
    sameMul, sameAdd, sameSub]

theorem width_eq (lo hi tw : Slice Fp) (stride offset : Std.Usize) :
    proposed_forward_width_pass lo hi tw stride offset =
      cpu_ntt_width_pass.proposed_forward_width_pass lo hi tw stride offset := by
  simp only [proposed_forward_width_pass, cpu_ntt_width_pass.proposed_forward_width_pass,
    proposed_forward_width_pass_loop, cpu_ntt_width_pass.proposed_forward_width_pass_loop,
    width_body]

/-- Decode a Rust vector of field words into the executable field model. -/
def modelGroup (row : alloc.vec.Vec Fp) : List ZK60.Exec.Fp := row.val.map toExecFp

@[simp] theorem deref_val {α : Type} (row : alloc.vec.Vec α) :
    row.deref.val = row.val := by
  simp [alloc.vec.Vec.deref]

@[simp] theorem deref_length {α : Type} (row : alloc.vec.Vec α) :
    row.deref.length = row.length := by
  change row.deref.val.length = row.val.length
  rw [deref_val]

theorem extend_halves (low high : alloc.vec.Vec Fp) (room : low.length + high.length ≤ Usize.max) :
    ∃ combined,
      alloc.vec.Vec.extend_from_slice Fp.Insts.CoreCloneClone low high.deref = ok combined ∧
      modelGroup combined = modelGroup low ++ modelGroup high := by
  obtain ⟨cloned, runClone, clonedVal, _⟩ := spec_success (List.clone_spec
    (clone := Fp.Insts.CoreCloneClone.clone) (l := high.deref.val) (fun _ _ => rfl))
  let combined := alloc.vec.Vec.from (low.val ++ high.val) (by simpa using room)
  have room' : low.length + high.deref.length ≤ Usize.max := by simpa using room
  have run : alloc.vec.Vec.extend_from_slice Fp.Insts.CoreCloneClone low high.deref = ok combined := by
    simp only [alloc.vec.Vec.extend_from_slice, room', ↓reduceDIte, runClone]
    simp [clonedVal, combined]
  exact ⟨combined, run, by simp [combined, modelGroup]⟩

theorem clone_group (row : alloc.vec.Vec Fp) :
    alloc.vec.CloneVec.clone Fp.Insts.CoreCloneClone row = ok row := by
  obtain ⟨result, run, agrees⟩ := spec_success (Slice.clone_spec
    (clone := Fp.Insts.CoreCloneClone.clone) (s := row.slice) (fun _ _ => rfl))
  rw [alloc.vec.CloneVec.clone, run, ← agrees]
  cases row
  simp [Bind.bind]

theorem twiddles_run (k : Std.U32) (bounded : k.val ≤ 32)
    (platform : k.val < System.Platform.numBits) :
    ∃ tw, proposed_forward_twiddles k = ok tw ∧
      (modelGroup tw).map ZK60.Exec.Fp.toGF =
        (List.range (max 1 (2 ^ k.val / 2))).map (fun j => ZK60.Exec.rootGF k.val ^ j) := by
  rw [twiddles_eq]
  have spec := CpuNttTwiddles.proposed_forward_twiddles_refines k bounded platform
  cases outcome : cpu_ntt_twiddles.proposed_forward_twiddles k with
  | ret out =>
    exact ⟨out, rfl, by
      simpa [outcome, modelGroup, List.map_map, Function.comp_def, List.range_eq_range'] using spec⟩
  | div => simp [outcome] at spec
  | vis _ _ => simp [outcome] at spec

theorem width_run (lo hi tw : Slice Fp) (stride : Std.Usize) (positive : 0 < stride.val)
    (addresses : ∀ j < min lo.length hi.length, j * stride.val < tw.length) :
    ∃ low high, proposed_forward_width_pass lo hi tw stride 0#usize = ok (low, high) ∧
      (modelGroup low, modelGroup high) =
        CpuNttWidthPass.passSpec (lo.val.map toExecFp) (hi.val.map toExecFp) (tw.val.map toExecFp)
          stride.val 0 := by
  rw [width_eq]
  have spec := CpuNttWidthPass.proposed_forward_width_pass_refines lo hi tw stride 0#usize
    positive (by simpa using addresses)
  cases outcome : cpu_ntt_width_pass.proposed_forward_width_pass lo hi tw stride 0#usize with
  | ret pair =>
    exact ⟨pair.1, pair.2, rfl, by simpa [outcome, modelGroup] using spec⟩
  | div => simp [outcome] at spec
  | vis _ _ => simp [outcome] at spec

end CpuNttDriver
