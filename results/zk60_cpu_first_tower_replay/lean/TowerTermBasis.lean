import TowerTermExpandModel
import ZK60Formal.B6bFirstExecSpec

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace TowerTerm

open ZK60.Exec (Fp2)
open ZK60.Circuit (GF)
open ZK60.Kernel.Bat (eqWeight)
open ZK60.B6b (bitW)
open ZK60.B6b.TowerExec (eqW eqW_toK)

private theorem kernel_weight_top_bits {K : Type} [Field K] (point : List K) (index : Nat) :
    eqWeight point index =
      (point.zipIdx.map fun (x, i) => bitW x (index.testBit (point.length - i - 1))).prod := by
  induction point generalizing index with
  | nil => rfl
  | cons x rest ih =>
    have firstFactor : (if index / 2 ^ rest.length % 2 = 0 then 1 - x else x) =
        bitW x (index.testBit rest.length) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (index / 2 ^ rest.length) with first | second <;> simp [bitW, *]
    have tailFactors :
        ((rest.zipIdx 1).map fun (w, i) => bitW w (index.testBit ((x :: rest).length - i - 1))) =
          (rest.zipIdx.map fun (w, i) =>
            bitW w ((index % 2 ^ rest.length).testBit (rest.length - i - 1))) := by
      rw [← show (rest.zipIdx.map (Prod.map id (· + 1))) = rest.zipIdx 1 from
        List.map_snd_add_zipIdx_eq_zipIdx]
      simp only [List.map_map]
      apply List.map_congr_left
      intro item member
      obtain ⟨i, atIndex, rfl⟩ := List.mem_iff_getElem.mp member
      have inside : i < rest.length := by simpa using atIndex
      rw [List.getElem_zipIdx]
      have bitIndex : (x :: rest).length - (0 + i + 1) - 1 = rest.length - i - 1 := by
        simp only [List.length_cons]
        omega
      have below : rest.length - i - 1 < rest.length := by omega
      change bitW rest[i] (index.testBit ((x :: rest).length - (0 + i + 1) - 1)) =
        bitW rest[i] ((index % 2 ^ rest.length).testBit (rest.length - (0 + i) - 1))
      rw [bitIndex, Nat.zero_add, Nat.testBit_mod_two_pow]
      simp [below]
    rw [eqWeight, ih, List.zipIdx_cons, List.map_cons, List.prod_cons, tailFactors]
    simpa only [List.length_cons, Nat.sub_zero, Nat.add_sub_cancel] using
      congrArg (fun value => value * (rest.zipIdx.map (fun (w, i) =>
        bitW w ((index % 2 ^ rest.length).testBit (rest.length - i - 1)))).prod) firstFactor

theorem executable_weight_toK {K : Type} [Field K] [Algebra GF K] (u : K)
    (sq : u ^ 2 = algebraMap GF K 7) (point : List Fp2) (admitted : ∀ x ∈ point, x.Canon)
    (index : Nat) : (eqW point index).toK u = eqWeight (point.map (Fp2.toK u)) index := by
  rw [eqW_toK u sq point admitted, kernel_weight_top_bits]
  have indexMap : (point.map (Fp2.toK u)).zipIdx =
      point.zipIdx.map (Prod.map (Fp2.toK u) id) := by
    apply List.ext_getElem
    · simp
    · intro i left right
      simp only [List.getElem_zipIdx, List.getElem_map, Prod.map, id_eq]
  rw [indexMap, List.map_map]
  congr 1
  apply List.map_congr_left
  intro pair _
  simp only [List.length_map, Function.comp_apply, Prod.map, id_eq, Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq]

#print axioms executable_weight_toK

end TowerTerm
