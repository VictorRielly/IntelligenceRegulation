import HostPublic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 350000

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result slot_weight_fold
open D102.FieldBridge (toExecFp)
open ZK60.Exec
open ZK60.Exec.Block (Hist)
open ZK60.Exec.Block.Join.W16 (wordGF cubeTab)
open ZK60.Exec.Block.Join.W16U1 (c0)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1)
open ZK60.Exec.Block.Join.W16U1.Chk (splitQ_ix splitK_ix msbIndex_natAdd_msbBits)
open ZK60.Exec.Block.Join.R13H (splitQ splitK)
open ZK60.Circuit (GF ropeSgn)
open ZK60.RunShape.Shield (ShieldLayer shieldShape)
open ZK60.ProtocolClassify (shdP_bitLay shdP_w16Pub)
open host_tables (HostTable)

attribute [local irreducible] hostValues cubeTab

private def dimensionTail (dimension : Fin 7 → Bool) (j : Fin 6) : Bool :=
  dimension ⟨j.val + 1, by omega⟩

private theorem dimension_tail_index (dimension : Fin 7 → Bool) :
    msbIndex 6 (dimensionTail dimension) = msbIndex 7 dimension % 64 := by
  have tail : dimensionTail dimension = fun j : Fin 6 =>
      msbBits 7 (msbIndex 7 dimension) (Fin.natAdd 1 j) := by
    funext j
    rw [msbBits_msbIndex]
    apply congrArg dimension
    apply Fin.ext
    simp [Nat.add_comm]
  rw [tail]
  exact msbIndex_natAdd_msbBits 1 6 _ (msbIndex_lt 7 dimension)

private theorem dimension_head_bit (dimension : Fin 7 → Bool) :
    dimension (0 : Fin 7) = decide (64 ≤ msbIndex 7 dimension) := by
  have range : msbIndex 7 dimension < 128 := msbIndex_lt 7 dimension
  have head := congrFun (msbBits_msbIndex 7 dimension) (0 : Fin 7)
  change decide (msbIndex 7 dimension / 64 % 2 = 1) = dimension (0 : Fin 7) at head
  have same : msbIndex 7 dimension / 64 % 2 = 1 ↔ 64 ≤ msbIndex 7 dimension := by omega
  simpa only [same] using head.symm

private theorem ofGF_negated (value : GF) : Fp.zero.sub (Fp.ofGF value) = Fp.ofGF (-value) := by
  have zeroCanon : Fp.zero.Canon := by decide +kernel
  have zeroField : Fp.zero.toGF = 0 := (Fp.toGF_zero_iff _ zeroCanon).mpr rfl
  apply Fp.toGF_injective (Fp.sub_canon _ _ zeroCanon (Fp.ofGF_canon _)) (Fp.ofGF_canon _)
  rw [Fp.toGF_sub _ _ zeroCanon (Fp.ofGF_canon _), zeroField, Fp.toGF_ofGF, Fp.toGF_ofGF, zero_sub]

section Installed

variable (layer : ShieldLayer) (publicBlock : ZK60.Block.BlockPublic (shieldShape layer))

def rotaryWord (sine : Bool) (index : Fin 8192) : GF :=
  let token : Fin 128 := ⟨index.val / 64, by omega⟩
  let column : Fin 64 := ⟨index.val % 64, Nat.mod_lt _ (by decide)⟩
  if sine then (publicBlock.sin token column : GF) else (publicBlock.cos token column : GF)

private theorem placed_rotary_at (values : Slice field.Fp) (sine : Bool)
    (placed : PublicRowPlaced values 8192 (rotaryWord layer publicBlock sine))
    (token : Fin 128) (column : Fin 64) :
    (values.val.map toExecFp).getD (token.val * 64 + column.val) Fp.zero =
      Fp.ofGF (if sine then (publicBlock.sin token column : GF) else (publicBlock.cos token column : GF)) := by
  let index : Fin 8192 := ⟨token.val * 64 + column.val, by have := token.isLt; have := column.isLt; omega⟩
  have t : (⟨index.val / 64, by omega⟩ : Fin 128) = token := by
    apply Fin.ext
    change (token.val * 64 + column.val) / 64 = token.val
    have := column.isLt
    omega
  have i : (⟨index.val % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) = column := by
    apply Fin.ext
    change (token.val * 64 + column.val) % 64 = column.val
    have := column.isLt
    omega
  have word := placed.entries index
  unfold rotaryWord at word
  rw [t, i] at word
  exact word

private def rotaryField (sine : Bool) (token dimension : Fin 7 → Bool) : GF :=
  let t : Fin 128 := ⟨msbIndex 7 token, msbIndex_lt 7 token⟩
  let j : Fin 64 := ⟨msbIndex 6 (dimensionTail dimension), msbIndex_lt 6 _⟩
  if sine then ((ropeSgn (dimension 0) * publicBlock.sin t j : Int) : GF) else (publicBlock.cos t j : GF)

private theorem rotary_index_word (values : Slice field.Fp) (sine : Bool)
    (placed : PublicRowPlaced values 8192 (rotaryWord layer publicBlock sine))
    (index stride : Nat) (token dimension : Fin 7 → Bool)
    (tokenIndex : msbIndex 7 token = index / stride) (dimensionIndex : msbIndex 7 dimension = index % 128) :
    Fp2.fromBase (hostRotary (values.val.map toExecFp) index stride sine) =
      wordGF (rotaryField layer publicBlock sine token dimension) := by
  let t : Fin 128 := ⟨msbIndex 7 token, msbIndex_lt 7 token⟩
  let j : Fin 64 := ⟨msbIndex 6 (dimensionTail dimension), msbIndex_lt 6 _⟩
  have ti : t.val = index / stride := tokenIndex
  have ji : j.val = index % 128 % 64 := (dimension_tail_index dimension).trans (by rw [dimensionIndex])
  have value := placed_rotary_at layer publicBlock values sine placed t j
  rw [ti, ji] at value
  have head : dimension (0 : Fin 7) = decide (64 ≤ index % 128) := by
    rw [dimension_head_bit dimension, dimensionIndex]
  unfold hostRotary rotaryField wordGF
  rw [value]
  cases sine with
  | false => rfl
  | true =>
    by_cases negative : index % 128 < 64
    · have first : dimension (0 : Fin 7) = false := by rw [head]; exact decide_eq_false (by omega)
      simp [first, ropeSgn, negative, ofGF_negated, t, j]
    · have second : dimension (0 : Fin 7) = true := by rw [head]; exact decide_eq_true (by omega)
      simp [second, ropeSgn, negative, t, j]

theorem native_query_rotary_public (hist : Hist) (draws : List Fp2) (values : Slice field.Fp) (sine : Bool)
    (placed : PublicRowPlaced values 8192 (rotaryWord layer publicBlock sine)) :
    ∃ out, host_tables.host_table (if sine then .QuerySine else .QueryCosine) values = ok (.Ok out) ∧
      out.val.map toWord = pubsU1 publicBlock (shdP_bitLay layer) (shdP_w16Pub layer publicBlock)
        (shieldShape layer).nG 15 hist draws (if sine then 1 else 0) := by
  let kind := if sine then HostTable.QuerySine else HostTable.QueryCosine
  have capacity : hostInputSize kind ≤ values.val.length := by cases sine <;> exact placed.capacity
  obtain ⟨out, ran, words⟩ := native_host_table kind values capacity
  let f := fun b : Fin 19 → Bool =>
    rotaryField layer publicBlock sine (splitQ c0 b).1 (splitQ c0 b).2.2
  have formula : hostValues kind (values.val.map toExecFp) = cubeTab 19 f := by
    refine host_values_eq_cube kind _ 19 (by cases sine <;> rfl) f (fun index hi => ?_)
    obtain ⟨token, _, dimension⟩ := splitQ_ix index hi
    have value := rotary_index_word layer publicBlock values sine placed index 4096 _ _ token dimension
    cases sine <;> exact value
  cases sine <;> exact ⟨out, ran, words.trans formula⟩

theorem native_key_rotary_public (hist : Hist) (draws : List Fp2) (values : Slice field.Fp) (sine : Bool)
    (placed : PublicRowPlaced values 8192 (rotaryWord layer publicBlock sine)) :
    ∃ out, host_tables.host_table (if sine then .KeySine else .KeyCosine) values = ok (.Ok out) ∧
      out.val.map toWord = pubsU1 publicBlock (shdP_bitLay layer) (shdP_w16Pub layer publicBlock)
        (shieldShape layer).nG 16 hist draws (if sine then 1 else 0) := by
  let kind := if sine then HostTable.KeySine else HostTable.KeyCosine
  have capacity : hostInputSize kind ≤ values.val.length := by cases sine <;> exact placed.capacity
  obtain ⟨out, ran, words⟩ := native_host_table kind values capacity
  let f := fun b : Fin 17 → Bool =>
    rotaryField layer publicBlock sine (splitK c0 b).1 (splitK c0 b).2.2
  have formula : hostValues kind (values.val.map toExecFp) = cubeTab 17 f := by
    refine host_values_eq_cube kind _ 17 (by cases sine <;> rfl) f (fun index hi => ?_)
    obtain ⟨token, dimension⟩ := splitK_ix index hi
    have value := rotary_index_word layer publicBlock values sine placed index 1024 _ _ token dimension
    cases sine <;> exact value
  cases sine <;> exact ⟨out, ran, words.trans formula⟩

end Installed

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.native_query_rotary_public
#print axioms SlotVerify.WeightFold.Native.native_key_rotary_public
