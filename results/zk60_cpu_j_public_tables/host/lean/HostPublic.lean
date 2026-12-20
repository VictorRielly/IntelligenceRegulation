import HostNative
import ZK60Formal.BlockW16U1ExportCheck
import ZK60Formal.RunShieldBlkInst

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 900000

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result slot_weight_fold
open D102.FieldBridge (toExecFp)
open ZK60.Exec
open ZK60.Exec.Block (Hist)
open ZK60.Exec.Block.Join.W16 (wordGF cubeTab)
open ZK60.Exec.Block.Join.W16U1 (c0)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1 gateLU1)
open ZK60.Exec.Block.Join.W16U1.Chk (ix splitD_ix splitF_ix splitS_ix wordGF_ite_one_zero wordGF_zero)
open ZK60.Exec.Block.Join.R13H (splitD splitF splitS)
open ZK60.Exec.Block.Join.R13H.Pub (gateLS)
open ZK60.Circuit (GF maskF)
open ZK60.RunShape.Shield (ShieldLayer shieldShape)
open ZK60.ProtocolClassify (shdP_bitLay shdP_w16Pub)
open host_tables (HostTable)

attribute [local irreducible] hostValues cubeTab

/-- The relevant prefix of the loaded public row is in the model's index order. -/
structure PublicRowPlaced (values : Slice field.Fp) (length : Nat) (expected : Fin length → GF) : Prop where
  capacity : length ≤ values.val.length
  entries : ∀ index : Fin length, (values.val.map toExecFp).getD index.val Fp.zero = Fp.ofGF (expected index)

theorem host_values_eq_cube (table : HostTable) (values : List Fp) (log : Nat)
    (size : hostSize table = 2 ^ log) (g : (Fin log → Bool) → GF)
    (entry : ∀ index < 2 ^ log, hostEntry table values index = wordGF (g (msbBits log index))) :
    hostValues table values = cubeTab log g := by
  unfold hostValues cubeTab
  rw [size]
  apply List.map_congr_left
  intro index seen
  exact entry index (List.mem_range.mp seen)

private theorem indicator_base (p : Prop) [Decidable p] :
    Fp2.fromBase (if p then Fp.one else Fp.zero) = wordGF (if p then 1 else 0) := by
  rw [wordGF_ite_one_zero]
  by_cases h : p <;> simp [h, Fp2.fromBase, Fp2.one, Fp2.zero]

private theorem padded_word (values : Slice field.Fp) (length : Nat) (expected : Fin length → GF)
    (placed : PublicRowPlaced values length expected) (index : Nat) :
    Fp2.fromBase (hostPadded (values.val.map toExecFp) index length) =
      wordGF (if h : index < length then expected ⟨index, h⟩ else 0) := by
  by_cases live : index < length
  · simp only [hostPadded, live, ↓reduceIte, ↓reduceDIte, placed.entries ⟨index, live⟩, wordGF]
  · simp only [hostPadded, live, ↓reduceIte, ↓reduceDIte, wordGF_zero, Fp2.fromBase, Fp2.zero]

section Installed

variable (layer : ShieldLayer) (publicBlock : ZK60.Block.BlockPublic (shieldShape layer))
  (hist : Hist) (draws : List Fp2)

abbrev installedHostTables :=
  pubsU1 publicBlock (shdP_bitLay layer) (shdP_w16Pub layer publicBlock) (shieldShape layer).nG

private theorem support_d_eq :
    ((shdP_w16Pub layer publicBlock).gD : (Fin 7 → Bool) × (Fin 12 → Bool) → GF) =
      fun point => if ix 12 point.2 < 3072 then 1 else 0 := by
  unfold shdP_w16Pub
  rfl

private theorem support_f_eq :
    ((shdP_w16Pub layer publicBlock).gF : (Fin 7 → Bool) × (Fin 14 → Bool) → GF) =
      fun point => if ix 14 point.2 < 9216 then 1 else 0 := by
  unfold shdP_w16Pub
  rfl

private theorem gamma_a_at (point : (Fin 7 → Bool) × (Fin 12 → Bool)) :
    (shdP_w16Pub layer publicBlock).gamA point =
      if h : ix 12 point.2 < 3072 then (publicBlock.gA ⟨_, h⟩ : GF) else 0 := rfl

private theorem gamma_m_at (point : (Fin 7 → Bool) × (Fin 12 → Bool)) :
    (shdP_w16Pub layer publicBlock).gamM point =
      if h : ix 12 point.2 < 3072 then (publicBlock.gM ⟨_, h⟩ : GF) else 0 := rfl

private theorem group_eq :
    ((shdP_w16Pub layer publicBlock).grpCol : (Fin 7 → Bool) × (Fin 14 → Bool) → GF) =
      fun point => if h : ix 14 point.2 < 9216 then (publicBlock.grpF ⟨_, h⟩ : GF) else 0 := by
  unfold shdP_w16Pub
  rfl

theorem native_support_d_public (values : Slice field.Fp) :
    ∃ out, host_tables.host_table .SupportD values = ok (.Ok out) ∧
      out.val.map toWord = installedHostTables layer publicBlock 0 hist draws 0 ∧
      out.val.map toWord = installedHostTables layer publicBlock 1 hist draws 0 ∧
      out.val.map toWord = installedHostTables layer publicBlock 14 hist draws 2 := by
  obtain ⟨out, ran, words⟩ := native_host_table .SupportD values (Nat.zero_le _)
  have formula : hostValues .SupportD (values.val.map toExecFp) =
      cubeTab 19 (fun b => (shdP_w16Pub layer publicBlock).gD (splitD c0 b)) := by
    refine host_values_eq_cube .SupportD _ 19 rfl _ (fun index hi => ?_)
    let point : (Fin 7 → Bool) × (Fin 12 → Bool) := splitD c0 (msbBits 19 index)
    have dim : ix 12 point.2 = index % 4096 := (splitD_ix index hi).2
    have fieldAt : (shdP_w16Pub layer publicBlock).gD point =
        (if ix 12 point.2 < 3072 then 1 else 0) := congrFun (support_d_eq layer publicBlock) point
    exact (indicator_base (index % 4096 < 3072)).trans
      ((congrArg (fun d : Nat => wordGF (if d < 3072 then 1 else 0)) dim.symm).trans
        (congrArg wordGF fieldAt).symm)
  have exactWords := words.trans formula
  exact ⟨out, ran, exactWords, exactWords, exactWords⟩

#print axioms SlotVerify.WeightFold.Native.native_support_d_public

theorem native_support_l_public (values : Slice field.Fp) :
    ∃ out, host_tables.host_table .SupportL values = ok (.Ok out) ∧ out.val.map toWord = installedHostTables layer publicBlock 3 hist draws 0 := by
  obtain ⟨out, ran, words⟩ := native_host_table .SupportL values (Nat.zero_le _)
  have formula : hostValues .SupportL (values.val.map toExecFp) = cubeTab 14 gateLU1 := by
    refine host_values_eq_cube .SupportL _ 14 rfl _ (fun index hi => ?_)
    change Fp2.fromBase (if index / 128 < 9 then Fp.one else Fp.zero) =
      wordGF (if msbIndex 14 (msbBits 14 index) / 128 < 9 then 1 else 0)
    rw [msbIndex_msbBits 14 index hi]
    exact indicator_base _
  exact ⟨out, ran, words.trans formula⟩

#print axioms SlotVerify.WeightFold.Native.native_support_l_public

theorem native_support_f_public (values : Slice field.Fp) :
    ∃ out, host_tables.host_table .SupportF values = ok (.Ok out) ∧ out.val.map toWord = installedHostTables layer publicBlock 18 hist draws 1 := by
  obtain ⟨out, ran, words⟩ := native_host_table .SupportF values (Nat.zero_le _)
  have formula : hostValues .SupportF (values.val.map toExecFp) =
      cubeTab 21 (fun b => (shdP_w16Pub layer publicBlock).gF (splitF c0 b)) := by
    refine host_values_eq_cube .SupportF _ 21 rfl _ (fun index hi => ?_)
    let point : (Fin 7 → Bool) × (Fin 14 → Bool) := splitF c0 (msbBits 21 index)
    have dim : ix 14 point.2 = index % 16384 := (splitF_ix index hi).2
    have fieldAt : (shdP_w16Pub layer publicBlock).gF point =
        (if ix 14 point.2 < 9216 then 1 else 0) := congrFun (support_f_eq layer publicBlock) point
    exact (indicator_base (index % 16384 < 9216)).trans
      ((congrArg (fun d : Nat => wordGF (if d < 9216 then 1 else 0)) dim.symm).trans
        (congrArg wordGF fieldAt).symm)
  exact ⟨out, ran, words.trans formula⟩

#print axioms SlotVerify.WeightFold.Native.native_support_f_public

theorem native_mask_public (values : Slice field.Fp) :
    ∃ out, host_tables.host_table .CausalMask values = ok (.Ok out) ∧
      out.val.map toWord = installedHostTables layer publicBlock 4 hist draws 0 ∧ out.val.map toWord = installedHostTables layer publicBlock 17 hist draws 0 := by
  obtain ⟨out, ran, words⟩ := native_host_table .CausalMask values (Nat.zero_le _)
  have formula : hostValues .CausalMask (values.val.map toExecFp) =
      cubeTab 19 (fun b => (shdP_w16Pub layer publicBlock).mask (splitS c0 b)) := by
    refine host_values_eq_cube .CausalMask _ 19 rfl _ (fun index hi => ?_)
    change Fp2.fromBase (if index % 128 ≤ index / 128 % 128 then Fp.one else Fp.zero) =
      wordGF (if ix 7 (splitS c0 (msbBits 19 index)).2.2 ≤
        ix 7 (splitS c0 (msbBits 19 index)).2.1 then 1 else 0)
    obtain ⟨query, key⟩ := splitS_ix index hi
    rw [query, key, show index % 16384 / 128 = index / 128 % 128 by omega]
    exact indicator_base _
  have exactWords := words.trans formula
  exact ⟨out, ran, exactWords, exactWords⟩

#print axioms SlotVerify.WeightFold.Native.native_mask_public

theorem native_ones_public (values : Slice field.Fp) :
    ∃ out, host_tables.host_table .Ones values = ok (.Ok out) ∧ out.val.map toWord = installedHostTables layer publicBlock 20 hist draws 0 := by
  obtain ⟨out, ran, words⟩ := native_host_table .Ones values (Nat.zero_le _)
  have formula : hostValues .Ones (values.val.map toExecFp) = cubeTab 14 (fun _ => 1) := by
    refine host_values_eq_cube .Ones _ 14 rfl _ (fun index _ => ?_)
    simpa only [hostEntry, ite_true] using indicator_base True
  exact ⟨out, ran, words.trans formula⟩

#print axioms SlotVerify.WeightFold.Native.native_ones_public

def gammaWord (attention : Bool) (index : Fin 3072) : GF :=
  if attention then (publicBlock.gA index : GF) else (publicBlock.gM index : GF)

theorem native_gamma_public (values : Slice field.Fp) (attention : Bool)
    (placed : PublicRowPlaced values 3072 (gammaWord layer publicBlock attention)) :
    ∃ out, host_tables.host_table .Gamma values = ok (.Ok out) ∧
      out.val.map toWord = installedHostTables layer publicBlock 14 hist draws (if attention then 0 else 1) := by
  obtain ⟨out, ran, words⟩ := native_host_table .Gamma values placed.capacity
  let g := fun b : Fin 19 → Bool =>
    if attention then (shdP_w16Pub layer publicBlock).gamA (splitD c0 b)
    else (shdP_w16Pub layer publicBlock).gamM (splitD c0 b)
  have formula : hostValues .Gamma (values.val.map toExecFp) = cubeTab 19 g := by
    refine host_values_eq_cube .Gamma _ 19 rfl _ (fun index hi => ?_)
    have dim := (splitD_ix index hi).2
    cases attention with
    | false =>
      change _ = wordGF ((shdP_w16Pub layer publicBlock).gamM (splitD c0 (msbBits 19 index)))
      erw [gamma_m_at layer publicBlock, dim]
      exact padded_word _ _ _ placed _
    | true =>
      change _ = wordGF ((shdP_w16Pub layer publicBlock).gamA (splitD c0 (msbBits 19 index)))
      erw [gamma_a_at layer publicBlock, dim]
      exact padded_word _ _ _ placed _
  cases attention <;> exact ⟨out, ran, words.trans formula⟩

#print axioms SlotVerify.WeightFold.Native.native_gamma_public

theorem native_group_public (values : Slice field.Fp)
    (placed : PublicRowPlaced values 9216 (fun channel => (publicBlock.grpF channel : GF))) :
    ∃ out, host_tables.host_table .Group values = ok (.Ok out) ∧ out.val.map toWord = installedHostTables layer publicBlock 18 hist draws 0 := by
  obtain ⟨out, ran, words⟩ := native_host_table .Group values placed.capacity
  have formula : hostValues .Group (values.val.map toExecFp) =
      cubeTab 21 (fun b => (shdP_w16Pub layer publicBlock).grpCol (splitF c0 b)) := by
    refine host_values_eq_cube .Group _ 21 rfl _ (fun index hi => ?_)
    let point : (Fin 7 → Bool) × (Fin 14 → Bool) := splitF c0 (msbBits 21 index)
    have dim : ix 14 point.2 = index % 16384 := (splitF_ix index hi).2
    have expected := padded_word values 9216 _ placed (index % 16384)
    have reindex := congrArg
      (fun d : Nat => wordGF (if h : d < 9216 then (publicBlock.grpF ⟨d, h⟩ : GF) else 0))
      dim.symm
    have fieldAt : (shdP_w16Pub layer publicBlock).grpCol point =
        (if h : ix 14 point.2 < 9216 then (publicBlock.grpF ⟨_, h⟩ : GF) else 0) :=
      congrFun (group_eq layer publicBlock) point
    exact expected.trans (reindex.trans (congrArg wordGF fieldAt).symm)
  exact ⟨out, ran, words.trans formula⟩

#print axioms SlotVerify.WeightFold.Native.native_group_public

end Installed

end SlotVerify.WeightFold.Native
