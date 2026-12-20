import ProviderLookup
import ProviderRegistry
import ColumnPublic
import RowPublicNative
import WeightFoldPublic
import HostRotaryPublic
import SlotConstStageBuilder

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

namespace SlotVerify.InstalledPublic

open Aeneas.Std Result slot_ir_eval public_table_provider
open ZK60.Exec (Fp2)
open ZK60.Exec.Block (Hist PubTabs)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1)
open ZK60.Exec.Block.Join.R13H.Pub
open ZK60.RunShape.Shield (ShieldLayer shieldShape)
open ZK60.ProtocolClassify (shdP_bitLay shdP_w16Pub)
open SlotIrEval (toWord)
open SlotVerify.Ordered (modelHistory)
open SlotVerify.WeightFold.Native hiding toWord
open SlotVerify.TableBuilder (StageInputs publicIndices shieldSlot)
open SlotVerify.TableBuilder.Native (StageProviderCall)
open alloc.vec (Vec)

abbrev installedProvider :=
  InstalledPublicTables.Insts.Slot_ir_evalBlock_definitionPublicTableProvider

abbrev installedPublic (layer : ShieldLayer) (data : ZK60.Block.BlockPublic (shieldShape layer)) : PubTabs :=
  pubsU1 data (shdP_bitLay layer) (shdP_w16Pub layer data) (shieldShape layer).nG

abbrev LookupInput (state : InstalledPublicTables) (beta gamma : field.Fp2) : lookup_tables.LookupInputs :=
  ⟨state.exp, state.activation, state.groups, beta, gamma⟩

abbrev WeightPlaced (weight : WeightTableInputs) (matrix : List Int) (coefficients : List Nat) : Prop :=
  SlotVerify.WeightFold.WeightsPlaced (weight.matrix.val.map IScalar.val) (weight.multipliers.val.map UScalar.val) matrix coefficients

/-- The loader must relate the source arrays to the installed public block, in their native layout. -/
structure InstalledTablesPlaced (layer : ShieldLayer) (data : ZK60.Block.BlockPublic (shieldShape layer))
    (state : InstalledPublicTables) : Prop where
  valid : data.Valid
  q : WeightPlaced state.q (wpMatQ layer data) (wpCoefQ layer data)
  k : WeightPlaced state.k (wpMatK layer data) (wpCoefK layer data)
  v : WeightPlaced state.v (wpMatV layer data) (wpCoefV layer data)
  output : WeightPlaced state.output (wpMatO layer data) (wpCoefO layer data)
  gate : WeightPlaced state.gate (wpMatG layer data) (wpCoefG layer data)
  up : WeightPlaced state.up (wpMatU layer data) (wpCoefU layer data)
  down : WeightPlaced state.down (wpMatD layer data) (wpCoefD layer data)
  gammaA : PublicRowPlaced state.gamma_a 3072 (gammaWord layer data true)
  gammaM : PublicRowPlaced state.gamma_m 3072 (gammaWord layer data false)
  cosine : PublicRowPlaced state.cosine 8192 (rotaryWord layer data false)
  sine : PublicRowPlaced state.sine 8192 (rotaryWord layer data true)
  groups : PublicRowPlaced state.group_ids 9216 (fun channel => (data.grpF channel : ZK60.Circuit.GF))
  lookup : LookupRowsPlaced (LookupInput state field.Fp2.ZERO field.Fp2.ZERO) data.exp data.act
  groupCount : state.groups.val = (shieldShape layer).nG

theorem InstalledTablesPlaced.lookup_rows {layer : ShieldLayer} {data : ZK60.Block.BlockPublic (shieldShape layer)}
    {state : InstalledPublicTables} (placed : InstalledTablesPlaced layer data state) (beta gamma : field.Fp2) :
    LookupRowsPlaced (LookupInput state beta gamma) data.exp data.act :=
  ⟨placed.lookup.groupsNonzero, placed.lookup.groupsFit, placed.lookup.expSize, placed.lookup.actSize,
    placed.lookup.expWords, placed.lookup.actWords, placed.lookup.actCenter⟩

private abbrev emptyFp : Slice field.Fp := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty field.Fp)

private theorem lift_empty : (lift emptyFp : Result (Slice field.Fp)) = ok emptyFp := rfl

private theorem native_lookup_installed (layer : ShieldLayer) (data : ZK60.Block.BlockPublic (shieldShape layer))
    (state : InstalledPublicTables) (placed : InstalledTablesPlaced layer data state)
    (history : slots_loop.History) (draws : Slice field.Fp2) :
    ∃ output, lookup_tables (LookupInput state history.beta history.gamma) = ok output ∧
      TablesMatch output 25 (installedPublic layer data 19 (modelHistory history) (draws.val.map toWord)) := by
  apply lookup_vector
  intro index below
  exact native_slot19_public layer data (modelHistory history) (draws.val.map toWord) _ index below
    placed.groupCount rfl rfl (placed.lookup_rows history.beta history.gamma)

theorem native_public_vectors (layer : ShieldLayer) (data : ZK60.Block.BlockPublic (shieldShape layer))
    (state : InstalledPublicTables) (placed : InstalledTablesPlaced layer data state)
    (slot : Usize) (scheduled : slot.val < 23) (history : slots_loop.History) (draws : Slice field.Fp2)
    (drawCount : foldDrawCountOK slot.val draws.val.length = true) :
    ∃ output, installedProvider.tables state slot history draws = ok output ∧
      TablesMatch output (publicCount slot.val)
        (installedPublic layer data slot.val (modelHistory history) (draws.val.map toWord)) := by
  let hist := modelHistory history
  let words := draws.val.map toWord
  change ∃ output, InstalledPublicTables.Insts.Slot_ir_evalBlock_definitionPublicTableProvider.tables
    state slot history draws = ok output ∧ _
  unfold InstalledPublicTables.Insts.Slot_ir_evalBlock_definitionPublicTableProvider.tables
  generalize slot.val = ordinal at scheduled drawCount ⊢
  interval_cases ordinal
  · obtain ⟨row, ran, exactWords⟩ := native_support_d_public layer data hist words emptyFp
    obtain ⟨out, packed, exported⟩ := one_values row
    exact ⟨out, by simp only [lift_empty, ran, public_table_provider.supplied, bind_ok, packed],
      one_table_match out _ row exported exactWords.1⟩
  · obtain ⟨row, ran, exactWords⟩ := native_support_d_public layer data hist words emptyFp
    obtain ⟨out, packed, exported⟩ := one_values row
    exact ⟨out, by simp only [lift_empty, ran, public_table_provider.supplied, bind_ok, packed],
      one_table_match out _ row exported exactWords.2.1⟩
  · exact ⟨Vec.new (Option TableValues), rfl, no_table_match _⟩
  · obtain ⟨row, ran, exactWords⟩ := native_support_l_public layer data hist words emptyFp
    obtain ⟨out, packed, exported⟩ := one_values row
    exact ⟨out, by simp only [lift_empty, ran, public_table_provider.supplied, bind_ok, packed],
      one_table_match out _ row exported exactWords⟩
  · obtain ⟨row, ran, exactWords⟩ := native_mask_public layer data hist words emptyFp
    obtain ⟨out, packed, exported⟩ := one_values row
    exact ⟨out, by simp only [lift_empty, ran, public_table_provider.supplied, bind_ok, packed],
      one_table_match out _ row exported exactWords.1⟩
  · obtain ⟨row, ran, exactWords⟩ := native_slot5_public layer data placed.valid hist draws
      (of_decide_eq_true drawCount) state.q.matrix state.q.multipliers placed.q
    obtain ⟨out, packed, exported⟩ := one_values row
    exact ⟨out, by simp only [ran, public_table_provider.supplied, bind_ok, packed],
      one_table_match out _ row exported exactWords⟩
  · obtain ⟨row, ran, exactWords⟩ := native_slot6_public layer data placed.valid hist draws
      (of_decide_eq_true drawCount) state.k.matrix state.k.multipliers placed.k
    obtain ⟨out, packed, exported⟩ := one_values row
    exact ⟨out, by simp only [ran, public_table_provider.supplied, bind_ok, packed],
      one_table_match out _ row exported exactWords⟩
  · obtain ⟨row, ran, exactWords⟩ := native_slot7_public layer data placed.valid hist draws
      (of_decide_eq_true drawCount) state.v.matrix state.v.multipliers placed.v
    obtain ⟨out, packed, exported⟩ := one_values row
    exact ⟨out, by simp only [ran, public_table_provider.supplied, bind_ok, packed],
      one_table_match out _ row exported exactWords⟩
  · exact ⟨Vec.new (Option TableValues), rfl, no_table_match _⟩
  · exact ⟨Vec.new (Option TableValues), rfl, no_table_match _⟩
  · obtain ⟨row, ran, exactWords⟩ := native_slot10_public layer data placed.valid hist draws
      (of_decide_eq_true drawCount) state.output.matrix state.output.multipliers placed.output
    obtain ⟨out, packed, exported⟩ := one_values row
    exact ⟨out, by simp only [ran, public_table_provider.supplied, bind_ok, packed],
      one_table_match out _ row exported exactWords⟩
  · obtain ⟨row, ran, exactWords⟩ := native_slot11_public layer data placed.valid hist draws
      (of_decide_eq_true drawCount) state.gate.matrix state.gate.multipliers placed.gate
    obtain ⟨out, packed, exported⟩ := one_values row
    exact ⟨out, by simp only [ran, public_table_provider.supplied, bind_ok, packed],
      one_table_match out _ row exported exactWords⟩
  · obtain ⟨row, ran, exactWords⟩ := native_slot12_public layer data placed.valid hist draws
      (of_decide_eq_true drawCount) state.up.matrix state.up.multipliers placed.up
    obtain ⟨out, packed, exported⟩ := one_values row
    exact ⟨out, by simp only [ran, public_table_provider.supplied, bind_ok, packed],
      one_table_match out _ row exported exactWords⟩
  · obtain ⟨row, ran, exactWords⟩ := native_slot13_public layer data placed.valid hist draws
      (of_decide_eq_true drawCount) state.down.matrix state.down.multipliers placed.down
    obtain ⟨out, packed, exported⟩ := one_values row
    exact ⟨out, by simp only [ran, public_table_provider.supplied, bind_ok, packed],
      one_table_match out _ row exported exactWords⟩
  · obtain ⟨a, ran0, exact0⟩ := native_gamma_public layer data hist words state.gamma_a true placed.gammaA
    obtain ⟨m, ran1, exact1⟩ := native_gamma_public layer data hist words state.gamma_m false placed.gammaM
    obtain ⟨d, ran2, exact2⟩ := native_support_d_public layer data hist words emptyFp
    obtain ⟨out, packed, exported⟩ := three_values a m d
    exact ⟨out, by simp only [lift_empty, ran0, ran1, ran2, public_table_provider.supplied, bind_ok, packed],
      three_table_match out _ a m d exported exact0 exact1 exact2.2.2⟩
  · obtain ⟨cosine, ran0, exact0⟩ := native_query_rotary_public layer data hist words state.cosine false placed.cosine
    obtain ⟨sine, ran1, exact1⟩ := native_query_rotary_public layer data hist words state.sine true placed.sine
    change host_tables.host_table .QueryCosine state.cosine = ok (.Ok cosine) at ran0
    change host_tables.host_table .QuerySine state.sine = ok (.Ok sine) at ran1
    obtain ⟨out, packed, exported⟩ := two_values cosine sine
    exact ⟨out, by simp only [ran0, ran1, public_table_provider.supplied, bind_ok, packed],
      two_table_match out _ cosine sine exported exact0 exact1⟩
  · obtain ⟨cosine, ran0, exact0⟩ := native_key_rotary_public layer data hist words state.cosine false placed.cosine
    obtain ⟨sine, ran1, exact1⟩ := native_key_rotary_public layer data hist words state.sine true placed.sine
    change host_tables.host_table .KeyCosine state.cosine = ok (.Ok cosine) at ran0
    change host_tables.host_table .KeySine state.sine = ok (.Ok sine) at ran1
    obtain ⟨out, packed, exported⟩ := two_values cosine sine
    exact ⟨out, by simp only [ran0, ran1, public_table_provider.supplied, bind_ok, packed],
      two_table_match out _ cosine sine exported exact0 exact1⟩
  · obtain ⟨row, ran, exactWords⟩ := native_mask_public layer data hist words emptyFp
    obtain ⟨out, packed, exported⟩ := one_values row
    exact ⟨out, by simp only [lift_empty, ran, public_table_provider.supplied, bind_ok, packed],
      one_table_match out _ row exported exactWords.2⟩
  · obtain ⟨groups, ran0, exact0⟩ := native_group_public layer data hist words state.group_ids placed.groups
    obtain ⟨support, ran1, exact1⟩ := native_support_f_public layer data hist words emptyFp
    obtain ⟨out, packed, exported⟩ := two_values groups support
    exact ⟨out, by simp only [lift_empty, ran0, ran1, public_table_provider.supplied, bind_ok, packed],
      two_table_match out _ groups support exported exact0 exact1⟩
  · exact native_lookup_installed layer data state placed history draws
  · obtain ⟨row, ran, exactWords⟩ := native_ones_public layer data hist words emptyFp
    obtain ⟨out, packed, exported⟩ := one_values row
    exact ⟨out, by simp only [lift_empty, ran, public_table_provider.supplied, bind_ok, packed],
      one_table_match out _ row exported exactWords⟩
  · exact ⟨Vec.new (Option TableValues), rfl, no_table_match _⟩
  · exact ⟨Vec.new (Option TableValues), rfl, no_table_match _⟩

theorem native_stage_provider_call (layer : ShieldLayer) (data : ZK60.Block.BlockPublic (shieldShape layer))
    (state : InstalledPublicTables) (placed : InstalledTablesPlaced layer data state)
    (stage : StageInputs) (slot : Usize) (scheduled : slot.val < 23)
    (history : slots_loop.History) (draws : Slice field.Fp2)
    (drawCount : foldDrawCountOK slot.val draws.val.length = true) :
    StageProviderCall installedProvider state stage (installedPublic layer data) slot history draws := by
  obtain ⟨out, ran, matched⟩ := native_public_vectors layer data state placed slot scheduled history draws drawCount
  refine ⟨out, ran, ?_⟩
  intro index actual
  rw [shipped_public_ordinals stage slot.val scheduled] at actual
  exact matched.2 index (List.mem_range.mp actual)

end SlotVerify.InstalledPublic

#print axioms SlotVerify.InstalledPublic.native_public_vectors
#print axioms SlotVerify.InstalledPublic.native_stage_provider_call
