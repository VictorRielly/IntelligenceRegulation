import LookupChecks
import ZK60Formal.BlockW16U1ExportCheck

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result slot_weight_fold
open D102.FieldBridge (toExecFp)
open ZK60.Circuit (GF)
open ZK60.Sound (Tup)
open ZK60.Exec (Fp Fp2)
open ZK60.Exec.Block.Join.W16 (wordGF)
open ZK60.Exec.Block.Join.W16.Tab (foldWd)
open ZK60.Exec.Block.Join.W16U1.Tab (tabTupEU1)
open ZK60.Exec.Block.Join.W16U1.Chk (wordGF_ite_one_zero)
open SlotIrEval (spec_success slice_read)

private theorem native_lookup_bound (entries table : Usize) (groups : Nat)
    (rowCount : entries.val = groups * 4096) (isGate : 16 ≤ table.val) (tableFits : table.val < 25) :
    ∃ bound, lookup_tables.gate_bound entries table = ok bound ∧ bound.val = lookupGateBound groups table.val := by
  by_cases byte : table.val = 16
  · exact ⟨256#usize, by simp only [lookup_tables.gate_bound, byte], by
      rw [lookupGateBound, byte, ite_eq_left rfl]
      scalar_tac⟩
  by_cases act : table.val = 17
  · exact ⟨entries, by simp only [lookup_tables.gate_bound, act], by
      simp only [lookupGateBound, act, show (17 : Nat) ≠ 16 by decide, ↓reduceIte, rowCount]⟩
  have isRange : 18 ≤ table.val := by omega
  have eighteen : (18#usize).val = 18 := by scalar_tac
  obtain ⟨index, shifted, indexView, _⟩ :=
    spec_success (UScalar.sub_spec (x := table) (y := 18#usize) (by simpa only [eighteen] using isRange))
  rw [eighteen] at indexView
  obtain ⟨⟨width, support, base⟩, read, view⟩ := native_range_descriptor index (by omega)
  refine ⟨support, ?_, ?_⟩
  · unfold lookup_tables.gate_bound
    split
    · omega
    · omega
    · simp only [shifted, read, bind_ok]
      rfl
  · have actual : support.val = (rangeDescriptor index.val).2.1 := congrArg (fun x => x.2.1) view
    simpa only [indexView, lookupGateBound, byte, act, ↓reduceIte] using actual

private theorem usize_to_u64 (value : Usize) :
    ∃ word, lift (UScalar.cast .U64 value) = ok word ∧ word.val = value.val := by
  have bits : UScalarTy.Usize.numBits ≤ UScalarTy.U64.numBits := by
    rw [UScalarTy.Usize_numBits_eq, UScalarTy.U64_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have fits : value.val ≤ UScalar.max .U64 := by
    have limit := lt_of_lt_of_le value.hBounds (Nat.pow_le_pow_right (by decide : 0 < 2) bits)
    rw [UScalar.max]
    omega
  exact spec_success (UScalar.cast_inBounds_spec .U64 value fits)

private theorem native_mod (value divisor : Usize) (positive : divisor.val ≠ 0) :
    ∃ result, value % divisor = ok result ∧ result.val = value.val % divisor.val :=
  spec_success (UScalar.rem_spec value positive)

private theorem zero_model : Fp.zero = Fp.ofGF (0 : GF) := by
  decide +kernel

private theorem native_lookup_tuple (input : lookup_tables.LookupInputs) (entries table index : Usize)
    (exp : Int → Int) (act : Nat → Int → Int) (placed : LookupRowsPlaced input exp act)
    (rowCount : entries.val = input.groups.val * 4096) (isValue : table.val < 16) :
    ∃ x tag y group,
      lookup_tables.value_tuple input entries table index = ok (x, tag, y, group) ∧
      let expected := tabTupEU1 exp act input.groups.val table.val index.val
      (x.val : GF) = expected.x ∧ (tag.val : GF) = expected.tag ∧
        toExecFp y = Fp.ofGF expected.y ∧ (group.val : GF) = expected.z := by
  by_cases byte : table.val = 0
  · obtain ⟨position, remainder, positionVal⟩ := native_mod index 256#usize (by scalar_tac)
    obtain ⟨word, casted, wordVal⟩ := usize_to_u64 position
    have value : word.val = index.val % 256 := by
      rw [wordVal, positionVal, show (256#usize).val = 256 by scalar_tac]
    refine ⟨word, 133#u64, field.Fp.ZERO, 0#u64, ?_, ?_⟩
    · simp only [lookup_tables.value_tuple, byte, remainder, casted, bind_ok]
    · simp [tabTupEU1, byte, value, zero_model, ZK60.Circuit.tagW]
  by_cases exponential : table.val = 1
  · obtain ⟨position, remainder, positionVal⟩ := native_mod index 256#usize (by scalar_tac)
    have value : position.val = index.val % 256 := by rw [positionVal, show (256#usize).val = 256 by scalar_tac]
    obtain ⟨word, casted, wordVal⟩ := usize_to_u64 position
    have inside : position.val < input.exp.val.length := by
      rw [placed.expSize, value]
      exact Nat.mod_lt _ (by decide)
    let y := input.exp.val[position.val]
    have acquired : Slice.index_usize input.exp position = ok y := slice_read _ _ inside
    have expValue : toExecFp y = Fp.ofGF (exp ((index.val % 256 : Nat) : Int) : GF) := by
      rw [← value]
      exact placed.expWords position.val inside
    refine ⟨word, 129#u64, y, 0#u64, ?_, ?_⟩
    · simp only [lookup_tables.value_tuple, exponential, remainder, casted, acquired, bind_ok]
    · simp [tabTupEU1, exponential, wordVal, value, expValue]
  by_cases activation : table.val = 2
  · by_cases live : index.val < input.groups.val * 4096
    · have liveNative : index < entries := by change index.val < entries.val; rwa [rowCount]
      obtain ⟨position, remainder, positionVal⟩ := native_mod index 4096#usize (by scalar_tac)
      obtain ⟨word, casted, wordVal⟩ := usize_to_u64 position
      obtain ⟨number, divided, numberVal⟩ := UScalar.div_spec index (y := 4096#usize) (by scalar_tac)
      obtain ⟨group, groupCast, groupVal⟩ := usize_to_u64 number
      have pos : word.val = index.val % 4096 := by
        rw [wordVal, positionVal, show (4096#usize).val = 4096 by scalar_tac]
      have groupIndex : group.val = index.val / 4096 := by
        rw [groupVal, numberVal, show (4096#usize).val = 4096 by scalar_tac]
      have inside : index.val < input.activation.val.length := by rw [placed.actSize]; exact live
      let y := input.activation.val[index.val]
      have acquired : Slice.index_usize input.activation index = ok y := slice_read _ _ inside
      have actValue : toExecFp y = Fp.ofGF (act (index.val / 4096) ((index.val % 4096 : Nat) : Int) : GF) :=
        placed.actWords index.val inside
      refine ⟨word, 134#u64, y, group, ?_, ?_⟩
      · simp only [lookup_tables.value_tuple, activation, liveNative, ↓reduceIte, remainder, casted, acquired,
          divided, groupCast, bind_ok]
      · simp [tabTupEU1, activation, live, pos, groupIndex, actValue]
    · have outside : ¬ index < entries := by change ¬ index.val < entries.val; rwa [rowCount]
      refine ⟨2048#u64, 134#u64, field.Fp.ZERO, 0#u64, ?_, ?_⟩
      · simp only [lookup_tables.value_tuple, activation, outside, ↓reduceIte]
      · simp [tabTupEU1, activation, live, zero_model, placed.actCenter 0 placed.groupsNonzero]
  have isRange : 3 ≤ table.val := by omega
  have three : (3#usize).val = 3 := by scalar_tac
  obtain ⟨range, shifted, rangeVal, _⟩ :=
    spec_success (UScalar.sub_spec (x := table) (y := 3#usize) (by simpa only [three] using isRange))
  rw [three] at rangeVal
  have inside : range.val < 13 := by omega
  obtain ⟨⟨width, support, base⟩, read, view⟩ := native_range_descriptor range inside
  have widthVal : width.val = (rangeDescriptor range.val).1 := congrArg Prod.fst view
  have supportVal : support.val = (rangeDescriptor range.val).2.1 := congrArg (fun t => t.2.1) view
  have baseVal : base.val = (rangeDescriptor range.val).2.2 := congrArg (fun t => t.2.2) view
  obtain ⟨widthBound, supportPositive, supportBound, baseBound⟩ := range_descriptor_bounds range.val inside
  obtain ⟨residue, remainder, residueVal⟩ := native_mod index support (by rw [supportVal]; omega)
  obtain ⟨word, casted, wordVal⟩ := usize_to_u64 residue
  have residueSmall : word.val < support.val := by rw [wordVal, residueVal]; exact Nat.mod_lt _ (by omega)
  have maxWord : 65536 ≤ UScalar.max .U64 := by scalar_tac
  obtain ⟨x, xRun, xVal⟩ := spec_success (UScalar.add_spec (x := base) (y := word) (by omega))
  have tagBase : (200#u64).val = 200 := by scalar_tac
  obtain ⟨tag, tagRun, tagVal⟩ := spec_success (UScalar.add_spec (x := 200#u64) (y := width) (by omega))
  have xValue : x.val = (rangeDescriptor (table.val - 3)).2.2 + index.val % (rangeDescriptor (table.val - 3)).2.1 := by
    rw [xVal, wordVal, residueVal, baseVal, supportVal, rangeVal]
  have tagValue : tag.val = 200 + (rangeDescriptor (table.val - 3)).1 := by
    rw [tagVal, tagBase, widthVal, rangeVal]
  refine ⟨x, tag, field.Fp.ZERO, 0#u64, ?_, ?_⟩
  · unfold lookup_tables.value_tuple
    split
    · omega
    · omega
    · omega
    · simp only [shifted, read, bind_ok]
      change (do
        let residue ← index % support
        let word ← lift (UScalar.cast .U64 residue)
        let x ← base + word
        let tag ← 200#u64 + width
        ok (x, tag, field.Fp.ZERO, 0#u64)) = _
      simp only [remainder, casted, xRun, tagRun, bind_tc_ok]
  · have notByte : (ZK60.Exec.Block.DefW16.subW ZK60.Exec.Block.Join.W16U1.c0).getD (table.val - 3) 0 ≠ 8 := by
      have known : ∀ j : Fin 13,
        (ZK60.Exec.Block.DefW16.subW ZK60.Exec.Block.Join.W16U1.c0).getD j.val 0 ≠ 8 := by decide +kernel
      exact known ⟨table.val - 3, by omega⟩
    have tagWidth : ((ZK60.Exec.Block.DefW16.subW ZK60.Exec.Block.Join.W16U1.c0)[table.val - 3]?).getD 0 ≠ 8 :=
      by simpa only [List.getD_eq_getElem?_getD] using notByte
    simp [tabTupEU1, byte, exponential, activation, rangeDescriptor, xValue, tagValue, zero_model,
      ZK60.Circuit.tagW, tagWidth]

theorem native_lookup_entry (input : lookup_tables.LookupInputs) (entries table index : Usize) (beta2 : field.Fp2)
    (exp : Int → Int) (act : Nat → Int → Int) (placed : LookupRowsPlaced input exp act)
    (rowCount : entries.val = input.groups.val * 4096)
    (tableFits : table.val < 25) (indexFits : index.val < 16384)
    (square : toWord beta2 = (toWord input.beta).mul (toWord input.beta)) :
    lookup_tables.lookup_entry input entries table index beta2 =
      ok (fromWord (lookupEntryModel exp act input.groups.val table.val index.val
        (toWord input.beta) (toWord input.gamma))) := by
  have sixteen : (16#usize).val = 16 := by scalar_tac
  by_cases gate : 16 ≤ table.val
  · have nativeGate : 16#usize ≤ table := by change (16#usize).val ≤ table.val; rwa [sixteen]
    obtain ⟨bound, ran, boundVal⟩ := native_lookup_bound entries table input.groups.val rowCount gate tableFits
    have notValue : ¬ table.val < 16 := by omega
    have active : index < bound ↔ index.val < lookupGateBound input.groups.val table.val := by
      change index.val < bound.val ↔ _
      rw [boundVal]
    have oneWord : fromWord Fp2.one = field.Fp2.ONE := word_one ▸ fromWord_toWord field.Fp2.ONE
    have zeroWord : fromWord Fp2.zero = field.Fp2.ZERO := by
      rw [field.Fp2.ZERO, field.Fp.ZERO]
      rfl
    simp only [lookup_tables.lookup_entry, nativeGate, ↓reduceIte, ran, bind_ok, lookupEntryModel,
      notValue, gate_model_bound _ _ _ gate tableFits indexFits, wordGF_ite_one_zero, active]
    split
    · rw [oneWord]
    · rw [zeroWord]
  · have isValue : table.val < 16 := by omega
    have nativeValue : ¬ 16#usize ≤ table := by change ¬ (16#usize).val ≤ table.val; rwa [sixteen]
    obtain ⟨x, tag, y, group, ran, xView, tagView, yView, groupView⟩ :=
      native_lookup_tuple input entries table index exp act placed rowCount isValue
    simp only [lookup_tables.lookup_entry, nativeValue, ↓reduceIte, ran, bind_ok, lookupEntryModel, isValue]
    have run := native_lookup_compressed x tag y group input.beta beta2 input.gamma _ yView square
    rw [xView, tagView, groupView] at run
    let tuple := tabTupEU1 exp act input.groups.val table.val index.val
    have same : (⟨tuple.x, tuple.tag, tuple.y, tuple.z⟩ : Tup GF) = tuple := by cases tuple; rfl
    rw [show (⟨tuple.x, tuple.tag, tuple.y, tuple.z⟩ : Tup GF) =
      tabTupEU1 exp act input.groups.val table.val index.val from same] at run
    exact run

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.native_lookup_entry
