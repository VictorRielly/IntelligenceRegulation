import HeaderDraws

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.Position

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes toExecBytes_append)
open D102.FieldBridge (uscalar_eq_of_bv)

/-- The two fixed slice writes cover exactly the original array. -/
private theorem list_setSlice_two_halves (l a0 a1 : List Std.U8)
    (hl : l.length = 32) (h0 : a0.length = 16) (h1 : a1.length = 16) :
    (l.setSlice! 0 a0).setSlice! 16 a1 = a0 ++ a1 := by
  apply List.ext_getElem?
  intro j
  have hlen0 : (l.setSlice! 0 a0).length = 32 := by simp [hl]
  by_cases hj16 : j < 32
  · by_cases hj8 : j < 16
    · rw [List.setSlice!_getElem?_prefix (l.setSlice! 0 a0) a1 16 j hj8]
      rw [List.setSlice!_getElem?_middle l a0 0 j ⟨Nat.zero_le j, by omega, by omega⟩]
      rw [List.getElem?_append_left (by omega)]
      simp
    · rw [List.setSlice!_getElem?_middle (l.setSlice! 0 a0) a1 16 j ⟨by omega, by omega, by omega⟩]
      rw [List.getElem?_append_right (by omega)]
      simp [h0]
  · rw [List.getElem?_eq_none (by simp [hlen0]; omega),
        List.getElem?_eq_none (by simp [h0, h1]; omega)]

private theorem write_second (b1 : Array U8 32#usize) (a1 : Array U8 16#usize) :
    ∃ out, Std.bind (core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) b1 { start := 16#usize })
      (fun p => Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU8 p.1 a1.to_slice)
        (fun s5 => ok (p.2 s5))) = ok out ∧ out.val = b1.val.setSlice! 16 a1.val := by
  have h8 : (16#usize).val = 16 := by scalar_tac
  have hb32 : b1.val.length = 32 := by rw [b1.property]; scalar_tac
  have him1 :
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) b1 { start := 16#usize } =
      ok (b1.to_slice.drop 16#usize,
        fun s' => Array.from_slice b1 (Slice.from (b1.val.setSlice! 16 s'.val) (by simp; scalar_tac))) := by
    simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, Array.val_to_slice]
    have hcond : 16 ≤ b1.to_slice.length := by
      simp only [Array.length_to_slice]; scalar_tac
    simp only [h8, hcond, ↓reduceIte, bind_tc_ok]
  have ha1_8 : a1.val.length = 16 := by rw [a1.property]; scalar_tac
  have hlen1 : (b1.to_slice.drop 16#usize).len = (Array.to_slice a1).len := by
    apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    have hl : (b1.to_slice.drop 16#usize).len.val = 16 := by
      simp [Slice.getElem!_val_drop, Array.val_to_slice, hb32, h8]
    have hr : (Array.to_slice a1).len.val = 16 := by
      simp [Array.val_to_slice, ha1_8]
    exact hl.trans hr.symm
  have hcp1 : core.slice.Slice.copy_from_slice core.marker.CopyU8
      (b1.to_slice.drop 16#usize) (Array.to_slice a1) = ok (Array.to_slice a1) := by
    unfold core.slice.Slice.copy_from_slice
    simp only [hlen1, ↓reduceIte]
  set out : Array Std.U8 32#usize := Array.from_slice b1 (Slice.from (b1.val.setSlice! 16 a1.val) (by simp; scalar_tac))
  have hout_val : out.val = b1.val.setSlice! 16 a1.val := by
    have hlen : (Slice.from (b1.val.setSlice! 16 a1.val) (by simp; scalar_tac)).val.length = (32#usize).val := by
      simp [b1.property]
    simp only [out, Array.from_slice_val b1 _ hlen, Slice.from_val]
  refine ⟨out, ?_, hout_val⟩
  rw [him1, bind_ok]
  change Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU8 (b1.to_slice.drop 16#usize) a1.to_slice)
    (fun s5 => ok (Array.from_slice b1 (Slice.from (b1.val.setSlice! 16 s5.val) (by simp; scalar_tac)))) = ok out
  rw [hcp1, bind_ok]
  simp only [out, Array.val_to_slice]

theorem join_refines (a0 a1 : Array U8 16#usize) :
    ∃ out, position.join a0 a1 = ok out ∧ out.val = a0.val ++ a1.val := by
  set b : Array Std.U8 32#usize := Array.repeat 32#usize 0#u8
  have h8 : (16#usize).val = 16 := by scalar_tac
  have hb16 : b.val.length = 32 := by simp [b]
  have hslice_le : (b.val.slice 0 16).length ≤ Usize.max := by
    rw [List.slice]; simp [hb16]; scalar_tac
  have him0 :
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) b { «end» := 16#usize } =
      ok (Slice.from (b.val.slice 0 16) hslice_le,
        fun s' => Array.from_slice b (Slice.from (b.val.setSlice! 0 s'.val) (by simp; scalar_tac))) := by
    simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Array.val_to_slice]
    have hcond : 16 ≤ b.to_slice.length := by
      simp only [Array.length_to_slice]; scalar_tac
    simp only [h8, hcond, ↓reduceIte, bind_tc_ok]
  have ha08 : a0.val.length = 16 := by rw [a0.property]; scalar_tac
  have hlen0 : (Slice.from (b.val.slice 0 16) hslice_le).len = (Array.to_slice a0).len := by
    apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    have hl : (Slice.from (b.val.slice 0 16) hslice_le).len.val = 16 := by
      simp [List.slice, hb16]
    have hr : (Array.to_slice a0).len.val = 16 := by
      simp [Array.val_to_slice, ha08]
    exact hl.trans hr.symm
  have hcp0 : core.slice.Slice.copy_from_slice core.marker.CopyU8
      (Slice.from (b.val.slice 0 16) hslice_le) (Array.to_slice a0) = ok (Array.to_slice a0) := by
    unfold core.slice.Slice.copy_from_slice
    simp only [hlen0, ↓reduceIte]
  set b1 : Array Std.U8 32#usize := Array.from_slice b (Slice.from (b.val.setSlice! 0 a0.val) (by simp; scalar_tac))
  have hb1_val : b1.val = b.val.setSlice! 0 a0.val := by
    have hlen : (Slice.from (b.val.setSlice! 0 a0.val) (by simp; scalar_tac)).val.length = (32#usize).val := by
      simp [b]
    simp only [b1, Array.from_slice_val b _ hlen, Slice.from_val]
  have hb1_16 : b1.val.length = 32 := by rw [b1.property]; scalar_tac
  obtain ⟨out, tailRun, hout_val⟩ := write_second b1 a1
  have ha1_8 : a1.val.length = 16 := by rw [a1.property]; scalar_tac
  have hrun : position.join a0 a1 = ok out := by
    unfold position.join
    dsimp only
    rw [him0, bind_ok]
    simp only [bind_ok, lift]
    change Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU8
        (Slice.from (b.val.slice 0 16) hslice_le) a0.to_slice) (fun s2 =>
      Std.bind (core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8))
          (Array.from_slice b (Slice.from (b.val.setSlice! 0 s2.val) (by simp; scalar_tac)))
          { start := 16#usize }) (fun p =>
        Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU8 p.1 a1.to_slice)
          (fun s5 => ok (p.2 s5)))) = ok out
    have restore0 : Array.from_slice b (Slice.from (b.val.setSlice! 0 a0.to_slice.val) (by simp; scalar_tac)) = b1 := by
      simp only [b1, Array.val_to_slice]
    rw [hcp0, bind_ok, restore0]
    exact tailRun
  refine ⟨out, hrun, ?_⟩
  have hout_eq : out.val = a0.val ++ a1.val := by
    rw [hout_val, hb1_val]
    exact list_setSlice_two_halves b.val a0.val a1.val hb16 ha08 ha1_8
  exact hout_eq


theorem word_bytes (word : field.Fp2) :
    ∃ bytes, field.Fp2.to_bytes word = ok bytes ∧ toExecBytes bytes.val = (SlotIrEval.toWord word).toBytes := by
  rcases word with ⟨lo, hi⟩
  exact D102.TranscriptBridge.field_fp2_to_bytes_eq (⟨lo, hi⟩ : transcript_spike.field.Fp2)

theorem pack_refines (first second : field.Fp2) :
    ∃ out, position.pack first second = ok out ∧
      toExecBytes out.val = (SlotIrEval.toWord first).toBytes ++ (SlotIrEval.toWord second).toBytes := by
  obtain ⟨a, ar, av⟩ := word_bytes first
  obtain ⟨b, br, bv⟩ := word_bytes second
  obtain ⟨out, run, value⟩ := join_refines a b
  refine ⟨out, ?_, ?_⟩
  · simp only [position.pack, ar, br, bind_ok, run]
  · rw [value, toExecBytes_append, av, bv]

end SlotVerify.Position

#print axioms SlotVerify.Position.join_refines
#print axioms SlotVerify.Position.pack_refines
