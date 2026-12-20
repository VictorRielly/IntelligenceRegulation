import SlotIrEval.Funs
import TranscriptBridge

set_option autoImplicit false

namespace SlotVerify

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (HIn Dig Tr absorbMsg squeezeMsg le64)
open D102.TranscriptBridge (toExecBytes toExecDig_toList toExecBytes_append toExecBytes_length
  ofExecDig_toExecDig toExecDig_ofExecDig u64_to_le_bytes_eq)

abbrev ByteVec := alloc.vec.Vec Std.U8

/-- A hash call agrees on the exact optional key and byte string. -/
def HashAgrees {Backend : Type} (impl : StepHash Backend) (hash : Backend) (H : HIn → Dig) : Prop :=
  ∀ key bytes, ∃ result, impl.digest hash key bytes = ok result ∧
    toExecDig result = H ⟨key.map toExecDig, toExecBytes bytes.val⟩

def modelTr (t : slot_ir_eval.Transcript) : Tr :=
  ⟨toExecDig t.state, UInt64.ofBitVec t.counter.bv, t.key.map toExecDig⟩

def nativeTr (t : Tr) : slot_ir_eval.Transcript :=
  ⟨ofExecDig t.state, ⟨t.counter.toBitVec⟩, t.key.map ofExecDig⟩

@[simp] theorem nativeTr_modelTr (t : slot_ir_eval.Transcript) : nativeTr (modelTr t) = t := by
  rcases t with ⟨state, counter, key⟩
  simp only [modelTr, nativeTr, ofExecDig_toExecDig, UInt64.toBitVec_ofBitVec, Option.map_map]
  have hctr : (⟨counter.bv⟩ : Std.U64) = counter := by cases counter; rfl
  rw [hctr]
  cases key <;> simp

@[simp] theorem modelTr_nativeTr (t : Tr) : modelTr (nativeTr t) = t := by
  rcases t with ⟨state, counter, key⟩
  simp only [modelTr, nativeTr, toExecDig_ofExecDig, Option.map_map]
  cases key <;> simp

theorem spec_success {α : Type _} {r : Result α} {post : α → Prop}
    (h : WP.spec r post) : ∃ value, r = ok value ∧ post value := by
  cases r <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

theorem extend_bytes (out : ByteVec) (bytes : Slice Std.U8)
    (fits : out.length + bytes.length ≤ Usize.max) :
    ∃ result, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out bytes = ok result ∧
      result.val = out.val ++ bytes.val := by
  obtain ⟨cloned, runClone, clonedVal, _⟩ := spec_success
    (List.clone_spec (clone := core.clone.CloneU8.clone) (l := bytes.val) (fun _ _ => rfl))
  let result := alloc.vec.Vec.from (out.val ++ bytes.val) (by simpa using fits)
  refine ⟨result, ?_, by simp [result]⟩
  simp only [alloc.vec.Vec.extend_from_slice, fits, ↓reduceDIte, runClone]
  simp [result, clonedVal]

private theorem usize_bits_le : UScalarTy.Usize.numBits ≤ UScalarTy.U64.numBits := by
  change System.Platform.numBits ≤ 64
  rcases System.Platform.numBits_eq with h | h <;> omega

private theorem cast_usize (x : Std.Usize) :
    UInt64.ofBitVec (UScalar.cast .U64 x).bv = UInt64.ofNat x.val := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofBitVec, UInt64.toNat_ofNat']
  have hcast : (UScalar.cast .U64 x).val = x.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .U64 x usize_bits_le
  have hlt : x.val < 2 ^ 64 := lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by omega) usize_bits_le)
  exact hcast.trans (Nat.mod_eq_of_lt hlt).symm

private theorem appended_length (out old : ByteVec) (suffix : Slice Std.U8)
    (h : out.val = old.val ++ suffix.val) : out.length = old.length + suffix.length := by
  exact (congrArg List.length h).trans List.length_append

theorem absorb_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : slot_ir_eval.Transcript)
    (label data : Slice Std.U8) (fits : 32 + 8 + label.length + 8 + data.length ≤ Usize.max) :
    slot_ir_eval.Transcript.absorb step t hash label data =
      ok (nativeTr ((modelTr t).absorb H (toExecBytes label.val) (toExecBytes data.val))) := by
  let empty := alloc.vec.Vec.new Std.U8
  let labelSize := core.num.U64.to_le_bytes (UScalar.cast .U64 (Slice.len label))
  let dataSize := core.num.U64.to_le_bytes (UScalar.cast .U64 (Slice.len data))
  have h0 : empty.length = 0 := rfl
  have hState : t.state.to_slice.length = 32 := Array.length_to_slice _
  have hLS : labelSize.to_slice.length = 8 := Array.length_to_slice _
  have hDS : dataSize.to_slice.length = 8 := Array.length_to_slice _
  obtain ⟨b0, r0, v0⟩ := extend_bytes empty t.state.to_slice (by omega)
  have h1 := appended_length b0 empty t.state.to_slice v0
  obtain ⟨b1, r1, v1⟩ := extend_bytes b0 labelSize.to_slice (by omega)
  have h2 := appended_length b1 b0 labelSize.to_slice v1
  obtain ⟨b2, r2, v2⟩ := extend_bytes b1 label (by omega)
  have h3 := appended_length b2 b1 label v2
  obtain ⟨b3, r3, v3⟩ := extend_bytes b2 dataSize.to_slice (by omega)
  have h4 := appended_length b3 b2 dataSize.to_slice v3
  obtain ⟨b4, r4, v4⟩ := extend_bytes b3 data (by omega)
  obtain ⟨digest, runHash, digestModel⟩ := agrees t.key (alloc.vec.Vec.deref b4)
  have hashMessage : toExecBytes (alloc.vec.Vec.deref b4).val =
      absorbMsg (toExecDig t.state) (toExecBytes label.val) (toExecBytes data.val) := by
    simp only [alloc.vec.Vec.deref, Slice.from_val, v4, v3, v2, v1, v0, empty, alloc.vec.Vec.new,
      alloc.vec.Vec.from_val, List.nil_append,
      Array.val_to_slice, toExecBytes_append, toExecBytes_length, absorbMsg, toExecDig_toList, List.append_assoc,
      labelSize, dataSize, u64_to_le_bytes_eq, cast_usize, Slice.len_val]
  rw [hashMessage] at digestModel
  have digestNative : digest = ofExecDig (H ⟨t.key.map toExecDig,
      absorbMsg (toExecDig t.state) (toExecBytes label.val) (toExecBytes data.val)⟩) := by
    rw [← digestModel, ofExecDig_toExecDig]
  unfold slot_ir_eval.Transcript.absorb
  simp only [lift, bind_ok]
  rw [r0, bind_ok, r1, bind_ok, r2, bind_ok, r3, bind_ok, r4, bind_ok, runHash, bind_ok]
  rw [digestNative]
  rcases t with ⟨state, counter, key⟩
  simp only [modelTr, nativeTr, Tr.absorb, UInt64.toBitVec_ofBitVec, Option.map_map]
  have hctr : (⟨counter.bv⟩ : Std.U64) = counter := by cases counter; rfl
  rw [hctr]
  cases key <;> simp

end SlotVerify

#print axioms SlotVerify.absorb_refines
