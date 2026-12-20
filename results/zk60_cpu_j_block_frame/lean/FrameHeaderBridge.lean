import FrameHeaderNative
import FrameCursor
import TranscriptBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000

namespace JointFrame

open Aeneas Aeneas.Std Result wire_field_reader
open ZK60.Exec (Dig le64)
open ZK60.J.Blk (jMagic rdJHeader)
open D102.TranscriptBridge (toExecBytes u64_to_le_bytes_eq)
open private WireFieldReader.spec_success from WireFieldReaderBridge

abbrev HeaderField := Sigma (Array U8)

private def parsedField (field : HeaderField) (bytes : Slice U8) : Except String (Slice U8) :=
  match headerField bytes field.2 with
  | .Ok rest => .ok rest
  | .Err err => .error err

private def headerFields : List HeaderField → Slice U8 → Except String (Slice U8)
  | [], bytes => .ok bytes
  | field :: fields, bytes => (parsedField field bytes).bind (headerFields fields)

private theorem header_fields_ok (fields : List HeaderField) (bytes rest : Slice U8) :
    headerFields fields bytes = .ok rest ↔ bytes.val = (fields.flatMap (fun field => field.2.val)) ++ rest.val := by
  induction fields generalizing bytes with
  | nil =>
    change Except.ok bytes = .ok rest ↔ bytes.val = rest.val
    exact ⟨fun returned => congrArg Slice.val (Except.ok.inj returned), fun raw => congrArg Except.ok (Slice.ext bytes rest raw)⟩
  | cons field fields ih =>
    constructor
    · intro result
      unfold headerFields parsedField at result
      cases read : headerField bytes field.2 with
      | Err err => simp [read, Except.bind] at result
      | Ok next =>
        have restRead : headerFields fields next = .ok rest := by simpa [read, Except.bind] using result
        rw [(header_field_ok bytes next field.2).mp read, (ih _).mp restRead]
        simp [List.append_assoc]
    · intro expected
      have firstSize := Array.length_eq field.2
      let next := bytes.drop field.1
      have tail : next.val = (fields.flatMap (fun field => field.2.val)) ++ rest.val := by
        simp only [next, Slice.drop, Slice.from_val, expected, List.flatMap_cons, List.append_assoc]
        rw [← firstSize, List.drop_left]
      have parsed : headerField bytes field.2 = .Ok next :=
        (header_field_ok bytes next field.2).mpr (by simpa [tail, List.append_assoc] using expected)
      simpa [headerFields, parsedField, parsed, Except.bind] using (ih _).mpr tail

private def indexBytes (i : Usize) : Array U8 8#usize :=
  core.num.U64.to_le_bytes (UScalar.cast .U64 i)

private def jointFields (index : Usize) (binding start : Array U8 32#usize) : List HeaderField :=
  [⟨_, JOINT_MAGIC⟩, ⟨_, binding⟩, ⟨_, indexBytes 28#usize⟩, ⟨_, indexBytes index⟩, ⟨_, start⟩]

private def toRustResult {α : Type} : Except String α → core.result.Result α String
  | .ok value => .Ok value
  | .error err => .Err err

private theorem native_total : TOTAL = ok 28#usize := by
  rw [TOTAL, BLOCKS]
  obtain ⟨sum, ran, value⟩ := WireFieldReader.spec_success
    (Usize.add_spec (x := 26#usize) (y := 2#usize) (by scalar_tac))
  have exactSum : sum = 28#usize := UScalar.eq_of_val_eq (by rw [value]; scalar_tac)
  rw [exactSum] at ran
  exact ran

private theorem convert_stage_outside :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "joint classifier stage outside schedule") =
      ok "joint classifier stage outside schedule" := by
  have text : String.fromUTF8? (wireStrBytes (toStr "joint classifier stage outside schedule")) =
      some "joint classifier stage outside schedule" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, text]

def exactJointHeader (bytes : Slice U8) (index : Usize) (binding start : Array U8 32#usize) :
    Except String Unit :=
  if index ≥ 28#usize then .error "joint classifier stage outside schedule"
  else (headerFields (jointFields index binding start) bytes).map (fun _ => ())

theorem native_joint_header (bytes : Slice U8) (index : Usize) (binding start : Array U8 32#usize) :
    joint_header bytes index binding start = ok (toRustResult (exactJointHeader bytes index binding start)) := by
  by_cases outside : index ≥ 28#usize
  · simp only [joint_header, native_total, exactJointHeader, outside, bind_ok, ↓reduceIte, toRustResult]
    simp [core.convert.IntoFrom.into, convert_stage_outside]
  · simp only [joint_header, native_total, exactJointHeader, outside, ↓reduceIte, bind_ok, lift, native_take_header_field]
    simp only [jointFields, indexBytes, headerFields, parsedField]
    cases field0 : headerField bytes JOINT_MAGIC with
    | Err err => simp [native_take_header_field, field0, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Except.bind, Except.map, toRustResult]
    | Ok rest0 =>
      cases field1 : headerField rest0 binding with
      | Err err => simp [native_take_header_field, field0, field1, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Except.bind, Except.map, toRustResult]
      | Ok rest1 =>
        cases field2 : headerField rest1
            (core.num.U64.to_le_bytes (UScalar.cast .U64 28#usize)) with
        | Err err => simp [native_take_header_field, field0, field1, indexBytes, field2, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Except.bind, Except.map, toRustResult]
        | Ok rest2 =>
          cases field3 : headerField rest2 (core.num.U64.to_le_bytes (UScalar.cast .U64 index)) with
          | Err err => simp [native_take_header_field, field0, field1, indexBytes, field2, field3, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Except.bind, Except.map, toRustResult]
          | Ok rest3 =>
            cases field4 : headerField rest3 start <;> simp [native_take_header_field, field0, field1, indexBytes, field2, field3, field4,
              core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              Except.bind, Except.map, toRustResult]

private theorem index_word (index : Usize) :
    UInt64.ofBitVec (UScalar.cast .U64 index).bv = UInt64.ofNat index.val := by
  have width : UScalarTy.Usize.numBits ≤ UScalarTy.U64.numBits := by
    change System.Platform.numBits ≤ 64
    rcases System.Platform.numBits_eq with h | h <;> omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofBitVec, UInt64.toNat_ofNat']
  have cast : (UScalar.cast .U64 index).val = index.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .U64 index width
  have fits : index.val < 2 ^ 64 := lt_of_lt_of_le index.bv.isLt (Nat.pow_le_pow_right (by omega) width)
  exact cast.trans (Nat.mod_eq_of_lt fits).symm

private theorem header_fields_view (index : Usize) (binding start : Array U8 32#usize) :
    toExecBytes ((jointFields index binding start).flatMap (fun field => field.2.val)) =
      headerPrefix 28 index.val (frameDigest binding) (frameDigest start) := by
  have magic : toExecBytes JOINT_MAGIC.val = jMagic := by
    rw [JOINT_MAGIC]
    decide +kernel
  simp only [jointFields, List.flatMap_cons, List.flatMap_nil]
  simp only [show ∀ xs ys, toExecBytes (xs ++ ys) = toExecBytes xs ++ toExecBytes ys by simp [toExecBytes]]
  simp only [headerPrefix, magic, indexBytes, u64_to_le_bytes_eq, index_word, frameDigest,
    show (28#usize).val = 28 by scalar_tac, show toExecBytes [] = [] from rfl, List.append_nil]
  rfl

theorem joint_header_accepts (bytes : Slice U8) (index : Usize) (binding start : Array U8 32#usize) :
    joint_header bytes index binding start = ok (.Ok ()) ↔
      rdJHeader 28 index.val (frameDigest binding) (frameDigest start) (toExecBytes bytes.val) =
        .ok ((), (toExecBytes bytes.val).drop 88) := by
  rw [native_joint_header, header_read_iff]
  have indexBound : (28#usize).val = 28 := by scalar_tac
  have injectiveByte : Function.Injective (fun byte : U8 => UInt8.ofBitVec byte.bv) := by
    intro x y equal
    apply UScalar.eq_of_val_eq
    simpa only [UInt8.toNat_ofBitVec, UScalar.val] using congrArg UInt8.toNat equal
  have injective : Function.Injective toExecBytes := List.map_injective_iff.mpr injectiveByte
  let front := (jointFields index binding start).flatMap (fun field => field.2.val)
  have view : toExecBytes front = headerPrefix 28 index.val (frameDigest binding) (frameDigest start) :=
    header_fields_view index binding start
  constructor
  · intro read
    by_cases outside : index ≥ 28#usize
    · simp [exactJointHeader, outside, toRustResult] at read
    · have inside : index.val < 28 := by
        change ¬ (28#usize).val ≤ index.val at outside
        omega
      cases raw : headerFields (jointFields index binding start) bytes with
      | error err => simp [exactJointHeader, outside, raw, Except.map, toRustResult] at read
      | ok rest =>
        have full := (header_fields_ok _ bytes rest).mp raw
        refine ⟨inside, ?_⟩
        have mapped : toExecBytes bytes.val = toExecBytes front ++ toExecBytes rest.val := by
          simp [full, toExecBytes, front]
        rw [mapped, view]
        have hlen : (headerPrefix 28 index.val (frameDigest binding) (frameDigest start)).length = 88 :=
          headerPrefix_length ..
        simp only [← hlen, List.drop_left]
  · rintro ⟨inside, exactPrefix⟩
    have outside : ¬ index ≥ 28#usize := by
      change ¬ (28#usize).val ≤ index.val
      omega
    let rest := bytes.drop 88#usize
    have tail : toExecBytes rest.val = (toExecBytes bytes.val).drop 88 := by
      simp only [rest, Slice.drop, Slice.from_val, toExecBytes, List.map_drop, show (88#usize).val = 88 by scalar_tac]
    have full : bytes.val = front ++ rest.val := by
      apply injective
      rw [show toExecBytes (front ++ rest.val) = toExecBytes front ++ toExecBytes rest.val by
        simp [toExecBytes], view, tail]
      exact exactPrefix
    have parsed : headerFields (jointFields index binding start) bytes = .ok rest :=
      (header_fields_ok _ bytes rest).mpr full
    simp [exactJointHeader, outside, parsed, Except.map, toRustResult]

end JointFrame

#print axioms JointFrame.native_joint_header
#print axioms JointFrame.joint_header_accepts
