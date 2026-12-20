import FrontierReadNative
import ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierRead

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec ZK60.Exec.Block
open D102.TranscriptBridge (toExecBytes toExecBytes_length toExecDig_toList)
open private nativeTake nativeDig from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

def message : frontier_read.Refusal → String
  | .Geometry => "unsupported tree geometry"
  | .ColumnTooLarge => "column too large"
  | .OpeningTooLarge => "opening too large"
  | .Truncated => "truncated column opening"
  | .WireTruncated => "private block wire: truncated frame"
  | .Noncanonical => "noncanonical column word"
  | .PayloadExtent => "invalid column payload extent"
  | .Position => "index outside committed domain"
  | .MissingNode => "missing frontier node"
  | .MissingColumn => "missing compact column"
  | .RootOrExtent => "compact proof extent or commitment root differs"

def observe {A B : Type} (f : A → B) : core.result.Result A frontier_read.Refusal → Except String B
  | .Ok value => .ok (f value)
  | .Err error => .error (message error)

theorem nativeTake_eq (n : Nat) (wire : List UInt8) :
    nativeTake n wire = if n ≤ wire.length then .ok (wire.take n, wire.drop n)
      else .error "truncated column opening" := by
  by_cases enough : n ≤ wire.length
  · simp [nativeTake, rdBytes, List.length_take, enough]
  · have short : min n wire.length ≠ n := by omega
    simp [nativeTake, rdBytes, List.length_take, short, enough]

theorem take_refines (wire : Slice U8) (len : Usize) :
    ∃ out, frontier_read.take wire len = ok out ∧
      observe (fun p => (toExecBytes p.1.val, toExecBytes p.2.val)) out =
        nativeTake len.val (toExecBytes wire.val) := by
  by_cases enough : len.val ≤ wire.length
  · obtain ⟨head, rest, ran, headValues, restValues, _⟩ := take_success wire len enough
    refine ⟨.Ok (head, rest), ran, ?_⟩
    have enoughModel : len.val ≤ (toExecBytes wire.val).length := by
      simpa only [toExecBytes_length] using enough
    rw [nativeTake_eq, ite_eq_left enoughModel]
    simp only [observe, headValues, restValues,
      toExecBytes, List.map_take, List.map_drop]
  · refine ⟨.Err .Truncated, take_refused wire len (by omega), ?_⟩
    have short : ¬ len.val ≤ (toExecBytes wire.val).length := by
      simpa only [toExecBytes_length] using enough
    simp only [observe, message, nativeTake_eq, short, ↓reduceIte]

theorem digOf_toExecDig (value : Array U8 32#usize) :
    digOf? (toExecDig value).toList = some (toExecDig value) := by
  have size : (toExecDig value).toList.length = 32 := (toExecDig value).property
  rw [digOf?, dite_eq_left size]
  apply congrArg some
  apply Subtype.ext
  simp [List.Vector.toList]

theorem digest_refines (wire : Slice U8) :
    ∃ out, frontier_read.digest wire = ok out ∧
      observe (fun p => (toExecDig p.1, toExecBytes p.2.val)) out =
        nativeDig (toExecBytes wire.val) := by
  by_cases enough : 32 ≤ wire.length
  · obtain ⟨value, rest, ran, values, restValues⟩ := digest_success wire enough
    refine ⟨.Ok (value, rest), ran, ?_⟩
    have enoughModel : 32 ≤ (toExecBytes wire.val).length := by
      simpa only [toExecBytes_length] using enough
    have taken : nativeTake 32 (toExecBytes wire.val) =
        .ok ((toExecDig value).toList, toExecBytes rest.val) := by
      rw [nativeTake_eq, ite_eq_left enoughModel]
      simp only [toExecDig_toList,
        values, restValues, toExecBytes, List.map_take, List.map_drop]
    simp only [nativeDig, Rd.bnd, taken, digOf_toExecDig, Rd.ret, observe]
  · refine ⟨.Err .Truncated, digest_refused wire (by omega), ?_⟩
    have short : ¬ 32 ≤ (toExecBytes wire.val).length := by
      simpa only [toExecBytes_length] using enough
    simp only [nativeDig, Rd.bnd, nativeTake_eq, short, ↓reduceIte, observe, message]

end SlotVerify.FrontierRead

#print axioms SlotVerify.FrontierRead.nativeTake_eq
#print axioms SlotVerify.FrontierRead.take_refines
#print axioms SlotVerify.FrontierRead.digOf_toExecDig
#print axioms SlotVerify.FrontierRead.digest_refines
