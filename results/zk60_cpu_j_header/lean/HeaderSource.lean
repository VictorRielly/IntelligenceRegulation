import SlotVerifyChallenge
import ZK60Formal.JBlockVerify

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.Header

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr)
open ZK60.Exec.Block (absorbRoot labA labM labH labRows labLogCols)
open ZK60.J.Blk (SrcShape absorbSource labDataRows labCodeLog labPads)
open D102.TranscriptBridge (toExecBytes u64_to_le_bytes_eq)

def shapeOf (s : header.SourceShape) : SrcShape :=
  ⟨s.lanes.val, s.width_log.val, s.data_rows.val, s.code_log.val, s.pads.val⟩

theorem u64_word (value : U64) : UInt64.ofBitVec value.bv = UInt64.ofNat value.val := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_ofBitVec, UInt64.toNat_ofNat']
  exact (Nat.mod_eq_of_lt value.bv.isLt).symm

theorem absorb_small {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript) (label data : Slice U8)
    (labelBound : label.length ≤ 20) (dataBound : data.length ≤ 32) :
    Transcript.absorb step t hash label data =
      ok (nativeTr ((modelTr t).absorb H (toExecBytes label.val) (toExecBytes data.val))) := by
  apply absorb_refines step hash H agrees t label data
  have bound : 100 ≤ Usize.max := by scalar_tac
  omega

theorem word_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript) (label : Slice U8) (value : U64)
    (labelBound : label.length ≤ 20) :
    header.word step hash t label value =
      ok (nativeTr ((modelTr t).absorbU64 H (toExecBytes label.val) (UInt64.ofNat value.val))) := by
  have size : (core.num.U64.to_le_bytes value).to_slice.length ≤ 32 := by simp
  have ran := absorb_small step hash H agrees t label (core.num.U64.to_le_bytes value).to_slice labelBound size
  simpa [header.word, lift, bind_ok, Array.val_to_slice, u64_to_le_bytes_eq, u64_word, Tr.absorbU64] using ran

theorem source_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (isH : Bool) (root : Array U8 32#usize) (shape : header.SourceShape) :
    header.source step hash t isH root shape =
      ok (nativeTr (absorbSource H (modelTr t) (if isH then labH else labA) (toExecDig root) (shapeOf shape))) := by
  cases isH <;>
    simp (disch := scalar_tac) only [header.source, Bool.false_eq_true, ite_false, ite_true, lift, bind_ok,
      absorb_small step hash H agrees, word_refines step hash H agrees, modelTr_nativeTr]
  all_goals
    simp [absorbSource, absorbRoot, shapeOf, labA, labH, labRows, labLogCols, labDataRows, labCodeLog, labPads,
      D102.TranscriptBridge.toExecDig_toList, toExecBytes, Array.val_to_slice, Tr.absorbU64]

@[simp] theorem source_counter (H : HIn → Dig) (t : Tr) (label : List UInt8) (root : Dig) (shape : SrcShape) :
    (absorbSource H t label root shape).counter = t.counter := rfl

end SlotVerify.Header

#print axioms SlotVerify.Header.word_refines
#print axioms SlotVerify.Header.source_refines
