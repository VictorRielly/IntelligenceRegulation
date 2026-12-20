import TowerWireCompose
import TowerWireViews
import TowerWireIndex

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open D102.FieldBridge (toExecFp)
open ZK60.B6b.TowerExec

abbrev wordReader := tower_read.WordReader.Insts.Slot_ir_evalTower_readReaderFp
abbrev extReader := tower_read.ExtReader.Insts.Slot_ir_evalTower_readReaderFp2
abbrev digestReader := tower_read.DigestReader.Insts.Slot_ir_evalTower_readReaderArrayU832
abbrev pairReader := tower_read.PairReader.Insts.Slot_ir_evalTower_readReaderPairFp2Fp2
abbrev indexReader := tower_read.IndexReader.Insts.Slot_ir_evalTower_readReaderUsize

theorem fp_view (value : U64) : toExecFp value = ⟨UInt64.ofNat value.val⟩ := by
  apply congrArg ZK60.Exec.Fp.mk
  apply UInt64.toNat_inj.mp
  change value.val = value.val % 2^64
  exact (Nat.mod_eq_of_lt (by scalar_tac)).symm

theorem word_refines : ReaderRefines (wordReader.read ()) toExecFp rdWord := by
  intro wire
  have modulus : field.P.val = ZK60.Exec.P64.toNat := by rw [field.P]; rfl
  obtain ⟨out, ran, same⟩ := u64_refines wire
  cases out with
  | Err reason =>
    refine ⟨.Err reason, ?_, ?_⟩
    · simp only [wordReader, tower_read.WordReader.Insts.Slot_ir_evalTower_readReaderFp.read,
        ran, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · rw [rdWord, ← same]
      rfl
  | Ok pair =>
    rcases pair with ⟨value, rest⟩
    by_cases outside : value >= field.P
    · have bad : ¬ value.val < ZK60.Exec.P64.toNat := by
        rw [← modulus]
        change field.P.val ≤ value.val at outside
        omega
      refine ⟨.Err .Noncanonical, ?_, ?_⟩
      · simp only [wordReader, tower_read.WordReader.Insts.Slot_ir_evalTower_readReaderFp.read,
          ran, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair,
          outside, ↓reduceIte]
      · rw [rdWord, ← same]
        simp only [readView, observe, bad, ↓reduceIte]
    · have good : value.val < ZK60.Exec.P64.toNat := by
        rw [← modulus]
        change ¬ field.P.val ≤ value.val at outside
        omega
      refine ⟨.Ok (value, rest), ?_, ?_⟩
      · simp only [wordReader, tower_read.WordReader.Insts.Slot_ir_evalTower_readReaderFp.read,
          ran, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair,
          outside, ↓reduceIte]
      · rw [rdWord, ← same]
        simp only [readView, observe, good, ↓reduceIte, fp_view]

theorem digest_reader_refines : ReaderRefines (digestReader.read ()) toExecDig rdDig :=
  digest_refines

theorem index_reader_refines (shape : tower_read.Columns) (supported : shape.depth.val ≤ 30) :
    ReaderRefines (indexReader.read ⟨shape.depth⟩) UScalar.val (rdIndex (colsOf shape)) :=
  fun wire => index_refines wire shape.depth supported shape.count.val shape.rows.val

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.fp_view
#print axioms SlotVerify.TowerWire.word_refines
#print axioms SlotVerify.TowerWire.digest_reader_refines
#print axioms SlotVerify.TowerWire.index_reader_refines
