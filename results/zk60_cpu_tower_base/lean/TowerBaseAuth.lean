import TowerBaseModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open CpuMerkleAuthenticate (RustDigest modelOutcome)
open D102.FieldBridge (toExecFp)
open ZK60.Exec (HIn Dig MTag P64)
open ZK60.B6b.TowerExec (Shp Role)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 authenticateR)
open private CpuMerkleAuthenticate.model_success from CpuMerkleAuthenticateBridge

theorem canonical_words_same (words : Slice field.Fp) :
    base_check.canonical_words words = cpu_merkle_authenticate.all_canonical words := by
  simp only [base_check.canonical_words, cpu_merkle_authenticate.all_canonical,
    base_check.canonical_words_loop, cpu_merkle_authenticate.all_canonical_loop,
    base_check.canonical_words_loop.body, cpu_merkle_authenticate.all_canonical_loop.body,
    field.P, cpu_merkle_authenticate.MODULUS]

def fromAuthResult : core.result.Result Unit cpu_merkle_authenticate.Rejection →
    core.result.Result Unit base_check.Refusal
  | .Ok () => .Ok ()
  | .Err .Geometry => .Err .Geometry
  | .Err .NonCanonical => .Err .NonCanonical
  | .Err .Authentication => .Err .Authentication

@[simp] theorem fromAuthResult_ok (r : core.result.Result Unit cpu_merkle_authenticate.Rejection) :
    fromAuthResult r = .Ok () ↔ r = .Ok () := by
  cases r with
  | Ok value => cases value; simp [fromAuthResult]
  | Err reason => cases reason <;> simp [fromAuthResult]

private theorem count_eq {A : Type} (v : alloc.vec.Vec A) (n : Usize) :
    v.len = n ↔ v.length = n.val := by
  constructor
  · intro same; exact congrArg UScalar.val same
  · intro same; exact UScalar.eq_of_val_eq same

theorem authenticate_pair_result {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tag : MTag)
    (keys : base_check.Keys) (leaf : tag.leaf = some (toExecDig keys.leaf))
    (node : tag.node = keys.node.map toExecDig) (domain depth : Usize)
    (root : RustDigest) (position : Usize) (column : base_check.Column) :
    base_check.authenticate_pair step hash keys domain depth root position column =
      ok (fromAuthResult (modelOutcome H tag domain.val 2 depth.val (toExecDig root)
        position.val (columnOf column))) := by
  have wordCount := count_eq column.words 2#usize
  have pathCount := count_eq column.path depth
  by_cases outside : domain.val ≤ position.val
  · simp [base_check.authenticate_pair, modelOutcome, columnOf, outside, fromAuthResult]
  by_cases words : column.words.length = 2
  · by_cases path : column.path.length = depth.val
    · have fit : 32 + 8 * column.words.deref.length ≤ Usize.max := by
        have size : column.words.deref.length = 2 := by
          simpa only [Slice.length, MaskDirect.deref_values] using words
        rw [size]
        scalar_tac
      have pathRun := MaskColumns.path_rejected_refines step hash H agrees tag
        (some keys.leaf) keys.node leaf node root position column.words.deref column.salt
        column.path.deref fit
      have canonicalRun : base_check.canonical_words column.words.deref =
          ok ((column.words.val.map toExecFp).all (fun w => decide (w.v.toNat < P64.toNat))) := by
        rw [canonical_words_same, CpuMerkleAuthenticate.canonical_refines, MaskDirect.deref_values]
        rfl
      have pathExact : mask_path.rejected step hash (some keys.leaf) keys.node root position
          column.words.deref column.salt column.path.deref =
          ok (!(ZK60.Exec.verifyPath H tag (toExecDig root) position.val
            (ZK60.Exec.saltedColLeaf H tag (toExecDig column.salt) (column.words.val.map toExecFp))
            (column.path.val.map toExecDig))) := by
        simpa only [MaskDirect.deref_values] using pathRun
      cases valid : (column.words.val.map toExecFp).all (fun w => decide (w.v.toNat < P64.toNat)) with
      | false =>
        simp [base_check.authenticate_pair, modelOutcome, columnOf, outside,
          wordCount, pathCount, words, path, canonicalRun, valid, fromAuthResult]
      | true =>
        cases checked : ZK60.Exec.verifyPath H tag (toExecDig root) position.val
          (ZK60.Exec.saltedColLeaf H tag (toExecDig column.salt) (column.words.val.map toExecFp))
          (column.path.val.map toExecDig) <;>
          simp [base_check.authenticate_pair, modelOutcome, columnOf, outside,
            wordCount, pathCount, words, path, canonicalRun, pathExact, valid, checked, leaf, fromAuthResult]
    · simp [base_check.authenticate_pair, modelOutcome, columnOf, outside,
        wordCount, pathCount, words, path, fromAuthResult]
  · simp [base_check.authenticate_pair, modelOutcome, columnOf, outside,
      wordCount, words, fromAuthResult]

theorem authenticate_pair_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tags : Role → MTag) (shape : Shp)
    (keys : base_check.Keys) (leaf : (tags shape.role).leaf = some (toExecDig keys.leaf))
    (node : (tags shape.role).node = keys.node.map toExecDig) (domain depth : Usize)
    (dom : domain.val = shape.domain) (lanes : shape.lanes = 2) (log : depth.val = shape.codeLog)
    (root : RustDigest) (position : Usize) (column : base_check.Column) : ∃ out,
      base_check.authenticate_pair step hash keys domain depth root position column = ok out ∧
      (out = .Ok () ↔ authenticateR lrV2 H tags shape (toExecDig root) position.val
        (columnOf column) = true) := by
  refine ⟨fromAuthResult (modelOutcome H (tags shape.role) domain.val 2 depth.val (toExecDig root)
    position.val (columnOf column)),
    authenticate_pair_result step hash H agrees _ keys leaf node domain depth root position column, ?_⟩
  rw [fromAuthResult_ok, dom, ← lanes, log, TowerAuthentication.authenticateR_v2]
  exact CpuMerkleAuthenticate.model_success H tags shape (toExecDig root) position.val
    (columnOf column) (toExecDig keys.leaf) leaf

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.canonical_words_same
#print axioms SlotVerify.TowerBase.authenticate_pair_result
#print axioms SlotVerify.TowerBase.authenticate_pair_refines
