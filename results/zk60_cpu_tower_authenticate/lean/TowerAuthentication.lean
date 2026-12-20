import CpuMerkleAuthenticateBridge
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleExec

set_option autoImplicit false
set_option Elab.async false

namespace TowerAuthentication

open Aeneas Aeneas.Std Result cpu_merkle_authenticate
open CpuMerkleAuthenticate (RustDigest HashAgrees modelOutcome modelColumn)
open ZK60.Exec (HIn Dig MTag)
open ZK60.B6b.TowerExec (Shp Col Role)
open ZK60.Lib.SegmentRun.JHonest.ProverCommitSalted (authenticateSalted)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 authenticateR)
open private CpuMerkleAuthenticate.slice_count_eq CpuMerkleAuthenticate.model_success from CpuMerkleAuthenticateBridge

theorem authenticateR_v2 (H : HIn → Dig) (tags : Role → MTag) (shape : Shp)
    (root : Dig) (position : Nat) (column : Col) :
    authenticateR lrV2 H tags shape root position column =
      authenticateSalted H tags shape root position column := rfl

/-- The actual word-count guard derives the payload bound from the expected lane count. -/
theorem authenticate_result {Backend : Type} (impl : MerkleHash Backend) (backend : Backend)
    (H : HIn → Dig) (agrees : HashAgrees impl backend H) (tag : MTag)
    (domain lanes depth : Usize) (leafKey nodeKey : Option RustDigest)
    (leaf : tag.leaf = leafKey.map toExecDig) (node : tag.node = nodeKey.map toExecDig)
    (laneRoom : 32 + 8 * lanes.val ≤ Usize.max)
    (root : RustDigest) (position : Usize) (words : Slice U64) (salt : RustDigest)
    (path : Slice RustDigest) :
    proposed_authenticate impl backend domain lanes depth leafKey nodeKey root position words salt path =
      ok (modelOutcome H tag domain.val lanes.val depth.val (toExecDig root) position.val
        (modelColumn words salt path)) := by
  by_cases size : words.length = lanes.val
  · exact CpuMerkleAuthenticate.proposed_authenticate_result agrees tag domain lanes depth leafKey nodeKey
      leaf node root position words salt path (by omega)
  · have different : Slice.len words ≠ lanes := by
      intro same
      exact size ((CpuMerkleAuthenticate.slice_count_eq words lanes).mp same)
    by_cases outside : domain.val ≤ position.val <;>
      simp [proposed_authenticate, modelOutcome, modelColumn, outside, different, size]

/-- The unchanged extracted authenticator implements the leaf-rule model used by all tower stages. -/
theorem authenticateR_refines {Backend : Type} (impl : MerkleHash Backend) (backend : Backend)
    (H : HIn → Dig) (agrees : HashAgrees impl backend H) (tags : Role → MTag) (shape : Shp)
    (domain lanes depth : Usize) (leafKey : RustDigest) (nodeKey : Option RustDigest)
    (dom : domain.val = shape.domain) (rows : lanes.val = shape.lanes) (log : depth.val = shape.codeLog)
    (leaf : (tags shape.role).leaf = some (toExecDig leafKey))
    (node : (tags shape.role).node = nodeKey.map toExecDig)
    (laneRoom : 32 + 8 * lanes.val ≤ Usize.max)
    (root : RustDigest) (position : Usize) (words : Slice U64) (salt : RustDigest)
    (path : Slice RustDigest) :
    ∃ result, proposed_authenticate impl backend domain lanes depth (some leafKey) nodeKey
        root position words salt path = ok result ∧
      (result = .Ok () ↔ authenticateR lrV2 H tags shape (toExecDig root) position.val
        (modelColumn words salt path) = true) := by
  refine ⟨modelOutcome H (tags shape.role) domain.val lanes.val depth.val (toExecDig root) position.val
      (modelColumn words salt path), ?_, ?_⟩
  · exact authenticate_result impl backend H agrees (tags shape.role) domain lanes depth (some leafKey)
      nodeKey leaf node laneRoom root position words salt path
  · rw [dom, rows, log, authenticateR_v2]
    exact CpuMerkleAuthenticate.model_success H tags shape (toExecDig root) position.val
      (modelColumn words salt path) (toExecDig leafKey) leaf

end TowerAuthentication

#print axioms TowerAuthentication.authenticateR_v2
#print axioms TowerAuthentication.authenticate_result
#print axioms TowerAuthentication.authenticateR_refines
