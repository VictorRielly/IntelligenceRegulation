import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleExec
import ZK60Formal.Lib.SegmentRun.JHonest.ProverCommitSalted

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 110000

namespace TowerColumn

open ZK60.Exec (HIn Dig MTag Fp P64)
open ZK60.B6b.TowerExec (Role Shp Col)
open ZK60.Lib.SegmentRun.JHonest.ProverCommitSalted (authenticateSalted)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (authenticateR lrV2)

/-- Accepted authentication supplies the exact word count and canonical word representation. -/
theorem authenticated_words (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig)
    (pos : Nat) (c : Col) (accepted : authenticateR lrV2 H tags s root pos c = true) :
    c.words.length = s.lanes ∧ ∀ w ∈ c.words, w.Canon := by
  change authenticateSalted H tags s root pos c = true at accepted
  simp only [authenticateSalted, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at accepted
  refine ⟨accepted.1.1.1.2, fun word inside => ?_⟩
  have bound := accepted.1.2 word inside
  simpa only [Fp.Canon, ZK60.Exec.P64_toNat, ← Fp.gP_val] using bound

#print axioms authenticated_words

end TowerColumn
