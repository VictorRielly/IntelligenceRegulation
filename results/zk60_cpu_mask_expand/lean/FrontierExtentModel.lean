import FrontierRestoreModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierRestore

open ZK60.Exec ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandR readInitialLevelR)
open ZK60.Lib.SegmentRun.JHonest.OutWire (jOutColumnsLimit)
open ZK60.ProtocolClassify (ex_bind_ok_iff)
open private Records Nodes rdPosition posNative_len rdManyNative_len sortedUnique
  readRestored readParentLevel node from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem expanded_size (H : HIn → Dig) (tag : MTag) (D : Columns)
    (root : Dig) (wire bytes : List UInt8)
    (accepted : expandR lrV2 H tag D root wire = .ok bytes) :
    bytes.length = D.count * (8 + (8 * D.rows + 32) + 32 * D.depth) := by
  unfold expandR at accepted
  obtain ⟨limit, _, accepted⟩ := (ex_bind_ok_iff _ _ _).mp accepted
  obtain ⟨⟨positions, rest⟩, readPositions, accepted⟩ := (ex_bind_ok_iff _ _ _).mp accepted
  dsimp only at accepted
  obtain ⟨⟨records, tree, afterInitial⟩, initialRun, accepted⟩ := (ex_bind_ok_iff _ _ _).mp accepted
  dsimp only at accepted
  obtain ⟨⟨selected, finalTree, ending⟩, _, accepted⟩ := (ex_bind_ok_iff _ _ _).mp accepted
  dsimp only at accepted
  obtain ⟨actual, _, accepted⟩ := (ex_bind_ok_iff _ _ _).mp accepted
  split at accepted
  · cases accepted
  · obtain ⟨restored, restoredRun, finalRun⟩ := (ex_bind_ok_iff _ _ _).mp accepted
    have finalEq : restored.flatten = bytes := Except.ok.inj finalRun
    have sized := FrontierInitial.initial_records_sized H tag D
      (sortedUnique positions) rest (records, tree, afterInitial) initialRun
    have count : positions.length = D.count :=
      (rdManyNative_len (rdPosition D) 8
        (fun _ _ _ ran => posNative_len D ran) D.count wire rest positions readPositions).1
    rw [← finalEq]
    rw [mapM_flatten_sized (readRestored D records finalTree)
      (8 + (8 * D.rows + 32) + 32 * D.depth)
      (fun position result ran => restored_size D records finalTree sized position result ran)
      positions restored restoredRun, count]

theorem limit_value (D : Columns) (limit : Nat)
    (accepted : jOutColumnsLimit D.count D.rows D.depth = .ok limit) :
    limit = D.count * (8 + (8 * D.rows + 32) + 32 * D.depth) := by
  unfold jOutColumnsLimit at accepted
  dsimp only at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · split at accepted
      · cases accepted
      · have same := Except.ok.inj accepted
        simpa only [Nat.mul_comm D.rows 8] using same.symm

theorem expanded_exact_limit (H : HIn → Dig) (tag : MTag) (D : Columns)
    (root : Dig) (wire bytes : List UInt8) (limit : Nat)
    (geometry : jOutColumnsLimit D.count D.rows D.depth = .ok limit)
    (accepted : expandR lrV2 H tag D root wire = .ok bytes) : bytes.length = limit := by
  rw [expanded_size H tag D root wire bytes accepted, limit_value D limit geometry]

end SlotVerify.FrontierRestore

#print axioms SlotVerify.FrontierRestore.expanded_size
#print axioms SlotVerify.FrontierRestore.limit_value
#print axioms SlotVerify.FrontierRestore.expanded_exact_limit
