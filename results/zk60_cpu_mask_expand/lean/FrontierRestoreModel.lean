import FrontierInitialModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierRestore

open ZK60.Exec
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open FrontierInitial (RecordsSized)
open private Records Nodes readRestored node sibling from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem mapM_success_length {A B : Type} (f : A → Except String B) (xs : List A) (ys : List B)
    (accepted : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    have same : [] = ys := Except.ok.inj accepted
    subst ys
    rfl
  | cons a xs ih =>
    rw [List.mapM_cons] at accepted
    cases first : f a with
    | error e => simp [first, Bind.bind, Except.bind] at accepted
    | ok value =>
      simp only [first, Bind.bind, Except.bind] at accepted
      cases rest : xs.mapM f with
      | error e => simp [rest] at accepted
      | ok tail =>
        have same : value :: tail = ys := by
          simpa only [rest, pure, Except.pure, Except.ok.injEq] using accepted
        simp only [← same, List.length_cons, ih tail rest]

theorem mapM_flatten_sized {A B : Type} (f : A → Except String (List B)) (size : Nat)
    (each : ∀ a result, f a = .ok result → result.length = size)
    (xs : List A) (ys : List (List B)) (accepted : xs.mapM f = .ok ys) :
    ys.flatten.length = xs.length * size := by
  induction xs generalizing ys with
  | nil =>
    have same : [] = ys := Except.ok.inj accepted
    simp [← same]
  | cons a xs ih =>
    rw [List.mapM_cons] at accepted
    cases first : f a with
    | error e => simp [first, Bind.bind, Except.bind] at accepted
    | ok value =>
      simp only [first, Bind.bind, Except.bind] at accepted
      cases rest : xs.mapM f with
      | error e => simp [rest] at accepted
      | ok tail =>
        have same : value :: tail = ys := by
          simpa only [rest, pure, Except.pure, Except.ok.injEq] using accepted
        rw [← same]
        simp only [List.flatten_cons, List.length_append, each a value first,
          ih tail rest, List.length_cons, Nat.succ_mul]
        omega

theorem digest_flat_length (path : List Dig) :
    (path.flatMap (fun d => d.toList)).length = path.length * 32 := by
  induction path with
  | nil => rfl
  | cons digest path ih =>
    simp only [List.flatMap_cons, List.length_append, List.Vector.toList_length,
      ih, List.length_cons, Nat.succ_mul]
    omega

theorem restored_size (D : Columns) (records : Records) (tree : Nodes)
    (sized : RecordsSized (8 * D.rows + 32) records) (position : Nat) (bytes : List UInt8)
    (accepted : readRestored D records tree position = .ok bytes) :
    bytes.length = 8 + (8 * D.rows + 32) + 32 * D.depth := by
  unfold readRestored at accepted
  cases found : records.get? position with
  | none =>
    rw [found] at accepted
    cases accepted
  | some payload =>
    rw [found] at accepted
    simp only [Bind.bind, Except.bind] at accepted
    cases paths : (List.range D.depth).mapM (fun level => node tree level (sibling (position / 2^level))) with
    | error e => simp [paths] at accepted
    | ok path =>
      have count : path.length = D.depth := by
        simpa only [List.length_range] using mapM_success_length _ _ _ paths
      have payloadSize : payload.length = 8 * D.rows + 32 := sized position payload found
      have same : le64 (UInt64.ofNat position) ++ payload ++ path.flatMap (fun d => d.toList) = bytes := by
        simpa only [paths, pure, Except.pure, Except.ok.injEq, List.append_assoc] using accepted
      rw [← same]
      simp only [List.length_append, le64_length, payloadSize, digest_flat_length, count]
      omega

end SlotVerify.FrontierRestore

#print axioms SlotVerify.FrontierRestore.mapM_success_length
#print axioms SlotVerify.FrontierRestore.mapM_flatten_sized
#print axioms SlotVerify.FrontierRestore.digest_flat_length
#print axioms SlotVerify.FrontierRestore.restored_size
