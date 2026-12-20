import TowerPositionPlan
import TowerOldLoop

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

namespace TowerFold

open ZK60.Exec (Dig HIn Tr MTag Fp2)
open ZK60.B6b.TowerExec (FirstGeo FoldP Role OldCol advance foldRounds)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 oldColsR authenticateR)

private theorem fold_points (H : HIn → Dig) (rs : List (Fp2 × Fp2)) (point : List Fp2)
    (target : Fp2) (t : Tr) (coeff : List Fp2) (result : List Fp2 × Fp2 × Tr × List Fp2)
    (ran : foldRounds H rs point target t coeff = some result) :
    result.1.length = point.length + rs.length := by
  induction rs generalizing point target t coeff result with
  | nil =>
    simp only [foldRounds, Option.some.injEq] at ran
    rw [← ran]
    simp
  | cons round rest ih =>
    rw [foldRounds] at ran
    cases executed : advance H round target t with
    | none => simp [executed] at ran
    | some vals =>
      obtain ⟨x, next, after⟩ := vals
      rw [executed] at ran
      have restSize := ih (point ++ [x]) next after (ZK60.B6b.TowerExec.shrink coeff x) result ran
      simp [restSize, Nat.add_assoc, Nat.add_comm 1]

theorem first_scalar_point_count (H : HIn → Dig) (G : FirstGeo) (key parent aRoot hRoot : Dig)
    (allow : Bool) (target : Fp2) (p : FoldP) (eps finish : Fp2) (point : List Fp2) (ending : Tr)
    (ran : firstScalar H G key parent aRoot hRoot allow target p = some (eps, point, finish, ending)) :
    point.length = G.k := by
  simp only [firstScalar, Option.bind_eq_bind] at ran
  obtain ⟨_, lengthRan, rest⟩ := Option.bind_eq_some_iff.mp ran
  have length : p.rounds.length = G.k := by
    by_contra wrong
    simp [guard, wrong] at lengthRan
  obtain ⟨⟨epsilon, start, t⟩, _, foldRan⟩ := Option.bind_eq_some_iff.mp rest
  change (foldRounds H p.rounds [] start t []).bind _ = _ at foldRan
  obtain ⟨result, hResult, declared⟩ := Option.bind_eq_some_iff.mp foldRan
  have size := fold_points H p.rounds [] start t [] result hResult
  obtain ⟨folded, target', t', coeff⟩ := result
  have pointed : folded = point := congrArg (fun p : Fp2 × List Fp2 × Fp2 × Tr => p.2.1)
    (Option.some.inj declared)
  simpa only [pointed, List.length_nil, Nat.zero_add, length] using size

private theorem old_pair_position (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot : Dig) (point : List Fp2) (position : Nat) (column : OldCol) (out : Nat × Fp2 × Fp2)
    (checked : TowerColumn.readPairModel H tags G aRoot hRoot point position column = some out) :
    out.1 < G.a.domain := by
  simp only [TowerColumn.readPairModel, Option.bind_eq_bind] at checked
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, auth, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨pair, _, projected⟩ := Option.bind_eq_some_iff.mp rest
  have accepted : authenticateR lrV2 H tags G.a aRoot position column.a = true := by
    by_contra wrong
    simp [guard, wrong] at auth
  have wordPosition : position < G.a.domain := by
    rw [TowerAuthentication.authenticateR_v2] at accepted
    simp only [ZK60.Lib.SegmentRun.JHonest.ProverCommitSalted.authenticateSalted,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at accepted
    tauto
  have first : position = out.1 := congrArg Prod.fst (Option.some.inj projected)
  exact first ▸ wordPosition

theorem old_columns_positions (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot : Dig) (point : List Fp2) (positions : List Nat) (columns : List OldCol)
    (targets : List (Nat × Fp2 × Fp2))
    (checked : oldColsR lrV2 H tags G aRoot hRoot point positions columns = some targets) :
    ∀ target ∈ targets, target.1 < G.a.domain := by
  let read := fun x : Nat × OldCol => TowerColumn.readPairModel H tags G aRoot hRoot point x.1 x.2
  have run (pairs : List (Nat × OldCol)) (out : List (Nat × Fp2 × Fp2)) (accepted : pairs.mapM read = some out) :
      ∀ target ∈ out, target.1 < G.a.domain := by
    induction pairs generalizing out with
    | nil =>
      have empty : out = [] := (Option.some.inj accepted).symm
      simp [empty]
    | cons first rest ih =>
      rw [List.mapM_cons] at accepted
      cases firstResult : read first with
      | none => simp [firstResult, Option.bind_eq_bind] at accepted
      | some target =>
        cases done : rest.mapM read with
        | none => simp [firstResult, done, Option.bind_eq_bind] at accepted
        | some tail =>
          have exactOut : target :: tail = out := by
            simpa [firstResult, done, Option.bind_eq_bind] using accepted
          rw [← exactOut]
          intro item member
          rcases List.mem_cons.mp member with same | present
          · have position := old_pair_position H tags G aRoot hRoot point first.1 first.2 target firstResult
            exact same.symm ▸ position
          · exact ih tail done item present
  exact run (positions.zip columns) targets checked

#print axioms first_scalar_point_count
#print axioms old_columns_positions

end TowerFold
