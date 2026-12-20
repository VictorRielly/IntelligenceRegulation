import TowerLaterPlanModel
import TowerFirstJoinFacts

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 155000

namespace TowerLater

open ZK60.Exec (Dig HIn Tr Fp2 ascii MTag)
open ZK60.B6b.TowerExec (Trans Batch LaterP Opened Role)
open ZK60.Lib.SegmentRun.JHonest.TowerWire (challengeIndices_length)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterColsR authenticateR)
open private TowerFold.length_mapM_success from TowerFirstJoinFacts

theorem later_schedule_sizes (H : HIn → Dig) (T : Trans) (root : Dig)
    (batch : Batch) (proof : LaterP) (sourceRows : T.src.rows ≤ 2 ^ T.src.rowVars)
    (eps target : Fp2) (point folded : List Fp2) (positions : List Nat) (ending : Tr)
    (ran : laterSchedule H T root batch proof = some (eps, point, target, folded, positions, ending)) :
    point.length = T.src.rowVars ∧ folded.length = T.src.width ∧ positions.length = T.src.checks := by
  rw [later_schedule_factor] at ran
  simp only [Option.bind_eq_bind] at ran
  obtain ⟨_, geom, ready⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨epsilon, start⟩, _, next⟩ := Option.bind_eq_some_iff.mp ready
  simp only [scheduleAfterDraw, Option.bind_eq_bind] at next
  obtain ⟨weights, padded, continued⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨fold, foldRun, sampled⟩ := Option.bind_eq_some_iff.mp continued
  obtain ⟨foldPoint, foldTarget, foldEnd, coefficients⟩ := fold
  have gates : laterGeometry T batch proof := by
    by_contra fail
    simp [guard, fail] at geom
  have validLength : batch.weights.length = T.src.rows * T.src.width := by
    by_contra fail
    simp [laterPreparedWeights, guard, fail] at padded
  have readPad : weights = ZK60.B6b.TowerExec.padded T.src batch.weights := by
    simpa [laterPreparedWeights, guard, validLength] using padded.symm
  have sizes := installed_folded_sizes H T.src proof.fold.rounds
    (proof.fold.maskSum.add (epsilon.mul batch.target)) start batch.weights
    (foldPoint, foldTarget, foldEnd, coefficients) gates.1 validLength sourceRows
    (by simpa only [readPad] using foldRun)
  rw [schedule_positions_factor] at sampled
  obtain ⟨⟨picked, t⟩, selected, equal⟩ := Option.map_eq_some_iff.mp sampled
  have posLen := challengeIndices_length H
    (foldEnd.absorb H (ascii "b6b-later-bind-next-before-old-positions") proof.nextRoot.toList)
    T.src.checks T.src.codeLog picked t selected
  cases equal
  exact ⟨sizes.1, sizes.2, posLen⟩

theorem later_columns_sizes (H : HIn → Dig) (tags : Role → MTag) (T : Trans)
    (root : Dig) (point : List Fp2) (positions : List Nat) (columns : List Opened)
    (targets : List (Nat × Fp2 × Fp2)) (sameLength : positions.length = columns.length)
    (ran : laterColsR lrV2 H tags T root point positions columns = some targets) :
    targets.length = positions.length ∧ ∀ g ∈ targets, g.1 < T.src.domain := by
  let read := fun x : Nat × Opened => laterColumnModel H tags T.src root point x.1 x.2
  have mapped : (positions.zip columns).mapM read = some targets := ran
  refine ⟨?_, ?_⟩
  · rw [TowerFold.length_mapM_success _ _ _ mapped, List.length_zip, sameLength, Nat.min_self]
  · have all (pairs : List (Nat × Opened)) (output : List (Nat × Fp2 × Fp2))
        (checked : pairs.mapM read = some output) : ∀ g ∈ output, g.1 < T.src.domain := by
      induction pairs generalizing output with
      | nil =>
        have empty : [] = output := Option.some.inj checked
        rw [← empty]
        simp
      | cons first tail ih =>
        rw [List.mapM_cons] at checked
        obtain ⟨head, headRan, rest⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨more, moreRan, joined⟩ := Option.bind_eq_some_iff.mp rest
        have position : head.1 = first.1 := by
          simp only [read, laterColumnModel, Option.bind_eq_bind] at headRan
          obtain ⟨_, _, alignment⟩ := Option.bind_eq_some_iff.mp headRan
          obtain ⟨_, _, authenticated⟩ := Option.bind_eq_some_iff.mp alignment
          obtain ⟨⟨x, u⟩, _, result⟩ := Option.bind_eq_some_iff.mp authenticated
          exact (congrArg Prod.fst (Option.some.inj result)).symm
        have inside : first.1 < T.src.domain := by
          simp only [read, laterColumnModel, Option.bind_eq_bind] at headRan
          obtain ⟨_, _, alignment⟩ := Option.bind_eq_some_iff.mp headRan
          obtain ⟨_, authentication, _⟩ := Option.bind_eq_some_iff.mp alignment
          have pass : authenticateR lrV2 H tags T.src root first.1 first.2.col = true := by
            by_contra fail
            simp [guard, fail] at authentication
          rw [TowerAuthentication.authenticateR_v2] at pass
          simp only [ZK60.Lib.SegmentRun.JHonest.ProverCommitSalted.authenticateSalted,
            Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at pass
          tauto
        rw [← Option.some.inj joined]
        intro g present
        rcases List.mem_cons.mp present with rfl | tailMember
        · exact position ▸ inside
        · exact ih more moreRan g tailMember
    exact all _ _ mapped

#print axioms later_schedule_sizes
#print axioms later_columns_sizes

end TowerLater
