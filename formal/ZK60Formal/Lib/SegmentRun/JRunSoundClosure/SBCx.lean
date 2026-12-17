/-
Profile J v2 (D109), lane J7b: **evidence for FINDING J7b-cen4** (the first rung's child statement `JFirst.childX`
is `none` on a header with no squeeze after the bind window).

`JFirst.childX hdr` is `some` only when the bind's reader `cRd J.R₁ J.W (hdr.drop J.a₁)` has completed its one round,
and the scheduled reader completes a round only on a squeeze (an absorb only sets the pending message). The joint
tower chain (the child from `Tr.newTagged (ascii jointOpening) kJ`) has no squeeze before the first rung's `eps`: its
eight child absorbs (`jointChildOps`) and `firstJointR`'s fold-target and mask-sum absorbs. The joint bind's draws
are made on the OUTER transcript (`bindJoint`'s `drawFields`). `LaterChainFacts.hrd` reads the first rung's rounds
from `J.a₂` with `eps`'s digest in round 0, so the header `τ.take J.a₂` holds only absorbs, and
`LaterChainFacts.hcx : J.childX (τ.take J.a₂) = some xθ` fails for EVERY `JFirst` `J` on that chain.

* `cRd_absorbs`: on absorbs only, the reader reads no round (it ends at `none` or at `some ([], _, _)`);
* **`childX_none_of_absorbs`**: `J.childX hdr = none` when every entry of `hdr.drop J.a₁` is an absorb;
* `childX_none_of_allAbs`: the same when every entry of `hdr` is an absorb;
* `jointChildOps_absorbs`: the eight child operations are absorbs.

No premise carries a conclusion. No probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a one-round reader with a message reads no round on the message alone,
and reads the round once a squeeze follows (failure control).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBCx

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower

/-! ## 1. The scheduled reader on absorbs reads no round -/

section Rd

variable {D : Type}

/-- **On absorbs only, the reader reads no round.** -/
theorem cRd_absorbs (R : Rounds) (W : UInt64 → ℕ) :
    ∀ (es : List (TItem × D)) (pm : Option (List UInt8)) (ds : List D), (∀ e ∈ es, ∃ l x, e.1 = .absorb l x) →
      es.foldl (cRdStep R W) (some ([], pm, ds)) = none
        ∨ ∃ pm' ds', es.foldl (cRdStep R W) (some ([], pm, ds)) = some ([], pm', ds')
  | [], pm, ds, _ => Or.inr ⟨pm, ds, rfl⟩
  | (it, dg) :: es, pm, ds, h => by
    obtain ⟨l, x, hit⟩ := h (it, dg) List.mem_cons_self
    have ht : ∀ e ∈ es, ∃ l x, e.1 = .absorb l x := fun e he => h e (List.mem_cons_of_mem _ he)
    simp only at hit
    subst hit
    rw [List.foldl_cons]
    by_cases hn : R.n ≤ ([] : List (List UInt8 × List D)).length
    · have hs : cRdStep R W (some ([], pm, ds)) (TItem.absorb l x, dg) = some ([], pm, ds) := by
        simp only [cRdStep, hn, if_true]
      rw [hs]
      exact cRd_absorbs R W es pm ds ht
    · rcases pm with _ | m
      · rcases ds with _ | ⟨d0, ds0⟩
        · by_cases hm : R.hasMsg ([] : List (List UInt8 × List D)).length = true
              ∧ l = R.lab ([] : List (List UInt8 × List D)).length
          · have hs : cRdStep R W (some ([], none, [])) (TItem.absorb l x, dg) = some ([], some x, []) := by
              simp only [cRdStep, hn, if_false, hm, and_self, if_true]
            rw [hs]
            exact cRd_absorbs R W es (some x) [] ht
          · have hs : cRdStep R W (some ([], none, [])) (TItem.absorb l x, dg) = none := by
              simp only [cRdStep, hn, if_false]
              exact if_neg hm
            rw [hs, foldl_cRdStep_none]
            exact Or.inl rfl
        · have hs : cRdStep R W (some ([], none, d0 :: ds0)) (TItem.absorb l x, dg) = none := by
            simp only [cRdStep, hn, if_false]
          rw [hs, foldl_cRdStep_none]
          exact Or.inl rfl
      · have hs : cRdStep R W (some ([], some m, ds)) (TItem.absorb l x, dg) = none := by
          simp only [cRdStep, hn, if_false]
        rw [hs, foldl_cRdStep_none]
        exact Or.inl rfl

end Rd

/-! ## 2. The child's statement on a header without squeezes -/

section Child

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]

/-- **The child's statement is `none`** when every entry after the bind window is an absorb. -/
theorem childX_none_of_absorbs (J : JFirst F μ ν Qc M₁ M₂ Sx Q) (hdr : List (TItem × Dig))
    (h : ∀ e ∈ hdr.drop J.a₁, ∃ l x, e.1 = .absorb l x) : J.childX hdr = none := by
  unfold JFirst.childX JFirst.bindDraws
  split_ifs with ht
  · rcases cRd_absorbs J.R₁ J.W (hdr.drop J.a₁) none [] h with h0 | ⟨pm', ds', h0⟩
    · unfold cRd
      rw [h0]
      rfl
    · unfold cRd
      rw [h0]
      rfl
  · rfl

/-- **The child's statement is `none` on a header of absorbs.** -/
theorem childX_none_of_allAbs (J : JFirst F μ ν Qc M₁ M₂ Sx Q) (hdr : List (TItem × Dig))
    (h : ∀ e ∈ hdr, ∃ l x, e.1 = .absorb l x) : J.childX hdr = none :=
  childX_none_of_absorbs J hdr (fun e he => h e (List.mem_of_mem_drop he))

end Child

/-! ## 3. The joint child's operations are absorbs -/

/-- **The eight operations of the joint child after `newTagged` are absorbs** (no squeeze before the first rung). -/
theorem jointChildOps_absorbs (kJoint key : Dig) (J : JointGeo) (root : Dig) (t : Tr) :
    ∀ o ∈ ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov.jointChildOps kJoint key J root t,
      ∃ l x, o = Op.absorb l x := by
  intro o ho
  simp only [ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov.jointChildOps, List.mem_cons, List.not_mem_nil,
    or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

/-! ## Non-vacuity -/

/-- A one-round reader with a message, width `1`. -/
def sbxR : Rounds := ⟨1, fun _ => 1, fun _ => true, fun _ => [1]⟩

/-- **A message alone reads no round; with a squeeze after it the round is read** (failure control). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List UInt8
  premises m := m = [2]
  honestAccepts m :=
    cRd sbxR (fun _ => 1) [((TItem.absorb [1] m), zeroDig)] = some ([], some m, [])
    ∧ cRd sbxR (fun _ => 1) [((TItem.absorb [1] m), zeroDig), (TItem.squeeze 0, zeroDig)]
      = some ([(m, [zeroDig])], none, [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[2], rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBCx
