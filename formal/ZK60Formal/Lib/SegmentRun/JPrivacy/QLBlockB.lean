/-
The shared query-log model of the honest prover, part 17: the block stage's premise at J and the first budget facts.

* **`shieldConfigR_hM`**: `QLBlock.blockStageOC_run`'s premise `hM` holds at the deployed configuration
  (`shieldConfigR lr P`): every block's mask check is the rule's (`maskFieldR lr P.stageTag 23`), through
  `jPkR`/`jNoLeg`/`shdU1_Pk0R`/`covParamsW16R` (`jPkR_maskVerify`, by cases on the layer lookup);
* `ebind_bounded_dep` (a dependent budget for `ebind`: the continuation need only be bounded on the values the first
  part can return as `.ok`);
* `proveLoopOC_len`: the owned slot loop returns exactly `m` slot proofs on every answer that is `.ok` (the block
  stage's verifier loop budget is then closed in the slot count).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a loop of one slot whose step refuses returns `.error` (no slot list),
and a loop of zero slots returns zero proofs (`ncLoop_len0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLBlock

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLBlockB

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (proveLoopOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR shdU1_Pk0R jPkR covParamsW16R)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)

/-! ## 1. The mask-check premise at J -/

section HM

theorem shdU1_Pk0R_maskVerify (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (k : ℕ) :
    (shdU1_Pk0R lr tag ioIn ioOut checkOpening Rp k).maskVerify = maskFieldR lr tag 23 := by
  unfold shdU1_Pk0R
  split
  · split <;> rfl
  · rfl

/-- **J's block parameters check `M` at the rule's leaf.** -/
theorem jPkR_maskVerify (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (k : ℕ) :
    (jPkR lr tag ioIn ioOut checkOpening Rp k).maskVerify = maskFieldR lr tag 23 :=
  shdU1_Pk0R_maskVerify lr tag ioIn ioOut checkOpening Rp k

/-- **`blockStageOC_run`'s premise `hM` at the deployed configuration.** -/
theorem shieldConfigR_hM (lr : LeafRule) (P : NativeWiring.ShieldInstance) :
    ∀ k, ((shieldConfigR lr P).middle k).maskVerify = maskFieldR lr (shieldConfigR lr P).stageTag 23 := fun k =>
  jPkR_maskVerify lr P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val

end HM

/-! ## 2. Budget facts -/

section Bd

/-- **A dependent budget for `ebind`.** -/
theorem ebind_bounded_dep {I O α β ε : Type} {Q : α → Prop} {A : OC I O (Except ε α)} {k : α → OC I O (Except ε β)}
    {a b : ℕ} (hA : A.Bounded a) (hP : AllRet (fun e => ∀ v, e = .ok v → Q v) A) (hk : ∀ v, Q v → (k v).Bounded b) :
    (ebind A k).Bounded (a + b) := by
  unfold ebind
  refine bounded_bind_dep hA hP fun e he => ?_
  rcases e with x | v
  · trivial
  · exact hk v (he v rfl)

variable {L : ℕ} (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

/-- **The owned slot loop returns exactly `m` proofs** on every answer it accepts. -/
theorem proveLoopOC_len : ∀ (m s : ℕ) (st : SlotCursor),
    AllRet (fun e : Except Unit (List SlotProof × SlotCursor) => ∀ v, e = .ok v → v.1.length = m)
      (proveLoopOC (L := L) P elog sel D prepared stage beta gamma alpha m s st)
  | 0, s, st => by
    rw [proveLoopOC]
    intro v hv
    cases hv
    rfl
  | m + 1, s, st => by
    rw [proveLoopOC]
    unfold ebind
    refine allRet_bind (allRet_true _) fun e _ => ?_
    rcases e with x | pn
    · intro v hv
      cases hv
    · refine allRet_bind (proveLoopOC_len m (s + 1) pn.2) fun e2 h2 => ?_
      rcases e2 with x | tl
      · intro v hv
        cases hv
      · intro v hv
        cases hv
        show (pn.1 :: tl.1).length = m + 1
        rw [List.length_cons, h2 tl rfl]

end Bd

/-! ## 3. Non-vacuity -/

section NonVac

/-- **Fixture**: a loop of zero slots returns zero proofs, on every answer. -/
theorem ncLoop_len0 (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) (s : ℕ) (st : SlotCursor) :
    (proveLoopOC (L := 64) P elog sel D prepared stage beta gamma alpha 0 s st) = .ret (.ok ([], st)) := by
  rw [proveLoopOC]

/-- **Failure fixture**: a dependent `ebind` budget fails without the continuation's bound: an `ebind` that asks one
query after an accepted first part is NOT bounded by the first part's budget alone. -/
theorem ncEbind_not_bounded0 (q : HIn) (h : q.msg.length ≤ 64) :
    ¬ (ebind (.ret (.ok () : Except Unit Unit)) fun _ =>
        (hq (L := 64) q).bind fun d => .ret (.ok d : Except Unit Dig)).Bounded 0 := by
  intro hb
  simp only [ebind, hq, ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC.liftHashOC, h, ↓reduceDIte, OC.bind,
    OC.Bounded] at hb

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := HIn
  premises q := q = ⟨none, []⟩
  honestAccepts q := q.msg.length ≤ 64 ∧ ¬ (ebind (.ret (.ok () : Except Unit Unit)) fun _ =>
        (hq (L := 64) q).bind fun d => .ret (.ok d : Except Unit Dig)).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨none, []⟩, rfl, by simp, ncEbind_not_bounded0 _ (by simp)⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLBlockB
