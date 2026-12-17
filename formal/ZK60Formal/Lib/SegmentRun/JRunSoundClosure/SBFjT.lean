/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-hd1, part 1: **the recording twin of the joint first rung**
(`CenFjOCSJ.firstJointOCA`), so the census replay can run AND record the joint later verification.

* **`firstJointOCAT au tags C sites child ws root fr`**: the same queries in the same order as `firstJointOCA`
  (built from the `TwPrim` writer primitives), also returning the operations it applies to the child transcript
  `child`, in order (the two fold-target absorbs, the draw, the fold rounds, the w2-root absorb, the index squeezes,
  the `jointT3Ops`, the batching draws); the source-column loop touches no transcript and is recorded as `[]`;
* **`prj_firstJointOCAT`**: `prj (firstJointOCAT …) = firstJointOCA …` (an equation of oracle computations, the
  `TwTerm` pattern), hence `firstJointOCAT_fst` / `firstJointOCAT_log` (same value, same log at every oracle);
* `bounded_of_prj` (a twin is bounded by its projection's budget) and **`firstJointOCAT_bounded`** (`7500`, v1's).

No premise beyond the authenticator contract of `CenAuSJ` for the bound. No probability bound; the constant is
untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): with more opened columns than checks the twin refuses with the empty
record and no query; failure control: the record of a fold-target absorb (`TwPrim.jcAbOCT`) is not empty.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwRung
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBFjT

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcDrawFieldOC jcFoldRoundsOC jcChIdxOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung (jcDrawsOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOGuard jcOBind)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcBatTail)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ s2J)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (jointT3Ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (OqF AuContract)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ (firstJointOCA firstJointOCA_bounded jcSrcColsOCA)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)

/-! ## 1. A twin is bounded by its projection's budget -/

section Bd

variable {I O α : Type}

/-- If a computation followed by a pure step is bounded, so is the computation. -/
theorem bounded_of_bind_ret {β : Type} (f : α → β) :
    ∀ (A : OC I O α) (q : ℕ), (A.bind fun a => OC.ret (f a)).Bounded q → A.Bounded q
  | .ret _, _, _ => trivial
  | .ask _ _, 0, h => h
  | .ask _ k, q + 1, h => fun o => bounded_of_bind_ret f (k o) q (h o)

/-- **A twin is bounded by its projection's budget.** -/
theorem bounded_of_prj (A : OC I O (α × List Op)) (q : ℕ) (h : (prj A).Bounded q) : A.Bounded q :=
  bounded_of_bind_ret Prod.fst A q h

end Bd

/-! ## 2. The recording joint first rung -/

section T

variable {L : ℕ}

/-- **The recording twin of `firstJointOCA`**: the record is every operation applied to the child transcript, in
order. -/
def firstJointOCAT (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ) (child : Tr)
    (ws : List Fp2) (root : Dig) (fr : LaterP) : OC (QB L) Dig (Option Batch × List Op) :=
  wOGuard (fr.cols.length ≤ sJ.checks) <|
  wOGuard (sites ≠ []) <|
  match claimBatch sJ.rowVars sJ.width true [(0, sites.map fun c => (c.terms, c.value))] ws with
  | none => wRet none
  | some (tgt, ts) =>
    wOGuard (fr.fold.rounds.length = sJ.rowVars) <|
    wOGuard (canon fr.fold.maskSum = true) <|
    wBind (wOps child [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
      .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)]) fun t0 =>
    wOBind (jcDrawFieldOCT t0 true) fun r1 =>
    wOBind (jcFoldRoundsOCT fr.fold.rounds [] (fr.fold.maskSum.add (r1.1.mul tgt)) r1.2 []) fun r2 =>
    wBind (jcAbOCT r2.2.2.1 (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList) fun t3 =>
    wOBind (jcChIdxOCT t3 sJ.checks sJ.domain) fun r3 =>
    wOGuard (r3.1.length = fr.cols.length) <|
    wOBind (wLift (jcSrcColsOCA au tags root r2.1 (r3.1.zip fr.cols))) fun gens =>
    wOGuard (gens.length ≤ sJ.checks) <|
    wBind (wOps r3.2 (jointT3Ops r2.2.1 gens)) fun t4 =>
    wOBind (jcDrawsOCT t4 (ascii "joint-classifier-w2-bat-weights") r2.2.1 gens true) fun r5 =>
    wRet (jcBatTail C.nttLog sJ sJ.maskWords s2J r1.1 r2.1 ts true r5)

/-- **Its projection IS `firstJointOCA`** (an equation of oracle computations). -/
theorem prj_firstJointOCAT (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ) (child : Tr)
    (ws : List Fp2) (root : Dig) (fr : LaterP) :
    prj (firstJointOCAT au tags C sites child ws root fr) = firstJointOCA au tags C sites child ws root fr := by
  unfold firstJointOCAT firstJointOCA
  rw [prj_wOGuard]
  congr 1
  rw [prj_wOGuard]
  congr 1
  generalize claimBatch sJ.rowVars sJ.width true [(0, sites.map fun c => (c.terms, c.value))] ws = cb
  rcases cb with _ | ⟨tgt, ts⟩
  · rfl
  · simp only [prj_wOGuard, prj_wBind, prj_wOBind, prj_wOps, prj_wLift, prj_wRet, prj_jcDrawFieldOCT,
      prj_jcFoldRoundsOCT, prj_jcAbOCT, prj_jcChIdxOCT, prj_jcDrawsOCT]

/-- Same value at every oracle. -/
theorem firstJointOCAT_fst (G : QB L → Dig) (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ)
    (child : Tr) (ws : List Fp2) (root : Dig) (fr : LaterP) :
    ((firstJointOCAT au tags C sites child ws root fr).run G).1 = (firstJointOCA au tags C sites child ws root fr).run G :=
  run_of_prj G _ _ (prj_firstJointOCAT au tags C sites child ws root fr)

/-- Same log at every oracle. -/
theorem firstJointOCAT_log (G : QB L → Dig) (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ)
    (child : Tr) (ws : List Fp2) (root : Dig) (fr : LaterP) :
    ((firstJointOCAT au tags C sites child ws root fr).runLog G).2
      = ((firstJointOCA au tags C sites child ws root fr).runLog G).2 :=
  log_of_prj G _ _ (prj_firstJointOCAT au tags C sites child ws root fr)

/-- **At most `7500` queries** (v1's count, under the authenticator contract). -/
theorem firstJointOCAT_bounded {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq)
    (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ) (child : Tr) (ws : List Fp2) (root : Dig)
    (fr : LaterP) : (firstJointOCAT au tags C sites child ws root fr).Bounded 7500 :=
  bounded_of_prj _ _ (by rw [prj_firstJointOCAT]; exact firstJointOCA_bounded ac tags C sites child ws root fr)

end T

/-! ## Non-vacuity -/

section NonVac

/-- A frame with more opened columns than checks. -/
def frBig : LaterP := ⟨zeroDig, ⟨Fp2.zero, []⟩, List.replicate (sJ.checks + 1) ⟨0, ⟨[], zeroDig, []⟩⟩⟩

theorem frBig_len : ¬ frBig.cols.length ≤ sJ.checks := by
  simp [frBig]

/-- **Too many opened columns: the twin refuses with the empty record and no query.** -/
theorem ncT_refuses (G : QB 64 → Dig) (au : AuOC 64) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ)
    (child : Tr) (ws : List Fp2) (root : Dig) :
    (firstJointOCAT au tags C sites child ws root frBig).run G = (none, [])
    ∧ (firstJointOCAT au tags C sites child ws root frBig).Bounded 0 := by
  unfold firstJointOCAT wOGuard
  rw [ite_eq_right_of_eq_false _ _ (eq_false frBig_len)]
  exact ⟨rfl, trivial⟩

/-- The component's non-vacuity (gate convention): with more opened columns than checks the twin refuses with the
empty record and no query; the record of one absorb at the same child transcript is not empty. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr
  premises _ := ¬ frBig.cols.length ≤ sJ.checks
  honestAccepts x := (∀ G : QB 64 → Dig, (firstJointOCAT (L := 64) (fun _ _ _ _ _ => .ret true) (fun _ => MTag.legacy)
      (attachmentCfg zeroDig 0) [] x [] zeroDig frBig).run G = (none, []))
    ∧ (∀ G : QB 64 → Dig, ((jcAbOCT (L := 64) x [] []).run G).2 ≠ [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨⟨zeroDig, 0, none⟩, frBig_len, fun G => (ncT_refuses G _ _ _ _ _ _ _).1, fun G => ?_⟩
  unfold jcAbOCT wOps
  rw [OC.run_bind]
  exact List.cons_ne_nil _ _

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBFjT
