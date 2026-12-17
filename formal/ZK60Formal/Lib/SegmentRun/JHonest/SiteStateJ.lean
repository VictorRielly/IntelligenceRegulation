/-
J8 completeness, the squeeze-freshness premise, part 19 (item 3 of the session-45 brief): **the query budget of the
tag-free state at S, and sites read from the state**.

Every per-site model starts with the tag-free state at its cursor (`TagFreeStateSJ.stateAtS`), so its budget premise
(`SiteTailJ.squeezeFreshSR_of_disc`, fewer than `2^64` queries) needs the state's budget:

* the walk: `stateFromTF_bounded` (at most the list length times a per-step bound), `enterTF_bounded`,
  `emitInTF_bounded`, `emitBlkTF_bounded`;
* **`stepJTF_bounded`**: one tag-free step asks at most an IN-C stage budget plus a block stage budget, at any
  configuration (kept abstract), sample rows and block bound;
* `incSB_shield`, `blockSB_shield`: at J's configuration (any instance) these fit `104,952` and `9,368,081`
  (`QLTopB.inJB_const_eq`, `QLTopB.blkJB_const_eq`), so a step fits `stepBudgetS`;
* `stateBudgetS` (the input plane `2^11 + 2^11`, the start `9`, the token tree `2^11 + 2^11`, the joint source
  commitment `2,097,152` and `28` steps) and `stateBudgetS_lt`: below `2^64`. The bound of `TagFreeStateSJ.stateAtS`
  itself by `stateBudgetS` is the next piece.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the walk over one step bounded by `5` is bounded by `5`; failure control: a
one-query step is not bounded by `0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteTailJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTopB

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SiteStateJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStepJ (stateFromTF stepTF enterTF emitInTF emitBlkTF)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_bounded ret_bounded ebind ebind_bounded)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The walk's budget -/

section Walk

variable {L : ℕ} {St : Type}

/-- **The walk asks at most the list length times a per-step bound.** -/
theorem stateFromTF_bounded (step : Cursor → St → OC (QB L) Dig (Except Unit St)) (b : ℕ)
    (hs : ∀ c' st, (step c' st).Bounded b) :
    ∀ (cs : List Cursor) (st : St) (c : Cursor), (stateFromTF step cs st c).Bounded (cs.length * b)
  | [], _, _ => ret_bounded (I := QB L) (O := Dig) _ _
  | c' :: cs, st, c => by
    unfold stateFromTF
    split
    · exact ret_bounded (I := QB L) (O := Dig) _ _
    · refine OC.Bounded.mono (OC.Bounded.bind (hs c' st) fun r => ?_) (by rw [List.length_cons, Nat.succ_mul,
        Nat.add_comm])
      rcases r with _ | st'
      · exact ret_bounded (I := QB L) (O := Dig) _ _
      · exact stateFromTF_bounded step b hs cs st' c

variable {Source : Type}

theorem enterTF_bounded (stmtD : Dig → Dig) (s : State (Owner Source)) : (enterTF (L := L) stmtD s).Bounded 2 := by
  unfold enterTF
  split
  · exact OC.Bounded.bind (jOpsOC_bounded _ _ 2 (by simp [jBindOps])) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0
  · exact ret_bounded (I := QB L) (O := Dig) _ _

theorem emitInTF_bounded (stmtD : Dig → Dig)
    (proveOC : State (Owner Source) → OC (QB L) Dig (Except String (StageSeg × LivePairs × Census × Tr))) (b : ℕ)
    (hp : ∀ st, (proveOC st).Bounded b) (before : State (Owner Source)) :
    (emitInTF stmtD proveOC before).Bounded (2 + b) := by
  unfold emitInTF
  refine OC.Bounded.mono (OC.Bounded.bind (ebind_bounded (enterTF_bounded stmtD before) fun st =>
    ebind_bounded (hp st) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0) fun _ =>
      ret_bounded (I := QB L) (O := Dig) _ 0) (by omega)

theorem emitBlkTF_bounded (bdig : ℕ → Dig)
    (proveOC : Fin blocks → WireRun.RunState Source →
      OC (QB L) Dig (Except String (ZK60.J.Blk.JFrame × LivePairs × Census × Tr))) (b : ℕ)
    (hp : ∀ k st, (proveOC k st).Bounded b) (k : Fin blocks) (before : WireRun.RunState Source) :
    (emitBlkTF bdig proveOC k before).Bounded (2 + b) := by
  unfold emitBlkTF
  split
  · exact ret_bounded (I := QB L) (O := Dig) _ _
  · exact OC.Bounded.mono (OC.Bounded.bind (jOpsOC_bounded _ _ 2 (by simp [jStageOps])) fun _ =>
      OC.Bounded.bind (hp k _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0) (by omega)

end Walk

/-! ## 2. The state's budget at S -/

section S

open ZK60.Circuit ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1 ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.QLDriveB (inJB blkJB)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg inJB_shield blkJB_shield startB_shield inJB_const_eq blkJB_const_eq
  startB_const_eq)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (stateAtS)

/-- The per-step budget at S: an IN-C step plus a block step. -/
def stepBudgetS : ℕ := 104952 + 9368081

/-- **The state's budget at S.** -/
def stateBudgetS : ℕ :=
  (2 ^ 11 + 2 ^ 11) + ((1 + 8) + ((2 ^ 11 * 1 + 2 ^ 11) + (2097152 + 28 * stepBudgetS)))

theorem stateBudgetS_lt : stateBudgetS < 2 ^ 64 := by
  unfold stateBudgetS stepBudgetS
  omega

/-- **One tag-free step asks at most an IN-C stage's and a block stage's budget**, at any configuration (kept
abstract), sample rows and block bound. -/
theorem stepJTF_bounded {L : ℕ} (C : NativeWiring.NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (lvTok : List (Array Dig)) (s : NativeWiring.NativeSample) (nA nH nTok bB : ℕ)
    (hA : s.input.a.rows.length ≤ nA) (hH : ∀ ch, (s.input.h ch).rows.length ≤ nH)
    (hT : s.token.rows.length ≤ nTok) (hB : ∀ k, QLBlockC.blockSB (lrV2OC (L := L)).bd C k ≤ bB) (c : Cursor)
    (st : WireRun.RunState Committed) :
    (TagFreeTraceJ.stepJTF (lrV2OC (L := L)) C bad lvTok s c st).Bounded
      ((2 + QLStageB.incSB (lrV2OC (L := L)).bd C nA nH nTok 2 256 3 256) + (2 + bB)) := by
  unfold TagFreeTraceJ.stepJTF
  cases c with
  | inC =>
    exact OC.Bounded.mono (emitInTF_bounded _ _ _ (fun st => QLStageB.incStageOC_bounded (lrV2OC (L := L)) shdP_U
      shdP_hbij C s lvTok 2 256 3 256 nA nH nTok hA hH hT st) st) (Nat.le_add_right _ _)
  | block k =>
    exact OC.Bounded.mono (emitBlkTF_bounded _ _ _ (fun k st => (QLBlockC.blockStageOC_bounded (lrV2OC (L := L))
      shdP_U shdP_hbij C bad s k st).mono (hB k)) k st) (Nat.le_add_left _ _)
  | outC => exact ret_bounded (I := QB L) (O := Dig) _ _
  | done => exact ret_bounded (I := QB L) (O := Dig) _ _

/-- At J's configuration (any instance) the IN-C stage budget at the exported row counts fits `104,952 - 2`. -/
theorem incSB_shield (P : NativeWiring.ShieldInstance) :
    2 + QLStageB.incSB 1 (shieldConfigR lrV2 P) 41 76 6 2 256 3 256 ≤ 104952 := by
  rw [← inJB_const_eq, ← inJB_shield P]
  unfold inJB
  omega

/-- At J's configuration (any instance) every block stage budget fits `9,368,081 - 2`. -/
theorem blockSB_shield (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    2 + QLBlockC.blockSB 1 (shieldConfigR lrV2 P) k ≤ 9368081 := by
  rw [← blkJB_const_eq k, ← blkJB_shield P k]
  unfold blkJB
  omega

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a per-step bound; premise: it is `5`; conclusion: the walk over one cursor whose step asks
nothing is bounded by `1 * 5`; failure control: one query is not bounded by `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises b := b = 5
  honestAccepts b :=
    (stateFromTF (L := 64) (St := Unit) (fun _ _ => .ret (.ok ())) [.inC] () .outC).Bounded ([Cursor.inC].length * b) ∧
    ¬ (OC.ask ((none, ⟨[], by decide⟩) : QB 64) fun d => (OC.ret d : OC (QB 64) Dig Dig)).Bounded 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(5 : ℕ), rfl, stateFromTF_bounded _ 5 (fun _ _ => ret_bounded (I := QB 64) (O := Dig) _ _) _ () _, fun h => h⟩

end ZK60.Lib.SegmentRun.JHonest.SiteStateJ
