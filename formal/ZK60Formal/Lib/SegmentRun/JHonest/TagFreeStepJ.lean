/-
J8 completeness, the squeeze-freshness premise, part 2: **the tag-free model of the run's state** (generic layer).

A site context reads only the run STATE at its cursor (transcript, binding, root, joint progress, owner), never the
frame bytes. The emitters' position tags (`posTag`, two squeezes of a clone of the run transcript) reach only the frame
bytes, but their queries can repeat a later run squeeze (`FreshLogJ.logBelow_posOC`), so the site models leave them
out. This file gives the emitters' state components by queries WITHOUT the tags, and the state at a cursor.

* `enterTF` / `enterTF_run`: the IN-C entry's bind absorbs, no tag (`= (enterJIn ..).map BoundIn.state`);
* **`emitInTF`** / **`emitInTF_run`**: the IN-C emitter's state, at a stage computation `proveOC`; its run is the
  state component of `LeafRuleRun.emitJInR lr` (errors forgotten) whenever the stage computation's run is the stage
  prover (`hp`) and the writer accepts what the stage prover returns (`hEnc`, a code fact proved at the rule-`lr`
  records in `InCoverGCRJ.in_encode_contradictR`);
* **`emitBlkTF`** / **`emitBlkTF_run`**: the same for `LeafRuleRun.emitBlockR lr` (writer fact:
  `BlkCoverRJ.blk_encode_contradictR`);
* `stepTF`, **`stateFromTF`** / **`stateFromTF_run`**: the state at cursor `c` along a cursor list, by queries; its
  run is `TraceStateRJ.traceStateFromRC lr` whenever each step before `c` runs to `planStepR lr`'s state.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the first cursor the model returns its input state with no query;
failure control: a cursor list without `c` gives no state.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLEmit
import ZK60Formal.Lib.SegmentRun.JHonest.TraceStateRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.TagFreeStepJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner BoundIn LocalEndpoint enterJIn)
open private stateAfter from ZK60Formal.Lib.SegmentRun.JHonest.Bookends
open ZK60.J.Blk (JFrame)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind ebind_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (ite_congr' hbE)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (emitJInR emitBlockR encodeInstalledJInR encodeInstalledJBlockR
  planStepR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateFromRC)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The IN-C and block emitters' states, without tags -/

section Emit

variable {lr : LeafRule} {L : ℕ} {Source : Type}

/-- **The IN-C entry without its position tag**: the bind absorbs only. -/
def enterTF (stmtD : Dig → Dig) (s : State (Owner Source)) :
    OC (QB L) Dig (Except String (State (Owner Source))) :=
  if s.cursor = .inC ∧ s.root = none ∧ s.transcript.key.isSome = true then
    (jOpsOC s.transcript (jBindOps (stmtD s.binding) s.owner.sourceSeal.root)).bind fun t =>
    .ret (.ok ⟨s.cursor, t, s.binding, some s.owner.sourceSeal.root, s.joint, s.owner⟩)
  else .ret (.error "joint input must start unbound at the keyed IN-C cursor")

theorem enterTF_run (G : QB L → Dig) (stmtD : Dig → Dig) (s : State (Owner Source)) :
    (enterTF (L := L) stmtD s).run G = (enterJIn (liftH G) stmtD s).map BoundIn.state := by
  unfold enterTF enterJIn
  rw [apply_ite (OC.run G), apply_ite (Except.map BoundIn.state)]
  refine ite_congr' rfl (fun _ => ?_) fun _ => rfl
  rw [OC.run_bind, jOpsOC_run, ← jBindRootC_ops]
  rfl

/-- **The IN-C emitter's state without tags**, at a stage computation `proveOC`. -/
def emitInTF (stmtD : Dig → Dig)
    (proveOC : State (Owner Source) → OC (QB L) Dig (Except String (StageSeg × LivePairs × Census × Tr)))
    (before : State (Owner Source)) : OC (QB L) Dig (Except Unit (State (Owner Source))) :=
  (ebind (enterTF stmtD before) fun st =>
    ebind (proveOC st) fun r => .ret (.ok (stateAfter st Cursor.inC.next r.2.1 r.2.2.1 r.2.2.2))).bind
    fun e => .ret (e.mapError fun _ => ())

/-- **The tag-free IN-C emitter's run is the state of `emitJInR lr`** whenever the stage computation's run is the
stage prover and the writer accepts what the stage prover returns. -/
theorem emitInTF_run (G : QB L → Dig) (stmtD : Dig → Dig) (tag : MTag) (g : StageGeom)
    (proveOC : State (Owner Source) → OC (QB L) Dig (Except String (StageSeg × LivePairs × Census × Tr)))
    (prove : LocalEndpoint Source) (hp : ∀ st, (proveOC st).run G = prove st) (before : State (Owner Source))
    (hEnc : ∀ (opened : BoundIn Source) (seg : StageSeg) (pairs : LivePairs) (claims : Census) (ending : Tr),
      enterJIn (liftH G) stmtD before = .ok opened → prove opened.state = .ok (seg, pairs, claims, ending) →
      ∃ bytes, encodeInstalledJInR lr (liftH G) tag g seg opened.state.owner.sourceSeal.root opened.state.binding
        opened.wireStart (posTag (liftH G) ending) = .ok bytes) :
    (emitInTF (L := L) stmtD proveOC before).run G =
      ((emitJInR lr (liftH G) stmtD tag g prove before).mapError fun _ => ()).map Prod.fst := by
  unfold emitInTF emitJInR
  rw [OC.run_bind, ebind_run, enterTF_run]
  cases he : enterJIn (liftH G) stmtD before with
  | error e => rfl
  | ok opened =>
    show ((ebind (proveOC opened.state) _).run G).mapError _ = _
    rw [ebind_run, hp, hbE]
    cases hpr : prove opened.state with
    | error e => rfl
    | ok r =>
      obtain ⟨seg, pairs, claims, ending⟩ := r
      obtain ⟨bytes, hb⟩ := hEnc opened seg pairs claims ending he hpr
      rw [hbE]
      dsimp only
      rw [hb]
      rfl

/-- **The block emitter's state without tags**, at a block stage computation `proveOC`. -/
def emitBlkTF (bdig : ℕ → Dig)
    (proveOC : Fin blocks → WireRun.RunState Source → OC (QB L) Dig (Except String (JFrame × LivePairs × Census × Tr)))
    (k : Fin blocks) (before : WireRun.RunState Source) : OC (QB L) Dig (Except Unit (WireRun.RunState Source)) :=
  if before.cursor ≠ .block k ∨ before.root ≠ some before.owner.sourceSeal.root then .ret (.error ())
  else
  (jOpsOC before.transcript (jStageOps k.val (bdig k.val))).bind fun t =>
  (proveOC k { before with transcript := t }).bind fun r =>
  .ret ((r.map fun r => (⟨(Cursor.block k).next, r.2.2.2, before.binding, before.root, ⟨r.2.1.next, r.2.2.1⟩,
    ⟨before.owner.sourceSeal, r.2.1⟩⟩ : WireRun.RunState Source)).mapError fun _ => ())

/-- **The tag-free block emitter's run is the state of `emitBlockR lr`** whenever the stage computation's run is the
block prover and the writer accepts what the block prover returns. -/
theorem emitBlkTF_run (G : QB L → Dig) (tag : MTag) (bdig : ℕ → Dig) (geom : Fin blocks → Geom)
    (rev2 : Fin blocks → Bool)
    (proveOC : Fin blocks → WireRun.RunState Source → OC (QB L) Dig (Except String (JFrame × LivePairs × Census × Tr)))
    (prove : WireRun.LocalBlock Source) (hp : ∀ k st, (proveOC k st).run G = prove k st) (k : Fin blocks)
    (before : WireRun.RunState Source)
    (hEnc : ∀ (f : JFrame) (pairs : LivePairs) (census : Census) (ending : Tr),
      prove k { before with transcript := jStageAbsC (liftH G) bdig k.val before.transcript } =
        .ok (f, pairs, census, ending) →
      ∃ bytes, encodeInstalledJBlockR lr (liftH G) tag (geom k) (rev2 k) k f before.binding
        (posTag (liftH G) before.transcript) (posTag (liftH G) ending) = .ok bytes) :
    (emitBlkTF (L := L) bdig proveOC k before).run G =
      ((emitBlockR lr (liftH G) tag bdig geom rev2 prove k before).mapError fun _ => ()).map Prod.fst := by
  unfold emitBlkTF emitBlockR
  rw [apply_ite (OC.run G), apply_ite (Except.mapError fun _ : String => ()),
    apply_ite (Except.map (Prod.fst : WireRun.RunState Source × Frame → WireRun.RunState Source))]
  refine ite_congr' rfl (fun _ => rfl) fun _ => ?_
  rw [OC.run_bind, jOpsOC_run, ← jStageAbsC_ops, OC.run_bind, hp]
  dsimp only
  cases hpr : prove k { before with transcript := jStageAbsC (liftH G) bdig k.val before.transcript } with
  | error e => rfl
  | ok r =>
    obtain ⟨f, pairs, census, ending⟩ := r
    obtain ⟨bytes, hb⟩ := hEnc f pairs census ending hpr
    rw [hbE]
    dsimp only
    rw [hb]
    rfl

end Emit

/-! ## 2. The state at a cursor, by queries -/

section State

variable {L : ℕ} {St : Type}

/-- The tag-free step at each cursor: IN-C and blocks (the only steps before a site's cursor); OUT-C and the end are
never stepped before a site. -/
def stepTF (emitIn : St → OC (QB L) Dig (Except Unit St)) (emitBlk : Fin blocks → St → OC (QB L) Dig (Except Unit St)) :
    Cursor → St → OC (QB L) Dig (Except Unit St)
  | .inC, st => emitIn st
  | .block k, st => emitBlk k st
  | _, _ => .ret (.error ())

/-- **The state at cursor `c`** along the cursor list, from `st`, by tag-free steps. -/
def stateFromTF (step : Cursor → St → OC (QB L) Dig (Except Unit St)) : List Cursor → St → Cursor → OC (QB L) Dig (Option St)
  | [], _, _ => .ret none
  | c' :: cs, st, c =>
    if c' = c then .ret (some st)
    else (step c' st).bind fun r =>
      match r with
      | .ok st' => stateFromTF step cs st' c
      | .error _ => .ret none

end State

section StateRun

variable (lr : LeafRule) {L : ℕ}

/-- **The tag-free state model's run is `traceStateFromRC lr`** whenever each step before `c` runs to the state of
`planStepR lr`. -/
theorem stateFromTF_run (G : QB L → Dig) (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (step : Cursor → WireRun.RunState ProverTower.Committed →
      OC (QB L) Dig (Except Unit (WireRun.RunState ProverTower.Committed))) (c : Cursor) :
    ∀ (cs : List Cursor) (st : WireRun.RunState ProverTower.Committed),
      (∀ c' ∈ cs.takeWhile (fun x => x ≠ c), ∀ st', (step c' st').run G =
        (planStepR lr (shieldPlanRC lr P) c' s st').map Prod.fst) →
      (stateFromTF step cs st c).run G = traceStateFromRC lr P s cs st c
  | [], _, _ => rfl
  | c' :: cs, st, hstep => by
    unfold stateFromTF traceStateFromRC
    by_cases h : c' = c
    · simp only [h, ↓reduceIte]
      rfl
    · simp only [h, ↓reduceIte]
      rw [OC.run_bind]
      have hmem : c' ∈ (c' :: cs).takeWhile (fun x => x ≠ c) := by
        rw [List.takeWhile_cons]; simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]
        exact List.mem_cons_self
      rw [hstep c' hmem st]
      have hrest : ∀ c'' ∈ cs.takeWhile (fun x => x ≠ c), ∀ st', (step c'' st').run G =
          (planStepR lr (shieldPlanRC lr P) c'' s st').map Prod.fst := by
        intro c'' hc'' st'
        refine hstep c'' ?_ st'
        rw [List.takeWhile_cons]; simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]
        exact List.mem_cons_of_mem _ hc''
      cases planStepR lr (shieldPlanRC lr P) c' s st with
      | error e => rfl
      | ok r =>
        obtain ⟨st', f⟩ := r
        exact stateFromTF_run G P s step c cs st' hrest

/-- OUT-C is never before an active cursor. -/
theorem outC_not_mem_takeWhile : ∀ c ∈ orderedCursors, Cursor.outC ∉ orderedCursors.takeWhile (fun x => x ≠ c) := by
  decide

/-- **Every cursor before an active cursor is IN-C or a block.** -/
theorem takeWhile_ordered (c : Cursor) (hc : c ∈ orderedCursors) :
    ∀ c' ∈ orderedCursors.takeWhile (fun x => x ≠ c), c' = .inC ∨ ∃ k, c' = .block k := by
  intro c' h
  have hm : c' ∈ orderedCursors := (List.takeWhile_prefix _).subset h
  have hne : c' ≠ .outC := fun he => outC_not_mem_takeWhile c hc (he ▸ h)
  simp only [orderedCursors, List.mem_append, List.mem_singleton, List.mem_map] at hm
  rcases hm with (rfl | ⟨j, _, rfl⟩) | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨j, rfl⟩
  · exact absurd rfl hne

end StateRun

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a state type's element (here `ℕ`) and a cursor list; premise: the list starts at IN-C;
conclusion: at IN-C the model returns its input with no query, and (failure control) the empty list gives no state. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ × List Cursor
  premises p := p.2 = orderedCursors
  honestAccepts p :=
    (stateFromTF (L := 64) (St := ℕ) (fun _ _ => .ret (.error ())) p.2 p.1 .inC = .ret (some p.1)) ∧
    stateFromTF (L := 64) (St := ℕ) (fun _ _ => .ret (.error ())) [] p.1 .inC = .ret none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(7, orderedCursors), rfl, ?_, rfl⟩
  show stateFromTF (L := 64) (St := ℕ) _ (.inC :: _) 7 .inC = _
  rw [stateFromTF]
  simp only [↓reduceIte]

end ZK60.Lib.SegmentRun.JHonest.TagFreeStepJ
