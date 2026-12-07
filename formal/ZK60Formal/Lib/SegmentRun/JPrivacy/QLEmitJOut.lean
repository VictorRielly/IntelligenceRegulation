/-
The shared query-log model of the honest prover, part 29: the OUT-C emitter.

* `finishJointOC` (`Bookends.finishJoint`: the census projection and the wide claim, pure; then the attachment by
  queries) with `finishJointOC_run`;
* `writeJOutOC` (`LeafRuleRun.writeJOutFrameR lr`: the cursor and root test, the wire shape, the finish, the frame
  writer `QLEmitOut.encodeJOutOC` at `packOutOC`, the two position tags) and **`emitJOutOC`** with **`emitJOutOC_run`**
  (= `emitJOutR lr`), generic in the stage computation and in the attachment computation (premises `hp`, `hA`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the frame writer at a state off the OUT-C cursor refuses with no query
(`ncJOut_cursor`), and the finish with no wide claim refuses with no query (`ncFinish_none`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLEmitOut

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLEmitJOut

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor JointProgress)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner LocalEndpoint Finished FinalOut finishJoint)
open private stateAfter from ZK60Formal.Lib.SegmentRun.JHonest.Bookends
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmitOut (packOutOC packOutOC_run encodeJOutOC encodeJOutOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (writeJOutFrameR emitJOutR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (ite_congr')
open ZK60.B6b.TowerExec (JointGeo)
open ZK60.Lib.SegmentRun.JHonest.OutWire (encodeInstalledJOut)

section JOut

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {Source Wide : Type}

/-- **`finishJoint` by queries**, at an attachment computation `attachOC`. -/
def finishJointOC (evalClaims : Census → Option Wide)
    (attachOC : Source → Wide → Tr → OC (QB L) Dig (Option (List UInt8 × Tr)))
    (src : Source) (p : LivePairs) (claims : Census) (afterEndpoint : Tr) :
    OC (QB L) Dig (Option (Finished Wide (List UInt8))) :=
  match finishCensusProjection ⟨p.next, claims⟩ with
  | none => .ret none
  | some c =>
    match evalClaims c with
    | none => .ret none
    | some w => (attachOC src w afterEndpoint).bind fun r => .ret (r.map fun (x : List UInt8 × Tr) => (⟨afterEndpoint, c, w, x.1, x.2⟩ : Finished Wide (List UInt8)))

theorem finishJointOC_run (G : QB L → Dig) (evalClaims : Census → Option Wide)
    (attachOC : Source → Wide → Tr → OC (QB L) Dig (Option (List UInt8 × Tr)))
    (attach : Source → Wide → Tr → Option (List UInt8 × Tr)) (hA : ∀ src w t, (attachOC src w t).run G = attach src w t)
    (src : Source) (p : LivePairs) (claims : Census) (afterEndpoint : Tr) :
    (finishJointOC evalClaims attachOC src p claims afterEndpoint).run G
      = finishJoint evalClaims attach src p claims afterEndpoint := by
  unfold finishJointOC finishJoint
  cases finishCensusProjection ⟨p.next, claims⟩ with
  | none => rfl
  | some c =>
    dsimp only [Bind.bind, Option.bind]
    cases evalClaims c with
    | none => rfl
    | some w =>
      dsimp only
      rw [OC.run_bind, hA]
      cases attach src w afterEndpoint with
      | none => rfl
      | some x => rfl

/-- **`writeJOutFrameR lr` by queries**, at an attachment computation. -/
def writeJOutOC (tag : MTag) (g : StageGeom) (J : JointGeo) (evalClaims : Census → Option Wide)
    (attachOC : Source → Wide → Tr → OC (QB L) Dig (Option (List UInt8 × Tr)))
    (before : State (Owner Source)) (seg : StageSeg) (pairs : LivePairs) (claims : Census) (afterEndpoint : Tr) :
    OC (QB L) Dig (Except String (FinalOut Source Wide)) :=
  if before.cursor ≠ .outC ∨ before.root ≠ some before.owner.sourceSeal.root then
    .ret (.error "joint output must use the existing OUT-C cursor and bound root")
  else
  ebind (.ret (InWire.validateStageWireShape g seg)) fun _ =>
  (finishJointOC evalClaims attachOC before.owner.sourceSeal.source pairs claims afterEndpoint).bind fun fo =>
  match fo with
  | none => .ret (.error "joint output census or attachment refused")
  | some finished =>
    (posOC before.transcript).bind fun st =>
    (posOC finished.afterTower).bind fun et =>
    ebind (encodeJOutOC (packOutOC lo tag g) g J seg finished.proof before.binding st et) fun frame =>
    .ret (.ok ⟨finished, frame, stateAfter before .done pairs finished.census finished.afterTower⟩)

theorem writeJOutOC_run (G : QB L → Dig) (tag : MTag) (g : StageGeom) (J : JointGeo)
    (evalClaims : Census → Option Wide) (attachOC : Source → Wide → Tr → OC (QB L) Dig (Option (List UInt8 × Tr)))
    (attach : Source → Wide → Tr → Option (List UInt8 × Tr)) (hA : ∀ src w t, (attachOC src w t).run G = attach src w t)
    (before : State (Owner Source)) (seg : StageSeg) (pairs : LivePairs) (claims : Census) (afterEndpoint : Tr) :
    (writeJOutOC lo tag g J evalClaims attachOC before seg pairs claims afterEndpoint).run G
      = writeJOutFrameR lr (liftH G) tag g J evalClaims attach before seg pairs claims afterEndpoint := by
  unfold writeJOutOC writeJOutFrameR
  rw [apply_ite (OC.run G)]
  refine ite_congr' rfl (fun _ => rfl) fun _ => ?_
  rw [ebind_run]
  cases InWire.validateStageWireShape g seg with
  | error e => rfl
  | ok u =>
    simp only [Bind.bind, Except.bind]
    rw [OC.run_bind, finishJointOC_run G evalClaims attachOC attach hA]
    cases finishJoint evalClaims attach before.owner.sourceSeal.source pairs claims afterEndpoint with
    | none => rfl
    | some finished =>
      dsimp only
      rw [OC.run_bind, posOC_run, OC.run_bind, posOC_run, ebind_run, encodeJOutOC_run G _ _ (packOutOC_run lo G tag g)]
      cases encodeInstalledJOut g J (ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver.packOutR lr (liftH G) tag g) seg
        finished.proof before.binding (posTag (liftH G) before.transcript) (posTag (liftH G) finished.afterTower) with
      | error e => rfl
      | ok frame => rfl

/-- **`emitJOutR lr` by queries**, at a stage computation and an attachment computation. -/
def emitJOutOC (tag : MTag) (g : StageGeom) (J : JointGeo) (evalClaims : Census → Option Wide)
    (attachOC : Source → Wide → Tr → OC (QB L) Dig (Option (List UInt8 × Tr)))
    (proveOC : State (Owner Source) → OC (QB L) Dig (Except String (StageSeg × LivePairs × Census × Tr)))
    (before : State (Owner Source)) : OC (QB L) Dig (Except String (FinalOut Source Wide)) :=
  ebind (proveOC before) fun r => writeJOutOC lo tag g J evalClaims attachOC before r.1 r.2.1 r.2.2.1 r.2.2.2

/-- **The OUT-C emitter's run is `emitJOutR lr`** whenever the stage and attachment computations run to the spine's. -/
theorem emitJOutOC_run (G : QB L → Dig) (tag : MTag) (g : StageGeom) (J : JointGeo)
    (evalClaims : Census → Option Wide) (attachOC : Source → Wide → Tr → OC (QB L) Dig (Option (List UInt8 × Tr)))
    (attach : Source → Wide → Tr → Option (List UInt8 × Tr)) (hA : ∀ src w t, (attachOC src w t).run G = attach src w t)
    (proveOC : State (Owner Source) → OC (QB L) Dig (Except String (StageSeg × LivePairs × Census × Tr)))
    (prove : LocalEndpoint Source) (hp : ∀ st, (proveOC st).run G = prove st) (before : State (Owner Source)) :
    (emitJOutOC lo tag g J evalClaims attachOC proveOC before).run G
      = emitJOutR lr (liftH G) tag g J evalClaims attach prove before := by
  unfold emitJOutOC emitJOutR
  rw [ebind_run, hp]
  cases prove before with
  | error e => rfl
  | ok r =>
    obtain ⟨seg, pairs, claims, ending⟩ := r
    rw [QLBlock.hbE]
    exact writeJOutOC_run lo G tag g J evalClaims attachOC attach hA before seg pairs claims ending

end JOut

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: the frame writer at a state off the OUT-C cursor refuses with no query. -/
theorem ncJOut_cursor {Source Wide : Type} (tag : MTag) (g : StageGeom) (J : JointGeo) (ev : Census → Option Wide)
    (attachOC : Source → Wide → Tr → OC (QB 64) Dig (Option (List UInt8 × Tr))) (before : State (Owner Source))
    (seg : StageSeg) (pairs : LivePairs) (claims : Census) (t : Tr) (h : before.cursor ≠ .outC) :
    writeJOutOC (QLTree.lrV2OC (L := 64)) tag g J ev attachOC before seg pairs claims t
      = .ret (.error "joint output must use the existing OUT-C cursor and bound root") := by
  unfold writeJOutOC
  exact ite_eq_left (Or.inl h)

/-- **Fixture**: with no wide claim the finish refuses with no query, whatever the census projection. -/
theorem ncFinish_none {Source Wide : Type} (attachOC : Source → Wide → Tr → OC (QB 64) Dig (Option (List UInt8 × Tr)))
    (src : Source) (p : LivePairs) (claims : Census) (t : Tr) :
    finishJointOC (fun _ => (none : Option Wide)) attachOC src p claims t = .ret none := by
  unfold finishJointOC
  cases finishCensusProjection ⟨p.next, claims⟩ <;> rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Cursor
  premises c := c = .inC
  honestAccepts c := (∀ (tag : MTag) (g : StageGeom) (J : JointGeo) (ev : Census → Option Unit)
      (attachOC : Unit → Unit → Tr → OC (QB 64) Dig (Option (List UInt8 × Tr))) (before : State (Owner Unit))
      (seg : StageSeg) (pairs : LivePairs) (claims : Census) (t : Tr), before.cursor = c →
      writeJOutOC (QLTree.lrV2OC (L := 64)) tag g J ev attachOC before seg pairs claims t
        = .ret (.error "joint output must use the existing OUT-C cursor and bound root"))
    ∧ ∀ (attachOC : Unit → Unit → Tr → OC (QB 64) Dig (Option (List UInt8 × Tr))) (p : LivePairs) (claims : Census)
      (t : Tr), finishJointOC (fun _ => (none : Option Unit)) attachOC () p claims t = .ret none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨.inC, rfl, fun tag g J ev attachOC before seg pairs claims t hc =>
    ncJOut_cursor tag g J ev attachOC before seg pairs claims t (by rw [hc]; decide),
    fun attachOC p claims t => ncFinish_none attachOC () p claims t⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLEmitJOut
