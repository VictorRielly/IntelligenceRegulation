/-
J8 endpoint bookends. IN-C's wire start is before bind_root.
OUT-C's end tag is after the attached proof of the same committed source.
The stage and tower witness algorithms are separate components.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.CensusFold
import ZK60Formal.Lib.SegmentRun.JHonest.InWire

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.Bookends

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open JRunInterface (State Frame Cursor JointProgress)

/-- A source is committed including its fresh unused words. Before the
root absorb there is no usable bound root in the run state. -/
structure SealedJSource (Source : Type) where
  source : Source
  root : Dig
  prepared : PreparedPairSource
  filler : Fin pairFillerCount → Fp

def sealJSource {Source : Type} (commit : List Fp → Option (Source × Dig))
    (prepared : PreparedPairSource) (filler : Fin pairFillerCount → Fp) : Option (SealedJSource Source) :=
  (commit (prepared.filled filler)).map fun p => ⟨p.1, p.2, prepared, filler⟩

theorem sealJSource_reads_filled {Source : Type} (commit : List Fp → Option (Source × Dig))
    (prepared : PreparedPairSource) (filler : Fin pairFillerCount → Fp) (out : SealedJSource Source)
    (h : sealJSource commit prepared filler = some out) :
    commit (prepared.filled filler) = some (out.source, out.root) ∧
      out.prepared = prepared ∧ out.filler = filler := by
  cases hm : commit (prepared.filled filler) with
  | none => simp [sealJSource, hm] at h
  | some payload =>
    obtain ⟨src, root⟩ := payload
    have he : out = ⟨src, root, prepared, filler⟩ := by simpa [sealJSource, hm] using h.symm
    subst out
    exact ⟨rfl, rfl, rfl⟩

structure Owner (Source : Type) where
  sourceSeal : SealedJSource Source
  pairs : LivePairs

def freshJState {Source : Type} (binding : Dig) (t : Tr) (sourceSeal : SealedJSource Source) :
    State (Owner Source) :=
  ⟨.inC, t, binding, none, ⟨0, []⟩, ⟨sourceSeal, sourceSeal.prepared.start⟩⟩

theorem freshJState_agrees {Source : Type} (binding : Dig) (t : Tr) (sourceSeal : SealedJSource Source) :
    let s := freshJState binding t sourceSeal
    s.owner.pairs.agrees sourceSeal.prepared ∧ s.joint.nextPair = s.owner.pairs.next ∧ s.joint.census = [] :=
  ⟨sourceSeal.prepared.start_agrees, rfl, rfl⟩

structure BoundIn (Source : Type) where
  wireStart : Dig
  state : State (Owner Source)

/-- Capture the tag at the frame entry, then bind the sealed root on
that same transcript. The native root binder refuses an unkeyed run. -/
def enterJIn {Source : Type} (H : HIn → Dig) (stmtD : Dig → Dig) (s : State (Owner Source)) :
    Except String (BoundIn Source) :=
  if s.cursor = .inC ∧ s.root = none ∧ s.transcript.key.isSome = true then
    let root := s.owner.sourceSeal.root
    let after : State (Owner Source) :=
      ⟨s.cursor, jBindRootC H stmtD s.binding root s.transcript, s.binding, some root, s.joint, s.owner⟩
    .ok ⟨posTag H s.transcript, after⟩
  else .error "joint input must start unbound at the keyed IN-C cursor"

theorem enterJIn_cuts {Source : Type} (H : HIn → Dig) (stmtD : Dig → Dig) (s : State (Owner Source))
    (opened : BoundIn Source) (h : enterJIn H stmtD s = .ok opened) :
    opened.wireStart = posTag H s.transcript ∧ opened.state.root = some s.owner.sourceSeal.root ∧
      opened.state.transcript = jBindRootC H stmtD s.binding s.owner.sourceSeal.root s.transcript ∧
      opened.state.binding = s.binding ∧ opened.state.owner = s.owner ∧ opened.state.joint = s.joint := by
  unfold enterJIn at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases h

structure Finished (Wide Proof : Type) where
  afterEndpoint : Tr
  census : Census
  wide : Wide
  proof : Proof
  afterTower : Tr

/-- The owner's count and census checks precede construction of the
wide claim and the attached proof from the originating sealed source. -/
def finishJoint {Source Wide Proof : Type}
    (evalClaims : Census → Option Wide) (attach : Source → Wide → Tr → Option (Proof × Tr))
    (src : Source) (p : LivePairs) (claims : Census) (afterEndpoint : Tr) : Option (Finished Wide Proof) := do
  let c ← finishCensusProjection ⟨p.next, claims⟩
  let w ← evalClaims c
  let (pr, afterTower) ← attach src w afterEndpoint
  some ⟨afterEndpoint, c, w, pr, afterTower⟩

theorem finishJoint_trace {Source Wide Proof : Type}
    (evalClaims : Census → Option Wide) (attach : Source → Wide → Tr → Option (Proof × Tr))
    (src : Source) (p : LivePairs) (claims : Census) (afterEndpoint : Tr) (out : Finished Wide Proof)
    (h : finishJoint evalClaims attach src p claims afterEndpoint = some out) :
    finishCensusProjection ⟨p.next, claims⟩ = some out.census ∧
      evalClaims out.census = some out.wide ∧ out.afterEndpoint = afterEndpoint ∧
      attach src out.wide afterEndpoint = some (out.proof, out.afterTower) := by
  simp only [finishJoint, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, w, hw, ⟨pr, t⟩, ha, he⟩ := h
  change some ⟨afterEndpoint, c, w, pr, t⟩ = some out at he
  cases he
  exact ⟨hc, hw, rfl, ha⟩

structure FinalOut (Source Wide : Type) where
  finished : Finished Wide (List UInt8)
  frame : Frame
  state : State (Owner Source)

private def stateAfter {Source : Type} (before : State (Owner Source))
    (cursor : Cursor) (pairs : LivePairs) (census : Census) (t : Tr) : State (Owner Source) :=
  ⟨cursor, t, before.binding, before.root, ⟨pairs.next, census⟩, ⟨before.owner.sourceSeal, pairs⟩⟩

/-- Thread the earlier source and binding through the same OUT-C
frame. The encode step takes the pre-endpoint tag and the post-tower
tag; the transcript and bytes are both from this returned finish. -/
def writeJOutFrame {Source Wide : Type}
    (H : HIn → Dig) (tag : MTag) (g : StageGeom) (J : ZK60.B6b.TowerExec.JointGeo)
    (evalClaims : Census → Option Wide) (attach : Source → Wide → Tr → Option (List UInt8 × Tr))
    (before : State (Owner Source)) (seg : StageSeg) (pairs : LivePairs) (claims : Census) (afterEndpoint : Tr) :
    Except String (FinalOut Source Wide) := do
  if before.cursor ≠ .outC ∨ before.root ≠ some before.owner.sourceSeal.root then
    .error "joint output must use the existing OUT-C cursor and bound root"
  else
    let _ ← InWire.validateStageWireShape g seg
    let finished ← match finishJoint evalClaims attach before.owner.sourceSeal.source pairs claims afterEndpoint with
      | some finished => .ok finished
      | none => .error "joint output census or attachment refused"
    let frame ← OutWire.encodeInstalledJOut g J (RetainedFrontier.packOut H tag g) seg finished.proof
      before.binding (posTag H before.transcript) (posTag H finished.afterTower)
    .ok ⟨finished, frame, stateAfter before .done pairs finished.census finished.afterTower⟩

theorem writeJOutFrame_cuts {Source Wide : Type}
    (H : HIn → Dig) (tag : MTag) (g : StageGeom) (J : ZK60.B6b.TowerExec.JointGeo)
    (evalClaims : Census → Option Wide) (attach : Source → Wide → Tr → Option (List UInt8 × Tr))
    (before : State (Owner Source)) (seg : StageSeg) (pairs : LivePairs) (claims : Census) (afterEndpoint : Tr)
    (out : FinalOut Source Wide)
    (h : writeJOutFrame H tag g J evalClaims attach before seg pairs claims afterEndpoint = .ok out) :
    InWire.validateStageWireShape g seg = .ok () ∧
    finishJoint evalClaims attach before.owner.sourceSeal.source pairs claims afterEndpoint = some out.finished ∧
    OutWire.encodeInstalledJOut g J (RetainedFrontier.packOut H tag g) seg out.finished.proof
      before.binding (posTag H before.transcript) (posTag H out.finished.afterTower) = .ok out.frame ∧
    out.state.owner.sourceSeal = before.owner.sourceSeal ∧ out.state.root = before.root ∧
    out.state.transcript = out.finished.afterTower ∧ out.state.binding = before.binding ∧
    out.state.cursor = .done := by
  unfold writeJOutFrame at h
  split at h
  · cases h
  · cases hs : InWire.validateStageWireShape g seg with
    | error e => simp [hs, Bind.bind, Except.bind] at h
    | ok u =>
      cases u
      cases hf : finishJoint evalClaims attach before.owner.sourceSeal.source pairs claims afterEndpoint with
      | none => simp [hs, hf, Bind.bind, Except.bind] at h
      | some fin =>
        cases he : OutWire.encodeInstalledJOut g J (RetainedFrontier.packOut H tag g) seg fin.proof
            before.binding (posTag H before.transcript) (posTag H fin.afterTower) with
        | error e => simp [hs, hf, he, Bind.bind, Except.bind] at h
        | ok frame =>
          have ho : out = ⟨fin, frame, stateAfter before .done pairs fin.census fin.afterTower⟩ := by
            simpa [hs, hf, he, Bind.bind, Except.bind] using h.symm
          subst out
          exact ⟨rfl, rfl, he, rfl, rfl, rfl, rfl, rfl⟩


/-- The stage arithmetic and opening backends return one transition,
including the advanced owner, actual census and transcript cut. -/
abbrev LocalEndpoint (Source : Type) :=
  State (Owner Source) → Except String (StageSeg × LivePairs × Census × Tr)

/-- Bind before proving IN-C, but use the prebind start in the wire
header. The same backend call supplies all the next state fields. -/
def emitJIn {Source : Type} (H : HIn → Dig) (stmtD : Dig → Dig) (tag : MTag)
    (g : StageGeom) (prove : LocalEndpoint Source) (before : State (Owner Source)) :
    Except String (State (Owner Source) × Frame) := do
  let opened ← enterJIn H stmtD before
  let (seg, pairs, claims, ending) ← prove opened.state
  let frame ← InWire.encodeInstalledJIn H tag g seg opened.state.owner.sourceSeal.root
    opened.state.binding opened.wireStart (posTag H ending)
  .ok (stateAfter opened.state Cursor.inC.next pairs claims ending, frame)

/-- Start OUT-C from the visited state and use the one resulting
endpoint tuple. The tag of that tuple is not its trailer; the attachment
advances the transcript inside `writeJOutFrame`. -/
def emitJOut {Source Wide : Type} (H : HIn → Dig) (tag : MTag) (g : StageGeom)
    (J : ZK60.B6b.TowerExec.JointGeo) (evalClaims : Census → Option Wide)
    (attach : Source → Wide → Tr → Option (List UInt8 × Tr)) (prove : LocalEndpoint Source)
    (before : State (Owner Source)) : Except String (FinalOut Source Wide) := do
  let (seg, pairs, claims, ending) ← prove before
  writeJOutFrame H tag g J evalClaims attach before seg pairs claims ending

theorem emitJOut_local {Source Wide : Type} (H : HIn → Dig) (tag : MTag) (g : StageGeom)
    (J : ZK60.B6b.TowerExec.JointGeo) (evalClaims : Census → Option Wide)
    (attach : Source → Wide → Tr → Option (List UInt8 × Tr)) (prove : LocalEndpoint Source)
    (before : State (Owner Source)) (out : FinalOut Source Wide)
    (h : emitJOut H tag g J evalClaims attach prove before = .ok out) :
    ∃ seg pairs claims ending, prove before = .ok (seg, pairs, claims, ending) ∧
      writeJOutFrame H tag g J evalClaims attach before seg pairs claims ending = .ok out := by
  unfold emitJOut at h
  rw [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨⟨seg, pairs, claims, ending⟩, hs, hw⟩ := h
  exact ⟨seg, pairs, claims, ending, hs, hw⟩

/-! The executable fixture checks the keyed root bind, not the whole IN-C stage. -/
private def testDig (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def testHash (q : HIn) : Dig := testDig (q.msg.headD 0 + (q.key.map (fun d => d.toList.headD 0)).getD 0)
private def testPrepared : PreparedPairSource :=
  ⟨List.replicate (planes * width) Fp.zero, List.replicate sites (Fp.zero, Fp.zero), by simp, by simp⟩
private def testSeal : SealedJSource Unit := ⟨(), testDig 9, testPrepared, fun _ => Fp.zero⟩
private def testStart (keyed : Bool) : State (Owner Unit) :=
  freshJState (testDig 5) ⟨testDig 7, 0, if keyed then some (testDig 11) else none⟩ testSeal
private def testEntered (keyed : Bool) : Except String (Dig × Option Dig) := do
  let w ← enterJIn testHash id (testStart keyed)
  .ok (w.wireStart, w.state.root)

theorem inputBookend_fixture :
    testEntered true = .ok (posTag testHash (testStart true).transcript, some (testDig 9)) := rfl

theorem inputBookend_refuses_unkeyed :
    testEntered false = .error "joint input must start unbound at the keyed IN-C cursor" := rfl

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises keyed := keyed = true
  honestAccepts keyed :=
    testEntered keyed = .ok (posTag testHash (testStart keyed).transcript, some (testDig 9))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨true, rfl, inputBookend_fixture⟩

end ZK60.Lib.SegmentRun.JHonest.Bookends
