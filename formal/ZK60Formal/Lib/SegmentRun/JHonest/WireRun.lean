/-
The installed 28-frame dispatcher. Block headers read the live position
before the block digest absorb. Stage backends produce the existing
local slot/opening objects; this driver does not assert their laws.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.Bookends
import ZK60Formal.Lib.SegmentRun.JHonest.BlockWire
import ZK60Formal.Lib.SegmentRun.JHonest.ScheduledTrace

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.WireRun

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open JRunInterface (State Frame Cursor)

abbrev RunState (Source : Type) := State (Bookends.Owner Source)
abbrev LocalBlock (Source : Type) :=
  (k : Fin blocks) → RunState Source → Except String (ZK60.J.Blk.JFrame × LivePairs × Census × Tr)

/-- The same visited state selects the block, opens its transcript
position, absorbs the public block digest, and supplies the callback's
linear owner. The callback's transcript is already post-tower. -/
def emitBlock {Source : Type} (H : HIn → Dig) (tag : MTag) (bdig : ℕ → Dig)
    (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool)
    (prove : LocalBlock Source) (k : Fin blocks) (before : RunState Source) :
    Except String (RunState Source × Frame) := do
  if before.cursor ≠ .block k ∨ before.root ≠ some before.owner.sourceSeal.root then
    .error "joint block requires its reached cursor and bound root"
  else
    let start := posTag H before.transcript
    let inBlock := { before with transcript := jStageAbsC H bdig k.val before.transcript }
    let (f, pairs, census, ending) ← prove k inBlock
    let bytes ← BlockWire.encodeInstalledJBlock H tag (geom k) (rev2 k) k f before.binding start (posTag H ending)
    let after : RunState Source := ⟨(Cursor.block k).next, ending, before.binding, before.root,
      ⟨pairs.next, census⟩, ⟨before.owner.sourceSeal, pairs⟩⟩
    .ok (after, bytes)

theorem emitBlock_cuts {Source : Type} (H : HIn → Dig) (tag : MTag) (bdig : ℕ → Dig)
    (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool) (prove : LocalBlock Source)
    (k : Fin blocks) (before after : RunState Source) (frame : Frame)
    (h : emitBlock H tag bdig geom rev2 prove k before = .ok (after, frame)) :
    ∃ f ps cs tr,
      prove k { before with transcript := jStageAbsC H bdig k.val before.transcript } = .ok (f, ps, cs, tr) ∧
      BlockWire.encodeInstalledJBlock H tag (geom k) (rev2 k) k f before.binding
        (posTag H before.transcript) (posTag H tr) = .ok frame ∧
      after.binding = before.binding ∧ after.root = before.root ∧
      after.owner.sourceSeal = before.owner.sourceSeal ∧ after.transcript = tr ∧
      after.cursor = (Cursor.block k).next := by
  unfold emitBlock at h
  split at h
  · cases h
  · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨f, ps, cs, tr⟩, hp, raw, he, hf⟩ := h
    cases hf
    exact ⟨f, ps, cs, tr, hp, he, rfl, rfl, rfl, rfl, rfl⟩

/-- A plan connects only stage-local arithmetic/commitment algorithms.
Its wire step uses the frozen schedule and the concrete framing already
proved in the dedicated writer modules. -/
structure Plan (Ω Source Wide : Type) where
  H : HIn → Dig
  tag : MTag
  stmtD : Dig → Dig
  inGeom : StageGeom
  outGeom : StageGeom
  blockGeom : Fin blocks → Geom
  blockRev2 : Fin blocks → Bool
  blockDigest : ℕ → Dig
  makeIn : Ω → Bookends.LocalEndpoint Source
  makeOut : Ω → Bookends.LocalEndpoint Source
  makeBlock : Ω → LocalBlock Source
  evalClaims : Census → Option Wide
  attach : Ω → Source → Wide → Tr → Option (List UInt8 × Tr)

def Plan.step {Ω Source Wide : Type} (P : Plan Ω Source Wide) (c : Cursor)
    (ω : Ω) (s : RunState Source) : Except Unit (RunState Source × Frame) :=
  let run := match c with
    | .inC => Bookends.emitJIn P.H P.stmtD P.tag P.inGeom (P.makeIn ω) s
    | .block k => emitBlock P.H P.tag P.blockDigest P.blockGeom P.blockRev2 (P.makeBlock ω) k s
    | .outC => (Bookends.emitJOut P.H P.tag P.outGeom OutWire.shield3bOutJointGeo
        P.evalClaims (P.attach ω) (P.makeOut ω) s).map (fun (out : Bookends.FinalOut Source Wide) => (out.state, out.frame))
    | .done => .error "no additional joint frame after OUT-C"
  run.mapError (fun _ => ())

/-- Refusal events still need to cover the actual failing step. This
structure carries the local event proof without replacing the step by
a supplied abstract accepted frame. -/
structure LocalReady {Ω Source Wide : Type} (Θ : Type) (P : Plan Ω Source Wide) (c : Cursor) where
  ready : Ω → RunState Source → Prop
  events : List (RefusalEvent Ω Θ)
  cover : ∀ ω s, ready ω s → P.step c ω s = .error () → ∃ e ∈ events, e.fires ω

def part {Ω Source Wide Θ : Type} (P : Plan Ω Source Wide) (c : Cursor) (L : LocalReady Θ P c) :
    TracedSegment Ω (RunState Source) Frame Θ :=
  ⟨P.step c, L.ready, L.events, L.cover⟩

def drive {Ω Source Wide Θ : Type} (P : Plan Ω Source Wide)
    (L : ∀ c, LocalReady Θ P c) (ω : Ω) (start : RunState Source) : Trace (RunState Source) Frame :=
  runTrace ω (ScheduledTrace.scheduledParts (fun c => part P c (L c))) start

/-- A published success comes from these concrete bookends and indexed
block writers on the same visited state, with precisely 28 frames. -/
theorem drive_structural {Ω Source Wide Θ : Type} (P : Plan Ω Source Wide)
    (L : ∀ c, LocalReady Θ P c) (ω : Ω) (start : RunState Source) (frames : List Frame)
    (h : JRunInterface.completedFrames (drive P L ω start) = .ok frames) :
    frames.length = segments ∧ (drive P L ω start).endState.cursor = .done ∧
      (drive P L ω start).visitedStates.map State.cursor = JRunInterface.orderedCursors ++ [.done] :=
  ScheduledTrace.scheduledCompletedFrames_structural (fun c => part P c (L c)) ω start frames h

/-! A writer handoff fixture. The local input is a toy already-produced
block object. This exercises both tag cuts through the real wire, not
native block sumcheck or its tower verifier. -/
private def tDig (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def tH (q : HIn) : Dig := tDig (q.msg.headD 0 * 3 + q.msg[32]?.getD 0 * 11)
private def tPrepared : PreparedPairSource :=
  ⟨List.replicate (planes * width) Fp.zero, List.replicate sites (Fp.zero, Fp.zero), by simp, by simp⟩
private def tSeal : Bookends.SealedJSource Unit := ⟨(), tDig 12, tPrepared, fun _ => Fp.zero⟩
private def tK : Fin blocks := ⟨0, by decide⟩
private def tGeom : Geom := ⟨[(0, 0, 1)], [1], 1, 1, 1, 0, 1, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 2 ^ 22⟩
private def tTag : MTag := .legacy
private def tColumn : Column := ⟨0, [Fp.new 5], tDig 19, []⟩
private def tRoot : Dig := saltLeaf tH tTag (colDigest tH tTag tColumn.col) tColumn.salt
private def tProof : ZK60.J.Blk.JFrame :=
  ⟨tDig 21, tDig 22, tRoot, [⟨Fp2.one, [], [Fp2.zero]⟩], ⟨[Fp2.one], [Fp2.zero], [tColumn]⟩, [42, 61, 37]⟩
private def tBlockDigest : ℕ → Dig := fun _ => tDig 15
private def tState (atBlock : Bool) : RunState Unit :=
  ⟨if atBlock then .block tK else .inC, ⟨tDig 7, 0, some (tDig 18)⟩, tDig 8, some tSeal.root,
    ⟨0, []⟩, ⟨tSeal, ⟨0, []⟩⟩⟩
private def tLocal : LocalBlock Unit := fun k entered =>
  .ok (tProof, entered.owner.pairs, entered.joint.census,
    entered.transcript.absorb tH [90] (tBlockDigest k.val).toList)
private def tRead (atBlock : Bool) : Except String (List UInt8 × Bool) := do
  let s := tState atBlock
  let (after, bytes) ← emitBlock tH tTag tBlockDigest (fun _ => tGeom) (fun _ => true) tLocal tK s
  let (read, ending) ← BlockWire.decodeInstalledJBlock tH tTag tGeom true tK s.binding (posTag tH s.transcript) bytes
  .ok (read.tower, decide (ending = posTag tH after.transcript ∧ after.cursor = Cursor.block ⟨1, by decide⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem blockTag_fixture : tRead true = .ok ([42, 61, 37], true) ∧
    tRead false = .error "joint block requires its reached cursor and bound root" := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = true
  honestAccepts b := tRead b = .ok ([42, 61, 37], true)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨true, rfl, blockTag_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.WireRun
