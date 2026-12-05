/-
Feed the one owned-slot run straight into the native endpoint opening
schedule. Its resulting pair owner and census are the values handed to
the bookends. Polynomial/opening generation remains table-local.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.Bookends
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.OwnedEndpoints

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData)

/-- The three root-specific honest opening algorithms. For the concrete
profile these are separate PCS routines with their own laws. -/
structure LocalOpenings where
  m : Dig → List Block.MaskFunctional → Tr → Except String Block.MaskOpening
  a : Dig → List Block.ZClaim → Tr → Except String Block.OpeningZk
  h : List Fp2 → Dig → List Block.ZClaim → Tr → Except String Block.OpeningZk

structure Opened where
  maskProof : Block.MaskOpening
  aProof : Block.OpeningZk
  hProof : Block.OpeningZk
  afterM : Tr
  afterA : Tr
  afterH : Tr

/-- Opening generators return only bytes/objects. The installed
phase readers derive the transcript used to enter each next phase. -/
def openM_A_H (D : LocalOpenings) (check : Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (verifyM : Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (verifyPCS : Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)
    (head : EndpointSlotHead) (nFunctional : ℕ) (outStage : Bool) (logup : Block.ZClaim)
    (st : OwnedSchedule.SlotCursor) : Except String Opened := do
  let acc := st.acc
  let fs := acc.fs ++ acc.hostFs
  if fs.length ≠ nFunctional then .error "classifier stage functional count" else
    let m ← D.m head.m fs st.tr
    let afterM ← verifyM head.m fs m st.tr
    if outStage && !acc.claims.out.isEmpty then .error "classifier stage OUT-C: output endpoint claim" else
      let _ ← check .a acc.claims.a afterM
      let a ← D.a head.a acc.claims.a afterM
      let afterA ← verifyPCS .a head.a acc.claims.a a afterM
      let hs := acc.claims.h ++ [logup]
      let _ ← check .h hs afterA
      let h ← D.h head.draws head.h hs afterA
      let afterH ← verifyPCS .h head.h hs h afterA
      .ok ⟨m, a, h, afterM, afterA, afterH⟩

def Opened.core (x : Opened) (head : EndpointSlotHead) (slots : List SlotProof) : Core :=
  ⟨head.a, head.h, head.m, slots, x.maskProof, x.aProof, x.hProof⟩

private def liftLocal {α : Type} (what : String) : Except Unit α → Except String α
  | .ok a => .ok a
  | .error _ => .error what

/-- Keep the producer's pair owner and census only when its routed
records are exactly the records independently read from its proof list.
Use the installed verifier's accumulator and transcript for openings. -/
def readSlots (produced : OwnedSchedule.SlotCursor)
    (native : List SlotRec × Acc × List (Lane × TermClaim) × Tr) : Except String OwnedSchedule.SlotCursor :=
  if produced.emitted = native.2.2.1 then
    .ok { produced with recs := native.1, acc := native.2.1, tr := native.2.2.2 }
  else .error "joint routed census differs from the produced slots"

variable (H : HIn → Dig)

/-- The entire IN-C local transition reads its prepared row/pair owner
from the bound sender state. Authenticated input-token open is after H.
It cannot leave a legacy pending output claim. -/
def inc {Source : Type} (V : IncV) (roots : EndpointSlotRoots) (openings : LocalOpenings)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (token : Dig → List Block.ZClaim → Tr → Except String Block.OpeningZk) :
    Bookends.LocalEndpoint Source := fun before => do
  let head := jIncSlotHead H V roots before.transcript
  let (slots, r) ← liftLocal "joint IN-C owned slot failed" (OwnedSchedule.ownedIncSlots H V roots D
    before.owner.sourceSeal.prepared before.owner.pairs before.joint.census before.transcript)
  let native ← jIncSlots H V (head.slotCore slots) (jIncFrame H V before.transcript)
  let r ← readSlots r native
  let opened ← openM_A_H openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H) head
    V.lay.nFunctionals false V.lay.logupSumClaim r
  let _ ← checkTokenEp H r.acc.claims.inp V.geo.epDataRows V.pub.epN opened.afterH
  let close ← token epRoot r.acc.claims.inp opened.afterH
  let afterToken ← V.epVerify H epRoot r.acc.claims.inp close opened.afterH
  if !r.acc.claims.out.isEmpty then .error "unexpected pending IN-C boundary claim" else
    .ok (⟨none, opened.core head slots, [close]⟩, r.pairs, r.census, afterToken)

/-- OUT-C's local output supplies the exact same pair owner, census and
after-H transcript together. The J attachment itself is written only
in the bookend, on that returned transcript. -/
def outc {Source : Type} (V : OutcV) (roots : EndpointSlotRoots) (openings : LocalOpenings)
    (D : (s : ℕ) → Fp2 → SlotData (atLog V.bp V.bp.endpointLogN)) :
    Bookends.LocalEndpoint Source := fun before => do
  let head := jOutcSlotHead H V roots before.transcript
  let (slots, r) ← liftLocal "joint OUT-C owned slot failed" (OwnedSchedule.ownedOutcSlots H V roots D
    before.owner.sourceSeal.prepared before.owner.pairs before.joint.census before.transcript)
  let native ← jOutcSlots H V (head.slotCore slots) (V.frame H before.transcript)
  let r ← readSlots r native.2
  let opened ← openM_A_H openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H)
        head V.lay.nFunctionals true V.lay.logupSumClaim r
  if !r.acc.claims.inp.isEmpty then .error "unexpected legacy OUT-C input boundary claim" else
    .ok (⟨none, opened.core head slots, []⟩, r.pairs, r.census, opened.afterH)

/-- Replaying slots cannot replace the pair owner or adjust the census. -/
theorem readSlots_custody (producer output : OwnedSchedule.SlotCursor)
    (native : List SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : readSlots producer native = .ok output) :
    producer.emitted = native.2.2.1 ∧ output.pairs = producer.pairs ∧
      output.census = producer.census ∧ output.tr = native.2.2.2 := by
  unfold readSlots at h
  split at h
  · rename_i he
    cases h
    exact ⟨he, rfl, rfl, rfl⟩
  · cases h

private def localReadback (run : Bool) : Except String (UInt64 × UInt64 × UInt64) := do
  let t := StageSlot.fixtureStart
  let r : OwnedSchedule.SlotCursor := ⟨[], {}, [], t, ⟨0, []⟩, []⟩
  let h : EndpointSlotHead := ⟨t.state, t.state, t.state, [Fp2.one], t⟩
  let o : Block.OpeningZk := ⟨[], [], []⟩
  let D : LocalOpenings := ⟨fun _ _ _ => .ok ⟨[], [], []⟩, fun _ _ _ => .ok o,
    fun ch _ _ _ => if ch = h.draws then .ok o else .error "H saw different draws"⟩
  let check : Block.Cm → List Block.ZClaim → Tr → Except String Unit := fun (c : Block.Cm) (_ : List Block.ZClaim) (t' : Tr) =>
    if (c = .a ∧ t'.counter = t.counter + 1) ∨ (c = .h ∧ t'.counter = t.counter + 2) then .ok ()
    else .error "wrong local transcript cut"
  let verifyM : Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr := fun (_ : Dig) (_ : List Block.MaskFunctional) (_ : Block.MaskOpening) (t' : Tr) =>
    .ok { t' with counter := t'.counter + 1 }
  let verifyPCS : Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr := fun (_ : Block.Cm) (_ : Dig) (_ : List Block.ZClaim) (_ : Block.OpeningZk) (t' : Tr) =>
    .ok { t' with counter := t'.counter + 1 }
  let x ← openM_A_H D check verifyM verifyPCS h (if run then 0 else 1) true ⟨[], Fp2.zero⟩ r
  .ok (x.afterM.counter, x.afterA.counter, x.afterH.counter)

set_option maxRecDepth 8192 in
theorem localTranscript_fixture :
    localReadback true = .ok (StageSlot.fixtureStart.counter + 1, StageSlot.fixtureStart.counter + 2,
      StageSlot.fixtureStart.counter + 3) ∧
    localReadback false = .error "classifier stage functional count" := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises x := x = true
  honestAccepts x := localReadback x = .ok (StageSlot.fixtureStart.counter + 1, StageSlot.fixtureStart.counter + 2,
    StageSlot.fixtureStart.counter + 3)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨true, rfl, localTranscript_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.OwnedEndpoints
