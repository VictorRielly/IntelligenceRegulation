/-
A stage's real slot loop, with the committed owner and installed census
running alongside the honest proof and its single live transcript.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedSlot
import ZK60Formal.Lib.SegmentRun.JHonest.StageFold

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.OwnedSchedule

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J
open ZK60.HonestClassify (SlotData)
open ZK60.J.Run

structure SlotCursor where
  recs : List SlotRec
  acc : Acc
  emitted : List (Lane × TermClaim)
  tr : Tr
  pairs : LivePairs
  census : Census

def slotStart (head : EndpointSlotHead) (p : LivePairs) (c : Census) : SlotCursor :=
  ⟨[], {}, [], head.beforeSlots, p, c⟩

private def appendSlot (before : SlotCursor) (r : OwnedSlot.SlotRun) (p : LivePairs) (c : Census) :
    SlotProof × SlotCursor :=
  (r.1, ⟨before.recs ++ [r.2.1], r.2.2.1, before.emitted ++ r.2.2.2.1, r.2.2.2.2, p, c⟩)

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
variable (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
variable (stage : Stage) (beta gamma alpha : Fp2)

def advance (s : ℕ) (before : SlotCursor) : Except Unit (SlotProof × SlotCursor) :=
  let hist := histOf beta gamma alpha before.recs
  match sel s with
  | none =>
    (jStSlotProve H (atLog P (elog s)) (D s Fp2.zero) none s hist before.acc before.tr).map
      (fun r => appendSlot before r before.pairs before.census)
  | some lane =>
    (OwnedSlot.proveFromPrepared H (atLog P (elog s)) (D s) prepared stage lane s hist before.acc
      before.tr before.pairs before.census).map (fun r => appendSlot before r.slot r.pairs r.census)

/-- All emitted slots and the final owner/census/authentication
transcript come from the same run. There is no independent slot census
reconstruction underneath the stage framing. -/
def proveLoop : ℕ → ℕ → SlotCursor → Except Unit (List SlotProof × SlotCursor)
  | 0, _, st => .ok ([], st)
  | m + 1, s, st => do
    let (proof, next) ← advance H P elog sel D prepared stage beta gamma alpha s st
    let (tail, last) ← proveLoop m (s + 1) next
    .ok (proof :: tail, last)

private theorem advance_noPair (s : ℕ) (before next : SlotCursor) (proof : SlotProof)
    (hs : sel s = none)
    (h : advance H P elog sel D prepared stage beta gamma alpha s before = .ok (proof, next)) :
    ∃ r, jStSlotProve H (atLog P (elog s)) (D s Fp2.zero) none s
      (histOf beta gamma alpha before.recs) before.acc before.tr = .ok r ∧
      (proof, next) = appendSlot before r before.pairs before.census := by
  unfold advance at h
  rw [hs] at h
  cases he : jStSlotProve H (atLog P (elog s)) (D s Fp2.zero) none s
      (histOf beta gamma alpha before.recs) before.acc before.tr with
  | error e => simp [he, Except.map] at h
  | ok r => exact ⟨r, rfl, (by simpa [he, Except.map] using h.symm)⟩

private theorem advance_withPair (s : ℕ) (lane : Lane) (before next : SlotCursor) (proof : SlotProof)
    (hs : sel s = some lane)
    (h : advance H P elog sel D prepared stage beta gamma alpha s before = .ok (proof, next)) :
    ∃ r, OwnedSlot.proveFromPrepared H (atLog P (elog s)) (D s) prepared stage lane s
        (histOf beta gamma alpha before.recs) before.acc before.tr before.pairs before.census = .ok r ∧
      (proof, next) = appendSlot before r.slot r.pairs r.census := by
  unfold advance at h
  rw [hs] at h
  cases he : OwnedSlot.proveFromPrepared H (atLog P (elog s)) (D s) prepared stage lane s
      (histOf beta gamma alpha before.recs) before.acc before.tr before.pairs before.census with
  | error e => simp [he, Except.map] at h
  | ok r => exact ⟨r, rfl, (by simpa [he, Except.map] using h.symm)⟩

/-- Count only the selected real slot edges, in their deployed order. -/
def scheduledSlotTakes (select : ℕ → Option Lane) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, s => (if (select s).isSome then 1 else 0) + scheduledSlotTakes select m (s + 1)

theorem advance_pairCounts (s : ℕ) (before next : SlotCursor) (sp : SlotProof)
    (hp : before.pairs.agrees prepared) (hc : before.pairs.next = before.census.length)
    (h : advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, next)) :
    next.pairs.agrees prepared ∧ next.pairs.next = next.census.length ∧
      next.pairs.next = before.pairs.next + (if (sel s).isSome then 1 else 0) := by
  cases hs : sel s with
  | none =>
    obtain ⟨r, _, hout⟩ := advance_noPair H P elog sel D prepared stage beta gamma alpha s before next sp hs h
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    rw [hn]
    simpa [appendSlot] using (show before.pairs.agrees prepared ∧
      before.pairs.next = before.census.length ∧ before.pairs.next = before.pairs.next from ⟨hp, hc, rfl⟩)
  | some lane =>
    obtain ⟨r, hr, hout⟩ := advance_withPair H P elog sel D prepared stage beta gamma alpha s lane before next sp hs h
    obtain ⟨_, _, hsucc, _, hpa, hca⟩ := OwnedSlot.proveFromPrepared_progress H (atLog P (elog s)) (D s)
      prepared stage lane s (histOf beta gamma alpha before.recs) before.acc before.tr before.pairs before.census r hp hr
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    rw [hn]
    simpa [appendSlot] using (show r.pairs.agrees prepared ∧ r.pairs.next = r.census.length ∧
      r.pairs.next = before.pairs.next + 1 from ⟨hpa, hca, hsucc⟩)

/-- The exact emitted proof-list length and selected owner/census count
come from one fold, preserving the link to the original prepared source. -/
theorem proveLoop_pairCounts : ∀ n s before slots ending,
    before.pairs.agrees prepared → before.pairs.next = before.census.length →
    proveLoop H P elog sel D prepared stage beta gamma alpha n s before = .ok (slots, ending) →
    slots.length = n ∧ ending.pairs.agrees prepared ∧ ending.pairs.next = ending.census.length ∧
      ending.pairs.next = before.pairs.next + scheduledSlotTakes sel n s
  | 0, s, before, slots, ending, hp, hc, h => by
    simp only [proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [scheduledSlotTakes] using (show before.pairs.agrees prepared ∧
      before.pairs.next = before.census.length from ⟨hp, hc⟩)
  | n + 1, s, before, slots, ending, hp, hc, h => by
    simp only [proveLoop, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨sp, next⟩, hf, ⟨tail, last⟩, hr, heq⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨hp', hc', hcount⟩ := advance_pairCounts H P elog sel D prepared stage beta gamma alpha s before next sp hp hc hf
    obtain ⟨hlen, hpa, hca, hn⟩ := proveLoop_pairCounts n (s + 1) next tail last hp' hc' hr
    refine ⟨by simp [hlen], hpa, hca, ?_⟩
    rw [hn, hcount, scheduledSlotTakes, Nat.add_assoc]

open ZK60.HonestClassify (SlotSum slotC slotD)
open ZK60.Circuit (GF gP)

section LocalArithmetic
variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- A local polynomial obligation on the actual strategy selected by the
sender. At a selected slot it is checked on `ownSlotData` using the
current owner's pair, not on a separate unmodified terminal callback. -/
def EdgeArithmetic (s : ℕ) (before : SlotCursor) : Prop :=
  let Q := atLog P (elog s)
  let hist := histOf beta gamma alpha before.recs
  let valid := fun sd => ∀ df, Q.define s hist (before.tr.challengeFp2Vec H (Q.draws s)).1 = .ok df →
    SlotSum Q U sd s hist before.acc df (slotC H Q s before.tr)
  match sel s with
  | none => valid (D s Fp2.zero)
  | some lane => ∀ pair next, before.pairs.take stage lane = some (pair, next) →
      valid (OwnedSlot.ownSlotData Q (D s) lane (OwnedSlot.sourcePlane prepared before.pairs.next) pair)

/-- Arithmetic is required at producer states reached from this cursor,
not at each arbitrary transcript in the branch's entire type. -/
def LoopArithmetic : ℕ → ℕ → SlotCursor → Prop
  | 0, _, _ => True
  | n + 1, s, before =>
    EdgeArithmetic H P elog sel D prepared stage beta gamma alpha U s before ∧
      ∀ sp next, advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, next) →
        LoopArithmetic n (s + 1) next

theorem advance_readback (hU : U ^ 2 = algebraMap GF K 7)
    (s : ℕ) (before next : SlotCursor) (sp : SlotProof)
    (hd : 1 ≤ slotD (atLog P (elog s)) s) (hdp : slotD (atLog P (elog s)) s < gP)
    (ha : EdgeArithmetic H P elog sel D prepared stage beta gamma alpha U s before)
    (h : advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, next)) :
    ∃ r a ios ending, jStSlotStep H (atLog P (elog s)) (sel s) s
        (histOf beta gamma alpha before.recs) sp before.acc before.tr = .ok (r, a, ios, ending) ∧
      next.recs = before.recs ++ [r] ∧ next.acc = a ∧ next.emitted = before.emitted ++ ios ∧ next.tr = ending := by
  cases hs : sel s with
  | none =>
    obtain ⟨r, hr, hout⟩ := advance_noPair H P elog sel D prepared stage beta gamma alpha s before next sp hs h
    simp only [EdgeArithmetic, hs] at ha
    have hv := jStSlotStep_of_prove H (atLog P (elog s)) U hU (D s Fp2.zero) none s
      (histOf beta gamma alpha before.recs) before.acc before.tr r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 hd hdp ha hr
    have hp := congrArg Prod.fst hout
    change sp = _ at hp
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    rw [hp, hn]
    exact ⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, by simpa [appendSlot] using hv, rfl, rfl, rfl, rfl⟩
  | some lane =>
    obtain ⟨z, hz, hout⟩ := advance_withPair H P elog sel D prepared stage beta gamma alpha s lane before next sp hs h
    obtain ⟨pair, ht, hr, _, _, _⟩ := OwnedSlot.proveOwnedSlot_trace H (atLog P (elog s)) (D s)
      (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s (histOf beta gamma alpha before.recs)
      before.acc before.tr before.pairs before.census z hz
    simp only [EdgeArithmetic, hs] at ha
    let r := z.slot
    have hv := jStSlotStep_of_prove H (atLog P (elog s)) U hU
      (OwnedSlot.ownSlotData (atLog P (elog s)) (D s) lane (OwnedSlot.sourcePlane prepared before.pairs.next) pair)
      (some lane) s (histOf beta gamma alpha before.recs) before.acc before.tr
      r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 hd hdp (ha pair z.pairs ht) hr
    have hp := congrArg Prod.fst hout
    change sp = _ at hp
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    rw [hp, hn]
    exact ⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, by simpa [appendSlot, r] using hv, rfl, rfl, rfl, rfl⟩

/-- The installed verifier consumes the same proof list and ends at the
same transcript, slot records, accumulator, and routed records. -/
theorem proveLoop_readback (hU : U ^ 2 = algebraMap GF K 7)
    (hdeg : ∀ s, s < P.geom.slots.length → 1 ≤ slotD (atLog P (elog s)) s ∧ slotD (atLog P (elog s)) s < gP) :
    ∀ n s before slots ending, s + n ≤ P.geom.slots.length →
      LoopArithmetic H P elog sel D prepared stage beta gamma alpha U n s before →
      proveLoop H P elog sel D prepared stage beta gamma alpha n s before = .ok (slots, ending) →
      jStSlotsLoop H P elog sel beta gamma alpha before.recs s slots before.acc before.emitted before.tr =
        .ok (ending.recs, ending.acc, ending.emitted, ending.tr)
  | 0, s, before, slots, ending, _, _, h => by
    simp only [proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | n + 1, s, before, slots, ending, hmax, ha, h => by
    simp only [proveLoop, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨sp, next⟩, hf, ⟨tail, last⟩, hr, heq⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hd := hdeg s (by omega)
    obtain ⟨r, a, ios, ending, hv, hrec, hacc, hios, ht⟩ :=
      advance_readback H P elog sel D prepared stage beta gamma alpha U hU s before next sp hd.1 hd.2 ha.1 hf
    simp only [jStSlotsLoop, hv]
    rw [← hrec, ← hacc, ← hios, ← ht]
    exact proveLoop_readback hU hdeg n (s + 1) next tail last (by omega) (ha.2 sp next hf) hr

end LocalArithmetic

/-- Mount the same native pre-slot head as the installed IN-C verifier,
including its refusal before the stage draws and slot-zero entry. -/
def ownedIncSlots (V : IncV) (roots : EndpointSlotRoots)
    (data : (ch : List Fp2) → (s : ℕ) → Fp2 →
      SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (source : PreparedPairSource) (pairs : LivePairs) (census : Census) (t : Tr) :
    Except Unit (List SlotProof × SlotCursor) :=
  let h := jIncSlotHead H V roots t
  if incAlphaBad (incCtx V.pub h.draws) then .error () else
    proveLoop H (V.bp (incCtx V.pub h.draws)) (incElog V.pub V.geo.bLogN) jIncSel
      (data h.draws) source .inC Fp2.zero Fp2.zero Fp2.zero V.lay.ns 0 (slotStart h pairs census)

/-- OUT-C runs at its one declared width and enters its selected input
slot from the same owner and census left by the preceding block. -/
def ownedOutcSlots (V : OutcV) (roots : EndpointSlotRoots)
    (data : (s : ℕ) → Fp2 → SlotData (atLog V.bp V.bp.endpointLogN))
    (source : PreparedPairSource) (pairs : LivePairs) (census : Census) (t : Tr) :
    Except Unit (List SlotProof × SlotCursor) :=
  let h := jOutcSlotHead H V roots t
  let bga := OutcV.bga h.draws
  if outcAlphaBad h.draws then .error () else
    proveLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel data source .outC
      bga.1 bga.2.1 bga.2.2 V.lay.ns 0 (slotStart h pairs census)

/-! The block verifier has a different refusal string for a bad route.
Its accepting slot and loop results nevertheless coincide. -/
open ZK60.J.Blk (selected routeCheck routeOk jSlotStep jSlotsLoop)

private theorem ownBlockAcceptStep (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (tr : Tr)
    (r : SlotRec) (acc' : Acc) (ios : List (Lane × TermClaim)) (tr' : Tr)
    (h : jStSlotStep H P (selected k s) s hist sp acc tr = .ok (r, acc', ios, tr')) :
    jSlotStep H P k s hist sp acc tr = .ok (r, acc', ios, tr') := by
  have hs := (jStSlotStep_ok H P (selected k s) s hist sp acc tr r acc' ios tr' h).1
  have hb : routeCheck H P k s hist tr = .ok () := by
    cases hsel : selected k s with
    | none => simp [routeCheck, hsel]
    | some lane =>
      cases hdf : P.define s hist (tr.challengeFp2Vec H (P.draws s)).1 with
      | error e => simp [jStRoute, hsel, hdf] at hs
      | ok df =>
        cases hroute : routeOk lane df.tabs with
        | false => simp [jStRoute, hsel, hdf, hroute] at hs
        | true => simp [routeCheck, hsel, hdf, hroute]
  unfold jStSlotStep at h
  unfold jSlotStep
  simpa only [hb, hs, Bind.bind, Except.bind] using h

/-- A matching stage-style fold for the block's own selected lanes is
accepted by the installed block loop with the same output. -/
theorem ownBlock_accept_loop (k : ℕ) (b g a : Fp2) :
    ∀ slots recs s acc ios tr result,
      jStSlotsLoop H P (fun _ => P.endpointLogN) (selected k) b g a recs s slots acc ios tr = .ok result →
      jSlotsLoop H P k b g a recs s slots acc ios tr = .ok result
  | [], _, _, _, _, _, _, h => h
  | sp :: tail, recs, s, acc, ios, tr, result, h => by
    change (match jStSlotStep H P (selected k s) s (histOf b g a recs) sp acc tr with
      | .error e => Except.error e
      | .ok (r, a', ios', tr') =>
        jStSlotsLoop H P (fun _ => P.endpointLogN) (selected k) b g a (recs ++ [r]) (s+1) tail a' (ios ++ ios') tr') = Except.ok result at h
    cases hs : jStSlotStep H P (selected k s) s (histOf b g a recs) sp acc tr with
    | error e => simp [hs] at h
    | ok r =>
      obtain ⟨r, a', ios', tr'⟩ := r
      have hb := ownBlockAcceptStep H P k s (histOf b g a recs) sp acc tr r a' ios' tr' hs
      simp only [hs] at h
      simp only [jSlotsLoop, hb]
      exact ownBlock_accept_loop k b g a tail (recs ++ [r]) (s+1) a' (ios ++ ios') tr' result h

namespace Fixture

private def fixturePrepared : PreparedPairSource :=
  ⟨List.replicate (planes * width) Fp.zero, List.replicate sites (Fp.zero, Fp.zero), by simp, by simp⟩

private def initial : SlotCursor := ⟨[], {}, [], StageSlot.fixtureStart, ⟨0, []⟩, []⟩

private def read (consume : Bool) : Option (ℕ × ℕ × ℕ) := do
  let P := StageSlot.fixtureParams
  let sel := fun _ : ℕ => if consume then some Lane.output else none
  let (slots, after) ← (proveLoop StageSlot.fixtureHash P (fun _ => 0) sel (fun _ _ => StageSlot.fixtureData)
    fixturePrepared .inC Fp2.zero Fp2.zero Fp2.zero 1 0 initial).toOption
  let (recs, _, _, _) ← (jStSlotsLoop StageSlot.fixtureHash P (fun _ => 0) sel
    Fp2.zero Fp2.zero Fp2.zero [] 0 slots {} [] StageSlot.fixtureStart).toOption
  some (recs.length, after.pairs.next, after.census.length)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem slotLoop_fixture : read false = some (1, 0, 0) ∧ read true = none := by
  decide +kernel

end Fixture

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = false
  honestAccepts b := Fixture.read b = some (1, 0, 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨false, rfl, Fixture.slotLoop_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
