/-
The locally generated census equals a replay of the emitted records.
This removes a run-level agreement premise at the shared verifier's
`pushAll` seam. The records are those read from the proof, since the
installed endpoint and block writers run `readSlots` on that proof.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.ReadbackCensus

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData slotProve)
open ZK60.J.Blk (jSlotClaims)
open OwnedSchedule (SlotCursor)

private theorem nonselected_empty (H : HIn → Dig) (P : BlockParams) (D : SlotData P)
    (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) (r : OwnedSlot.SlotRun)
    (h : jStSlotProve H P D none s hist acc t = .ok r) : r.2.2.2.1 = [] := by
  unfold jStSlotProve at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rw [jSlotClaims_none] at h
        cases h
        rfl

section Fold

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
variable (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
variable (stage : Stage) (beta gamma alpha : Fp2)

private theorem advance_census (s : ℕ) (before after : SlotCursor) (sp : SlotProof)
    (h : OwnedSchedule.advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, after)) :
    ∃ rs, after.emitted = before.emitted ++ rs ∧ pushAll before.census stage rs = some after.census := by
  unfold OwnedSchedule.advance at h
  cases hs : sel s with
  | none =>
    rw [hs] at h
    cases hr : jStSlotProve H (atLog P (elog s)) (D s Fp2.zero) none s (histOf beta gamma alpha before.recs) before.acc before.tr with
    | error e => simp [hr, Except.map] at h
    | ok r =>
      have hn := nonselected_empty H (atLog P (elog s)) (D s Fp2.zero) s (histOf beta gamma alpha before.recs) before.acc before.tr r hr
      simp only [hr, Except.map, Except.ok.injEq] at h
      cases h
      exact ⟨r.2.2.2.1, rfl, by rw [hn]; rfl⟩
  | some lane =>
    rw [hs] at h
    cases hr : OwnedSlot.proveFromPrepared H (atLog P (elog s)) (D s) prepared stage lane s (histOf beta gamma alpha before.recs) before.acc
        before.tr before.pairs before.census with
    | error e => simp [hr, Except.map] at h
    | ok r =>
      have hp := OwnedSlot.proveOwnedSlot_trace H (atLog P (elog s)) (D s)
        (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s (histOf beta gamma alpha before.recs) before.acc before.tr
        before.pairs before.census r hr
      obtain ⟨_, _, _, _, _, hp⟩ := hp
      simp only [hr, Except.map, Except.ok.injEq] at h
      cases h
      exact ⟨r.slot.2.2.2.1, rfl, hp⟩

/-- There is precisely one ordered public census replay for the new
records from the successful local slot fold. -/
theorem proveLoop_census : ∀ n s before slots last,
    OwnedSchedule.proveLoop H P elog sel D prepared stage beta gamma alpha n s before = .ok (slots, last) →
    ∃ rs, last.emitted = before.emitted ++ rs ∧ pushAll before.census stage rs = some last.census
  | 0, s, before, slots, last, h => by
    simp only [OwnedSchedule.proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, rfl⟩
  | n + 1, s, before, slots, last, h => by
    simp only [OwnedSchedule.proveLoop, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨sp, next⟩, ha, ⟨tail, st⟩, hb, hc⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨ra, he, hca⟩ := advance_census H P elog sel D prepared stage beta gamma alpha s before next sp ha
    obtain ⟨rb, hf, hcb⟩ := proveLoop_census n (s + 1) next tail st hb
    refine ⟨ra ++ rb, by rw [hf, he, List.append_assoc], ?_⟩
    unfold pushAll at hca hcb ⊢
    rw [List.foldlM_append, hca]
    exact hcb

/-- When the actual wire reader consumed these slots, the records it
returns replay to the same owner census, without a prover-side record
list premise. -/
theorem proveLoop_readSlots_census (n s : ℕ) (before produced replayed : SlotCursor)
    (slots : List SlotProof) (native : List SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h0 : before.emitted = [])
    (h : OwnedSchedule.proveLoop H P elog sel D prepared stage beta gamma alpha n s before = .ok (slots, produced))
    (hr : OwnedEndpoints.readSlots produced native = .ok replayed) :
    pushAll before.census stage native.2.2.1 = some replayed.census := by
  obtain ⟨rs, he, hc⟩ := proveLoop_census H P elog sel D prepared stage beta gamma alpha n s before slots produced h
  have hs := OwnedEndpoints.readSlots_custody produced replayed native hr
  rw [← hs.1, he, h0, List.nil_append, hs.2.2.1]
  exact hc

end Fold

private def readOwnedCensus (admitted : Bool) : Option (List Word2) := do
  let P := StageSlot.fixtureParams
  let H := StageSlot.fixtureHash
  let t := StageSlot.fixtureStart
  let hist := histOf Fp2.zero Fp2.zero Fp2.zero []
  let src : LivePairs := ⟨0, if admitted then [(Fp.new 3, Fp.zero)] else []⟩
  let owned ← (OwnedSlot.proveOwnedSlot H P (fun _ => StageSlot.fixtureData) [Fp.zero]
    .inC .output 0 hist {} t src []).toOption
  let native ← (jStSlotsLoop H P (fun _ => P.endpointLogN) (fun _ => some .output) Fp2.zero Fp2.zero Fp2.zero
    [] 0 [owned.slot.1] {} [] t).toOption
  let written : SlotCursor := ⟨[owned.slot.2.1], owned.slot.2.2.1, owned.slot.2.2.2.1, owned.slot.2.2.2.2,
    owned.pairs, owned.census⟩
  let replayed ← (OwnedEndpoints.readSlots written native).toOption
  let publicRows ← pushAll [] .inC native.2.2.1
  guard (publicRows = replayed.census)
  some (publicRows.map fun x => x.2.value)

set_option maxRecDepth 24576 in
set_option maxHeartbeats 1500000 in
theorem readOwnedCensus_fixture : readOwnedCensus true = some [(6, 0)] ∧ readOwnedCensus false = none := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = true
  honestAccepts b := readOwnedCensus b = some [(6, 0)]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨true, rfl, readOwnedCensus_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.ReadbackCensus
