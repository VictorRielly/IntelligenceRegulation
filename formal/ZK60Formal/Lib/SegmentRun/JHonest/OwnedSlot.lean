/-
Consume the scheduled J pair in the same producer step that writes the
selected private terminal and records it. The arithmetic backend sees
that same pair for scalar and rounds; it cannot supply the selected
terminal independently.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.CensusFold
import ZK60Formal.Lib.SegmentRun.JHonest.StageSlot
import ZK60Formal.B6bTowerExec

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.OwnedSlot

open ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.HonestClassify (SlotData)
open ZK60.J.Blk (ioLane recordOf w2)
open ZK60.B6b.TowerExec (eqW)

/-- A selected ordinal counts private terminal words, not public or
equality tables. The slot's existing route check excludes duplicates
and other-lane private tables on the successful path. -/
def selectedPrivate (lane : Lane) :
    ℕ → List Tab → Option (ℕ × Priv)
  | _, [] => none
  | i, .priv p :: rest =>
    if ioLane p.cm = some lane then some (i, p) else selectedPrivate lane (i + 1) rest
  | i, _ :: rest => selectedPrivate lane i rest

/-- Evaluate the selected table on its data plane at the actual
MSB-first claim point, without inserting a default for a missing word. -/
def evalPlaneTable (plane : List Fp) (p : Priv) (point : List Fp2) : Option Fp2 := do
  let n := 2 ^ p.log
  if point.length ≠ p.log ||
      !(p.slices.all (fun s => decide (s.1 + n ≤ plane.length))) then none else
    let eval := fun base =>
      (((plane.drop base).take n).zipIdx).foldl
        (fun acc (word, i) => acc.add ((eqW point i).mul (Fp2.fromBase word))) Fp2.zero
    some (p.slices.foldl (fun acc s => acc.add (s.2.mul (eval s.1))) Fp2.zero)

/-- The input row and all cuts are recovered from the actual private
table and slot transcript. Only its one designated extension round
uses the consumed pair. -/
def terminalFor (plane : List Fp) (p : Priv) (rho es : List Fp2) : Option SelectedTerminal := do
  let e ← es[p.extRound]?
  let point := claimPoint p rho
  let ev ← evalPlaneTable plane p point
  some ⟨p.slices.map (fun s => (s.1, w2 s.2)), p.log, point.map w2,
    es.take p.extRound, e, es.drop (p.extRound + 1), ev⟩

/-- Use the actual pair in all the arithmetic callbacks. The selected
terminal is written here from the sealed plane and the actual rounds,
rather than accepted from the callback for the other private tables.
Failure to obtain its ingredients is rejected by checkSelected below. -/
def ownSlotData (P : BlockParams) (D : Fp2 → SlotData P) (lane : Lane)
    (plane : List Fp) (pair : Fp2) : SlotData P :=
  { D pair with terms := fun s hist acc df c full =>
      let other := (D pair).terms s hist acc df c full
      let n := (slotShape P s).1
      match selectedPrivate lane 0 df.tabs with
      | none => other
      | some (idx, p) =>
        match terminalFor plane p (full.take n) (full.drop n) with
        | none => other
        | some t => other.set idx (t.value pair) }

abbrev SlotRun := SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr

structure SelectedCheck where
  word : ℕ
  table : Priv
  terminal : SelectedTerminal
  record : TermClaim

private def orRefuse {α : Type} : Option α → Except Unit α
  | some a => .ok a
  | none => .error ()

private theorem orRefuse_ok {α : Type} {a : α} {o : Option α} :
    orRefuse o = .ok a → o = some a := by
  cases o <;> simp [orRefuse]

/-- Verify the correspondence between the exact emitted word, actual
extension challenges and the routed census record. This is not a
whole-slot acceptance assumption. -/
def checkSelected (P : BlockParams) (plane : List Fp) (pair : Fp2) (lane : Lane)
    (s : ℕ) (hist : Hist) (r : SlotRun) : Except Unit SelectedCheck := do
  let df ← (P.define s hist r.2.1.draws).mapError (fun _ => ())
  let (idx, p) ← orRefuse (selectedPrivate lane 0 df.tabs)
  let term ← orRefuse (terminalFor plane p r.2.1.rho r.2.1.es)
  if r.1.terms[idx]? ≠ some (term.value pair) ∨ term.challenges ≠ r.2.1.es then .error () else
    let rec ← orRefuse (recordOf p (claimPoint p r.2.1.rho) (oneMinusProd r.2.1.es)
      (maskCoef r.2.1.es p.extRound) (term.value pair))
    if r.2.2.2.1 = [(lane, rec)] then .ok ⟨idx, p, term, rec⟩ else .error ()

theorem checkSelected_cuts (P : BlockParams) (plane : List Fp) (pair : Fp2) (lane : Lane)
    (s : ℕ) (hist : Hist) (r : SlotRun) (c : SelectedCheck)
    (h : checkSelected P plane pair lane s hist r = .ok c) :
    terminalFor plane c.table r.2.1.rho r.2.1.es = some c.terminal ∧
    r.1.terms[c.word]? = some (c.terminal.value pair) ∧ c.terminal.challenges = r.2.1.es ∧
    r.2.2.2.1 = [(lane, c.record)] := by
  unfold checkSelected at h
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨df, _, ⟨idx, p⟩, _, term, ht, h⟩ := h
  by_cases hw : r.1.terms[idx]? ≠ some (term.value pair) ∨ term.challenges ≠ r.2.1.es
  · simp [hw] at h
  · rw [if_neg hw, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨rec, _, h⟩ := h
    by_cases hs : r.2.2.2.1 = [(lane, rec)]
    · rw [if_pos hs] at h
      cases h
      have ht1 : r.1.terms[idx]? = some (term.value pair) :=
        of_not_not (fun hn => hw (Or.inl hn))
      have ht2 : term.challenges = r.2.1.es :=
        of_not_not (fun hn => hw (Or.inr hn))
      exact ⟨orRefuse_ok ht, ht1, ht2, hs⟩
    · simp [hs] at h

structure OwnedRun where
  slot : SlotRun
  selected : SelectedCheck
  pairs : LivePairs
  census : Census

/-- The pure producer consumes its current pair once. A refusal does
not publish a successor. On success the exact routed record is pushed
in this step, not regenerated by a later independent pass. -/
def proveOwnedSlot (H : HIn → Dig) (P : BlockParams) (D : Fp2 → SlotData P)
    (plane : List Fp) (stage : Stage) (lane : Lane) (s : ℕ) (hist : Hist) (acc : Acc) (tr : Tr)
    (pairs : LivePairs) (census : Census) : Except Unit OwnedRun := do
  let (pair, next) ← orRefuse (pairs.take stage lane)
  let r ← jStSlotProve H P (ownSlotData P D lane plane pair) (some lane) s hist acc tr
  let checked ← checkSelected P plane pair lane s hist r
  let c ← orRefuse (pushAll census stage r.2.2.2.1)
  .ok ⟨r, checked, next, c⟩

theorem proveOwnedSlot_trace (H : HIn → Dig) (P : BlockParams) (D : Fp2 → SlotData P)
    (plane : List Fp) (stage : Stage) (lane : Lane) (s : ℕ) (hist : Hist) (acc : Acc) (tr : Tr)
    (pairs : LivePairs) (census : Census) (out : OwnedRun)
    (h : proveOwnedSlot H P D plane stage lane s hist acc tr pairs census = .ok out) :
    ∃ pair, pairs.take stage lane = some (pair, out.pairs) ∧
      jStSlotProve H P (ownSlotData P D lane plane pair) (some lane) s hist acc tr = .ok out.slot ∧
      out.slot.1.terms[out.selected.word]? = some (out.selected.terminal.value pair) ∧
      out.slot.2.2.2.1 = [(lane, out.selected.record)] ∧
      pushAll census stage out.slot.2.2.2.1 = some out.census := by
  unfold proveOwnedSlot at h
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨⟨pair, next⟩, ht, slot, hp, sel, hs, c, hc, ho⟩ := h
  cases ho
  have spec := checkSelected_cuts P plane pair lane s hist slot sel hs
  exact ⟨pair, orRefuse_ok ht, hp, spec.2.1, spec.2.2.2, orRefuse_ok hc⟩

def sourcePlane (prepared : PreparedPairSource) (site : ℕ) : List Fp :=
  (prepared.message.drop (siteRow site * width)).take width


/-- The local row reader has the exact absolute word address in the
filled sealed source. It never reads any of the trailing pair words
or unused filler when evaluating a data table. -/
theorem sourcePlane_at_filled (p : PreparedPairSource) (fresh : Fin pairFillerCount → Fp)
    (site i : ℕ) (hs : site < sites) (hi : i < width) :
    (sourcePlane p site)[i]? = (p.filled fresh)[siteRow site * width + i]? := by
  have hr : siteRow site < planes := by
    simp only [siteRow, sites] at hs ⊢
    omega
  have hmul : (siteRow site + 1) * width ≤ planes * width :=
    Nat.mul_le_mul_right width (Nat.succ_le_of_lt hr)
  have hi' : siteRow site * width + i < p.message.length := by
    rw [p.messageLength]
    apply (Nat.add_lt_add_left hi _).trans_le
    simpa only [Nat.add_mul, Nat.one_mul] using hmul
  rw [sourcePlane, List.getElem?_take_of_lt hi, List.getElem?_drop, PreparedPairSource.filled,
    PreparedPairSource.packed, packOwned, List.append_assoc, List.getElem?_append_left hi']

/-- Select the row from the same prepared source that supplies the
linear owner. Stage/lane ordering is still enforced by its own take. -/
def proveFromPrepared (H : HIn → Dig) (P : BlockParams) (D : Fp2 → SlotData P)
    (source : PreparedPairSource) (stage : Stage) (lane : Lane) (s : ℕ)
    (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census) : Except Unit OwnedRun :=
  proveOwnedSlot H P D (sourcePlane source pairs.next) stage lane s hist acc tr pairs census

/-- The actual word written by a successful slot uses the two words at
the exact sealed mask-row offsets, after unused words were added. -/
theorem proveFromPrepared_custody (H : HIn → Dig) (P : BlockParams) (D : Fp2 → SlotData P)
    (source : PreparedPairSource) (filler : Fin pairFillerCount → Fp) (stage : Stage) (lane : Lane) (s : ℕ)
    (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census) (out : OwnedRun)
    (ha : pairs.agrees source)
    (h : proveFromPrepared H P D source stage lane s hist acc tr pairs census = .ok out) :
    ∃ pair,
      (source.filled filler)[(maskPair pairs.next).1]? = some pair.c0 ∧
      (source.filled filler)[(maskPair pairs.next).2]? = some pair.c1 ∧
      out.pairs.agrees source ∧
      out.slot.1.terms[out.selected.word]? = some (out.selected.terminal.value pair) ∧
      out.slot.2.2.2.1 = [(lane, out.selected.record)] := by
  obtain ⟨pair, ht, _, hw, hr, _⟩ := proveOwnedSlot_trace H P D (sourcePlane source pairs.next)
    stage lane s hist acc tr pairs census out h
  obtain ⟨hre, him⟩ := LivePairs.take_from_filled_source source filler pairs out.pairs stage lane pair ha ht
  obtain ⟨_, _, hpa, _, _⟩ := LivePairs.take_from_source source pairs out.pairs stage lane pair ha ht
  exact ⟨pair, hre, him, hpa, hw, hr⟩


/-- The slot cannot advance only one of the owner and the census.
It appends this one verified record at the same ordinal as the taken
pair and preserves agreement with the original prepared suffix. -/
theorem proveFromPrepared_progress (H : HIn → Dig) (P : BlockParams) (D : Fp2 → SlotData P)
    (source : PreparedPairSource) (stage : Stage) (lane : Lane) (s : ℕ)
    (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census) (out : OwnedRun)
    (ha : pairs.agrees source)
    (h : proveFromPrepared H P D source stage lane s hist acc tr pairs census = .ok out) :
    stage.site lane = some pairs.next ∧ pairs.next = census.length ∧
    out.pairs.next = pairs.next + 1 ∧ out.census = census ++ [(pairs.next, out.selected.record)] ∧
    out.pairs.agrees source ∧ out.pairs.next = out.census.length := by
  obtain ⟨pair, ht, _, _, hr, hc⟩ := proveOwnedSlot_trace H P D (sourcePlane source pairs.next)
    stage lane s hist acc tr pairs census out h
  obtain ⟨hs, hNext, hPa, _, _⟩ := LivePairs.take_from_source source pairs out.pairs stage lane pair ha ht
  have hpush : pushOne census (stage, lane, out.selected.record) = some out.census := by
    simpa [hr, pushAll, pushOne] using hc
  obtain ⟨n, hSite, hGood, hC⟩ := (pushOne_eq_some.mp hpush)
  have hOrdinal : n = pairs.next := Option.some.inj (hSite.symm.trans hs)
  subst n
  have hCount : pairs.next = census.length := hGood.1.2.1
  refine ⟨hs, hCount, hNext, hC, hPa, ?_⟩
  rw [hNext, hCount, hC]
  simp

/-! A zero table with one designated extension round, from the existing
slot fixture. The shared verifier reads the actual produced slot. -/
private def fixture (word : Fp) : Option (Word2 × Word2) := do
  let H := StageSlot.fixtureHash
  let P := StageSlot.fixtureParams
  let hist := histOf Fp2.zero Fp2.zero Fp2.zero []
  let result ← (proveOwnedSlot H P (fun _ => StageSlot.fixtureData) [Fp.zero]
    .inC .output 0 hist {} StageSlot.fixtureStart ⟨0, [(word, Fp.zero)]⟩ []).toOption
  let (_, _, rs, _) ←
    (ZK60.J.Run.jStSlotStep H P (some .output) 0 hist result.slot.1 {} StageSlot.fixtureStart).toOption
  let (_, emitted) ← rs.head?
  let (_, recorded) ← result.census.head?
  pure (emitted.value, recorded.value)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem fixture_pair_changes_written_word_and_census :
    fixture (Fp.new 3) = some ((6, 0), (6, 0)) ∧
    fixture (Fp.new 5) = some ((10, 0), (10, 0)) := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fp
  premises word := word = Fp.new 3
  honestAccepts word := fixture word = some ((6, 0), (6, 0))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨Fp.new 3, rfl, fixture_pair_changes_written_word_and_census.1⟩

end ZK60.Lib.SegmentRun.JHonest.OwnedSlot
