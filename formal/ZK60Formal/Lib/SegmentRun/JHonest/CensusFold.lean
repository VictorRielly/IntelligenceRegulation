/-
J8's fold over the live pair cursor and claim census. A successful
completion pins the exact terminal schedule and the actual census.
-/
import ZK60Formal.Lib.SegmentRun.JHonest
import ZK60Formal.JBlockVerify

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest

open ZK60.J
open JRunInterface (JointProgress)

/-- The sequential update succeeds exactly when both installed local
machine projections do. The two projections use this same terminal. -/
theorem takeAndRecord_eq_some_iff (p q : JointProgress) (x : TermIn) :
    takeAndRecord p x = some q ↔
      pairTake p.nextPair x.stage x.lane = some q.nextPair ∧
      stepIn terminalMul p.census x = some q.census := by
  rcases q with ⟨m, cs⟩
  cases ht : pairTake p.nextPair x.stage x.lane <;>
    cases hc : stepIn terminalMul p.census x <;>
    simp [takeAndRecord, ht, hc]

/-- The joint state traverses one ordered list of actual terminal inputs,
including all effects of record and push. -/
def takeAndRecordList (p : JointProgress) (xs : List TermIn) : Option JointProgress :=
  xs.foldlM takeAndRecord p

def tagsOf (xs : List TermIn) : List (Stage × Lane) :=
  xs.map fun x => (x.stage, x.lane)

/-- One shared fold has the same acceptances as the original pair and
census procedures on the very same terminal inputs. On error the theorem
does not pretend there is a successful prefix state for both procedures. -/
theorem takeAndRecordList_eq_some_iff (xs : List TermIn) (p q : JointProgress) :
    takeAndRecordList p xs = some q ↔
      pairTakeAll p.nextPair (tagsOf xs) = some q.nextPair ∧
      xs.foldlM (stepIn terminalMul) p.census = some q.census := by
  induction xs generalizing p with
  | nil =>
    cases p
    cases q
    simp [takeAndRecordList, tagsOf, pairTakeAll]
  | cons x xs ih =>
    cases ht : pairTake p.nextPair x.stage x.lane with
    | none =>
      simp [takeAndRecordList, takeAndRecord, tagsOf, pairTakeAll, ht]
    | some n =>
      cases hc : stepIn terminalMul p.census x with
      | none =>
        simp [takeAndRecordList, takeAndRecord, tagsOf, pairTakeAll, ht, hc]
      | some c =>
        simpa [takeAndRecordList, takeAndRecord, tagsOf, pairTakeAll, ht, hc] using ih (⟨n, c⟩ : JointProgress)

/-- The checks before the joint opening consume their complete owner
and census. Producing the attached tower is a separate step. -/
def finishCensusProjection (p : JointProgress) : Option Census :=
  if p.nextPair = sites then censusFinish p.census else none

/-- A successful completed local run uses exactly the deployed pair
order, and hands the joint opening precisely the installed census. -/
theorem finishedCensus_schedule (xs : List TermIn) (out : Census)
    (h : (takeAndRecordList ⟨0, []⟩ xs).bind finishCensusProjection = some out) :
    tagsOf xs = siteSchedule ∧ censusRunIn terminalMul xs = some out := by
  obtain ⟨last, hlist, hfin⟩ := Option.bind_eq_some_iff.mp h
  have hs : last.nextPair = sites := by
    by_contra hne
    simp [finishCensusProjection, hne] at hfin
  have hout : censusFinish last.census = some out := by
    simpa [finishCensusProjection, hs] using hfin
  obtain ⟨hpa, hca⟩ := (takeAndRecordList_eq_some_iff xs ⟨0, []⟩ last).mp hlist
  have horder : pairTakeAll 0 (tagsOf xs) = some sites := by simpa [hs] using hpa
  refine ⟨(pairTakeAll_iff _).mp horder, ?_⟩
  simpa [censusRunIn, hca] using hout

/-- A diagnostic fixture traverses the full deployed schedule with small
canonical terminal words. It is not a full honest prover instance. -/
private def fixtureAt (tag : Stage × Lane) : TermIn :=
  ⟨tag.1, tag.2, [(0, (1, 0))], 0, [], (1, 0), (1, 0), (0, 0)⟩

private def fixtureTerms : List TermIn := siteSchedule.map fixtureAt

set_option maxRecDepth 4096 in
theorem censusFixture_finishes :
    ((takeAndRecordList ⟨0, []⟩ fixtureTerms).bind finishCensusProjection).isSome = true := by
  decide

set_option maxRecDepth 4096 in
theorem censusFixture_refuses_zero_mask_last :
    (takeAndRecordList ⟨0, []⟩ (fixtureTerms.modify (sites - 1) fun x => { x with cm := (0, 0) })).bind
      finishCensusProjection = none := by
  decide

namespace CensusFold

/-- The component's ready fixture follows the actual site schedule and
must pass the complete pair and census counts. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List TermIn
  premises xs := tagsOf xs = siteSchedule
  honestAccepts xs := ((takeAndRecordList ⟨0, []⟩ xs).bind finishCensusProjection).isSome = true

set_option maxRecDepth 4096 in
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨fixtureTerms, by
    change tagsOf fixtureTerms = siteSchedule
    decide, censusFixture_finishes⟩

end CensusFold

/-! ## Consuming the pair that was packed in the J source -/

open ZK60.Exec

/-- Before unused-word fill, the source packs the message planes followed
by the two base limbs of every prepared pair, in site order. -/
structure PreparedPairSource where
  message : List Fp
  pairs : List (Fp × Fp)
  messageLength : message.length = planes * width
  pairCount : pairs.length = sites

def PreparedPairSource.packed (source : PreparedPairSource) : List Fp :=
  packOwned source.message source.pairs

/-- A suffix representation of the sequential Rust owner's unconsumed
entries. Popping the head has the same active entries as zeroing its old
indexed cell and advancing the index. No fork capabilities are modeled. -/
structure LivePairs where
  next : ℕ
  unread : List (Fp × Fp)
  deriving DecidableEq

def PreparedPairSource.start (source : PreparedPairSource) : LivePairs := ⟨0, source.pairs⟩

def LivePairs.agrees (p : LivePairs) (source : PreparedPairSource) : Prop :=
  p.unread = source.pairs.drop p.next

theorem PreparedPairSource.start_agrees (source : PreparedPairSource) : source.start.agrees source := by
  simp [PreparedPairSource.start, LivePairs.agrees]

/-- Take exactly the selected stage's next pair. This is the native
extension-round `StageIo::take`, before the later record push. -/
def LivePairs.take (p : LivePairs) (stage : Stage) (lane : Lane) : Option (Fp2 × LivePairs) := do
  let next ← pairTake p.next stage lane
  match p.unread with
  | [] => none
  | (re, im) :: tail => some (⟨re, im⟩, ⟨next, tail⟩)

/-- A successful take uses the exact words in J's committed source at
this site's two packed positions, advances the cursor, and leaves the
remaining source suffix in its original order. -/
theorem LivePairs.take_from_source (source : PreparedPairSource) (p q : LivePairs) (stage : Stage) (lane : Lane)
    (x : Fp2) (ha : p.agrees source) (ht : p.take stage lane = some (x, q)) :
    stage.site lane = some p.next ∧ q.next = p.next + 1 ∧ q.agrees source ∧
      source.packed[(maskPair p.next).1]? = some x.c0 ∧ source.packed[(maskPair p.next).2]? = some x.c1 := by
  change p.unread = source.pairs.drop p.next at ha
  cases hsite : stage.site lane with
  | none => simp [LivePairs.take, pairTake, hsite] at ht
  | some s =>
    by_cases hs : s = p.next
    · subst s
      cases hu : p.unread with
      | nil => simp [LivePairs.take, pairTake, hsite, hu] at ht
      | cons ab tail =>
        obtain ⟨re, im⟩ := ab
        have hpq : (x, q) = (⟨re, im⟩, ⟨p.next + 1, tail⟩) := by
          simpa [LivePairs.take, pairTake, hsite, hu] using ht.symm
        cases hpq
        have hsrc : source.pairs.drop p.next = (re, im) :: tail := by
          rw [← ha, hu]
        have hlen : 0 < (source.pairs.drop p.next).length := by rw [hsrc]; simp
        have hb : p.next < source.pairs.length := by rw [List.length_drop] at hlen; omega
        have hread : source.pairs[p.next] = (re, im) := by
          have h0 := congrArg (fun xs : List (Fp × Fp) => xs[0]?) hsrc
          simpa [List.getElem?_drop, List.getElem?_eq_getElem hb] using h0
        have htail : tail = source.pairs.drop (p.next + 1) := by
          have hd := congrArg (List.drop 1) hsrc
          simpa [List.drop_drop, Nat.add_comm] using hd.symm
        obtain ⟨hre, him⟩ := packOwned_pair source.message source.pairs source.messageLength p.next hb
        refine ⟨by simp [hsite], rfl, htail, ?_, ?_⟩
        · simpa [PreparedPairSource.packed, hread] using hre
        · simpa [PreparedPairSource.packed, hread] using him
    · simp [LivePairs.take, pairTake, hsite, hs] at ht

/-- The same pair cannot be taken again by the same stage and lane. -/
theorem LivePairs.take_cannot_repeat (source : PreparedPairSource) (p q : LivePairs) (stage : Stage) (lane : Lane)
    (x : Fp2) (ha : p.agrees source) (ht : p.take stage lane = some (x, q)) : q.take stage lane = none := by
  obtain ⟨hs, hn, _⟩ := LivePairs.take_from_source source p q stage lane x ha ht
  simp [LivePairs.take, pairTake, hs, hn]

/-! ## The fresh unused-word suffix of the packed J source -/

/-- Sites consume two base words each. The rest of the final row is
filled by the same fresh supplier; its distribution is a separate law. -/
def pairFillerCount : ℕ := width - 2 * sites

theorem pairFillerCount_installed : pairFillerCount = 524180 := by decide

/-- The complete word vector presented to the J commitment, including
all unused mask-row words rather than only the consumed-pair prefix. -/
def PreparedPairSource.filled (source : PreparedPairSource) (fresh : Fin pairFillerCount → Fp) : List Fp :=
  source.packed ++ List.ofFn fresh

private theorem length_pair_words (ps : List (Fp × Fp)) :
    (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih, Nat.mul_succ, Nat.add_comm] <;> omega

theorem PreparedPairSource.filled_length (source : PreparedPairSource) (fresh : Fin pairFillerCount → Fp) :
    (source.filled fresh).length = planes * width + width := by
  have hcap : 2 * sites ≤ width := by decide
  have hf : (List.ofFn fresh).length = pairFillerCount := List.length_ofFn
  rw [PreparedPairSource.filled, List.length_append, hf, PreparedPairSource.packed, packOwned,
    List.length_append, length_pair_words, source.messageLength, source.pairCount]
  unfold pairFillerCount
  omega

private theorem filled_preserves_prefix (source : PreparedPairSource) (fresh : Fin pairFillerCount → Fp)
    (i : ℕ) (x : Fp) (h : source.packed[i]? = some x) : (source.filled fresh)[i]? = some x := by
  have hi : i < source.packed.length := by
    by_contra! hout
    rw [List.getElem?_eq_none_iff.mpr hout] at h
    cases h
  rwa [PreparedPairSource.filled, List.getElem?_append_left hi]

/-- The exact pair returned by a successful extension-round take sits
at the same two positions after the fresh suffix has been appended. -/
theorem LivePairs.take_from_filled_source (source : PreparedPairSource) (fresh : Fin pairFillerCount → Fp)
    (p q : LivePairs) (stage : Stage) (lane : Lane) (x : Fp2) (ha : p.agrees source)
    (ht : p.take stage lane = some (x, q)) :
    (source.filled fresh)[(maskPair p.next).1]? = some x.c0 ∧
      (source.filled fresh)[(maskPair p.next).2]? = some x.c1 := by
  obtain ⟨_, _, _, hr, hi⟩ := LivePairs.take_from_source source p q stage lane x ha ht
  exact ⟨filled_preserves_prefix source fresh _ _ hr, filled_preserves_prefix source fresh _ _ hi⟩

/-! ## One terminal using its owned extension-round word -/

open ZK60.Exec.Block (oneMinusProd maskCoef)
open ZK60.J.Blk (w2)

/-- The selected table before its extension rounds, its source slice,
and the challenges with its own round made explicit. This is local data,
not a premise that the resulting slot or whole run verifies. -/
structure SelectedTerminal where
  slices : List (ℕ × Word2)
  log : ℕ
  point : List Word2
  before : List Fp2
  own : Fp2
  after : List Fp2
  eval : Fp2

def SelectedTerminal.challenges (T : SelectedTerminal) : List Fp2 := T.before ++ T.own :: T.after

/-- Executable `masked_terminal`: a private table reads its owned mask
only at its own round, and a zero mask word at every other round. -/
def terminalExtend (value mask e : Fp2) : Fp2 := value.add (e.mul (mask.sub value))

def SelectedTerminal.value (T : SelectedTerminal) (pair : Fp2) : Fp2 :=
  let v := T.before.foldl (fun v e => terminalExtend v Fp2.zero e) T.eval
  T.after.foldl (fun v e => terminalExtend v Fp2.zero e) (terminalExtend v pair T.own)

def SelectedTerminal.input (T : SelectedTerminal) (stage : Stage) (lane : Lane) (pair : Fp2) : TermIn :=
  ⟨stage, lane, T.slices, T.log, T.point, w2 (oneMinusProd T.challenges),
    w2 (maskCoef T.challenges T.before.length), w2 (T.value pair)⟩

/-- The value recorded in the census is computed with the actual word
from the extension-round take. A refusal discards this local execution;
it does not return a successor in which to retry the same consumed word. -/
def takePreparedTerminal (p : LivePairs) (c : Census) (stage : Stage) (lane : Lane) (T : SelectedTerminal) :
    Option (LivePairs × Census) := do
  let (pair, p') ← p.take stage lane
  if T.challenges.any (fun e => e.isZero || decide (e = Fp2.one)) then none else
    let c' ← stepIn terminalMul c (T.input stage lane pair)
    pure (p', c')

/-- A successful terminal records the value computed from precisely the
two words in the original prepared source at this site's mask positions. -/
theorem takePreparedTerminal_from_source (source : PreparedPairSource) (p p' : LivePairs)
    (c c' : Census) (stage : Stage) (lane : Lane) (T : SelectedTerminal) (ha : p.agrees source)
    (h : takePreparedTerminal p c stage lane T = some (p', c')) :
    ∃ x : Fp2, stage.site lane = some p.next ∧ p'.next = p.next + 1 ∧ p'.agrees source ∧
      source.packed[(maskPair p.next).1]? = some x.c0 ∧ source.packed[(maskPair p.next).2]? = some x.c1 ∧
      stepIn terminalMul c (T.input stage lane x) = some c' := by
  cases htake : p.take stage lane with
  | none => simp [takePreparedTerminal, htake] at h
  | some got =>
    obtain ⟨pair, next⟩ := got
    by_cases hdeg : T.challenges.any (fun e => e.isZero || decide (e = Fp2.one)) = true
    · simp [takePreparedTerminal, htake, hdeg] at h
    · cases hc : stepIn terminalMul c (T.input stage lane pair) with
      | none => simp [takePreparedTerminal, htake, hdeg, hc] at h
      | some out =>
        have e : (p', c') = (next, out) := by
          simpa [takePreparedTerminal, htake, hdeg, hc] using h.symm
        have hsource := LivePairs.take_from_source source p next stage lane pair ha htake
        cases e
        obtain ⟨hs, hn, hag, hr, hi⟩ := hsource
        exact ⟨pair, hs, hn, hag, hr, hi, hc⟩

private def pairDiagnostic (re : Fp) : Option Census :=
  let T : SelectedTerminal := ⟨[(0, (1, 0))], 0, [], [], ⟨Fp.new 2, Fp.zero⟩, [], Fp2.zero⟩
  (takePreparedTerminal ⟨0, [(re, Fp.zero)]⟩ [] .inC .output T).map Prod.snd

set_option maxRecDepth 4096 in
/-- At the same site and challenge 2, different prepared mask words give
the corresponding different terminal values, with all other data fixed. -/
theorem preparedTerminal_fixture :
    pairDiagnostic (Fp.new 3) = some [(0, ⟨0, 0, (ZK60.Circuit.gP - 1, 0), [], (2, 0), (6, 0)⟩)] ∧
    pairDiagnostic (Fp.new 5) = some [(0, ⟨0, 0, (ZK60.Circuit.gP - 1, 0), [], (2, 0), (10, 0)⟩)] := by
  decide

/-- Terminal formation takes the same pair even when all of the unused
mask words are included in the source. -/
theorem takePreparedTerminal_from_filled_source (source : PreparedPairSource) (fresh : Fin pairFillerCount → Fp)
    (p p' : LivePairs) (c c' : Census) (stage : Stage) (lane : Lane) (T : SelectedTerminal) (ha : p.agrees source)
    (h : takePreparedTerminal p c stage lane T = some (p', c')) :
    ∃ x : Fp2, stage.site lane = some p.next ∧ p'.next = p.next + 1 ∧ p'.agrees source ∧
      (source.filled fresh)[(maskPair p.next).1]? = some x.c0 ∧ (source.filled fresh)[(maskPair p.next).2]? = some x.c1 ∧
      stepIn terminalMul c (T.input stage lane x) = some c' := by
  obtain ⟨x, hs, hn, hag, hre, him, hr⟩ := takePreparedTerminal_from_source source p p' c c' stage lane T ha h
  exact ⟨x, hs, hn, hag, filled_preserves_prefix source fresh _ _ hre,
    filled_preserves_prefix source fresh _ _ him, hr⟩

end ZK60.Lib.SegmentRun.JHonest
