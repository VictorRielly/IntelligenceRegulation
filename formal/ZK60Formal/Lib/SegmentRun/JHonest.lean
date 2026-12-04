/-
D102 Step 7, J8. The sequential joint terminal combines the installed
pair-owner cursor and census transitions without an independent draw.
This initial component covers the census projection, not the wire
encoder or the complete J run.
-/
import ZK60Formal.Lib.SegmentRun.JRunInterface
import ZK60Formal.JMask

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest

open ZK60.Exec ZK60.J
open scoped ENNReal
open JRunInterface (JointProgress)

/-- Executable field multiplication on the two canonical limbs of the
record's coefficient, in the same order as the J4 agreement check. -/
def terminalMul (a b : Word2) : Word2 :=
  let r := Fp2.mul ⟨⟨UInt64.ofNat a.1⟩, ⟨UInt64.ofNat a.2⟩⟩
    ⟨⟨UInt64.ofNat b.1⟩, ⟨UInt64.ofNat b.2⟩⟩
  (r.c0.v.toNat, r.c1.v.toNat)

/-- The cursor/census projection of the prover's sequential terminal.
Take exactly the stage's next pair and push the actual record into the
same census. The terminal's supplied limbs already include its pair
and transcript evaluation; this projection does not evaluate either. -/
def takeAndRecord (p : JointProgress) (x : TermIn) : Option JointProgress := do
  let next ← pairTake p.nextPair x.stage x.lane
  let census ← stepIn terminalMul p.census x
  pure ⟨next, census⟩

/-- Successful projection advances the installed pair handle and census
by exactly one on the same scheduled site. -/
theorem takeAndRecord_success {p q : JointProgress} {x : TermIn}
    (h : takeAndRecord p x = some q) :
    q.nextPair = p.nextPair + 1 ∧ q.census.length = p.census.length + 1 ∧
    x.stage.site x.lane = some p.nextPair ∧ p.nextPair = p.census.length := by
  cases ht : pairTake p.nextPair x.stage x.lane with
  | none => simp [takeAndRecord, ht] at h
  | some n =>
    cases hr : recordIn terminalMul x with
    | none => simp [takeAndRecord, stepIn, ht, hr] at h
    | some a =>
      cases hp : pushOne p.census a with
      | none => simp [takeAndRecord, stepIn, ht, hr, hp] at h
      | some c =>
        have hq : q = ⟨n, c⟩ := by simpa [takeAndRecord, stepIn, ht, hr, hp] using h.symm
        subst q
        obtain ⟨s, hsite, hok, hc⟩ := pushOne_eq_some.mp hp
        have ha : a.1 = x.stage ∧ a.2.1 = x.lane := by
          unfold recordIn at hr
          cases hrec : record terminalMul x.slices x.log x.point x.cd x.cm x.value with
          | none => simp [hrec] at hr
          | some t =>
              have e : a = (x.stage, x.lane, t) := by simpa [hrec] using hr.symm
              simp [e]
        rw [ha.1, ha.2] at hsite
        have hsn : s = p.nextPair := by
          by_cases he : s = p.nextPair
          · exact he
          · simp [pairTake, hsite, he] at ht
        have hn : n = p.nextPair + 1 := by simpa [pairTake, hsite, hsn] using ht.symm
        have hslen : s = p.census.length := hok.1.2.1
        exact ⟨hn, by simp [hc], by simpa [hsn] using hsite, hsn.symm.trans hslen⟩

private def start : JointProgress := ⟨0, []⟩

/-- A fixture over one actual IN-C terminal shape. The Boolean chooses
a valid or zero mask word. Its distribution is a fixture law, not a
claim about the chance of reaching this terminal or word in deployed J. -/
private def inputTerminal (good : Bool) : TermIn where
  stage := .inC
  lane := .output
  slices := [(0, (1, 0))]
  log := 0
  point := []
  cd := (1, 0)
  cm := if good then (1, 0) else (0, 0)
  value := (0, 0)

private def inputClaim : TermClaim := ⟨0, 0, (1, 0), [], (1, 0), (0, 0)⟩
private def inputEnd : JointProgress := ⟨1, [(0, inputClaim)]⟩

private theorem input_accepts : takeAndRecord start (inputTerminal true) = some inputEnd := by decide
private theorem input_refuses : takeAndRecord start (inputTerminal false) = none := by decide

private noncomputable def zeroMaskEvent : RefusalEvent Bool Unit where
  fires w := w = false
  term := ⟨"J IN-C census site 0: zero mask coefficient (fixture)", fun _ => (2 : ℝ≥0∞)⁻¹⟩

/-- The trace records the actual census delta as its frame for this local
fixture. It is not a serialized J wire segment. -/
private noncomputable def inputPart :
    TracedSegment Bool JointProgress J.Census Unit where
  step w p :=
    match takeAndRecord p (inputTerminal w) with
    | none => .error ()
    | some q => .ok (q, q.census.drop p.census.length)
  ready _ p := p = start
  events := [zeroMaskEvent]
  cover w p hr he := by
    change p = start at hr
    subst p
    cases w
    · exact ⟨zeroMaskEvent, List.mem_cons_self, rfl⟩
    · simp [input_accepts] at he

private noncomputable def fixtureMass : MeasureTheory.OuterMeasure Bool :=
  (PMF.uniformOfFintype Bool).toOuterMeasure

/-- The finite local experiment exercises both the accepted terminal and
its real zero-mask refusal. This bound is only about the fixture draw. -/
theorem inputFixture_refusal :
    fixtureMass {w | (runTrace w [inputPart] start).publicView = .error ()} =
      (2 : ℝ≥0∞)⁻¹ := by
  have hset : {w | (runTrace w [inputPart] start).publicView = .error ()} =
      ({false} : Set Bool) := by
    ext w
    cases w <;>
      simp [runTrace, inputPart, input_accepts, input_refuses, Trace.publicView, Trace.outcome, Except.map]
  rw [hset]
  change ((PMF.uniformOfFintype Bool).toOuterMeasure) ({false} : Set Bool) = _
  rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  norm_num

theorem inputFixture_refusal_lt_one :
    fixtureMass {w | (runTrace w [inputPart] start).publicView = .error ()} < 1 := by
  rw [inputFixture_refusal]
  exact ENNReal.inv_lt_one.mpr ENNReal.one_lt_two

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises w := Ready w [inputPart.erase] start
  honestAccepts w := (runTrace w [inputPart] start).outcome = .ok ([[(0, inputClaim)]], inputEnd)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, by simp [nonVacuitySpec, Ready, TracedSegment.erase, inputPart],
    by
      change (runTrace true [inputPart] start).outcome = .ok ([[(0, inputClaim)]], inputEnd)
      simp only [runTrace, inputPart, input_accepts] <;> rfl⟩

end ZK60.Lib.SegmentRun.JHonest
