/-
D102 step 6 spike. A list of prepared segment transitions with an explicit
refusal cover. The sites already include the prefix oracle computation.
A first-refusal theorem and the union bound do not need independent sites.
The W16R2 adapter below does not change the shipped executable or its proofs.
-/
import ZK60Formal.Lib.Budget
import ZK60Formal.HonestShieldU1RunProg

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun

open scoped ENNReal BigOperators

/-- A bad event on the original draw, not on an independently resampled carry. -/
structure RefusalEvent (Ω Θ : Type) where
  fires : Ω → Prop
  term : ErrTerm Θ

/-- A prepared segment, with readiness and refusal sites kept separate. -/
structure Segment (Ω St Θ : Type) where
  step : Ω → St → Except Unit St
  ready : Ω → St → Prop
  events : List (RefusalEvent Ω Θ)
  cover : ∀ ω s, ready ω s → step ω s = .error () →
    ∃ e ∈ events, e.fires ω

variable {Ω St Θ : Type}

/-- Honest sequential execution, exposing the state actually handed forward. -/
def run (ω : Ω) : List (Segment Ω St Θ) → St → Except Unit St
  | [], s => .ok s
  | a :: as, s =>
    match a.step ω s with
    | .error _ => .error ()
    | .ok s' => run ω as s'

/-- Readiness on reached edges only. A refusal has no later state. -/
def Ready (ω : Ω) : List (Segment Ω St Θ) → St → Prop
  | [], _ => True
  | a :: as, s =>
    a.ready ω s ∧ ∀ t, a.step ω s = .ok t → Ready ω as t

def events : List (Segment Ω St Θ) → List (RefusalEvent Ω Θ)
  | [] => []
  | a :: as => a.events ++ events as

def budget (ss : List (Segment Ω St Θ)) : Budget Θ :=
  (events ss).map RefusalEvent.term

@[simp] theorem run_singleton (ω : Ω) (a : Segment Ω St Θ) (s : St) :
    run ω [a] s = a.step ω s := by
  cases h : a.step ω s with
  | error e => cases e; simp [run, h]
  | ok t => simp [run, h]

theorem run_append (ω : Ω) (xs ys : List (Segment Ω St Θ)) (s : St) :
    run ω (xs ++ ys) s = (run ω xs s).bind (fun t => run ω ys t) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih =>
    cases h : a.step ω s with
    | error e => simp [run, h, Except.bind]
    | ok t => simpa [run, h] using ih t

theorem events_append (xs ys : List (Segment Ω St Θ)) :
    events (xs ++ ys) = events xs ++ events ys := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [events, ih, List.append_assoc]

theorem budget_append (xs ys : List (Segment Ω St Θ)) :
    budget (xs ++ ys) = budget xs ++ budget ys := by
  simp [budget, events_append]

/-- The first refusing transition contributes an event in the original draw. -/
theorem refusal_cover (ω : Ω) (ss : List (Segment Ω St Θ)) (s : St)
    (hr : Ready ω ss s) (he : run ω ss s = .error ()) :
    ∃ e ∈ events ss, e.fires ω := by
  induction ss generalizing s with
  | nil => simp [run] at he
  | cons a as ih =>
    rcases hr with ⟨hlocal, hnext⟩
    cases h : a.step ω s with
    | error err =>
      cases err
      obtain ⟨e, hm, hf⟩ := a.cover ω s hlocal h
      exact ⟨e, List.mem_append_left (events as) hm, hf⟩
    | ok t =>
      have hrest : run ω as t = .error () := by simpa [run, h] using he
      obtain ⟨e, hm, hf⟩ := ih t (hnext t h) hrest
      exact ⟨e, List.mem_append_right a.events hm, hf⟩

theorem run_succeeds_of_no_event (ω : Ω) (ss : List (Segment Ω St Θ)) (s : St)
    (hr : Ready ω ss s) (hn : ∀ e ∈ events ss, ¬ e.fires ω) :
    ∃ t, run ω ss s = .ok t := by
  cases h : run ω ss s with
  | ok t => exact ⟨t, rfl⟩
  | error err =>
    cases err
    obtain ⟨e, hm, hf⟩ := refusal_cover ω ss s hr h
    exact (hn e hm hf).elim

/-- Bind the analytic budget only after specifying the distribution. -/
theorem event_union_le (μ : MeasureTheory.OuterMeasure Ω) (θ : Θ)
    (es : List (RefusalEvent Ω Θ))
    (hb : ∀ e ∈ es, μ {ω | e.fires ω} ≤ e.term.bound θ) :
    μ {ω | ∃ e ∈ es, e.fires ω} ≤ Budget.total (es.map RefusalEvent.term) θ := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have hset : {ω : Ω | ∃ a ∈ e :: es, a.fires ω}
        = {ω | e.fires ω} ∪ {ω | ∃ a ∈ es, a.fires ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨a, ha, hf⟩
        rcases List.mem_cons.mp ha with h | h
        · subst a
          exact Or.inl hf
        · exact Or.inr ⟨a, h, hf⟩
      · rintro (h | ⟨a, ha, hf⟩)
        · exact ⟨e, List.mem_cons_self, h⟩
        · exact ⟨a, List.mem_cons_of_mem e ha, hf⟩
    rw [hset, List.map_cons, Budget.total_cons]
    exact (MeasureTheory.measure_union_le _ _).trans
      (add_le_add (hb e List.mem_cons_self) (ih (fun a ha => hb a (List.mem_cons_of_mem e ha))))

/-- The error on ready runs is bounded on the shared oracle/coin law. -/
theorem refusal_le (μ : MeasureTheory.OuterMeasure Ω) (θ : Θ)
    (ss : List (Segment Ω St Θ)) (s : St)
    (hb : ∀ e ∈ events ss, μ {ω | e.fires ω} ≤ e.term.bound θ) :
    μ {ω | Ready ω ss s ∧ run ω ss s = .error ()} ≤ Budget.total (budget ss) θ := by
  refine (MeasureTheory.measure_mono (s := {ω | Ready ω ss s ∧ run ω ss s = .error ()})
    (t := {ω | ∃ e ∈ events ss, e.fires ω}) ?_).trans (event_union_le μ θ (events ss) hb)
  intro ω h
  exact refusal_cover ω ss s h.1 h.2

/-- When every reached edge is ready, the bound covers all honest refusals. -/
theorem refusal_le_of_ready (μ : MeasureTheory.OuterMeasure Ω) (θ : Θ)
    (ss : List (Segment Ω St Θ)) (s : St)
    (hr : ∀ ω, Ready ω ss s)
    (hb : ∀ e ∈ events ss, μ {ω | e.fires ω} ≤ e.term.bound θ) :
    μ {ω | run ω ss s = .error ()} ≤ Budget.total (budget ss) θ := by
  have he : {ω | Ready ω ss s ∧ run ω ss s = .error ()} = {ω | run ω ss s = .error ()} := by
    ext ω
    simp [hr ω]
  simpa only [he] using refusal_le μ θ ss s hb

/-- Keep the original draws when the start transcript is produced by a
preceding oracle program. No conditional resampling is introduced. -/
theorem refusal_le_from (μ : MeasureTheory.OuterMeasure Ω) (θ : Θ)
    (ss : List (Segment Ω St Θ)) (start : Ω → St)
    (hb : ∀ e ∈ events ss, μ {ω | e.fires ω} ≤ e.term.bound θ) :
    μ {ω | Ready ω ss (start ω) ∧ run ω ss (start ω) = .error ()}
      ≤ Budget.total (budget ss) θ := by
  refine (MeasureTheory.measure_mono
    (s := {ω | Ready ω ss (start ω) ∧ run ω ss (start ω) = .error ()})
    (t := {ω | ∃ e ∈ events ss, e.fires ω}) ?_).trans (event_union_le μ θ (events ss) hb)
  intro ω h
  exact refusal_cover ω ss (start ω) h.1 h.2

/-! The real adapter is below the independent list combinator. -/

section Inc

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Exec.StageCheck ZK60.Sound ZK60.TokenRun
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestOracle ZK60.HonestRun
open ZK60.HonestShield ZK60.HonestShieldU1
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Circuit (gP)
open ZK60.Exec.Block (labH absorbRoot)

/-- Symbolic refusal parameters, shared by the classified sites. -/
structure IncBudget where
  maxBad : Fin 7 → ℕ
  fiber : ℕ
  digestCard : ℕ
  freshness : Fin 7 → ℝ≥0∞

noncomputable def incBudget : IncBudget :=
  ⟨kPer gP (2 ^ 17) (2 ^ 20), fibC, Fintype.card Dig, fun _ => 0⟩

variable {α Coins : Type} [Fintype Coins] [Nonempty Coins]
variable (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig)
variable (domain : List UInt8) (hdom : domain.length ≠ 35)
variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hV : Rp.inp.V = 131072)
variable (embDigest : Dig) (bInRow : ℕ)
variable (pre : Coins → TProg α) (mPre : ℕ)
variable (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c))
variable (hmPre : mPre + 1000 < 2 ^ 64)
variable (TB TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
variable (hrA : ∀ c, (TA c).rows.length ≤ 41) (hrH : ∀ c ch, (TH c ch).rows.length ≤ 76)
variable (Dc : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
  (incCtx (shdVi tag Rp embDigest bInRow).pub ch)))
variable (collA : OpenCollFamily Lq Coins 3) (collH : OpenCollFamily Lq Coins 6)

local notation "Draw" => ((QB Lq → Dig) × Coins)
local notation "V" => (shdVi tag Rp embDigest bInRow)
local notation "siteFor" => (incU1SegSite Lq hLq key domain hdom tag Rp hV embDigest bInRow
  pre mPre hs hsq hmPre TB TA M TH hrA hrH Dc collA collH)

noncomputable def incEvent (i : SiteIdx incSegCount) : RefusalEvent Draw IncBudget where
  fires ω := (siteFor i).fires shdP_U ω.1 ω.2
  term := ⟨"IN-C/" ++ toString i.1.val ++ "/" ++ toString i.2.val,
    fun p => ((p.maxBad i.1 * p.fiber : ℕ) : ℝ≥0∞) / p.digestCard + p.freshness i.1⟩

local notation "eventFor" => (incEvent Lq hLq key domain hdom tag Rp hV embDigest bInRow
  pre mPre hs hsq hmPre TB TA M TH hrA hrH Dc collA collH)

/-- The structural hypotheses of IN-C's real cover, at its actual input. -/
structure IncReadyAt (G : QB Lq → Dig) (c : Coins) (D : IncData V) (τ : Tr) : Prop where
  start_eq : τ = ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1
  rootB : D.bRoot = rootOf (liftH G) tag 15 (TB c)
  rootA : D.aRoot = rootOf (liftH G) tag 14 (TA c)
  rootM : D.maskRoot = rootOf (liftH G) tag 12 (mTab 4 (cosetPt (rootFp 12)) (M c))
  rootH : ∀ ch, D.hRoot ch = rootOf (liftH G) tag 14 (TH c ch)
  slot : D.slot = Dc c
  openM : D.mOpen = bMask (liftH G) tag shdP_U shdP_hbij (M c) 4
  openA : D.aOpen = bOpen (liftH G) tag ⟨12, 4, 256, 256⟩ 14 (TA c)
  openH : D.hOpen = bOpen (liftH G) tag ⟨12, 4, 256, 256⟩ 14
    (TH c (incCh (liftH G) V D τ).1)
  auditA : ∀ sps recs acc t4,
    let ch := (incCh (liftH G) V D τ).1
    stSlotsProve (liftH G) ((V).bp (incCtx (V).pub ch)) (incElog (V).pub (V).geo.bLogN) (D.slot ch)
      Fp2.zero Fp2.zero Fp2.zero 4 [] 0 {}
      (absorbRoot (liftH G) (incCh (liftH G) V D τ).2 labH (D.hRoot ch) (V).lay.hRows (V).lay.logN)
      = .ok (sps, recs, acc, t4) →
    OpenAuditOk ⟨(V).lay.aRows, (V).lay.aSiteRows, none, (V).lay.aProx, incAGroups⟩ 12 3 3 collA G c acc.claims.a
  auditH : ∀ sps recs acc t4,
    let ch := (incCh (liftH G) V D τ).1
    stSlotsProve (liftH G) ((V).bp (incCtx (V).pub ch)) (incElog (V).pub (V).geo.bLogN) (D.slot ch)
      Fp2.zero Fp2.zero Fp2.zero 4 [] 0 {}
      (absorbRoot (liftH G) (incCh (liftH G) V D τ).2 labH (D.hRoot ch) (V).lay.hRows (V).lay.logN)
      = .ok (sps, recs, acc, t4) →
    OpenAuditOk ⟨(V).lay.hRows, (V).lay.hSiteRows, some (V).lay.hURows, (V).lay.hProx, incHGroups⟩
      12 4 6 collH G c (acc.claims.h ++ [(V).lay.logupSumClaim])

/-- Named proof boundary between the concrete theorem and the list interface.
Substitute the identical input transcript once, before invoking the old proof. -/
theorem incPart_cover (hIn : Rp.inp.Valid) (G : QB Lq → Dig) (c : Coins)
    (D : IncData V) (τ : Tr)
    (hReady : IncReadyAt Lq key domain tag Rp embDigest bInRow pre TB TA M TH Dc
      collA collH G c D τ)
    (hRef : incProve (liftH G) V D τ = .error ()) :
    ∃ i : SiteIdx incSegCount, (siteFor i).fires shdP_U G c := by
  have hp := hReady.start_eq
  subst τ
  exact incU1Seg_refuse_cover Lq hLq key domain hdom tag Rp hIn hV embDigest bInRow
    pre mPre hs hsq hmPre TB TA M TH hrA hrH Dc collA collH G c D
    hReady.rootB hReady.rootA hReady.rootM hReady.rootH hReady.slot
    hReady.openM hReady.openA hReady.openH hReady.auditA hReady.auditH hRef

/-- Refusing a projection of a prover result is precisely refusing the prover. -/
private theorem map_error_iff {A B : Type} (p : Except Unit A) (f : A → B) :
    p.map f = .error () ↔ p = .error () := by
  cases p with
  | error e => cases e; simp [Except.map]
  | ok a => simp [Except.map]

/-- One real W16R2 segment is a value of the generic component interface. -/
noncomputable def incSegment (hIn : Rp.inp.Valid) (data : Draw → IncData V) :
    Segment Draw (Carry × Tr) IncBudget where
  step ω st := (incProve (liftH ω.1) V (data ω) st.2).map
    (fun r => (⟨r.acc.claims.out, (data ω).bRoot⟩, r.t8))
  ready ω st := IncReadyAt Lq key domain tag Rp embDigest bInRow pre TB TA M TH Dc
    collA collH ω.1 ω.2 (data ω) st.2
  events := (Finset.univ : Finset (SiteIdx incSegCount)).toList.map eventFor
  cover := by
    rintro ⟨G, c⟩ ⟨cr, τ⟩ hReady herr
    have href := (map_error_iff _ _).mp herr
    obtain ⟨i, hi⟩ := incPart_cover Lq hLq key domain hdom tag Rp hV embDigest bInRow
      pre mPre hs hsq hmPre TB TA M TH hrA hrH Dc collA collH hIn G c (data (G, c)) τ hReady href
    exact ⟨eventFor i, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, hi⟩

local notation "uniform" => (PMF.toOuterMeasure (PMF.uniformOfFintype Draw))

theorem incEvent_le (i : SiteIdx incSegCount) :
    uniform {ω | (eventFor i).fires ω} ≤ (eventFor i).term.bound incBudget := by
  have hkd := incU1SegSite_k_delta Lq hLq key domain hdom tag Rp hV embDigest bInRow
    pre mPre hs hsq hmPre TB TA M TH hrA hrH Dc collA collH i
  have hp : uniform {ω : Draw | (eventFor i).fires ω} ≤
      ((((siteFor i).k * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig + (siteFor i).δ) := by
    simpa only [prHC, incEvent] using (siteFor i).prob_le shdP_U shdP_hbij
  refine hp.trans ?_
  simp only [incEvent, incBudget]
  refine add_le_add ?_ ?_
  · exact ENNReal.div_le_div_right (by exact_mod_cast Nat.mul_le_mul_right _ hkd.1) _
  · exact hkd.2.le

/-- The generic list theorem, specialized to the real one-segment execution. -/
theorem incRun_refusal_le (hIn : Rp.inp.Valid) (data : Draw → IncData V) (start : Draw → Carry × Tr) :
    let a := incSegment Lq hLq key domain hdom tag Rp hV embDigest bInRow
      pre mPre hs hsq hmPre TB TA M TH hrA hrH Dc collA collH hIn data
    uniform {ω | Ready ω [a] (start ω) ∧ run ω [a] (start ω) = .error ()} ≤ Budget.total (budget [a]) incBudget := by
  intro a
  apply refusal_le_from
  intro e he
  simp only [events, List.append_nil] at he
  change e ∈ (Finset.univ : Finset (SiteIdx incSegCount)).toList.map eventFor at he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact incEvent_le Lq hLq key domain hdom tag Rp hV embDigest bInRow
    pre mPre hs hsq hmPre TB TA M TH hrA hrH Dc collA collH i

/-- Explicit transport exposes the old prover result and the new run carry.
Only the singleton-list law is needed to relate the runs. -/
theorem run_incSegment (hIn : Rp.inp.Valid) (data : Draw → IncData V)
    (ω : Draw) (st : Carry × Tr) :
    let a := incSegment Lq hLq key domain hdom tag Rp hV embDigest bInRow
      pre mPre hs hsq hmPre TB TA M TH hrA hrH Dc collA collH hIn data
    run ω [a] st = (incProve (liftH ω.1) V (data ω) st.2).map
      (fun r => (⟨r.acc.claims.out, (data ω).bRoot⟩, r.t8)) := by
  intro a
  rw [run_singleton]
  rfl

/-- The real IN-C list of sites reuses the established completeness charge.
This is a bound on the prover's refusals, not on accepting a false claim. -/
theorem incRun_budget_lt_one (hIn : Rp.inp.Valid) (data : Draw → IncData V) :
    let a := incSegment Lq hLq key domain hdom tag Rp hV embDigest bInRow
      pre mPre hs hsq hmPre TB TA M TH hrA hrH Dc collA collH hIn data
    Budget.total (budget [a]) incBudget < 1 := by
  intro a
  have hK := shield_k_le incSegCount (2 ^ 17) (2 ^ 20)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    le_rfl le_rfl
  have hδ : ∑ _ : SiteIdx incSegCount, (0 : ℝ≥0∞) ≤ (2⁻¹ : ℝ≥0∞) ^ 41 := by simp
  have h := ProtocolClassify.refusal_total_le_target
    (fun i : SiteIdx incSegCount => kPer gP (2 ^ 17) (2 ^ 20) i.1) (fun _ => 0) hK hδ
  have hEvents : a.events = (Finset.univ : Finset (SiteIdx incSegCount)).toList.map eventFor := rfl
  simp only [budget, events, List.append_nil, Budget.total, hEvents, List.map_map]
  change (((Finset.univ : Finset (SiteIdx incSegCount)).toList.map
    (fun i => ((kPer gP (2 ^ 17) (2 ^ 20) i.1 * fibC : ℕ) : ℝ≥0∞) /
      Fintype.card Dig + 0)).sum) < 1
  rw [Finset.sum_map_toList]
  exact h.trans_lt (by
    unfold εcTarget
    exact pow_lt_one₀ (by positivity) (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two) (by decide))


end Inc

/-! A tiny actual draw law, accepted honest run and accepted false claim. -/

noncomputable def fixtureProb : MeasureTheory.OuterMeasure (Fin 4) :=
  (PMF.uniformOfFintype (Fin 4)).toOuterMeasure

def fixtureLanguage (claim : Bool) : Prop := claim = true

def fixtureStep (ω : Fin 4) (claim : Bool) : Except Unit Bool :=
  if claim = true then (if ω = 1 then .error () else .ok true) else .ok (decide (ω = 0))

noncomputable def fixtureSegment : Segment (Fin 4) Bool ℕ where
  step := fixtureStep
  ready _ _ := True
  events := [⟨fun ω => ω = 1, ⟨"honest refusal", fun n => (n : ℝ≥0∞)⁻¹⟩⟩]
  cover := by
    intro ω s _ he
    change fixtureStep ω s = .error () at he
    cases s
    · simp [fixtureStep] at he
    · by_cases h : ω = 1
      · exact ⟨_, List.mem_cons_self, h⟩
      · simp [fixtureStep, h] at he

theorem fixtureProb_singleton (i : Fin 4) :
    fixtureProb {ω | ω = i} = (4 : ℝ≥0∞)⁻¹ := by
  change (PMF.uniformOfFintype (Fin 4)).toOuterMeasure {i} = (4 : ℝ≥0∞)⁻¹
  rw [PMF.toOuterMeasure_apply_singleton]
  norm_num [PMF.uniformOfFintype_apply]

theorem fixtureHonest_accepts :
    run (0 : Fin 4) [fixtureSegment] true = .ok true := by
  simp [fixtureSegment, fixtureStep]

theorem fixtureHonest_refusal_le :
    fixtureProb {ω | run ω [fixtureSegment] true = .error ()}
      ≤ Budget.total (budget [fixtureSegment]) 4 := by
  apply refusal_le_of_ready
  · intro ω
    simp [Ready, fixtureSegment]
  · intro e he
    simp [events, fixtureSegment] at he
    subst e
    exact (fixtureProb_singleton 1).le

theorem fixtureFalse_probability :
    fixtureProb {ω | run ω [fixtureSegment] false = .ok true} = (4 : ℝ≥0∞)⁻¹ := by
  have hset : {ω | run ω [fixtureSegment] false = .ok true} = {ω | ω = (0 : Fin 4)} := by
    ext ω
    simp [fixtureSegment, fixtureStep]
  rw [hset, fixtureProb_singleton]

theorem fixtureFalse_nontrivial :
    ¬ fixtureLanguage false ∧ run (0 : Fin 4) [fixtureSegment] false = .ok true ∧
    0 < fixtureProb {ω | run ω [fixtureSegment] false = .ok true} ∧
    fixtureProb {ω | run ω [fixtureSegment] false = .ok true} ≤ (4 : ℝ≥0∞)⁻¹ ∧
    (4 : ℝ≥0∞)⁻¹ < 1 := by
  refine ⟨by simp [fixtureLanguage], by simp [fixtureSegment, fixtureStep], ?_, fixtureFalse_probability.le, ?_⟩
  · rw [fixtureFalse_probability]
    exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  · exact ENNReal.inv_lt_one.mpr (by norm_num)

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 4
  premises ω := Ready ω [fixtureSegment] true
  honestAccepts ω := run ω [fixtureSegment] true = .ok true ∧
    fixtureProb {q | run q [fixtureSegment] true = .error ()} ≤ Budget.total (budget [fixtureSegment]) 4

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : Fin 4), by simp [nonVacuitySpec, Ready, fixtureSegment], fixtureHonest_accepts, fixtureHonest_refusal_le⟩

end ZK60.Lib.SegmentRun
