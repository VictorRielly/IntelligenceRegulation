/-
D102 step 6 (Antigravity lane): generic run-view, prefix-conditioned coin-shift
composition, trace coupling, and D63 hybrid privacy budgets over the frozen
`Lib/SegmentRun/Trace.lean` contract.

Design invariants:
1. Built directly over `ZK60.Lib.SegmentRun.Trace` without modifying it.
2. Zero unproved joint-view assumption: every multi-segment joint law equality
   is derived constructively by induction from conditional single-step laws
   (`twoLevel_joint_law_eq`, `prefixChain_law_eq`, `pi_joint_law_eq`) or
   `Lib.CoinShift` translations, never from marginal equalities alone.
3. Explicit D63 privacy error budgets (`d63Budget`, `εzkTarget q R = q·2^-128 + R·2^-120`)
   plus symbolic tighter-term preservation and explicit transparent OS-RNG transfer.
4. No profile constants, no `QB`/`Carry`/`Tr` baked in, everything in `Type`.
5. Concrete honest-run non-vacuity witness (`nonVacuitySpec` / `nonVacuity`) plus
   separate nontrivial negative hiding (`leaky_distinguish_witness`) and coupling
   bad-event (`coupling_bad_nontrivial`) fixtures with exact probabilities in `(0, 1)`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.Trace
import ZK60Formal.Lib.CoinShift
import ZK60Formal.Lib.Refusal
import ZK60Formal.Lib.Budget
import ZK60Formal.Lib.NonVacuity
import ZK60Formal.ZKHybrid
import ZK60Formal.StatementsD76Bridge

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.Privacy

open scoped ENNReal BigOperators
open Finset
open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.ZKHybrid
open ZK60.D76

/-! ## 1. Trace-Level Coupling & `StepAgreement` Algebra -/

section TraceCoupling

variable {Ω Ω' St Frame Θ Θ' : Type}

/-- Chaining `StepAgreement` across list concatenation: if the prefix agrees on
all reached states and whenever the prefix finishes at `t` the suffix also agrees
from `t`, then the concatenated segment lists agree from `s`. -/
theorem stepAgreement_append (ω : Ω) (ω' : Ω')
    (as₁ as₂ : List (TracedSegment Ω St Frame Θ))
    (bs₁ bs₂ : List (TracedSegment Ω' St Frame Θ'))
    (s : St)
    (h₁ : StepAgreement ω ω' as₁ bs₁ s)
    (h₂ : ∀ fs t, (runTrace ω as₁ s).outcome = .ok (fs, t) →
      StepAgreement ω ω' as₂ bs₂ t) :
    StepAgreement ω ω' (as₁ ++ as₂) (bs₁ ++ bs₂) s := by
  induction as₁ generalizing bs₁ s with
  | nil =>
    cases bs₁ with
    | nil => exact h₂ [] s rfl
    | cons b bs₁ => simp [StepAgreement] at h₁
  | cons a as₁ ih =>
    cases bs₁ with
    | nil => simp [StepAgreement] at h₁
    | cons b bs₁ =>
      obtain ⟨hstep, hrest⟩ := h₁
      refine ⟨hstep, fun t f ha => ?_⟩
      apply ih bs₁ t (hrest t f ha)
      intro fs' t' hok
      apply h₂ (f :: fs') t'
      simp [runTrace, ha, Trace.outcome, hok, Except.map]

/-- Agreed traces have identical `outcome`. -/
theorem trace_outcome_eq_of_step_eq (ω : Ω) (ω' : Ω')
    (as : List (TracedSegment Ω St Frame Θ)) (bs : List (TracedSegment Ω' St Frame Θ'))
    (s : St) (h : StepAgreement ω ω' as bs s) :
    (runTrace ω as s).outcome = (runTrace ω' bs s).outcome :=
  congrArg Trace.outcome (runTrace_eq_of_step_eq ω ω' as bs s h)

/-- Agreed traces have identical `publicView`. -/
theorem trace_publicView_eq_of_step_eq (ω : Ω) (ω' : Ω')
    (as : List (TracedSegment Ω St Frame Θ)) (bs : List (TracedSegment Ω' St Frame Θ'))
    (s : St) (h : StepAgreement ω ω' as bs s) :
    (runTrace ω as s).publicView = (runTrace ω' bs s).publicView :=
  congrArg Trace.publicView (runTrace_eq_of_step_eq ω ω' as bs s h)

/-- Agreed traces have identical `result`. -/
theorem trace_result_eq_of_step_eq (ω : Ω) (ω' : Ω')
    (as : List (TracedSegment Ω St Frame Θ)) (bs : List (TracedSegment Ω' St Frame Θ'))
    (s : St) (h : StepAgreement ω ω' as bs s) :
    (runTrace ω as s).result = (runTrace ω' bs s).result :=
  congrArg Trace.result (runTrace_eq_of_step_eq ω ω' as bs s h)

/-- **General trace coupling bound**: if `φ : Ω → Ω'` transports outer measure `μ`
to `μ'` and outside `Bad ω` the two runs start at the same state and satisfy
`StepAgreement`, then any observation event `E` on `runTrace` moves by at most
`μ {ω | Bad ω}`. -/
theorem trace_coupling_prob_le {Obs : Type}
    (μ : MeasureTheory.OuterMeasure Ω) (μ' : MeasureTheory.OuterMeasure Ω')
    (φ : Ω → Ω') (hφ : ∀ S : Set Ω', μ (φ ⁻¹' S) ≤ μ' S)
    (as : List (TracedSegment Ω St Frame Θ)) (bs : List (TracedSegment Ω' St Frame Θ'))
    (start : Ω → St) (start' : Ω' → St)
    (Bad : Ω → Prop)
    (hgood : ∀ ω, ¬ Bad ω → start ω = start' (φ ω) ∧ StepAgreement ω (φ ω) as bs (start ω))
    (obs : Trace St Frame → Obs) (E : Set Obs) :
    μ {ω | obs (runTrace ω as (start ω)) ∈ E}
      ≤ μ' {ω' | obs (runTrace ω' bs (start' ω')) ∈ E} + μ {ω | Bad ω} := by
  have hsub : {ω | obs (runTrace ω as (start ω)) ∈ E}
      ⊆ (φ ⁻¹' {ω' | obs (runTrace ω' bs (start' ω')) ∈ E}) ∪ {ω | Bad ω} := by
    intro ω hω
    by_cases hb : Bad ω
    · exact Or.inr hb
    · left
      obtain ⟨hst, hag⟩ := hgood ω hb
      have htr : runTrace ω as (start ω) = runTrace (φ ω) bs (start' (φ ω)) :=
        (runTrace_eq_of_step_eq ω (φ ω) as bs (start ω) hag).trans (by rw [hst])
      simpa [Set.mem_preimage, htr] using hω
  exact (MeasureTheory.measure_mono hsub).trans
    ((MeasureTheory.measure_union_le _ _).trans (add_le_add (hφ _) le_rfl))

/-- **Bijective uniform trace coupling**: any bijection `e : Ω ≃ Ω'` between finite
uniform draw spaces yields the coupling bound automatically. -/
theorem trace_coupling_equiv_uniform_le {Obs : Type}
    [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω']
    (e : Ω ≃ Ω')
    (as : List (TracedSegment Ω St Frame Θ)) (bs : List (TracedSegment Ω' St Frame Θ'))
    (start : Ω → St) (start' : Ω' → St)
    (Bad : Ω → Prop)
    (hgood : ∀ ω, ¬ Bad ω → start ω = start' (e ω) ∧ StepAgreement ω (e ω) as bs (start ω))
    (obs : Trace St Frame → Obs) (E : Set Obs) :
    (PMF.uniformOfFintype Ω).toOuterMeasure {ω | obs (runTrace ω as (start ω)) ∈ E}
      ≤ (PMF.uniformOfFintype Ω').toOuterMeasure {ω' | obs (runTrace ω' bs (start' ω')) ∈ E}
        + (PMF.uniformOfFintype Ω).toOuterMeasure {ω | Bad ω} := by
  refine trace_coupling_prob_le
    (PMF.uniformOfFintype Ω).toOuterMeasure (PMF.uniformOfFintype Ω').toOuterMeasure
    e ?_ as bs start start' Bad hgood obs E
  intro S
  rw [← PMF.toOuterMeasure_map_apply, ZK60.Hiding.map_uniform_equiv]

/-- **Two-sided involutive trace coupling** (the `ZKHybrid.progSwap` pattern): an
involution `σ : Ω → Ω` preserving `Bad` bounds the observation distance in BOTH
directions by `(PMF.uniformOfFintype Ω).toOuterMeasure {ω | Bad ω}`. -/
theorem trace_coupling_invol_uniform_le {Obs : Type}
    [Fintype Ω] [Nonempty Ω]
    (σ : Ω → Ω) (hσ : Function.Involutive σ)
    (as bs : List (TracedSegment Ω St Frame Θ))
    (start start' : Ω → St)
    (Bad : Ω → Prop) (hBad : ∀ ω, Bad (σ ω) ↔ Bad ω)
    (hgood : ∀ ω, ¬ Bad ω → start ω = start' (σ ω) ∧ StepAgreement ω (σ ω) as bs (start ω))
    (obs : Trace St Frame → Obs) (E : Set Obs) :
    (PMF.uniformOfFintype Ω).toOuterMeasure {ω | obs (runTrace ω as (start ω)) ∈ E}
      ≤ (PMF.uniformOfFintype Ω).toOuterMeasure {ω | obs (runTrace ω bs (start' ω)) ∈ E}
        + (PMF.uniformOfFintype Ω).toOuterMeasure {ω | Bad ω}
    ∧ (PMF.uniformOfFintype Ω).toOuterMeasure {ω | obs (runTrace ω bs (start' ω)) ∈ E}
      ≤ (PMF.uniformOfFintype Ω).toOuterMeasure {ω | obs (runTrace ω as (start ω)) ∈ E}
        + (PMF.uniformOfFintype Ω).toOuterMeasure {ω | Bad ω} := by
  let e : Ω ≃ Ω := hσ.toPerm
  have h1 := trace_coupling_equiv_uniform_le e as bs start start' Bad hgood obs E
  have hgood' : ∀ ω, ¬ Bad ω → start' ω = start (e ω) ∧ StepAgreement ω (e ω) bs as (start' ω) := by
    intro ω hnb
    have hnb' : ¬ Bad (σ ω) := fun h => hnb ((hBad ω).mp h)
    obtain ⟨hst, hag⟩ := hgood (σ ω) hnb'
    have hss : σ (σ ω) = ω := hσ ω
    have hst' : start' ω = start (σ ω) := by simpa [hss] using hst.symm
    have hag' : StepAgreement ω (σ ω) bs as (start' ω) := by
      have hsym : ∀ (xs ys : List (TracedSegment Ω St Frame Θ)) (s : St),
          StepAgreement (σ ω) ω xs ys s → StepAgreement ω (σ ω) ys xs s := by
        intro xs
        induction xs with
        | nil =>
          intro ys s h
          cases ys with
          | nil => trivial
          | cons _ _ => simp [StepAgreement] at h
        | cons x xs ih =>
          intro ys s h
          cases ys with
          | nil => simp [StepAgreement] at h
          | cons y ys =>
            obtain ⟨heq, hrest⟩ := h
            refine ⟨heq.symm, fun t f hy => ih ys t (hrest t f (heq.trans hy))⟩
      rw [hst']
      exact hsym as bs (start (σ ω)) (by simpa [hss] using hag)
    exact ⟨hst', hag'⟩
  have h2 := trace_coupling_equiv_uniform_le e bs as start' start Bad hgood' obs E
  exact ⟨h1, h2⟩

end TraceCoupling

/-! ## 2. Transition-Wise & Two-Level Joint View Composition -/

section ViewComposition

/-- Exact uniform product law decomposition on finite nonempty types. -/
private theorem uniform_prod_map_apply {C₁ C₂ W : Type}
    [Fintype C₁] [Nonempty C₁] [Fintype C₂] [Nonempty C₂]
    (f : C₁ × C₂ → W) (w : W) :
    ((PMF.uniformOfFintype (C₁ × C₂)).map f) w =
      ∑ c₁ : C₁, (Fintype.card C₁ : ℝ≥0∞)⁻¹ *
        ((PMF.uniformOfFintype C₂).map (fun c₂ => f (c₁, c₂))) w := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c₁ _ => ?_)
  rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c₂ _ => ?_)
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  by_cases h : w = f (c₁, c₂) <;> simp [h]

/-- Re-index a sum over `c₁ : C₁` by `v₁ c₁ : V₁` using the pushed-forward PMF. -/
private theorem sum_inv_card_mul_eq_tsum_map {C₁ V₁ : Type}
    [Fintype C₁] [Nonempty C₁]
    (v₁ : C₁ → V₁) (g : V₁ → ℝ≥0∞) :
    ∑ c₁ : C₁, (Fintype.card C₁ : ℝ≥0∞)⁻¹ * g (v₁ c₁) =
      ∑' y : V₁, ((PMF.uniformOfFintype C₁).map v₁) y * g y := by
  classical
  have h1 : ∀ y : V₁, ((PMF.uniformOfFintype C₁).map v₁) y * g y =
      ∑ c₁ : C₁, if y = v₁ c₁ then (Fintype.card C₁ : ℝ≥0∞)⁻¹ * g (v₁ c₁) else 0 := by
    intro y
    rw [PMF.map_apply, tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c₁ _ => ?_)
    by_cases h : y = v₁ c₁
    · subst h; simp [PMF.uniformOfFintype_apply]
    · simp [h]
  simp_rw [h1]
  rw [show (∑' y : V₁, ∑ c₁ : C₁, if y = v₁ c₁ then (Fintype.card C₁ : ℝ≥0∞)⁻¹ * g (v₁ c₁) else 0)
      = ∑' y : V₁, ∑' c₁ : C₁, if y = v₁ c₁ then (Fintype.card C₁ : ℝ≥0∞)⁻¹ * g (v₁ c₁) else 0
      from tsum_congr (fun y => (tsum_fintype _).symm)]
  rw [ENNReal.tsum_comm, tsum_fintype]
  refine Finset.sum_congr rfl (fun c₁ _ => ?_)
  rw [tsum_eq_single (v₁ c₁)]
  · simp
  · intro y hy; simp [hy]

/-- **Two-level joint law equality (NO unproved marginal-implies-joint assumption)**:
if Level-1 views `v₁, v₁'` have the same uniform law AND for every fixed Level-1
value `y : V₁`, the conditional Level-2 views `v₂ y, v₂' y` have the same uniform
law, then the joint pairs `(v₁ c₁, v₂ (v₁ c₁) c₂)` and `(v₁' c₁, v₂' (v₁' c₁) c₂)`
have the exact same joint law under `PMF.uniformOfFintype (C₁ × C₂)`. -/
theorem twoLevel_joint_law_eq {C₁ C₂ V₁ V₂ : Type}
    [Fintype C₁] [Nonempty C₁] [Fintype C₂] [Nonempty C₂]
    (v₁ v₁' : C₁ → V₁) (v₂ v₂' : V₁ → C₂ → V₂)
    (h₁ : (PMF.uniformOfFintype C₁).map v₁ = (PMF.uniformOfFintype C₁).map v₁')
    (h₂ : ∀ y : V₁, (PMF.uniformOfFintype C₂).map (v₂ y) = (PMF.uniformOfFintype C₂).map (v₂' y)) :
    (PMF.uniformOfFintype (C₁ × C₂)).map (fun c => (v₁ c.1, v₂ (v₁ c.1) c.2))
      = (PMF.uniformOfFintype (C₁ × C₂)).map (fun c => (v₁' c.1, v₂' (v₁' c.1) c.2)) := by
  classical
  ext ⟨y₀, z₀⟩
  rw [uniform_prod_map_apply, uniform_prod_map_apply]
  have hp : ∀ (u : V₁ → C₂ → V₂) (y : V₁),
      ((PMF.uniformOfFintype C₂).map (fun c₂ => (y, u y c₂))) (y₀, z₀) =
        if y₀ = y then ((PMF.uniformOfFintype C₂).map (u y)) z₀ else 0 := by
    intro u y
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    by_cases hy : y₀ = y
    · subst hy; simp [Prod.mk.injEq]
    · simp [hy, Prod.mk.injEq]
  simp_rw [hp]
  rw [sum_inv_card_mul_eq_tsum_map v₁ (fun y => if y₀ = y then ((PMF.uniformOfFintype C₂).map (v₂ y)) z₀ else 0),
      sum_inv_card_mul_eq_tsum_map v₁' (fun y => if y₀ = y then ((PMF.uniformOfFintype C₂).map (v₂' y)) z₀ else 0)]
  rw [h₁]
  refine tsum_congr (fun y => ?_)
  by_cases hy : y₀ = y
  · simp [hy, h₂ y]
  · simp [hy]

/-- Post-processed two-level joint law equality: any deterministic reconstruction
`Rc : V₁ → V₂ → Out` preserves exact distribution equality. -/
theorem twoLevel_joint_law_eq_post {C₁ C₂ V₁ V₂ Out : Type}
    [Fintype C₁] [Nonempty C₁] [Fintype C₂] [Nonempty C₂]
    (v₁ v₁' : C₁ → V₁) (v₂ v₂' : V₁ → C₂ → V₂) (Rc : V₁ → V₂ → Out)
    (h₁ : (PMF.uniformOfFintype C₁).map v₁ = (PMF.uniformOfFintype C₁).map v₁')
    (h₂ : ∀ y : V₁, (PMF.uniformOfFintype C₂).map (v₂ y) = (PMF.uniformOfFintype C₂).map (v₂' y)) :
    (PMF.uniformOfFintype (C₁ × C₂)).map (fun c => Rc (v₁ c.1) (v₂ (v₁ c.1) c.2))
      = (PMF.uniformOfFintype (C₁ × C₂)).map (fun c => Rc (v₁' c.1) (v₂' (v₁' c.1) c.2)) := by
  have hj := twoLevel_joint_law_eq v₁ v₁' v₂ v₂' h₁ h₂
  have hc := congrArg (PMF.map (fun p : V₁ × V₂ => Rc p.1 p.2)) hj
  simpa only [PMF.map_comp, Function.comp_def] using hc

/-- Constructive `CoinShift` discharge for `twoLevel_joint_law_eq`: no hiding-law
premise, only explicit additive coin translations at each level. -/
theorem twoLevel_law_eq_of_coinShift {D₁ D₂ C₁ C₂ V₁ V₂ Pub₁ Pub₂ : Type}
    [AddGroup C₁] [Fintype C₁] [Nonempty C₁]
    [AddGroup C₂] [Fintype C₂] [Nonempty C₂]
    {view₁ : D₁ → C₁ → V₁} {pub₁ : D₁ → Pub₁}
    {view₂ : V₁ → D₂ → C₂ → V₂} {pub₂ : V₁ → D₂ → Pub₂}
    (hS₁ : CoinShift view₁ pub₁)
    (hS₂ : ∀ y : V₁, CoinShift (view₂ y) (pub₂ y))
    {d₁ d₁' : D₁} {d₂ d₂' : V₁ → D₂}
    (hp₁ : pub₁ d₁ = pub₁ d₁')
    (hp₂ : ∀ y : V₁, pub₂ y (d₂ y) = pub₂ y (d₂' y)) :
    (PMF.uniformOfFintype (C₁ × C₂)).map (fun c => (view₁ d₁ c.1, view₂ (view₁ d₁ c.1) (d₂ (view₁ d₁ c.1)) c.2))
      = (PMF.uniformOfFintype (C₁ × C₂)).map (fun c => (view₁ d₁' c.1, view₂ (view₁ d₁' c.1) (d₂' (view₁ d₁' c.1)) c.2)) :=
  twoLevel_joint_law_eq (view₁ d₁) (view₁ d₁')
    (fun y => view₂ y (d₂ y)) (fun y => view₂ y (d₂' y))
    (hS₁.law_eq hp₁) (fun y => (hS₂ y).law_eq (hp₂ y))

/-- **Sequential prefix-conditioned multi-segment view execution** over `n`
segments with independent per-segment coin types `SegC : Fin n → Type` (strictly
in `Type`). Segment `i` observes the full accumulated prefix view `acc : List V`
and emits its own view `step i acc (c i)`. -/
def runPrefixView {V : Type} :
    (n : ℕ) → {SegC : Fin n → Type} →
    ((i : Fin n) → List V → SegC i → V) →
    List V → ((i : Fin n) → SegC i) → List V
  | 0, _, _, acc, _ => acc
  | n + 1, _, step, acc, c =>
    runPrefixView n (fun i p ci => step i.succ p ci) (acc ++ [step 0 acc (c 0)]) (fun i => c i.succ)

/-- **Inductive transition-wise joint law composition over `n` segments** (NO
unproved marginal-implies-joint assumption): if every segment `i` has identical
conditional single-step law given ANY accumulated prefix `acc : List V`, then the
entire `n`-segment joint view distribution agrees under `PMF.uniformOfFintype`. -/
theorem prefixChain_law_eq {V : Type} :
    ∀ (n : ℕ) {SegC : Fin n → Type} [∀ i, Fintype (SegC i)] [∀ i, Nonempty (SegC i)]
      (step step' : (i : Fin n) → List V → SegC i → V),
      (∀ (i : Fin n) (acc : List V),
        (PMF.uniformOfFintype (SegC i)).map (step i acc)
          = (PMF.uniformOfFintype (SegC i)).map (step' i acc)) →
      ∀ (acc : List V),
        (PMF.uniformOfFintype ((i : Fin n) → SegC i)).map (runPrefixView n step acc)
          = (PMF.uniformOfFintype ((i : Fin n) → SegC i)).map (runPrefixView n step' acc)
  | 0, _, _, _, _, _, _, acc => rfl
  | n + 1, SegC, hF, hNe, step, step', hstep, acc => by
    let e : (SegC 0 × ((i : Fin n) → SegC i.succ)) ≃ ((i : Fin (n + 1)) → SegC i) :=
      Fin.consEquiv SegC
    have heq : ∀ (f : (i : Fin (n + 1)) → List V → SegC i → V),
        (PMF.uniformOfFintype ((i : Fin (n + 1)) → SegC i)).map (runPrefixView (n + 1) f acc) =
        (PMF.uniformOfFintype (SegC 0 × ((i : Fin n) → SegC i.succ))).map
          (fun p => runPrefixView n (fun i q ci => f i.succ q ci) (acc ++ [f 0 acc p.1]) p.2) := by
      intro f
      rw [← ZK60.Hiding.map_uniform_equiv e, PMF.map_comp]
      rfl
    rw [heq step, heq step']
    have h1 : (PMF.uniformOfFintype (SegC 0)).map (fun c0 => acc ++ [step 0 acc c0])
        = (PMF.uniformOfFintype (SegC 0)).map (fun c0 => acc ++ [step' 0 acc c0]) := by
      have hc := congrArg (PMF.map (fun v => acc ++ [v])) (hstep 0 acc)
      simpa only [PMF.map_comp, Function.comp_def] using hc
    have h2 : ∀ acc' : List V,
        (PMF.uniformOfFintype ((i : Fin n) → SegC i.succ)).map
            (runPrefixView n (fun i q ci => step i.succ q ci) acc')
          = (PMF.uniformOfFintype ((i : Fin n) → SegC i.succ)).map
              (runPrefixView n (fun i q ci => step' i.succ q ci) acc') :=
      fun acc' => prefixChain_law_eq n
        (fun i q ci => step i.succ q ci) (fun i q ci => step' i.succ q ci)
        (fun i q => hstep i.succ q) acc'
    exact twoLevel_joint_law_eq_post
      (fun c0 => acc ++ [step 0 acc c0]) (fun c0 => acc ++ [step' 0 acc c0])
      (fun acc' crest => runPrefixView n (fun i q ci => step i.succ q ci) acc' crest)
      (fun acc' crest => runPrefixView n (fun i q ci => step' i.succ q ci) acc' crest)
      (fun _ res => res) h1 h2

/-- **Constructive `CoinShift` discharge for `prefixChain_law_eq`**: if each segment
`i` admits a `CoinShift` conditioned on the accumulated prefix `acc : List V` and
the public part agrees for `d` and `d'`, then the full `n`-segment joint view law
agrees identically. -/
theorem prefixChain_law_eq_of_coinShift {V : Type} (n : ℕ)
    {Data SegC Pub : Fin n → Type}
    [∀ i, AddGroup (SegC i)] [∀ i, Fintype (SegC i)] [∀ i, Nonempty (SegC i)]
    (view : (i : Fin n) → List V → Data i → SegC i → V)
    (pub : (i : Fin n) → List V → Data i → Pub i)
    (hShift : ∀ (i : Fin n) (acc : List V), CoinShift (view i acc) (pub i acc))
    (d d' : (i : Fin n) → List V → Data i)
    (hPub : ∀ (i : Fin n) (acc : List V), pub i acc (d i acc) = pub i acc (d' i acc))
    (acc : List V) :
    (PMF.uniformOfFintype ((i : Fin n) → SegC i)).map
        (runPrefixView n (fun i p ci => view i p (d i p) ci) acc)
      = (PMF.uniformOfFintype ((i : Fin n) → SegC i)).map
          (runPrefixView n (fun i p ci => view i p (d' i p) ci) acc) :=
  prefixChain_law_eq n
    (fun i p ci => view i p (d i p) ci) (fun i p ci => view i p (d' i p) ci)
    (fun i p => (hShift i p).law_eq (hPub i p)) acc

/-- **Independent `n`-segment family law equality** (`Fin n`-indexed product,
without `DecidableEq` on views): if each segment `i : Fin n` has equal law on its
own coins `SegC i`, then the full `n`-tuple has equal joint law. -/
theorem pi_joint_law_eq :
    ∀ (n : ℕ) {SegC V : Fin n → Type} [∀ i, Fintype (SegC i)] [∀ i, Nonempty (SegC i)]
      (f f' : (i : Fin n) → SegC i → V i),
      (∀ i, (PMF.uniformOfFintype (SegC i)).map (f i) = (PMF.uniformOfFintype (SegC i)).map (f' i)) →
      (PMF.uniformOfFintype ((i : Fin n) → SegC i)).map (fun c i => f i (c i))
        = (PMF.uniformOfFintype ((i : Fin n) → SegC i)).map (fun c i => f' i (c i))
  | 0, _, _, _, _, f, f', _ => by
    have hfun : (fun (c : (i : Fin 0) → _) (i : Fin 0) => f i (c i))
        = (fun (c : (i : Fin 0) → _) (i : Fin 0) => f' i (c i)) := by
      funext _ i; exact Fin.elim0 i
    rw [hfun]
  | n + 1, SegC, V, hF, hNe, f, f', hf => by
    let eC : (SegC 0 × ((i : Fin n) → SegC i.succ)) ≃ ((i : Fin (n + 1)) → SegC i) :=
      Fin.consEquiv SegC
    let eV : (V 0 × ((i : Fin n) → V i.succ)) → ((i : Fin (n + 1)) → V i) :=
      fun p => Fin.cons p.1 p.2
    have hrew : ∀ (g : (i : Fin (n + 1)) → SegC i → V i),
        (PMF.uniformOfFintype ((i : Fin (n + 1)) → SegC i)).map (fun c i => g i (c i)) =
        (PMF.uniformOfFintype (SegC 0 × ((i : Fin n) → SegC i.succ))).map
          (fun p => eV (g 0 p.1, fun i => g i.succ (p.2 i))) := by
      intro g
      rw [← ZK60.Hiding.map_uniform_equiv eC, PMF.map_comp]
      congr 1
      funext ⟨c0, crest⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [eC, eV, Fin.consEquiv]
      · intro j; simp [eC, eV, Fin.consEquiv]
    rw [hrew f, hrew f']
    exact twoLevel_joint_law_eq_post
      (f 0) (f' 0)
      (fun (_ : V 0) (crest : (i : Fin n) → SegC i.succ) (i : Fin n) => f i.succ (crest i))
      (fun (_ : V 0) (crest : (i : Fin n) → SegC i.succ) (i : Fin n) => f' i.succ (crest i))
      (fun v0 vrest => eV (v0, vrest))
      (hf 0)
      (fun _ => pi_joint_law_eq n (fun i => f i.succ) (fun i => f' i.succ) (fun i => hf i.succ))

/-- **Two-level `n`-segment joint law equality**: Level 1 produces `y : V₁`, and
given `y`, all `n` Level-2 segments produce conditionally independent views
`v₂ i y (c₂ i)`. Exact generic form behind W16R2 (`n = 28`) and R13 (`n = 28`). -/
theorem twoLevel_pi_law_eq {C₁ V₁ Out : Type} (n : ℕ)
    {C₂ V₂ : Fin n → Type} [Fintype C₁] [Nonempty C₁]
    [∀ i, Fintype (C₂ i)] [∀ i, Nonempty (C₂ i)]
    (v₁ v₁' : C₁ → V₁)
    (v₂ v₂' : (i : Fin n) → V₁ → C₂ i → V₂ i)
    (Rc : V₁ → ((i : Fin n) → V₂ i) → Out)
    (h₁ : (PMF.uniformOfFintype C₁).map v₁ = (PMF.uniformOfFintype C₁).map v₁')
    (h₂ : ∀ (y : V₁) (i : Fin n),
      (PMF.uniformOfFintype (C₂ i)).map (v₂ i y) = (PMF.uniformOfFintype (C₂ i)).map (v₂' i y)) :
    (PMF.uniformOfFintype (C₁ × ((i : Fin n) → C₂ i))).map
        (fun c => Rc (v₁ c.1) (fun i => v₂ i (v₁ c.1) (c.2 i)))
      = (PMF.uniformOfFintype (C₁ × ((i : Fin n) → C₂ i))).map
          (fun c => Rc (v₁' c.1) (fun i => v₂' i (v₁' c.1) (c.2 i))) :=
  twoLevel_joint_law_eq_post v₁ v₁'
    (fun (y : V₁) (c₂ : (i : Fin n) → C₂ i) (i : Fin n) => v₂ i y (c₂ i))
    (fun (y : V₁) (c₂ : (i : Fin n) → C₂ i) (i : Fin n) => v₂' i y (c₂ i))
    Rc h₁ (fun y => pi_joint_law_eq n (fun i => v₂ i y) (fun i => v₂' i y) (h₂ y))

/-- **Trace-linked honest-verifier law from a prefix-chain view**: if a run's
`Trace` observation (`publicView`, `outcome`, or receipt) factors through a
uniform-preserving coin projection `π : C → (i : Fin n) → SegC i` and a
reconstruction `Rc : List V → Obs`, then equal conditional per-segment laws imply
exact trace-observation distribution equality. -/
theorem trace_obs_law_eq_of_prefixChain {C St Frame V Obs : Type}
    [Fintype C] [Nonempty C]
    (n : ℕ) {SegC : Fin n → Type} [∀ i, Fintype (SegC i)] [∀ i, Nonempty (SegC i)]
    (π : C → (i : Fin n) → SegC i)
    (hπ : (PMF.uniformOfFintype C).map π = PMF.uniformOfFintype ((i : Fin n) → SegC i))
    (tr tr' : C → Trace St Frame) (obs : Trace St Frame → Obs)
    (step step' : (i : Fin n) → List V → SegC i → V)
    (acc : List V) (Rc : List V → Obs)
    (hfac : ∀ c, obs (tr c) = Rc (runPrefixView n step acc (π c)))
    (hfac' : ∀ c, obs (tr' c) = Rc (runPrefixView n step' acc (π c)))
    (hstep : ∀ (i : Fin n) (p : List V),
      (PMF.uniformOfFintype (SegC i)).map (step i p)
        = (PMF.uniformOfFintype (SegC i)).map (step' i p)) :
    (PMF.uniformOfFintype C).map (fun c => obs (tr c))
      = (PMF.uniformOfFintype C).map (fun c => obs (tr' c)) := by
  have h1 : (fun c => obs (tr c)) = (Rc ∘ runPrefixView n step acc) ∘ π := by
    funext c; exact hfac c
  have h2 : (fun c => obs (tr' c)) = (Rc ∘ runPrefixView n step' acc) ∘ π := by
    funext c; exact hfac' c
  rw [h1, h2]
  simp only [← PMF.map_comp]
  rw [hπ]
  exact congrArg (PMF.map Rc) (prefixChain_law_eq n step step' hstep acc)

/-- **Trace-linked honest-verifier law from a two-level `n`-segment view**:
connects any coin space `C` pushing uniformly onto `C₁ × ((i : Fin n) → C₂ i)`
directly to trace-observation / receipt equality. -/
theorem trace_obs_law_eq_of_twoLevel {C C₁ V₁ St Frame Obs : Type}
    [Fintype C] [Nonempty C] [Fintype C₁] [Nonempty C₁]
    (n : ℕ) {C₂ V₂ : Fin n → Type} [∀ i, Fintype (C₂ i)] [∀ i, Nonempty (C₂ i)]
    (π : C → C₁ × ((i : Fin n) → C₂ i))
    (hπ : (PMF.uniformOfFintype C).map π = PMF.uniformOfFintype (C₁ × ((i : Fin n) → C₂ i)))
    (tr tr' : C → Trace St Frame) (obs : Trace St Frame → Obs)
    (v₁ v₁' : C₁ → V₁) (v₂ v₂' : (i : Fin n) → V₁ → C₂ i → V₂ i)
    (Rc : V₁ → ((i : Fin n) → V₂ i) → Obs)
    (hfac : ∀ c, obs (tr c) = Rc (v₁ (π c).1) (fun i => v₂ i (v₁ (π c).1) ((π c).2 i)))
    (hfac' : ∀ c, obs (tr' c) = Rc (v₁' (π c).1) (fun i => v₂' i (v₁' (π c).1) ((π c).2 i)))
    (h₁ : (PMF.uniformOfFintype C₁).map v₁ = (PMF.uniformOfFintype C₁).map v₁')
    (h₂ : ∀ (y : V₁) (i : Fin n),
      (PMF.uniformOfFintype (C₂ i)).map (v₂ i y) = (PMF.uniformOfFintype (C₂ i)).map (v₂' i y)) :
    (PMF.uniformOfFintype C).map (fun c => obs (tr c))
      = (PMF.uniformOfFintype C).map (fun c => obs (tr' c)) := by
  have h1 : (fun c => obs (tr c))
      = (fun p : C₁ × ((i : Fin n) → C₂ i) => Rc (v₁ p.1) (fun i => v₂ i (v₁ p.1) (p.2 i))) ∘ π := by
    funext c; exact hfac c
  have h2 : (fun c => obs (tr' c))
      = (fun p : C₁ × ((i : Fin n) → C₂ i) => Rc (v₁' p.1) (fun i => v₂' i (v₁' p.1) (p.2 i))) ∘ π := by
    funext c; exact hfac' c
  rw [h1, h2, ← PMF.map_comp, ← PMF.map_comp, hπ]
  exact twoLevel_pi_law_eq n v₁ v₁' v₂ v₂' Rc h₁ h₂

/-- **Refusal-class lift (challenge-only)** over traced run observations: directly
delegates to `Lib.RefusalClass.law_eq`. -/
theorem trace_refusal_challengeOnly_law_eq {Dt K Ch Co St Frame Obs : Type}
    [DecidableEq K] [Fintype K] [Nonempty K] [Fintype Ch] [Nonempty Ch] [Fintype Co] [Nonempty Co]
    (R : RefusalClass Dt K Ch) (hKind : R.kind = .challengeOnly) (d d' : Dt)
    (tr tr' : K × Ch → Co → Trace St Frame) (obs : Trace St Frame → Obs)
    (hv : ∀ ch, (PMF.uniformOfFintype Co).map (fun c => obs (tr ch c))
      = (PMF.uniformOfFintype Co).map (fun c => obs (tr' ch c))) :
    (PMF.uniformOfFintype ((K × Ch) × Co)).map
        (ZK60.Hiding.attempt (fun ch : K × Ch => ch.1 ∈ R.pubPart ch.2 ∪ R.dataPart d ch.2)
          (fun ch c => obs (tr ch c)))
      = (PMF.uniformOfFintype ((K × Ch) × Co)).map
          (ZK60.Hiding.attempt (fun ch : K × Ch => ch.1 ∈ R.pubPart ch.2 ∪ R.dataPart d' ch.2)
            (fun ch c => obs (tr' ch c))) :=
  R.law_eq hKind d d' (fun ch c => obs (tr ch c)) (fun ch c => obs (tr' ch c)) hv

/-- **Refusal-class lift (data-dependent)** over traced run observations: directly
delegates to `Lib.RefusalClass.prob_le` with explicit `refusalErr N N |K|`. -/
theorem trace_refusal_dataDependent_prob_le {Dt K Ch Co St Frame Obs : Type}
    [DecidableEq K] [Fintype K] [Nonempty K] [Fintype Ch] [Nonempty Ch] [Fintype Co] [Nonempty Co]
    (R : RefusalClass Dt K Ch) {N : ℕ} (hKind : R.kind = .dataDependent N) (d d' : Dt)
    (tr tr' : K × Ch → Co → Trace St Frame) (obs : Trace St Frame → Obs)
    (hv : ∀ ch, (PMF.uniformOfFintype Co).map (fun c => obs (tr ch c))
      = (PMF.uniformOfFintype Co).map (fun c => obs (tr' ch c)))
    (E : Set (Option ((K × Ch) × Obs))) :
    ((PMF.uniformOfFintype ((K × Ch) × Co)).map
        (ZK60.Hiding.attempt (fun ch : K × Ch => ch.1 ∈ R.pubPart ch.2 ∪ R.dataPart d ch.2)
          (fun ch c => obs (tr ch c)))).toOuterMeasure E
      ≤ ((PMF.uniformOfFintype ((K × Ch) × Co)).map
          (ZK60.Hiding.attempt (fun ch : K × Ch => ch.1 ∈ R.pubPart ch.2 ∪ R.dataPart d' ch.2)
            (fun ch c => obs (tr' ch c)))).toOuterMeasure E
        + refusalErr N N (Fintype.card K) :=
  R.prob_le hKind d d' (fun ch c => obs (tr ch c)) (fun ch c => obs (tr' ch c)) hv E

end ViewComposition

/-! ## 3. D63 Symbolic Privacy Budgets, Hybrid Composition, & OS-RNG Transfer -/

section HybridAndD63Budget

/-- Parameters for D63 privacy error budgets: hash queries `q` and proof requests `R`. -/
structure ZKParam where
  q : ℕ
  R : ℕ

/-- A symbolic privacy error budget as a `Lib.Budget ZKParam`. -/
abbrev PrivacyBudget := Budget ZKParam

/-- D63 query term: `q · 2^-128`. -/
noncomputable def d63QueryTerm : ErrTerm ZKParam :=
  ⟨"D63 query term (q·2^-128)", fun p => (p.q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128⟩

/-- D63 receipt term: `R · 2^-120`. -/
noncomputable def d63ReceiptTerm : ErrTerm ZKParam :=
  ⟨"D63 receipt term (R·2^-120)", fun p => (p.R : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 120⟩

/-- The approved D63 privacy error budget `q · 2^-128 + R · 2^-120` as symbolic data. -/
noncomputable def d63Budget : PrivacyBudget := [d63QueryTerm, d63ReceiptTerm]

/-- Exact equality between `Budget.total d63Budget ⟨q, R⟩` and `εzkTarget q R`. -/
theorem d63Budget_total_eq (q R : ℕ) :
    Budget.total d63Budget ⟨q, R⟩ = εzkTarget q R := by
  simp [d63Budget, d63QueryTerm, d63ReceiptTerm, Budget.total_cons, Budget.total_nil, εzkTarget]

/-- Strict subunit non-triviality of the D63 budget at `(q = 1, R = 1)`:
`0 < Budget.total d63Budget ⟨1, 1⟩ < 1`. -/
theorem d63Budget_unit_nontrivial :
    0 < Budget.total d63Budget ⟨1, 1⟩ ∧ Budget.total d63Budget ⟨1, 1⟩ < 1 := by
  rw [d63Budget_total_eq]
  unfold εzkTarget
  have hpos : (0 : ℝ≥0∞) < ((1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 := by
    simp only [Nat.cast_one, one_mul]
    exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) 128
  refine ⟨lt_of_lt_of_le hpos le_self_add, ?_⟩
  have hle : (2⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.mpr (by norm_num)
  have h128 : (2⁻¹ : ℝ≥0∞) ^ 128 ≤ (2⁻¹ : ℝ≥0∞) ^ 2 :=
    pow_le_pow_of_le_one (by simp) hle (by decide)
  have h120 : (2⁻¹ : ℝ≥0∞) ^ 120 ≤ (2⁻¹ : ℝ≥0∞) ^ 2 :=
    pow_le_pow_of_le_one (by simp) hle (by decide)
  simp only [Nat.cast_one, one_mul]
  calc (2⁻¹ : ℝ≥0∞) ^ 128 + (2⁻¹ : ℝ≥0∞) ^ 120
      ≤ (2⁻¹ : ℝ≥0∞) ^ 2 + (2⁻¹ : ℝ≥0∞) ^ 2 := add_le_add h128 h120
    _ = (2⁻¹ : ℝ≥0∞) := by
        rw [← two_mul, sq, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ < 1 := ENNReal.inv_lt_one.mpr ENNReal.one_lt_two

section HybridProtocol

variable {Q D Coins : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
  [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
  {M : IntModel} (P : Protocol Q D Coins M)

/-- **Hybrid composition with symbolic `PrivacyBudget` per step**: wraps
`ZKHybrid.ProgSim` so every step's bound remains an explicit symbolic
`PrivacyBudget`. -/
theorem hybrid_zk_of_budget [Inhabited D] {SC : Type} [Fintype SC] [Nonempty SC] [Inhabited SC]
    (PS : ProgSim M P SC) (stepB : ℕ → PrivacyBudget)
    (hstep : ∀ (W : M.Weights) (q R j : ℕ)
      (Dist : OC (Q ⊕ M.Input) (D ⊕ (P.Stmt × P.Receipt)) Bool),
      Dist.Within q R → j < R →
      hybProb PS W (q + R) Dist j ≤ hybProb PS W (q + R) Dist (j + 1)
          + Budget.total (stepB j) ⟨q, R⟩
        ∧ hybProb PS W (q + R) Dist (j + 1) ≤ hybProb PS W (q + R) Dist j
          + Budget.total (stepB j) ⟨q, R⟩) :
    ZeroKnowledge M P (fun q R => ∑ j ∈ Finset.range R, Budget.total (stepB j) ⟨q, R⟩) := by
  refine ⟨PS.toSim, fun W q R Dist hD => ?_⟩
  have hlo : hybProb PS W (q + R) Dist 0 = realProb M P W (q + R) Dist :=
    hybProb_zero PS W (q + R) Dist
  have hhi : hybProb PS W (q + R) Dist R = idealProb M P PS.toSim W (q + R) Dist :=
    hybProb_ge PS W q R Dist hD R le_rfl
  have hchain : ∀ k ≤ R,
      hybProb PS W (q + R) Dist 0 ≤ hybProb PS W (q + R) Dist k
          + ∑ j ∈ Finset.range k, Budget.total (stepB j) ⟨q, R⟩
      ∧ hybProb PS W (q + R) Dist k ≤ hybProb PS W (q + R) Dist 0
          + ∑ j ∈ Finset.range k, Budget.total (stepB j) ⟨q, R⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hs1, hs2⟩ := hstep W q R k Dist hD hk
      rw [Finset.sum_range_succ]
      refine ⟨?_, ?_⟩
      · calc hybProb PS W (q + R) Dist 0
            ≤ hybProb PS W (q + R) Dist k
                + ∑ j ∈ Finset.range k, Budget.total (stepB j) ⟨q, R⟩ := ih1
          _ ≤ (hybProb PS W (q + R) Dist (k + 1) + Budget.total (stepB k) ⟨q, R⟩)
                + ∑ j ∈ Finset.range k, Budget.total (stepB j) ⟨q, R⟩ := add_le_add hs1 le_rfl
          _ = hybProb PS W (q + R) Dist (k + 1)
                + ((∑ j ∈ Finset.range k, Budget.total (stepB j) ⟨q, R⟩)
                  + Budget.total (stepB k) ⟨q, R⟩) := by
              rw [add_assoc, add_comm (Budget.total (stepB k) ⟨q, R⟩)]
      · calc hybProb PS W (q + R) Dist (k + 1)
            ≤ hybProb PS W (q + R) Dist k + Budget.total (stepB k) ⟨q, R⟩ := hs2
          _ ≤ (hybProb PS W (q + R) Dist 0
                + ∑ j ∈ Finset.range k, Budget.total (stepB j) ⟨q, R⟩)
              + Budget.total (stepB k) ⟨q, R⟩ := add_le_add ih2 le_rfl
          _ = hybProb PS W (q + R) Dist 0
                + ((∑ j ∈ Finset.range k, Budget.total (stepB j) ⟨q, R⟩)
                  + Budget.total (stepB k) ⟨q, R⟩) := by rw [add_assoc]
  obtain ⟨h1, h2⟩ := hchain R le_rfl
  rw [hlo, hhi] at h1 h2
  exact ⟨h1, h2⟩

/-- **D76 `ZeroKnowledgeL` and `SemanticHidingL` at an explicit tighter `PrivacyBudget`**:
preserves the exact tighter symbolic budget `B` proven by a profile. -/
theorem zeroKnowledgeL_and_sem_of_budget {L : Type} (Λ : M.Input → L) (hf : LeaksAtMost P Λ)
    (B : PrivacyBudget) {ε : ℕ → ℕ → ℝ≥0∞}
    (hzk : ZeroKnowledge M P ε)
    (hle : ∀ q R, q ≤ 2 ^ 64 → R ≤ 2 ^ 64 → ε q R ≤ Budget.total B ⟨q, R⟩) :
    ZeroKnowledgeL M P Λ (fun q R => Budget.total B ⟨q, R⟩)
      ∧ SemanticHidingL M P Λ (fun q => Budget.total B ⟨q, 1⟩) := by
  have hL := zeroKnowledgeL_of_zeroKnowledge_le Λ hf hzk hle
  exact ⟨hL, semanticHidingL_of_zeroKnowledgeL P Λ hL⟩

/-- **D76 `ZeroKnowledgeL` and `SemanticHidingL` at the approved D63 target**
`εzkTarget q R = q·2^-128 + R·2^-120` via `d63Budget`. -/
theorem zeroKnowledgeL_and_sem_d63 {L : Type} (Λ : M.Input → L) (hf : LeaksAtMost P Λ)
    {ε : ℕ → ℕ → ℝ≥0∞} (hzk : ZeroKnowledge M P ε)
    (hle : ∀ q R, q ≤ 2 ^ 64 → R ≤ 2 ^ 64 → ε q R ≤ Budget.total d63Budget ⟨q, R⟩) :
    ZeroKnowledgeL M P Λ εzkTarget ∧ SemanticHidingL M P Λ (fun q => εzkTarget q 1) := by
  have hle' : ∀ q R, q ≤ 2 ^ 64 → R ≤ 2 ^ 64 → ε q R ≤ εzkTarget q R := by
    intro q R hq hR
    simpa only [d63Budget_total_eq] using hle q R hq hR
  have hL := zeroKnowledgeL_of_zeroKnowledge_le Λ hf hzk hle'
  exact ⟨hL, semanticHidingL_of_zeroKnowledgeL P Λ hL⟩

/-- Protocol with coins expanded from an arbitrary finite seed type `Seed` via
`expand : Seed → Coins`. -/
def protocolMapCoins {Seed : Type} (expand : Seed → Coins) : Protocol Q D Seed M where
  Stmt := P.Stmt
  Receipt := P.Receipt
  Salt := P.Salt
  Leak := P.Leak
  leak := P.leak
  ypub := P.ypub
  opensIn := P.opensIn
  opensOut := P.opensOut
  prove H W x s := P.prove H W x (expand s)
  verify := P.verify

/-- **Transparent computational assumption for coin-expander / OS-RNG transfer**
(a plain `Prop` hypothesis, never an axiom or postulate): multi-instance RO-aided
indistinguishability of `expand : Seed → Coins` from uniform `Coins`. -/
def CoinExpanderIndist {Seed : Type} [Fintype Seed] [Nonempty Seed] [Inhabited Seed]
    (expand : Seed → Coins) (εrng : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (W : M.Weights) (q R : ℕ)
    (Dist : OC (Q ⊕ M.Input) (D ⊕ (P.Stmt × P.Receipt)) Bool), Dist.Within q R →
      realProb M (protocolMapCoins P expand) W (q + R) Dist ≤ realProb M P W (q + R) Dist + εrng q R
        ∧ realProb M P W (q + R) Dist ≤ realProb M (protocolMapCoins P expand) W (q + R) Dist + εrng q R

/-- Lift a `SimulatorL` across `protocolMapCoins` unchanged. -/
private def simLMapCoins {Seed L : Type} (expand : Seed → Coins)
    (S : SimulatorL M P L) : SimulatorL M (protocolMapCoins P expand) L where
  State := S.State
  SCoins := S.SCoins
  fin := S.fin
  ne := S.ne
  inh := S.inh
  init := S.init
  step := S.step

/-- **Generic OS-RNG / coin-expander transfer for D76 `ZeroKnowledgeL` + `SemanticHidingL`**:
adds `εrng` explicitly to the ideal-coin budget `B` via the `ℝ≥0∞` triangle inequality. -/
theorem zeroKnowledgeL_coinExpander_transfer {Seed L : Type}
    [Fintype Seed] [Nonempty Seed] [Inhabited Seed]
    (Λ : M.Input → L) (expand : Seed → Coins)
    (Bideal Brng : PrivacyBudget)
    (hRng : CoinExpanderIndist P expand (fun q R => Budget.total Brng ⟨q, R⟩))
    (hZk : ZeroKnowledgeL M P Λ (fun q R => Budget.total Bideal ⟨q, R⟩)) :
    ZeroKnowledgeL M (protocolMapCoins P expand) Λ (fun q R => Budget.total (Bideal ++ Brng) ⟨q, R⟩)
      ∧ SemanticHidingL M (protocolMapCoins P expand) Λ (fun q => Budget.total (Bideal ++ Brng) ⟨q, 1⟩) := by
  have hL : ZeroKnowledgeL M (protocolMapCoins P expand) Λ
      (fun q R => Budget.total (Bideal ++ Brng) ⟨q, R⟩) := by
    obtain ⟨S, hS⟩ := hZk
    refine ⟨simLMapCoins P expand S, fun W q R Dist hq hR hD => ?_⟩
    obtain ⟨hzk1, hzk2⟩ := hS W q R Dist hq hR hD
    obtain ⟨hrng1, hrng2⟩ := hRng W q R Dist hD
    dsimp only
    rw [Budget.total_append]
    refine ⟨?_, ?_⟩
    · calc realProb M (protocolMapCoins P expand) W (q + R) Dist
          ≤ realProb M P W (q + R) Dist + Budget.total Brng ⟨q, R⟩ := hrng1
        _ ≤ (idealProbL M P Λ S W (q + R) Dist + Budget.total Bideal ⟨q, R⟩)
              + Budget.total Brng ⟨q, R⟩ := add_le_add hzk1 le_rfl
        _ = idealProbL M (protocolMapCoins P expand) Λ (simLMapCoins P expand S) W (q + R) Dist
              + (Budget.total Bideal ⟨q, R⟩ + Budget.total Brng ⟨q, R⟩) := by
            rw [add_assoc]; rfl
    · calc idealProbL M (protocolMapCoins P expand) Λ (simLMapCoins P expand S) W (q + R) Dist
          = idealProbL M P Λ S W (q + R) Dist := rfl
        _ ≤ realProb M P W (q + R) Dist + Budget.total Bideal ⟨q, R⟩ := hzk2
        _ ≤ (realProb M (protocolMapCoins P expand) W (q + R) Dist + Budget.total Brng ⟨q, R⟩)
              + Budget.total Bideal ⟨q, R⟩ := add_le_add hrng2 le_rfl
        _ = realProb M (protocolMapCoins P expand) W (q + R) Dist
              + (Budget.total Bideal ⟨q, R⟩ + Budget.total Brng ⟨q, R⟩) := by
            rw [add_assoc, add_comm (Budget.total Brng ⟨q, R⟩) (Budget.total Bideal ⟨q, R⟩)]
  exact ⟨hL, semanticHidingL_of_zeroKnowledgeL (protocolMapCoins P expand) Λ hL⟩

end HybridProtocol

end HybridAndD63Budget

/-! ## 4. Concrete Non-Vacuity & Nontrivial Negative / Coupling Fixtures -/

section Fixtures

/-- A two-segment traced run over `ZMod 2` where segment 0 masks secret `d₀` with
coin `c 0`, hands the resulting state `st₁ = d₀ + c 0` to segment 1, and segment 1
masks `st₁ + d₁` with coin `c 1`. -/
def maskSeg (d : ZMod 2) (idx : Fin 2) :
    TracedSegment (Fin 2 → ZMod 2) (ZMod 2) (ZMod 2) ℕ where
  step c st := let y := st + d + c idx; .ok (y, y)
  ready _ _ := True
  events := []
  cover := by intro _ _ _ h; cases h

/-- Constructive `CoinShift` for one masked segment step (no hiding-law premise). -/
theorem maskSeg_coinShift (st : ZMod 2) :
    CoinShift (fun (d c : ZMod 2) => st + d + c) (fun _ => ()) where
  shift d d' _ := ⟨d - d', fun c => by abel⟩

/-- The two-segment traced run's `publicView` equals `Except.ok` of `runPrefixView`. -/
theorem maskRun_publicView_eq (d : ZMod 2 × ZMod 2) (c : Fin 2 → ZMod 2) :
    (runTrace c [maskSeg d.1 0, maskSeg d.2 1] 0).publicView =
      .ok (runPrefixView 2
        (fun i acc ci =>
          match i with
          | ⟨0, _⟩ => 0 + d.1 + ci
          | ⟨1, _⟩ => acc.headD 0 + d.2 + ci)
        [] c) := by
  simp [runTrace, maskSeg, Trace.publicView, Trace.outcome, Except.map, runPrefixView]

/-- **Constructive two-segment joint privacy witness**: distinct secrets `d` and `d'`
produce the EXACT SAME joint `publicView` distribution over `Fin 2 → ZMod 2`, proved
through `trace_obs_law_eq_of_prefixChain` + `maskSeg_coinShift` (no hiding-law premise). -/
theorem maskRun_publicView_law_eq (d d' : ZMod 2 × ZMod 2) :
    (PMF.uniformOfFintype (Fin 2 → ZMod 2)).map
        (fun c => (runTrace c [maskSeg d.1 0, maskSeg d.2 1] 0).publicView)
      = (PMF.uniformOfFintype (Fin 2 → ZMod 2)).map
          (fun c => (runTrace c [maskSeg d'.1 0, maskSeg d'.2 1] 0).publicView) := by
  refine trace_obs_law_eq_of_prefixChain 2 id (PMF.map_id _)
    (fun c => runTrace c [maskSeg d.1 0, maskSeg d.2 1] 0)
    (fun c => runTrace c [maskSeg d'.1 0, maskSeg d'.2 1] 0)
    Trace.publicView
    (fun i acc ci => match i with | ⟨0, _⟩ => 0 + d.1 + ci | ⟨1, _⟩ => acc.headD 0 + d.2 + ci)
    (fun i acc ci => match i with | ⟨0, _⟩ => 0 + d'.1 + ci | ⟨1, _⟩ => acc.headD 0 + d'.2 + ci)
    [] Except.ok
    (maskRun_publicView_eq d) (maskRun_publicView_eq d') ?_
  intro i acc
  fin_cases i
  · exact (maskSeg_coinShift 0).law_eq (d := d.1) (d' := d'.1) rfl
  · exact (maskSeg_coinShift (acc.headD 0)).law_eq (d := d.2) (d' := d'.2) rfl

/-- **Negative hiding fixture (load-bearing `CoinShift` check)**: when segment 1
omits its coin mask (`st + d₁`), the event `publicView = .ok [0, 0]` has exact
probability `1/2` for secret `(0, 0)` versus `0` for secret `(0, 1)` — distinguishing
advantage `1/2 ∈ (0, 1)`. -/
def leakySeg (d : ZMod 2) : TracedSegment (Fin 2 → ZMod 2) (ZMod 2) (ZMod 2) ℕ where
  step _ st := let y := st + d; .ok (y, y)
  ready _ _ := True
  events := []
  cover := by intro _ _ _ h; cases h

theorem leaky_distinguish_witness :
    (PMF.uniformOfFintype (Fin 2 → ZMod 2)).toOuterMeasure
        {c | (runTrace c [maskSeg 0 0, leakySeg 0] 0).publicView = .ok [0, 0]} = (2 : ℝ≥0∞)⁻¹
    ∧ (PMF.uniformOfFintype (Fin 2 → ZMod 2)).toOuterMeasure
        {c | (runTrace c [maskSeg 0 0, leakySeg 1] 0).publicView = .ok [0, 0]} = 0
    ∧ (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ∧ (2 : ℝ≥0∞)⁻¹ < 1 := by
  have hcard : Fintype.card (Fin 2 → ZMod 2) = 4 := by decide
  have h1 : (PMF.uniformOfFintype (Fin 2 → ZMod 2)).toOuterMeasure
      {c | (runTrace c [maskSeg 0 0, leakySeg 0] 0).publicView = .ok [0, 0]} = (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    have hsum : (∑ c : Fin 2 → ZMod 2,
        if c ∈ {c | (runTrace c [maskSeg 0 0, leakySeg 0] 0).publicView = .ok [0, 0]}
        then (PMF.uniformOfFintype (Fin 2 → ZMod 2)) c else 0)
        = (2 : ℕ) * (4 : ℝ≥0∞)⁻¹ := by
      have hcnt : (Finset.univ.filter (fun c : Fin 2 → ZMod 2 =>
          (runTrace c [maskSeg 0 0, leakySeg 0] 0).publicView = .ok [0, 0])).card = 2 := by
        decide
      have hs : (∑ c : Fin 2 → ZMod 2,
          if c ∈ {c | (runTrace c [maskSeg 0 0, leakySeg 0] 0).publicView = .ok [0, 0]}
          then (PMF.uniformOfFintype (Fin 2 → ZMod 2)) c else 0)
          = ∑ c ∈ Finset.univ.filter (fun c : Fin 2 → ZMod 2 =>
              (runTrace c [maskSeg 0 0, leakySeg 0] 0).publicView = .ok [0, 0]),
            (4 : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        simp only [Set.mem_ofPred_eq, PMF.uniformOfFintype_apply, hcard]
        rfl
      rw [hs, Finset.sum_const, hcnt, nsmul_eq_mul]
    have hind : (∑ c : Fin 2 → ZMod 2,
        Set.indicator {c | (runTrace c [maskSeg 0 0, leakySeg 0] 0).publicView = .ok [0, 0]}
          (fun c => (PMF.uniformOfFintype (Fin 2 → ZMod 2)) c) c)
        = (2 : ℕ) * (4 : ℝ≥0∞)⁻¹ := by
      simpa only [Set.indicator] using hsum
    rw [hind]
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc]
    simp only [Nat.cast_ofNat]
    rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have h2 : (PMF.uniformOfFintype (Fin 2 → ZMod 2)).toOuterMeasure
      {c | (runTrace c [maskSeg 0 0, leakySeg 1] 0).publicView = .ok [0, 0]} = 0 := by
    have hemp : {c : Fin 2 → ZMod 2 | (runTrace c [maskSeg 0 0, leakySeg 1] 0).publicView = .ok [0, 0]} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      simp [runTrace, maskSeg, leakySeg, Trace.publicView, Trace.outcome, Except.map]
      intro h0
      rw [h0]
      decide
    rw [hemp, MeasureTheory.measure_empty]
  refine ⟨h1, h2, ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top, ENNReal.inv_lt_one.mpr ENNReal.one_lt_two⟩

/-- **Nontrivial trace-coupling failure fixture** on `Fin 4`: two 1-segment traced
runs agree everywhere except at the single bad draw `ω = 1` (probability `1/4 ∈ (0, 1)`),
exercising `trace_coupling_equiv_uniform_le` on a nonempty bad event strictly below `1`. -/
noncomputable def realCoupSeg : TracedSegment (Fin 4) Bool Bool ℕ where
  step ω _ := if ω = 1 then .error () else .ok (true, decide (ω = 0))
  ready _ _ := True
  events := [⟨fun ω => ω = 1, ⟨"coupling refusal", fun n => (n : ℝ≥0∞)⁻¹⟩⟩]
  cover := by
    intro ω _ _ he
    by_cases h : ω = 1
    · exact ⟨_, List.mem_cons_self, h⟩
    · simp [h] at he

def progCoupSeg : TracedSegment (Fin 4) Bool Bool ℕ where
  step ω _ := .ok (true, decide (ω = 0))
  ready _ _ := True
  events := []
  cover := by intro _ _ _ h; cases h

theorem coupling_bad_nontrivial :
    let μ := (PMF.uniformOfFintype (Fin 4)).toOuterMeasure
    μ {ω : Fin 4 | (runTrace ω [realCoupSeg] true).publicView = .ok [true]}
      ≤ μ {ω : Fin 4 | (runTrace ω [progCoupSeg] true).publicView = .ok [true]}
        + μ {ω : Fin 4 | ω = 1}
    ∧ μ {ω : Fin 4 | ω = 1} = (4 : ℝ≥0∞)⁻¹
    ∧ (0 : ℝ≥0∞) < μ {ω : Fin 4 | ω = 1}
    ∧ μ {ω : Fin 4 | ω = 1} < 1 := by
  dsimp only
  have hbad : (PMF.uniformOfFintype (Fin 4)).toOuterMeasure {ω : Fin 4 | ω = 1} = (4 : ℝ≥0∞)⁻¹ := by
    change (PMF.uniformOfFintype (Fin 4)).toOuterMeasure {1} = (4 : ℝ≥0∞)⁻¹
    rw [PMF.toOuterMeasure_apply_singleton]
    norm_num [PMF.uniformOfFintype_apply]
  have hcoup :
      (PMF.uniformOfFintype (Fin 4)).toOuterMeasure
          {ω : Fin 4 | (runTrace ω [realCoupSeg] true).publicView = .ok [true]}
        ≤ (PMF.uniformOfFintype (Fin 4)).toOuterMeasure
            {ω : Fin 4 | (runTrace ω [progCoupSeg] true).publicView = .ok [true]}
          + (PMF.uniformOfFintype (Fin 4)).toOuterMeasure {ω : Fin 4 | ω = 1} := by
    refine trace_coupling_equiv_uniform_le (Equiv.refl (Fin 4))
      [realCoupSeg] [progCoupSeg] (fun _ => true) (fun _ => true) (fun ω => ω = 1) ?_
      Trace.publicView {v | v = .ok [true]}
    intro ω hne
    refine ⟨rfl, ?_⟩
    simp [StepAgreement, realCoupSeg, progCoupSeg, hne]
  refine ⟨hcoup, hbad, ?_, ?_⟩
  · rw [hbad]; exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  · rw [hbad]; exact ENNReal.inv_lt_one.mpr (by norm_num)

/-- **Standard D103 non-vacuity spec for `Lib/SegmentRun/Privacy.lean`**:
concrete 2-segment traced run on `ZMod 2`, with constructive `CoinShift` and
`Ready` premises, witnessing both accepting execution (`outcome = .ok ([0, 0], 0)`)
and exact 2-segment joint `publicView` privacy across distinct secrets `(0, 0)` vs `(1, 1)`. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)
  premises p :=
    Ready (fun _ : Fin 2 => (0 : ZMod 2))
      ([maskSeg p.1.1 0, maskSeg p.1.2 1].map TracedSegment.erase) 0
    ∧ (∀ st : ZMod 2, CoinShift (fun (d c : ZMod 2) => st + d + c) (fun _ => ()))
  honestAccepts p :=
    (runTrace (fun _ : Fin 2 => (0 : ZMod 2)) [maskSeg p.1.1 0, maskSeg p.1.2 1] 0).outcome
      = .ok ([p.1.1, p.1.1 + p.1.2], p.1.1 + p.1.2)
    ∧ (PMF.uniformOfFintype (Fin 2 → ZMod 2)).map
        (fun c => (runTrace c [maskSeg p.1.1 0, maskSeg p.1.2 1] 0).publicView)
      = (PMF.uniformOfFintype (Fin 2 → ZMod 2)).map
          (fun c => (runTrace c [maskSeg p.2.1 0, maskSeg p.2.2 1] 0).publicView)

/-- Concrete fixture `((0, 0), (1, 1))`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨((0, 0), (1, 1)),
   ⟨by simp [Ready, TracedSegment.erase, maskSeg, Except.map],
    fun st => maskSeg_coinShift st⟩,
   ⟨by simp [runTrace, maskSeg, Trace.outcome, Except.map],
    maskRun_publicView_law_eq (0, 0) (1, 1)⟩⟩

end Fixtures

end ZK60.Lib.SegmentRun.Privacy
