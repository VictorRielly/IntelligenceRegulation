/-
Squeeze freshness for the installed 28-frame Profile J producer, restated in the random-oracle model.

`InstalledCover28Sealed.JDeployedSealedAligned.hSqueezeUnif` asks for a bound at EVERY bad set `B G cs x`, including
sets that read the oracle `G` at the very point being bounded. With `B := {G q}` the event is certain, so that field
cannot hold and the bound built on it is vacuous. This file states the condition so that the bad set cannot read the
answer it bounds, and PROVES the bound from the uniform oracle.

1. Generic (any finite `Q`, `D`, coins).
   * `ReprogInvariant ctx Coll`: the site context `ctx H = some (q, B)` (the point the honest computation squeezes
     and the set of bad answers there) does not change when the oracle is reprogrammed at `q`, except on an
     exception event `Coll` (which is itself unchanged by that reprogramming). The bad set may depend on anything
     the computation read BEFORE the site (other oracle points, coins), never on the answer at `q`.
   * `prH_site_le`, `prHC_site_le`: then the answer at `q` lands in `B` (`|B| ≤ K`) with probability at most
     `K / |D| + Pr[Coll]`, by `Sound.prob_fresh_mem_le` (a not-yet-fixed coordinate of a uniform function).
   * `reprogInvariant_of_oc`: a context computed by an oracle computation (`OC`) that never asks its own point is
     reprogramming-invariant with `Coll := False`. This is how Profile J's instance is built: each site's honest
     computation as a transcript program (`HonestClassify.TProg`, `HonestOracle.StartProg`), whose squeeze points
     are proved never asked (`TProg.tprog_point_fresh`, `startProg_point_fresh`).
   * `oracleReadingCtx_not_invariant`: negative control, the audit's counterexample `B := {H q}` is excluded.
2. Deployed (Profile J's installed producer).
   * `siteCtxOf`: each site's point (in `QB Lq`) and bad digests, read off the producer's sample through
     `InstalledCover28Sealed.siteExtractor`; `siteCtxOf_card` (at most `kPer kind · fibC` bad digests);
     `siteCtxOf_hit` (a firing extractor is a hit of its context under `P.H = liftH G`).
3. Non-vacuity: `toyCtx` (a context that does not read the oracle) is invariant, its hit has strictly positive
   probability and its bound `1/2` is strictly below `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Sealed
import ZK60Formal.CompleteSub
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Circuit
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28InC
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Blk
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28OutC
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Sealed
open JRunInterface

/-! ## 1. Generic: reprogramming invariance and the fresh-point bound -/

section Generic

variable {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]

/-- **The site context does not read the answer it bounds.** Whenever `Coll` fails and the honest computation reaches
the site with point `q` and bad answers `B`, reprogramming the oracle at `q` (to any `d`) leaves both the context and
the failure of `Coll` unchanged. -/
def ReprogInvariant (ctx : (Q → D) → Option (Q × Finset D)) (Coll : (Q → D) → Prop) : Prop :=
  ∀ (H : Q → D) (q : Q) (B : Finset D) (d : D), ¬ Coll H → ctx H = some (q, B) →
    ¬ Coll (Function.update H q d) ∧ ctx (Function.update H q d) = some (q, B)

/-- The site is hit: the oracle's answer at the site's point is a bad answer. -/
def SiteHit (ctx : (Q → D) → Option (Q × Finset D)) (H : Q → D) : Prop :=
  ∃ q B, ctx H = some (q, B) ∧ H q ∈ B

/-- The bad set the context names (empty if the site is not reached). -/
def ctxBad (ctx : (Q → D) → Option (Q × Finset D)) (H : Q → D) : Finset D :=
  ((ctx H).map Prod.snd).getD ∅

omit [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] in
theorem ctxBad_of_eq (ctx : (Q → D) → Option (Q × Finset D)) (H : Q → D) (q : Q) (B : Finset D)
    (h : ctx H = some (q, B)) : ctxBad ctx H = B := by
  simp only [ctxBad, h, Option.map_some, Option.getD_some]

/-- **The fresh part of a site's hit**: outside `Coll`, the answer at the point is uniform given the context, so it is
bad with probability at most `K / |D|`. -/
theorem prH_site_fresh_le (ctx : (Q → D) → Option (Q × Finset D)) (Coll : (Q → D) → Prop) (K : ℕ)
    (hK : ∀ H q B, ctx H = some (q, B) → B.card ≤ K) (hinv : ReprogInvariant ctx Coll) :
    prH (fun H => ¬ Coll H ∧ SiteHit ctx H) ≤ (K : ℝ≥0∞) / Fintype.card D := by
  classical
  have h := Sound.prob_fresh_mem_le (fun y H => ¬ Coll H ∧ ∃ B, ctx H = some (y, B))
    (fun _ H => ctxBad ctx H) K
    (fun y y' H h1 h2 => by
      obtain ⟨_, B, e1⟩ := h1
      obtain ⟨_, B', e2⟩ := h2
      rw [e1] at e2
      exact (Prod.mk.inj (Option.some.inj e2)).1)
    (fun y H d h1 => by
      obtain ⟨hn, B, e1⟩ := h1
      obtain ⟨hn', e2⟩ := hinv H y B d hn e1
      exact ⟨⟨hn', B, e2⟩, by rw [ctxBad_of_eq ctx _ y B e2, ctxBad_of_eq ctx _ y B e1]⟩)
    (fun y H h1 => by
      obtain ⟨_, B, e1⟩ := h1
      rw [ctxBad_of_eq ctx _ y B e1]
      exact hK H y B e1)
  unfold prH
  refine le_trans (MeasureTheory.measure_mono ?_) h
  rintro H ⟨hn, q, B, e, hm⟩
  exact ⟨q, ⟨hn, B, e⟩, by rw [ctxBad_of_eq ctx H q B e]; exact hm⟩

/-- **A site's hit probability over the oracle**: at most `K / |D| + Pr[Coll]`. -/
theorem prH_site_le (ctx : (Q → D) → Option (Q × Finset D)) (Coll : (Q → D) → Prop) (K : ℕ)
    (hK : ∀ H q B, ctx H = some (q, B) → B.card ≤ K) (hinv : ReprogInvariant ctx Coll) :
    prH (fun H => SiteHit ctx H) ≤ (K : ℝ≥0∞) / Fintype.card D + prH Coll := by
  have h1 := prH_site_fresh_le ctx Coll K hK hinv
  unfold prH at h1 ⊢
  refine le_trans (MeasureTheory.measure_mono (t := {H | ¬ Coll H ∧ SiteHit ctx H} ∪ {H | Coll H}) ?_)
    ((MeasureTheory.measure_union_le _ _).trans (add_le_add h1 le_rfl))
  intro H hH
  by_cases hc : Coll H
  · exact Or.inr hc
  · exact Or.inl ⟨hc, hH⟩

variable {Coins : Type} [Fintype Coins] [Nonempty Coins]

/-- **A site's hit probability over the oracle and the prover's coins**: at most `K / |D| + Pr[Coll]`, the context
reprogramming-invariant at every coin. -/
theorem prHC_site_le (ctx : (Q → D) → Coins → Option (Q × Finset D)) (Coll : (Q → D) → Coins → Prop) (K : ℕ)
    (hK : ∀ H c q B, ctx H c = some (q, B) → B.card ≤ K)
    (hinv : ∀ c, ReprogInvariant (fun H => ctx H c) (fun H => Coll H c)) :
    prHC (fun H c => SiteHit (fun H' => ctx H' c) H) ≤ (K : ℝ≥0∞) / Fintype.card D + prHC Coll := by
  have h1 : prHC (fun H c => ¬ Coll H c ∧ SiteHit (fun H' => ctx H' c) H) ≤ (K : ℝ≥0∞) / Fintype.card D :=
    Complete.prHC_le_of_forall _ (fun c =>
      prH_site_fresh_le (fun H => ctx H c) (fun H => Coll H c) K (fun H q B h => hK H c q B h) (hinv c))
  unfold prHC at h1 ⊢
  refine le_trans (MeasureTheory.measure_mono
      (t := {p : (Q → D) × Coins | ¬ Coll p.1 p.2 ∧ SiteHit (fun H' => ctx H' p.2) p.1} ∪
        {p : (Q → D) × Coins | Coll p.1 p.2}) ?_)
    ((MeasureTheory.measure_union_le _ _).trans (add_le_add h1 le_rfl))
  intro p hp
  by_cases hc : Coll p.1 p.2
  · exact Or.inr hc
  · exact Or.inl ⟨hc, hp⟩

omit [Fintype Q] [Fintype D] [Nonempty D] in
/-- **The route to an instance**: a context computed by an oracle computation that never asks its own point is
reprogramming-invariant, with no exception event. -/
theorem reprogInvariant_of_oc (A : OC Q D (Option (Q × Finset D)))
    (hfresh : ∀ H q B, A.run H = some (q, B) → q ∉ OC.queries H A) :
    ReprogInvariant (fun H => A.run H) (fun _ => False) := by
  intro H q B d _ hc
  refine ⟨not_false, ?_⟩
  have hl := OC.runLog_eq_of_agree H (Function.update H q d) A (fun y hy =>
    Function.update_of_ne (fun e => hfresh H q B hc (by rw [← e]; exact hy)) d H)
  change A.run (Function.update H q d) = some (q, B)
  rw [← OC.runLog_fst, hl, OC.runLog_fst]
  exact hc

/-- `prH` of an empty event is `0`. -/
theorem prH_false : prH (Q := Q) (D := D) (fun _ => False) = 0 := by
  unfold prH
  have : {H : Q → D | False} = ∅ := Set.eq_empty_of_forall_notMem (fun _ h => h)
  rw [this, MeasureTheory.measure_empty]

/-- `prHC` of an empty event is `0`. -/
theorem prHC_false : prHC (Q := Q) (D := D) (Coins := Coins) (fun _ _ => False) = 0 := by
  unfold prHC
  have : {p : (Q → D) × Coins | False} = ∅ := Set.eq_empty_of_forall_notMem (fun _ h => h)
  rw [this, MeasureTheory.measure_empty]

end Generic

/-- **Negative control**: the audit's counterexample, a bad set that reads the oracle at the site's point
(`B := {H q}`), is NOT reprogramming-invariant. -/
theorem oracleReadingCtx_not_invariant :
    ¬ ReprogInvariant (Q := Unit) (D := Bool) (fun H => some ((), {H ()})) (fun _ => False) := by
  intro h
  have h2 := (h (fun _ => true) () {true} false not_false rfl).2
  simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq, true_and,
    Finset.singleton_inj] at h2
  exact Bool.false_ne_true h2

/-! ## 2. Deployed: each site's point and bad digests, read off the installed producer -/

/-- The point of `QB Lq` at which `liftH` reads a hash input, when its message fits. -/
def toQB (Lq : ℕ) (q : HIn) : Option (QB Lq) :=
  if h : q.msg.length ≤ Lq then some (q.key, ⟨q.msg, h⟩) else none

theorem liftH_of_toQB {Lq : ℕ} (G : QB Lq → Dig) (q : HIn) (y : QB Lq) (h : toQB Lq q = some y) :
    liftH G q = G y := by
  by_cases hl : q.msg.length ≤ Lq
  · simp only [toQB, hl, ↓reduceDIte, Option.some.injEq] at h
    subst h
    simp only [liftH, hl, ↓reduceDIte]
  · simp only [toQB, hl, ↓reduceDIte, reduceCtorEq] at h

theorem toQB_squeezeIn (Lq : ℕ) (hLq : 47 ≤ Lq) (tr : Tr) :
    ∃ y, toQB Lq (squeezeIn tr) = some y := by
  have hl : (squeezeIn tr).msg.length ≤ Lq := by
    change (squeezeMsg tr.state tr.counter).length ≤ Lq
    rw [squeezeMsg_length]
    exact hLq
  exact ⟨((squeezeIn tr).key, ⟨(squeezeIn tr).msg, hl⟩), by simp only [toQB, hl, ↓reduceDIte]⟩

/-- The bad digests of a site whose bad challenge values are `bad`. -/
noncomputable def badDigs (bad : Finset shdP_K) : Finset Dig :=
  Finset.univ.filter fun dg : Dig => (challengeFp2Of dg).toK shdP_U ∈ bad

/-- **The site context of the installed producer** at site `(c, kind, idx)`: the squeeze point (in `QB Lq`) and the
bad digests there, from the extractor's pre-squeeze transcript and prior context. -/
noncomputable def siteCtxOf (Lq : ℕ) (P : NativeWiring.ShieldInstance) (t0 : Tr) (c : Cursor) (kind : Fin 7)
    (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample) : Option (QB Lq × Finset Dig) :=
  match (siteExtractor P t0 c kind idx).trOf s, (siteExtractor P t0 c kind idx).prevOf s with
  | some tr, some x => (toQB Lq (squeezeIn tr)).map fun y => (y, badDigs ((siteExtractor P t0 c kind idx).bad x))
  | _, _ => none

/-- The extractor's bound against the per-kind cap (`InstalledCover28Sealed`'s private lemma, restated). -/
theorem siteExtractor_boundK_le (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) :
    (siteExtractor P t0 c kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  cases c with
  | inC => exact inCSiteExtractor_bound_le P t0 kind idx
  | block k => exact blkSiteExtractor_bound_le P t0 k kind idx
  | outC => exact outCSiteExtractor_bound_le P t0 kind idx
  | done => exact idx.elim0

/-- **At most `kPer kind · fibC` bad digests** at every site. -/
theorem siteCtxOf_card (Lq : ℕ) (P : NativeWiring.ShieldInstance) (t0 : Tr) (c : Cursor) (kind : Fin 7)
    (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample) (y : QB Lq) (B : Finset Dig)
    (h : siteCtxOf Lq P t0 c kind idx s = some (y, B)) :
    B.card ≤ kPer gP (2 ^ 17) (2 ^ 20) kind * fibC := by
  unfold siteCtxOf at h
  split at h
  · rename_i tr x _ _
    obtain ⟨y', _, e⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact (chal_bad_card shdP_U shdP_hbij _).trans (Nat.mul_le_mul_right fibC
      (((siteExtractor P t0 c kind idx).card_le x).trans (siteExtractor_boundK_le P t0 c kind idx)))
  · cases h

/-- **A firing extractor is a hit of its site context**, when the instance hashes with `liftH G`. -/
theorem siteCtxOf_hit (Lq : ℕ) (hLq : 47 ≤ Lq) (G : QB Lq → Dig) (P : NativeWiring.ShieldInstance)
    (hH : P.H = liftH G) (t0 : Tr) (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (s : NativeWiring.NativeSample) (hf : extractorFires P (siteExtractor P t0 c kind idx) s) :
    ∃ y B, siteCtxOf Lq P t0 c kind idx s = some (y, B) ∧ G y ∈ B := by
  obtain ⟨tr, x, htr, hx, hmem⟩ := hf
  obtain ⟨y, hy⟩ := toQB_squeezeIn Lq hLq tr
  refine ⟨y, badDigs ((siteExtractor P t0 c kind idx).bad x), ?_, ?_⟩
  · unfold siteCtxOf
    rw [htr, hx]
    simp only [hy, Option.map_some]
  · rw [hH, liftH_of_toQB G _ y hy] at hmem
    simp only [badDigs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem

/-! ## 3. Non-vacuity: a context that does not read the oracle -/

/-- A toy site: point `true`, bad answer `false`, read without consulting the oracle. -/
def toyCtx : (Bool → Bool) → Option (Bool × Finset Bool) := fun _ => some (true, {false})

theorem toyCtx_invariant : ReprogInvariant toyCtx (fun _ => False) :=
  fun _ _ _ _ hn h => ⟨hn, h⟩

theorem toyCtx_card : ∀ H q B, toyCtx H = some (q, B) → B.card ≤ 1 := by
  intro H q B h
  simp only [toyCtx, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  simp

/-- The toy bound evaluates to `1/2 < 1`. -/
theorem toy_bound_lt_one :
    ((1 : ℕ) : ℝ≥0∞) / Fintype.card Bool + prH (Q := Bool) (D := Bool) (fun _ => False) < 1 := by
  rw [prH_false, add_zero, Fintype.card_bool, Nat.cast_one]
  exact ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top

/-- Failure fixture: the toy site's hit has strictly positive probability (the all-`false` oracle hits it). -/
theorem toy_hit_pos : 0 < prH (Q := Bool) (D := Bool) (fun H => SiteHit toyCtx H) := by
  unfold prH
  have hmem : (fun _ => false : Bool → Bool) ∈ {H : Bool → Bool | SiteHit toyCtx H} :=
    ⟨true, {false}, rfl, Finset.mem_singleton_self _⟩
  refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hmem))
  rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- The toy hit is bounded by the proved lemma, strictly below `1`. -/
theorem toy_hit_le : prH (Q := Bool) (D := Bool) (fun H => SiteHit toyCtx H) < 1 :=
  lt_of_le_of_lt (prH_site_le toyCtx (fun _ => False) 1 toyCtx_card toyCtx_invariant) toy_bound_lt_one

/-- Non-vacuity: the generic site bound at a context that does not read the oracle (premises: invariance and the
card bound), its hit of strictly positive probability and the proved bound below `1`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := (Bool → Bool) → Option (Bool × Finset Bool)
  premises ctx := ReprogInvariant ctx (fun _ => False) ∧ ∀ H q B, ctx H = some (q, B) → B.card ≤ 1
  honestAccepts ctx := 0 < prH (Q := Bool) (D := Bool) (fun H => SiteHit ctx H) ∧
    prH (Q := Bool) (D := Bool) (fun H => SiteHit ctx H) < 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨toyCtx, ⟨toyCtx_invariant, toyCtx_card⟩, ⟨toy_hit_pos, toy_hit_le⟩⟩

end ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh
