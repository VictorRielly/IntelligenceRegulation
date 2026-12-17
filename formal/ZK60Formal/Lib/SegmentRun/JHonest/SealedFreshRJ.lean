/-
Item 5 (assembly), part 2 of the J8 lane record (FINDING 12 ruling (a)): **non-refusal of the v2 prover at S**
(twin of `SealedFreshGC` at S's objects and the rule-`lrV2` site family).

* `siteCtxOfCR`, `siteCtxOfCR_card` (at most `kPer kind · fibC` bad digests, through `SealedCoverRJ.siteCR_bound_le`),
  `siteCtxOfCR_hit`: the site contexts of `SealedCoverRJ.siteCR lr`;
* `deployedCtxSR`: site `(c, kind, idx)`'s context in the v2 run at `(G, cs)` (instance `dInstS`, start `dT0R`, sample
  `dSampleS`, at `lrV2`); **`JDeployedSqueezeFreshSR`**: the squeeze-freshness premise on these contexts (the text of
  `SealedFreshGC.JDeployedSqueezeFreshSC` over `deployedCtxSR`; a privacy-lane premise);
* **`refusal_hits_siteSR`**: a refusal of the v2 prover hits one of the 28 cursors' sites. Its cover is
  `SealedCoverRJ.sealedCoverRC lrV2` (swapped in for the configuration's own readiness family by
  `RefusalFrameRJ.shieldReceiptRC_irrel_ready`: no budget comes from `cfg.localReadyAt`); the start exists and is ready
  (`CensusReadyRJ.startOfRC_readyT`, `StepReadyRJ.startOfRC_stateReady`, `stepInv_stateReadyRC`); the honest
  acceptance `hAcc` is `EmittedRunTraceRJ.emittedRun_acceptR` on S's public sample facts (`SampleSJ.installedSampleOk_SS`);
  the bundle holds (`SealedCoverRJ.sealedPremisesRC_S`), so the reserved site never fires;
* **`jDeployedS_nonrefusal_le_freshR`**: refusal probability `≤ εcTarget + collTotal`; `..._epsCTarget`: `≤ εcTarget`
  when the freshness collision predicate is `False`.

Premises: the public pins `JConfigPinsS`, the run shape of `R`, and `JDeployedSqueezeFreshSR` (privacy lane).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the collision total of the empty collision predicate is `0`; failure
control: a site context that is `none` everywhere is never hit.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SealedCoverRJ
import ZK60Formal.Lib.SegmentRun.JHonest.EmittedRunTraceRJ
import ZK60Formal.Lib.SegmentRun.JHonest.SealedFreshGC

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2048

namespace ZK60.Lib.SegmentRun.JHonest.SealedFreshRJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Sealed
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal (collTotal collTotal_false site_budget_le)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC shieldReceiptRC)
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (installedLocalReadyRC releasePartsRC)
open ZK60.Lib.SegmentRun.JHonest.SealedCoverRJ
open ZK60.Lib.SegmentRun.JHonest.SampleSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. Site contexts on the rule-`lr` family -/

/-- **The site context** at site `(c, kind, idx)` of `SealedCoverRJ.siteCR lr`. -/
noncomputable def siteCtxOfCR (lr : LeafRule) (Lq : ℕ) (P : NativeWiring.ShieldInstance) (t0 : Tr) (c : Cursor)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample) :
    Option (QB Lq × Finset Dig) :=
  match (siteCR lr P t0 c kind idx).trOf s, (siteCR lr P t0 c kind idx).prevOf s with
  | some tr, some x => (toQB Lq (squeezeIn tr)).map fun y => (y, badDigs ((siteCR lr P t0 c kind idx).bad x))
  | _, _ => none

/-- **At most `kPer kind · fibC` bad digests** at every site. -/
theorem siteCtxOfCR_card (lr : LeafRule) (Lq : ℕ) (P : NativeWiring.ShieldInstance) (t0 : Tr) (c : Cursor)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample) (y : QB Lq) (B : Finset Dig)
    (h : siteCtxOfCR lr Lq P t0 c kind idx s = some (y, B)) :
    B.card ≤ kPer gP (2 ^ 17) (2 ^ 20) kind * fibC := by
  unfold siteCtxOfCR at h
  split at h
  · rename_i tr x _ _
    obtain ⟨y', _, e⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact (chal_bad_card shdP_U shdP_hbij _).trans (Nat.mul_le_mul_right fibC
      (((siteCR lr P t0 c kind idx).card_le x).trans (siteCR_bound_le lr P t0 c kind idx)))
  · cases h

/-- **A firing extractor is a hit of its site context**, when the instance hashes with `liftH G`. -/
theorem siteCtxOfCR_hit (lr : LeafRule) (Lq : ℕ) (hLq : 47 ≤ Lq) (G : QB Lq → Dig) (P : NativeWiring.ShieldInstance)
    (hH : P.H = liftH G) (t0 : Tr) (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (s : NativeWiring.NativeSample) (hf : extractorFires P (siteCR lr P t0 c kind idx) s) :
    ∃ y B, siteCtxOfCR lr Lq P t0 c kind idx s = some (y, B) ∧ G y ∈ B := by
  obtain ⟨tr, x, htr, hx, hmem⟩ := hf
  obtain ⟨y, hy⟩ := toQB_squeezeIn Lq hLq tr
  refine ⟨y, badDigs ((siteCR lr P t0 c kind idx).bad x), ?_, ?_⟩
  · unfold siteCtxOfCR
    rw [htr, hx]
    simp only [hy, Option.map_some]
  · rw [hH, liftH_of_toQB G _ y hy] at hmem
    simp only [badDigs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem

/-! ## 2. The v2 run's site contexts and squeeze freshness -/

section Struct

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- Site `(c, kind, idx)`'s context in the v2 run at `(G, cs)`, from the v2 start transcript. -/
noncomputable def deployedCtxSR (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) : Option (QB Lq × Finset Dig) :=
  siteCtxOfCR lrV2 Lq (dInstS Lq hL20 R cfg tok v G cs) (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c kind idx
    (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)

/-- **Squeeze freshness at every site of the v2 run** (a privacy-lane premise). -/
structure JDeployedSqueezeFreshSR
    (Coll : (c : Cursor) → (kind : Fin 7) → Fin (cursorSiteCounts c kind) →
      (QB Lq → Dig) → JFullSaltedCoins rJ tJ rB tB → Prop) : Prop where
  hFresh : ∀ (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) (cs : JFullSaltedCoins rJ tJ rB tB),
    ReprogInvariant (fun G => deployedCtxSR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv c kind idx G cs)
      (fun G => Coll c kind idx G cs)

end Struct

/-! ## 3. Non-refusal of the v2 prover -/

section Main

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)

/-- **A refusal of the v2 prover hits one of the 28 cursors' sites.** -/
theorem refusal_hits_siteSR (hPins : JConfigPinsS R cfg) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (hp : ((jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
      G () tok cs).2.isOk ≠ true) :
    ∃ c ∈ orderedCursors, ∃ (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)),
      SiteHit (fun G' => deployedCtxSR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv c kind idx G' cs)
        G := by
  let P := dInstS Lq hL20 R cfg tok v G cs
  let t0 := dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)
  let s := dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
  let Rr := cfg.runDataAt (liftH G) (dStmtS Lq hL20 R cfg tok v G cs)
  let Lc := installedLocalReadyRC lrV2 P t0 (sealedCoverRC lrV2 P t0)
  rw [proveS_snd Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs] at hp
  have hirrel : shieldReceiptRC lrV2 P Rr (cfg.localReadyAt (liftH G) (dStmtS Lq hL20 R cfg tok v G cs)) s =
      shieldReceiptRC lrV2 P Rr Lc s :=
    RefusalFrameRJ.shieldReceiptRC_irrel_ready lrV2 P Rr _ Lc s
  have hp' : (shieldReceiptRC lrV2 P Rr Lc s).isOk ≠ true := by
    rw [← hirrel]
    exact hp
  have hrcErr : shieldReceiptRC lrV2 P Rr Lc s = .error () := by
    cases hsr : shieldReceiptRC lrV2 P Rr Lc s with
    | ok _ => rw [hsr] at hp'; exact absurd rfl hp'
    | error e => cases e; rfl
  have hBundle := sealedPremisesRC_S Lq hL20 R hR hWeights hIn hOut cfg dBase hPins tok v hv G cs
  obtain ⟨hJC, hInA, hInH, hTok, hOutA, hOutH, hEntry, hStart, hKey, hIO1, hIO2, hStmt, hLayout⟩ :=
    installedSampleOk_SS Lq hL20 R hR hWeights hIn hOut cfg dBase hPins tok v hv G cs
  obtain ⟨st0, hst0, -⟩ := CensusReadyRJ.startOfRC_readyT lrV2 P s t0 hKey hJC
  have h0 := StepReadyRJ.startOfRC_stateReady lrV2 P s t0 st0 hKey hst0
  have hReady := RefusalFrameRJ.ready_of_startRC lrV2 P t0 (sealedCoverRC lrV2 P t0) s
    (StepReadyRJ.stepInv_stateReadyRC lrV2 P s t0) st0 hst0 h0
  obtain ⟨e, heMem, heFires⟩ := RefusalFrameRJ.release_refusal_coverRC lrV2 P Rr Lc s t0 st0 hStart hst0 hReady
    (EmittedRunTraceRJ.emittedRun_acceptR lrV2 P Rr Lc s t0 st0 hInA hInH hTok hOutA hOutH hEntry hStart
      ⟨hIO1, hIO2⟩ hStmt hLayout hst0) hrcErr
  rw [List.mem_flatMap] at heMem
  obtain ⟨seg, hsegMem, heSeg⟩ := heMem
  unfold releasePartsRC ScheduledTrace.scheduledParts at hsegMem
  rw [List.mem_map] at hsegMem
  obtain ⟨c, hcMem, rfl⟩ := hsegMem
  change e ∈ cursorEventsOf c (sealedSiteFiresRC lrV2 P t0 c) at heSeg
  unfold cursorEventsOf at heSeg
  rw [List.mem_flatMap] at heSeg
  obtain ⟨kind, _, heKind⟩ := heSeg
  rw [List.mem_map] at heKind
  obtain ⟨idx, _, rfl⟩ := heKind
  have hF : sealedSiteFiresRC lrV2 P t0 c kind idx s := heFires
  refine ⟨c, hcMem, kind, idx, ?_⟩
  rcases hF with ⟨_, _, _, hnot⟩ | hfire
  · exact absurd hBundle hnot
  · exact siteCtxOfCR_hit lrV2 Lq (by omega) G P rfl t0 c kind idx s hfire

/-- **Non-refusal of the v2 prover**: refusal probability at most `εcTarget + collTotal`. -/
theorem jDeployedS_nonrefusal_le_freshR (hPins : JConfigPinsS R cfg) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v)
    (Coll : (c : Cursor) → (kind : Fin 7) → Fin (cursorSiteCounts c kind) →
      (QB Lq → Dig) → JFullSaltedCoins rJ tJ rB tB → Prop)
    (hFresh : JDeployedSqueezeFreshSR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv Coll) :
    prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
      ((jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        G () tok cs).2.isOk ≠ true) ≤ εcTarget + collTotal Lq rJ tJ rB tB Coll := by
  let m := (PMF.uniformOfFintype ((QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB)).toOuterMeasure
  let siteEv : (c : Cursor) → (kind : Fin 7) → (idx : Fin (cursorSiteCounts c kind)) →
      Set ((QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB) := fun c kind idx =>
    {p | SiteHit (fun G' =>
      deployedCtxSR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv c kind idx G' p.2) p.1}
  have hCover : {p : (QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB |
      ((jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        p.1 () tok p.2).2.isOk ≠ true} ⊆
      ⋃ c ∈ orderedCursors.toFinset, ⋃ kind ∈ (Finset.univ : Finset (Fin 7)),
        ⋃ idx ∈ (Finset.univ : Finset (Fin (cursorSiteCounts c kind))), siteEv c kind idx := by
    rintro ⟨G, cs⟩ hp
    obtain ⟨c, hc, kind, idx, hhit⟩ :=
      refusal_hits_siteSR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hPins tok v hv G cs hp
    exact Set.mem_iUnion₂.mpr ⟨c, List.mem_toFinset.mpr hc,
      Set.mem_iUnion₂.mpr ⟨kind, Finset.mem_univ _, Set.mem_iUnion₂.mpr ⟨idx, Finset.mem_univ _, hhit⟩⟩⟩
  have hSite : ∀ c kind idx, m (siteEv c kind idx) ≤
      j8SiteBound kind + prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) => Coll c kind idx G cs) :=
    fun c kind idx =>
      prHC_site_le (fun G cs => deployedCtxSR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
          c kind idx G cs)
        (Coll c kind idx) (kPer gP (2 ^ 17) (2 ^ 20) kind * fibC)
        (fun G cs q B h => siteCtxOfCR_card lrV2 Lq _ _ c kind idx _ q B h)
        (fun cs => hFresh.hFresh c kind idx cs)
  calc m {p | ((jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
          p.1 () tok p.2).2.isOk ≠ true}
      ≤ m (⋃ c ∈ orderedCursors.toFinset, ⋃ kind ∈ (Finset.univ : Finset (Fin 7)),
          ⋃ idx ∈ (Finset.univ : Finset (Fin (cursorSiteCounts c kind))), siteEv c kind idx) :=
        MeasureTheory.OuterMeasure.mono m hCover
    _ ≤ ∑ c ∈ orderedCursors.toFinset, ∑ kind : Fin 7, ∑ idx : Fin (cursorSiteCounts c kind),
          m (siteEv c kind idx) := by
        refine (MeasureTheory.measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        refine (MeasureTheory.measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun kind _ => ?_)
        exact MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ c ∈ orderedCursors.toFinset, ∑ kind : Fin 7, ∑ idx : Fin (cursorSiteCounts c kind),
          (j8SiteBound kind +
            prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) => Coll c kind idx G cs)) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun kind _ => Finset.sum_le_sum fun idx _ =>
          hSite c kind idx
    _ = (∑ c ∈ orderedCursors.toFinset, ∑ kind : Fin 7, ∑ _idx : Fin (cursorSiteCounts c kind),
          j8SiteBound kind) + collTotal Lq rJ tJ rB tB Coll := by
        simp only [Finset.sum_add_distrib, collTotal]
    _ ≤ εcTarget + collTotal Lq rJ tJ rB tB Coll := add_le_add site_budget_le le_rfl

/-- **Non-refusal `≤ εcTarget = 2^-40`** when every site's context is reprogramming-invariant outright. -/
theorem jDeployedS_nonrefusal_le_epsCTargetR (hPins : JConfigPinsS R cfg) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v)
    (hFresh : JDeployedSqueezeFreshSR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
      (fun _ _ _ _ _ => False)) :
    prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
      ((jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        G () tok cs).2.isOk ≠ true) ≤ εcTarget := by
  have h := jDeployedS_nonrefusal_le_freshR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hPins tok v hv _
    hFresh
  rwa [collTotal_false, add_zero] at h

end Main

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a site context family; premise: it is `none` everywhere; conclusion: it is never hit (the
failure control of `refusal_hits_siteSR`'s conclusion), and the empty collision predicate is reprogramming-invariant
for it, at every query length. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := (Lq : ℕ) → (QB Lq → Dig) → Option (QB Lq × Finset Dig)
  premises f := f = fun _ _ => none
  honestAccepts f := ∀ (Lq : ℕ) (G : QB Lq → Dig), ¬ SiteHit (f Lq) G

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨fun _ _ => none, rfl, fun Lq G h => ?_⟩
  obtain ⟨y, B, hy, -⟩ := h
  cases hy

end ZK60.Lib.SegmentRun.JHonest.SealedFreshRJ
