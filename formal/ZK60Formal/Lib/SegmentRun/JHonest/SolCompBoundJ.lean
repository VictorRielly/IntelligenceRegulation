/-
Non-refusal through the corrected prefix cover. Per-kind bounds and the
site-count sum are unchanged, so the same completeness error applies.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SolCollSiteJ
import ZK60Formal.Lib.SegmentRun.JHonest.SealedFreshRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2048

namespace ZK60.Lib.SegmentRun.JHonest.SolCompBoundJ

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

open ZK60.Lib.SegmentRun.JHonest.SolCollCoverJ (prefixCoverRC prefixSiteFires prefixCtx_card prefixCtx_hit)
open ZK60.Lib.SegmentRun.JHonest.SolCollSiteJ (prefixDeployedCtx)

section Main

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)

/-- The unchanged reprogramming contract on the corrected deployed contexts. -/
def PrefixFreshS (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (Coll : (c : Cursor) → (kind : Fin 7) → Fin (cursorSiteCounts c kind) →
      (QB Lq → Dig) → JFullSaltedCoins rJ tJ rB tB → Prop) : Prop :=
  ∀ c kind idx (cs : JFullSaltedCoins rJ tJ rB tB), ReprogInvariant
    (fun G => prefixDeployedCtx Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx G cs)
    (fun G => Coll c kind idx G cs)

theorem refusal_hits_prefix (hPins : JConfigPinsS R cfg) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (hp : ((jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
      G () tok cs).2.isOk ≠ true) :
    ∃ c ∈ orderedCursors, ∃ (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)),
      SiteHit (fun G' => prefixDeployedCtx Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx G' cs)
        G := by
  let P := dInstS Lq hL20 R cfg tok v G cs
  let t0 := dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)
  let s := dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
  let Rr := cfg.runDataAt (liftH G) (dStmtS Lq hL20 R cfg tok v G cs)
  let Lc := installedLocalReadyRC lrV2 P t0 (prefixCoverRC lrV2 P t0)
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
  have hReady := RefusalFrameRJ.ready_of_startRC lrV2 P t0 (prefixCoverRC lrV2 P t0) s
    (StepReadyRJ.stepInv_stateReadyRC lrV2 P s t0) st0 hst0 h0
  obtain ⟨e, heMem, heFires⟩ := RefusalFrameRJ.release_refusal_coverRC lrV2 P Rr Lc s t0 st0 hStart hst0 hReady
    (EmittedRunTraceRJ.emittedRun_acceptR lrV2 P Rr Lc s t0 st0 hInA hInH hTok hOutA hOutH hEntry hStart
      ⟨hIO1, hIO2⟩ hStmt hLayout hst0) hrcErr
  rw [List.mem_flatMap] at heMem
  obtain ⟨seg, hsegMem, heSeg⟩ := heMem
  unfold releasePartsRC ScheduledTrace.scheduledParts at hsegMem
  rw [List.mem_map] at hsegMem
  obtain ⟨c, hcMem, rfl⟩ := hsegMem
  change e ∈ cursorEventsOf c (prefixSiteFires lrV2 P t0 c) at heSeg
  unfold cursorEventsOf at heSeg
  rw [List.mem_flatMap] at heSeg
  obtain ⟨kind, _, heKind⟩ := heSeg
  rw [List.mem_map] at heKind
  obtain ⟨idx, _, rfl⟩ := heKind
  have hF : prefixSiteFires lrV2 P t0 c kind idx s := heFires
  refine ⟨c, hcMem, kind, idx, ?_⟩
  rcases hF with ⟨_, _, _, hnot⟩ | hfire
  · exact absurd hBundle hnot
  · exact prefixCtx_hit lrV2 Lq (by omega) G P rfl t0 c kind idx s hfire

/-- **Non-refusal of the v2 prover**: refusal probability at most `εcTarget + collTotal`. -/
theorem nonrefusal_prefix_le_fresh (hPins : JConfigPinsS R cfg) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v)
    (Coll : (c : Cursor) → (kind : Fin 7) → Fin (cursorSiteCounts c kind) →
      (QB Lq → Dig) → JFullSaltedCoins rJ tJ rB tB → Prop)
    (hFresh : PrefixFreshS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv Coll) :
    prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
      ((jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        G () tok cs).2.isOk ≠ true) ≤ εcTarget + collTotal Lq rJ tJ rB tB Coll := by
  let m := (PMF.uniformOfFintype ((QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB)).toOuterMeasure
  let siteEv : (c : Cursor) → (kind : Fin 7) → (idx : Fin (cursorSiteCounts c kind)) →
      Set ((QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB) := fun c kind idx =>
    {p | SiteHit (fun G' =>
      prefixDeployedCtx Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx G' p.2) p.1}
  have hCover : {p : (QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB |
      ((jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        p.1 () tok p.2).2.isOk ≠ true} ⊆
      ⋃ c ∈ orderedCursors.toFinset, ⋃ kind ∈ (Finset.univ : Finset (Fin 7)),
        ⋃ idx ∈ (Finset.univ : Finset (Fin (cursorSiteCounts c kind))), siteEv c kind idx := by
    rintro ⟨G, cs⟩ hp
    obtain ⟨c, hc, kind, idx, hhit⟩ :=
      refusal_hits_prefix Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hPins tok v hv G cs hp
    exact Set.mem_iUnion₂.mpr ⟨c, List.mem_toFinset.mpr hc,
      Set.mem_iUnion₂.mpr ⟨kind, Finset.mem_univ _, Set.mem_iUnion₂.mpr ⟨idx, Finset.mem_univ _, hhit⟩⟩⟩
  have hSite : ∀ c kind idx, m (siteEv c kind idx) ≤
      j8SiteBound kind + prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) => Coll c kind idx G cs) :=
    fun c kind idx =>
      prHC_site_le (fun G cs => prefixDeployedCtx Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
          c kind idx G cs)
        (Coll c kind idx) (kPer gP (2 ^ 17) (2 ^ 20) kind * fibC)
        (fun G cs q B h => prefixCtx_card lrV2 Lq _ _ c kind idx _ q B h)
        (fun cs => hFresh c kind idx cs)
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
theorem nonrefusal_prefix_le_eps (hPins : JConfigPinsS R cfg) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v)
    (hFresh : PrefixFreshS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
      (fun _ _ _ _ _ => False)) :
    prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
      ((jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        G () tok cs).2.isOk ≠ true) ≤ εcTarget := by
  have h := nonrefusal_prefix_le_fresh Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hPins tok v hv _
    hFresh
  rwa [collTotal_false, add_zero] at h

end Main

/-- The same generic hit bound has a positive-probability hit and an evaluated bound below one. -/
def nonVacuitySpec := InstalledCover28Fresh.nonVacuitySpec

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := InstalledCover28Fresh.nonVacuity

end ZK60.Lib.SegmentRun.JHonest.SolCompBoundJ
