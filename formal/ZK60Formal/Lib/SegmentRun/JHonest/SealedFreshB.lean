/-
Non-refusal and completeness of the deployed Profile J producer on the restated covers (`jDeployed_complete_freshB`).

`InstalledCover28FreshSeal`'s theorems with its `JDeployedSampleDet` (which contains the defective
`HonestSampleDetOk`, FINDING 2 / 3 of the J8 lane record) replaced by `JDeployedSampleDetB`: at every oracle and coin,
`InstalledSampleOk` and the restated premise bundle `SealedCoverB.SealedPremisesB` (`ShieldInstanceOk`,
`HonestSampleDetOkB`, the corrected tower input `TowerOkJK`, the tower witness facts `TowerFactsJ`). The cover is
`SealedCoverB.sealedCover28SpecB`; the site extractors, their budget and the freshness condition are unchanged, so the
evaluated bound is the same: refusal `<= εcTarget + collTotal`, and `<= εcTarget = 2^-40` with no exception event.

Non-vacuity: with no exception event the collision total is `0` and `εcTarget + 0 < 1` (the site bound's witness and
failure fixture are in `InstalledCover28Fresh`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal
import ZK60Formal.Lib.SegmentRun.JHonest.SealedCoverB

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2048

namespace ZK60.Lib.SegmentRun.JHonest.SealedFreshB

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
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal
open ZK60.Lib.SegmentRun.JHonest.SealedCoverB
open private prHC_compl_le' from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal

/-! ## The restated deterministic facts -/

section Struct

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- **The producer's deterministic facts on the restated covers** at every oracle and coin: `InstalledSampleOk` and
the premise bundle `SealedPremisesB` (no clause over a proof object; the tower input `TowerOkJK` is the one temporary
input). -/
def JDeployedSampleDetB : Prop :=
  ∀ (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
    InstalledSampleOk (cfg.runDataAt (liftH G) (dStmt Lq hL20 cfg tok v G cs)) (dT0 cfg G)
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) ∧
      SealedPremisesB (dInst Lq hL20 cfg tok v G cs) (dT0 cfg G)
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)

end Struct

/-! ## 3. Non-refusal and completeness -/

section Main

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)

/-- A refusal of the deployed prover hits one of the 28 cursors' sites. -/
theorem refusal_hits_siteB (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (hDet : JDeployedSampleDetB Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (hp : ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
      G () tok cs).2.isOk ≠ true) :
    ∃ c ∈ orderedCursors, ∃ (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)),
      SiteHit (fun G' => deployedCtx Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx G' cs) G := by
  let P := dInst Lq hL20 cfg tok v G cs
  let t0 := dT0 cfg G
  let s := dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
  let Rr := cfg.runDataAt (liftH G) (dStmt Lq hL20 cfg tok v G cs)
  rw [prove_isOk_eq Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv G cs] at hp
  change (WireVerify.shieldReceipt P Rr (cfg.localReadyAt (liftH G) (dStmt Lq hL20 cfg tok v G cs)) s).isOk ≠ true
    at hp
  have hirrel : WireVerify.shieldReceipt P Rr (cfg.localReadyAt (liftH G) (dStmt Lq hL20 cfg tok v G cs)) s =
      WireVerify.shieldReceipt P Rr (installedLocalReady P t0 (sealedCover28SpecB P t0).toLocalCover) s :=
    shieldReceipt_irrel_ready _ _ _ _ _
  rw [hirrel] at hp
  have hrcErr : WireVerify.shieldReceipt P Rr (installedLocalReady P t0 (sealedCover28SpecB P t0).toLocalCover) s =
      .error () := by
    cases hsr : WireVerify.shieldReceipt P Rr (installedLocalReady P t0 (sealedCover28SpecB P t0).toLocalCover) s with
    | ok _ => rw [hsr] at hp; exact absurd rfl hp
    | error e => cases e; rfl
  obtain ⟨hsok, hBundle⟩ := hDet G cs
  obtain ⟨e, heMem, heFires⟩ :=
    installed_shieldReceipt_refusal_cover P Rr t0 (sealedCover28SpecB P t0).toLocalCover s hsok hrcErr
  rw [List.mem_flatMap] at heMem
  obtain ⟨seg, hsegMem, heSeg⟩ := heMem
  unfold ReleaseRefusal.releaseParts ScheduledTrace.scheduledParts at hsegMem
  rw [List.mem_map] at hsegMem
  obtain ⟨c, hcMem, rfl⟩ := hsegMem
  change e ∈ InstalledCover28.cursorEventsOf c (sealedSiteFiresB P t0 c) at heSeg
  unfold InstalledCover28.cursorEventsOf at heSeg
  rw [List.mem_flatMap] at heSeg
  obtain ⟨kind, _, heKind⟩ := heSeg
  rw [List.mem_map] at heKind
  obtain ⟨idx, _, rfl⟩ := heKind
  have hF : sealedSiteFiresB P t0 c kind idx s := heFires
  refine ⟨c, hcMem, kind, idx, ?_⟩
  rcases hF with ⟨_, _, _, hnot⟩ | hfire
  · exact absurd hBundle hnot
  · exact siteCtxOf_hit Lq (by omega) G P rfl t0 c kind idx s hfire


/-- **Non-refusal of the deployed producer**: refusal probability at most `εcTarget + collTotal`. Premises:
`hDet` (deterministic success facts, OPEN for item 2) and `hFresh` (the corrected squeeze freshness). -/
theorem jDeployed_nonrefusal_le_freshB (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (Coll : (c : Cursor) → (kind : Fin 7) → Fin (cursorSiteCounts c kind) →
      (QB Lq → Dig) → JFullSaltedCoins rJ tJ rB tB → Prop)
    (hDet : JDeployedSampleDetB Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (hFresh : JDeployedSqueezeFresh Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv Coll) :
    prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
      ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        G () tok cs).2.isOk ≠ true) ≤ εcTarget + collTotal Lq rJ tJ rB tB Coll := by
  let m := (PMF.uniformOfFintype ((QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB)).toOuterMeasure
  let siteEv : (c : Cursor) → (kind : Fin 7) → (idx : Fin (cursorSiteCounts c kind)) →
      Set ((QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB) := fun c kind idx =>
    {p | SiteHit (fun G' => deployedCtx Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx G' p.2) p.1}
  have hCover : {p : (QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB |
      ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        p.1 () tok p.2).2.isOk ≠ true} ⊆
      ⋃ c ∈ orderedCursors.toFinset, ⋃ kind ∈ (Finset.univ : Finset (Fin 7)),
        ⋃ idx ∈ (Finset.univ : Finset (Fin (cursorSiteCounts c kind))), siteEv c kind idx := by
    rintro ⟨G, cs⟩ hp
    obtain ⟨c, hc, kind, idx, hhit⟩ :=
      refusal_hits_siteB Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv hDet G cs hp
    exact Set.mem_iUnion₂.mpr ⟨c, List.mem_toFinset.mpr hc,
      Set.mem_iUnion₂.mpr ⟨kind, Finset.mem_univ _, Set.mem_iUnion₂.mpr ⟨idx, Finset.mem_univ _, hhit⟩⟩⟩
  have hSite : ∀ c kind idx, m (siteEv c kind idx) ≤
      j8SiteBound kind + prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) => Coll c kind idx G cs) :=
    fun c kind idx =>
      prHC_site_le (fun G cs => deployedCtx Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx G cs)
        (Coll c kind idx) (kPer gP (2 ^ 17) (2 ^ 20) kind * fibC)
        (fun G cs q B h => siteCtxOf_card Lq _ _ c kind idx _ q B h)
        (fun cs => hFresh.hFresh c kind idx cs)
  calc m {p | ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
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
theorem jDeployed_nonrefusal_le_epsCTarget_freshB (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v)
    (hDet : JDeployedSampleDetB Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (hFresh : JDeployedSqueezeFresh Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
      (fun _ _ _ _ _ => False)) :
    prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
      ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        G () tok cs).2.isOk ≠ true) ≤ εcTarget := by
  have h := jDeployed_nonrefusal_le_freshB Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv _ hDet hFresh
  rwa [collTotal_false, add_zero] at h

/-- **Completeness `Complete ... εcTarget`** of the deployed protocol, under the deterministic success facts and the
corrected squeeze freshness at every admissible input. -/
theorem jDeployed_complete_freshB (hRValid : R.Valid)
    (hDet : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSampleDetB Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (hFresh : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSqueezeFresh Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
        (fun _ _ _ _ _ => False)) :
    Complete (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget := by
  refine jDeployed_complete_of_nonrefusal Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid εcTarget ?_
  intro tok hadm
  obtain ⟨v, hv⟩ := hadm
  have hRef := jDeployed_nonrefusal_le_epsCTarget_freshB Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    tok v hv (hDet tok v hv) (hFresh tok v hv)
  have hCompl := prHC_compl_le' (fun G cs =>
    ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () tok cs).2.isOk = true)
  exact (tsub_le_tsub_left hRef 1).trans hCompl

end Main

/-! ## Non-vacuity -/

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises Lq := ∀ (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
    (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain),
    collTotal Lq rJ tJ rB tB (fun _ _ _ _ _ => False) = 0
  honestAccepts Lq := ∀ (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
    (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain),
    εcTarget + collTotal Lq rJ tJ rB tB (fun _ _ _ _ _ => False) < 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(2 ^ 20 : ℕ), fun rJ tJ rB tB => collTotal_false _ rJ tJ rB tB, fun rJ tJ rB tB => ?_⟩
  rw [collTotal_false, add_zero]
  exact epsCTarget_lt_one

end ZK60.Lib.SegmentRun.JHonest.SealedFreshB
