/-
Copy of the `R` file against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 9 of the J8 lane record, ruling (a): an opening-group count other than the schedule's is allowed when two designated keys collide (`CollFireJ.KeyColl`); the collision is a charged kind-1 site of `CollFireJ.siteExtractorC`).

Copy of `SealedFreshG` against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 8 of the J8 lane record, option (a): the IN-C route clause is required only where the slot's `define` accepts; a `define` refusal is the charged kind-4 site). Proofs unchanged except the IN-C route branch (`InCoverBR.in_loopErr_some_coverB2`).

Non-refusal and completeness of the deployed Profile J producer on the guarded covers (FINDING 7, option (a)):
`SealedFreshS`'s chain with the premise bundle `SealedCoverGC.SealedPremisesG` (guarded `HonestSampleDetOkG3`) and the
site family `CollFireJ.siteExtractorC` (block `α` sites). The site counts and per-kind bounds are unchanged, so the
evaluated bound is the same: refusal `≤ εcTarget + collTotal`, `≤ εcTarget = 2^-40` with no exception event
(`InstalledCover28FreshSeal.site_budget_le`). `jDeployed_complete_G2`: the final assembly, `TowerOkJK` discharged.

Non-vacuity: the new family's per-kind bounds (`siteExtractorC_bound_le`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SealedCoverGC
import ZK60Formal.Lib.SegmentRun.JHonest.CursorJGC
import ZK60Formal.Lib.SegmentRun.JHonest.CompleteS3

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2048

namespace ZK60.Lib.SegmentRun.JHonest.SealedFreshGC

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
open ZK60.Lib.SegmentRun.JHonest.SealedCoverGC
open ZK60.Lib.SegmentRun.JHonest.SealedFreshS
open ZK60.Lib.SegmentRun.JHonest.SealedFactsS (TowerClaimsJ towerFactsJ_of)
open ZK60.Lib.SegmentRun.JHonest.CollFireJ (siteExtractorC siteExtractorC_bound_le)
open ZK60.Lib.SegmentRun.JHonest.HonestDetOkGC
open ZK60.Lib.SegmentRun.JHonest.CursorJGC
open ZK60.Lib.SegmentRun.JHonest.BlockCommitJ (BlockPadsOk)
open ZK60.Lib.SegmentRun.JHonest.HonestDetOkB
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK
open ZK60.Lib.SegmentRun.JHonest.HonestTowerFacts
open ZK60.Lib.SegmentRun.JHonest.HonestSampleData
open ZK60.Lib.SegmentRun.JHonest.CursorJ
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace (EntryFlags)
open private prHC_compl_le' from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal

/-! ## 1. Site contexts on the new site family -/

/-- **The site context** at site `(c, kind, idx)` of `CollFireJ.siteExtractorC` (as `InstalledCover28Fresh.siteCtxOf`). -/
noncomputable def siteCtxOfC (Lq : ℕ) (P : NativeWiring.ShieldInstance) (t0 : Tr) (c : Cursor) (kind : Fin 7)
    (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample) : Option (QB Lq × Finset Dig) :=
  match (siteExtractorC P t0 c kind idx).trOf s, (siteExtractorC P t0 c kind idx).prevOf s with
  | some tr, some x => (toQB Lq (squeezeIn tr)).map fun y => (y, badDigs ((siteExtractorC P t0 c kind idx).bad x))
  | _, _ => none

/-- **At most `kPer kind · fibC` bad digests** at every site. -/
theorem siteCtxOfA_card (Lq : ℕ) (P : NativeWiring.ShieldInstance) (t0 : Tr) (c : Cursor) (kind : Fin 7)
    (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample) (y : QB Lq) (B : Finset Dig)
    (h : siteCtxOfC Lq P t0 c kind idx s = some (y, B)) :
    B.card ≤ kPer gP (2 ^ 17) (2 ^ 20) kind * fibC := by
  unfold siteCtxOfC at h
  split at h
  · rename_i tr x _ _
    obtain ⟨y', _, e⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact (chal_bad_card shdP_U shdP_hbij _).trans (Nat.mul_le_mul_right fibC
      (((siteExtractorC P t0 c kind idx).card_le x).trans (siteExtractorC_bound_le P t0 c kind idx)))
  · cases h

/-- **A firing extractor is a hit of its site context**, when the instance hashes with `liftH G`. -/
theorem siteCtxOfA_hit (Lq : ℕ) (hLq : 47 ≤ Lq) (G : QB Lq → Dig) (P : NativeWiring.ShieldInstance)
    (hH : P.H = liftH G) (t0 : Tr) (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (s : NativeWiring.NativeSample) (hf : extractorFires P (siteExtractorC P t0 c kind idx) s) :
    ∃ y B, siteCtxOfC Lq P t0 c kind idx s = some (y, B) ∧ G y ∈ B := by
  obtain ⟨tr, x, htr, hx, hmem⟩ := hf
  obtain ⟨y, hy⟩ := toQB_squeezeIn Lq hLq tr
  refine ⟨y, badDigs ((siteExtractorC P t0 c kind idx).bad x), ?_, ?_⟩
  · unfold siteCtxOfC
    rw [htr, hx]
    simp only [hy, Option.map_some]
  · rw [hH, liftH_of_toQB G _ y hy] at hmem
    simp only [badDigs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem

/-! ## 2. The deployed run on the guarded covers -/

section Struct

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- Site `(c, kind, idx)`'s context in the deployed run at `(G, cs)`, from the real start transcript. -/
noncomputable def deployedCtxSC (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) : Option (QB Lq × Finset Dig) :=
  siteCtxOfC Lq (dInst Lq hL20 cfg tok v G cs) (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs)) c kind idx
    (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)

/-- **Squeeze freshness at every site** of the deployed run (from the real start transcript). -/
structure JDeployedSqueezeFreshSC
    (Coll : (c : Cursor) → (kind : Fin 7) → Fin (cursorSiteCounts c kind) →
      (QB Lq → Dig) → JFullSaltedCoins rJ tJ rB tB → Prop) : Prop where
  hFresh : ∀ (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) (cs : JFullSaltedCoins rJ tJ rB tB),
    ReprogInvariant (fun G => deployedCtxSC Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv c kind idx G cs)
      (fun G => Coll c kind idx G cs)

/-- **The producer's deterministic facts** at every oracle and coin, at the real start transcript. -/
def JDeployedSampleDetSG : Prop :=
  ∀ (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
    InstalledSampleOk (cfg.runDataAt (liftH G) (dStmt Lq hL20 cfg tok v G cs))
        (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs))
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) ∧
      SealedPremisesG (dInst Lq hL20 cfg tok v G cs) (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs))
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
theorem refusal_hits_siteSG (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (hDet : JDeployedSampleDetSG Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (hp : ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
      G () tok cs).2.isOk ≠ true) :
    ∃ c ∈ orderedCursors, ∃ (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)),
      SiteHit (fun G' => deployedCtxSC Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv c kind idx G' cs) G := by
  let P := dInst Lq hL20 cfg tok v G cs
  let t0 := dT0S cfg G (dStmt Lq hL20 cfg tok v G cs)
  let s := dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
  let Rr := cfg.runDataAt (liftH G) (dStmt Lq hL20 cfg tok v G cs)
  rw [prove_isOk_eq Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv G cs] at hp
  change (WireVerify.shieldReceipt P Rr (cfg.localReadyAt (liftH G) (dStmt Lq hL20 cfg tok v G cs)) s).isOk ≠ true
    at hp
  have hirrel : WireVerify.shieldReceipt P Rr (cfg.localReadyAt (liftH G) (dStmt Lq hL20 cfg tok v G cs)) s =
      WireVerify.shieldReceipt P Rr (installedLocalReady P t0 (sealedCover28SpecG P t0).toLocalCover) s :=
    shieldReceipt_irrel_ready _ _ _ _ _
  rw [hirrel] at hp
  have hrcErr : WireVerify.shieldReceipt P Rr (installedLocalReady P t0 (sealedCover28SpecG P t0).toLocalCover) s =
      .error () := by
    cases hsr : WireVerify.shieldReceipt P Rr (installedLocalReady P t0 (sealedCover28SpecG P t0).toLocalCover) s with
    | ok _ => rw [hsr] at hp; exact absurd rfl hp
    | error e => cases e; rfl
  obtain ⟨hsok, hBundle⟩ := hDet G cs
  obtain ⟨e, heMem, heFires⟩ :=
    installed_shieldReceipt_refusal_cover P Rr t0 (sealedCover28SpecG P t0).toLocalCover s hsok hrcErr
  rw [List.mem_flatMap] at heMem
  obtain ⟨seg, hsegMem, heSeg⟩ := heMem
  unfold ReleaseRefusal.releaseParts ScheduledTrace.scheduledParts at hsegMem
  rw [List.mem_map] at hsegMem
  obtain ⟨c, hcMem, rfl⟩ := hsegMem
  change e ∈ InstalledCover28.cursorEventsOf c (sealedSiteFiresG P t0 c) at heSeg
  unfold InstalledCover28.cursorEventsOf at heSeg
  rw [List.mem_flatMap] at heSeg
  obtain ⟨kind, _, heKind⟩ := heSeg
  rw [List.mem_map] at heKind
  obtain ⟨idx, _, rfl⟩ := heKind
  have hF : sealedSiteFiresG P t0 c kind idx s := heFires
  refine ⟨c, hcMem, kind, idx, ?_⟩
  rcases hF with ⟨_, _, _, hnot⟩ | hfire
  · exact absurd hBundle hnot
  · exact siteCtxOfA_hit Lq (by omega) G P rfl t0 c kind idx s hfire


/-- **Non-refusal of the deployed producer**: refusal probability at most `εcTarget + collTotal`. Premises:
`hDet` (deterministic success facts, OPEN for item 2) and `hFresh` (the corrected squeeze freshness). -/
theorem jDeployed_nonrefusal_le_freshSG (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (Coll : (c : Cursor) → (kind : Fin 7) → Fin (cursorSiteCounts c kind) →
      (QB Lq → Dig) → JFullSaltedCoins rJ tJ rB tB → Prop)
    (hDet : JDeployedSampleDetSG Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (hFresh : JDeployedSqueezeFreshSC Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv Coll) :
    prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
      ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        G () tok cs).2.isOk ≠ true) ≤ εcTarget + collTotal Lq rJ tJ rB tB Coll := by
  let m := (PMF.uniformOfFintype ((QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB)).toOuterMeasure
  let siteEv : (c : Cursor) → (kind : Fin 7) → (idx : Fin (cursorSiteCounts c kind)) →
      Set ((QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB) := fun c kind idx =>
    {p | SiteHit (fun G' => deployedCtxSC Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv c kind idx G' p.2) p.1}
  have hCover : {p : (QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB |
      ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        p.1 () tok p.2).2.isOk ≠ true} ⊆
      ⋃ c ∈ orderedCursors.toFinset, ⋃ kind ∈ (Finset.univ : Finset (Fin 7)),
        ⋃ idx ∈ (Finset.univ : Finset (Fin (cursorSiteCounts c kind))), siteEv c kind idx := by
    rintro ⟨G, cs⟩ hp
    obtain ⟨c, hc, kind, idx, hhit⟩ :=
      refusal_hits_siteSG Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv hDet G cs hp
    exact Set.mem_iUnion₂.mpr ⟨c, List.mem_toFinset.mpr hc,
      Set.mem_iUnion₂.mpr ⟨kind, Finset.mem_univ _, Set.mem_iUnion₂.mpr ⟨idx, Finset.mem_univ _, hhit⟩⟩⟩
  have hSite : ∀ c kind idx, m (siteEv c kind idx) ≤
      j8SiteBound kind + prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) => Coll c kind idx G cs) :=
    fun c kind idx =>
      prHC_site_le (fun G cs => deployedCtxSC Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv c kind idx G cs)
        (Coll c kind idx) (kPer gP (2 ^ 17) (2 ^ 20) kind * fibC)
        (fun G cs q B h => siteCtxOfA_card Lq _ _ c kind idx _ q B h)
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
theorem jDeployed_nonrefusal_le_epsCTarget_freshSG (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v)
    (hDet : JDeployedSampleDetSG Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (hFresh : JDeployedSqueezeFreshSC Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
      (fun _ _ _ _ _ => False)) :
    prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
      ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        G () tok cs).2.isOk ≠ true) ≤ εcTarget := by
  have h := jDeployed_nonrefusal_le_freshSG Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv _ hDet hFresh
  rwa [collTotal_false, add_zero] at h

/-- **Completeness `Complete ... εcTarget`** of the deployed protocol, under the deterministic success facts and the
corrected squeeze freshness at every admissible input. -/
theorem jDeployed_complete_freshSG (hRValid : R.Valid)
    (hDet : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSampleDetSG Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (hFresh : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSqueezeFreshSC Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
        (fun _ _ _ _ _ => False)) :
    Complete (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget := by
  refine jDeployed_complete_of_nonrefusal Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid εcTarget ?_
  intro tok hadm
  obtain ⟨v, hv⟩ := hadm
  have hRef := jDeployed_nonrefusal_le_epsCTarget_freshSG Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    tok v hv (hDet tok v hv) (hFresh tok v hv)
  have hCompl := prHC_compl_le' (fun G cs =>
    ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () tok cs).2.isOk = true)
  exact (tsub_le_tsub_left hRef 1).trans hCompl

end Main

/-! ## 3. The final assembly -/

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)

/-- **Completeness of the deployed protocol** (`Complete ... εcTarget`, refusal `≤ 2^-40`) on the guarded cursor
clauses (FINDING 7) and the site family with the block `α` sites, with the tower input discharged
(`TowerBlockTower.towerOkJK_holds`). Premises: public facts (`hRValid`, `JConfigPins`, `BasePadsOk`, `BlockPadsOk`),
the run shape of `R`, and at every admissible input, oracle and coin the guarded cursor clauses `HonestCursorJG3`, the
tower claim facts `TowerClaimsJ`, and squeeze freshness on the new site family. -/
theorem jDeployed_complete_G3 (hRValid : R.Valid) (hPins : JConfigPins cfg) (hPads : BasePadsOk dBase)
    (hBP : BlockPadsOk dBase)
    (hCur : ∀ tok v (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
      HonestCursorJG3 (dInst Lq hL20 cfg tok v G cs) (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs))
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs))
    (hTC : ∀ tok v (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
      TowerClaimsJ (dInst Lq hL20 cfg tok v G cs) (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs))
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs))
    (hFresh : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSqueezeFreshSC Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
        (fun _ _ _ _ _ => False)) :
    Complete (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget := by
  refine jDeployed_complete_freshSG Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid ?_ hFresh
  intro tok v hv G cs
  refine ⟨installedSampleOk_S Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hPins hPads tok v hv G cs, ?_⟩
  have hSI := shieldInstanceOk_S Lq hL20 R hR hWeights hIn hOut cfg rJ tJ rB tB hPins tok v G cs
  unfold SealedPremisesG
  exact ⟨hSI, detOkG3_of _ _ _ hSI.hR (dSample_data Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hPads G cs)
    (hCur tok v hv G cs), TowerBlockTower.towerOkJK_holds _ _ _,
    towerFactsJ_of Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hBP tok v hv G cs _ (hTC tok v hv G cs)⟩

end Final

/-! ## Non-vacuity -/

/-- Non-vacuity: the module's statement, plus the OUT-C slot schedule `(m, k, d)` as the concrete fixture
(every scheduled slot has degree `≥ 1`); failure control: past the schedule the degree is `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ × ℕ)
  premises L := L =
    [(12, 1, 2), (12, 1, 4), (1, 1, 3), (12, 1, 2), (12, 1, 4), (12, 1, 5), (12, 1, 3), (12, 1, 2)]
  honestAccepts L := (∀ (P : NativeWiring.ShieldInstance) (t0 : Tr) (c : Cursor) (kind : Fin 7)
      (idx : Fin (cursorSiteCounts c kind)), (siteExtractorC P t0 c kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨siteExtractorC_bound_le, ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.SealedFreshGC
