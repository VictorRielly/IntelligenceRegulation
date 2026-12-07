/-
Non-refusal of the deployed Profile J producer under the corrected squeeze-freshness condition.

Replaces `InstalledCover28Sealed.JDeployedSealedAligned.hSqueezeUnif` (unsatisfiable: its bad set may read the oracle
at the point it bounds) by `JDeployedSqueezeFresh`, the reprogramming invariance of every site's context
(`InstalledCover28Fresh.ReprogInvariant`), outside an exception event `Coll` per site.

* `dStmt`, `dInst`, `dT0`, `dSample`, `deployedCtx`: the statement, instance, start transcript, sample and site
  contexts the deployed protocol `jDeployedShieldProtocol` computes from the oracle `G` and coins `cs`.
* `JDeployedSqueezeFresh`: every site's context is reprogramming-invariant at its own point, outside `Coll`.
  No probability, no acceptance, no refusal is mentioned. `squeezeFresh_of_oc`: it holds with `Coll := False` when
  each site's context is computed by an oracle computation that never asks its own point (Profile J's route: the
  sites as `HonestClassify.TProg` / `HonestOracle.StartProg` programs, fresh by `TProg.tprog_point_fresh`).
* `JDeployedSampleDet`: the producer's deterministic success facts (`InstalledSampleOk`, `ShieldInstanceOk`,
  `HonestSampleDetOk`) at every oracle and coin. This is the oracle-free half of the old structure, kept as a
  hypothesis here; it still contains producer-success facts (`HonestSampleDetOk`'s `encode* = .ok`, `tower = .ok`,
  `auditClaims`, `openingGroupsAt`, `attachVerified = some`) that must be discharged by totality proofs.
* `jDeployed_nonrefusal_le_fresh`: refusal probability `≤ εcTarget + collTotal`, `collTotal` the sum over the
  28 cursors' sites of `Pr[Coll site]` (an evaluated term, not a premise). `jDeployed_nonrefusal_le_epsCTarget_fresh`
  (`Coll := False`): `≤ εcTarget = 2^-40`. `jDeployed_complete_fresh`: `Complete ... εcTarget`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Fresh

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2048

namespace ZK60.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal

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

/-! ## 1. What the deployed protocol computes from `(G, cs)` -/

/-- The statement the deployed prover publishes (`jDeployedShieldProtocol.prove`, admissible branch). -/
noncomputable def dStmt {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
    (cfg : JDeployedConfig Hdr PB Θ R) {rJ : Level1View.JJointFirstRung} {tJ : Level1View.JJointTailChain}
    {rB : Fin blocks → Level1View.JBlkFirstRung} {tB : Fin blocks → Level1View.JBlkTailChain}
    (tok : shieldS0.Tok → ℕ) (v : ℕ) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) : ClsStmt Hdr :=
  ⟨cfg.hdr, honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq (by omega : 64 ≤ Lq)
    (shdP_hr cfg.P₀.stageTag hL20) G tok (CompleteNativeCoinsBridge.jTeCoinsToEpx cs.1.1.1.1), v⟩

/-- The instance the deployed prover runs. -/
noncomputable def dInst {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
    (cfg : JDeployedConfig Hdr PB Θ R) {rJ : Level1View.JJointFirstRung} {tJ : Level1View.JJointTailChain}
    {rB : Fin blocks → Level1View.JBlkFirstRung} {tB : Fin blocks → Level1View.JBlkTailChain}
    (tok : shieldS0.Tok → ℕ) (v : ℕ) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    NativeWiring.ShieldInstance :=
  cfg.instAt (liftH G) (dStmt Lq hL20 cfg tok v G cs)

/-- The start transcript. -/
noncomputable def dT0 {Hdr PB Θ : Type} {Lq : ℕ} {R : ClassifyRunPublicP shieldS0}
    (cfg : JDeployedConfig Hdr PB Θ R) (G : QB Lq → Dig) : Tr :=
  Tr.newKeyed (liftH G) cfg.domain cfg.key

/-- The sample the deployed prover draws. -/
noncomputable def dSample {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R) (dBase : ShieldSample.Draws)
    {rJ : Level1View.JJointFirstRung} {tJ : Level1View.JJointTailChain}
    {rB : Fin blocks → Level1View.JBlkFirstRung} {tB : Fin blocks → Level1View.JBlkTailChain}
    (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) : NativeWiring.NativeSample :=
  let P := dInst Lq hL20 cfg tok v G cs
  let hStmt : P.statement = R := cfg.hStmt₀
  ShieldSample.fromAdmissible P (hStmt.symm ▸ hR) (hStmt.symm ▸ hWeights)
    (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv) (jInstallFullSaltedDraws dBase cs)

/-- Site `(c, kind, idx)`'s context (squeeze point and bad digests) in the deployed run at `(G, cs)`. -/
noncomputable def deployedCtx {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R) (dBase : ShieldSample.Draws)
    {rJ : Level1View.JJointFirstRung} {tJ : Level1View.JJointTailChain}
    {rB : Fin blocks → Level1View.JBlkFirstRung} {tB : Fin blocks → Level1View.JBlkTailChain}
    (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) : Option (QB Lq × Finset Dig) :=
  siteCtxOf Lq (dInst Lq hL20 cfg tok v G cs) (dT0 cfg G) c kind idx
    (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)

/-! ## 2. The corrected freshness condition and the deterministic success facts -/

section Struct

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- **Squeeze freshness at every site of the deployed run.** Outside `Coll c kind idx`, reprogramming the oracle at a
site's own squeeze point changes neither that site's point nor its bad digests (nor the failure of `Coll`). The bad
set may depend on the coins and on everything asked before the site; it cannot read the answer it bounds. -/
structure JDeployedSqueezeFresh
    (Coll : (c : Cursor) → (kind : Fin 7) → Fin (cursorSiteCounts c kind) →
      (QB Lq → Dig) → JFullSaltedCoins rJ tJ rB tB → Prop) : Prop where
  hFresh : ∀ (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) (cs : JFullSaltedCoins rJ tJ rB tB),
    ReprogInvariant (fun G => deployedCtx Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx G cs)
      (fun G => Coll c kind idx G cs)

/-- **How the instance is built**: if each site's context is computed by an oracle computation that never asks its
own point, the condition holds with no exception event. -/
theorem squeezeFresh_of_oc
    (A : (c : Cursor) → (kind : Fin 7) → Fin (cursorSiteCounts c kind) → JFullSaltedCoins rJ tJ rB tB →
      OC (QB Lq) Dig (Option (QB Lq × Finset Dig)))
    (hrun : ∀ c kind idx cs G,
      deployedCtx Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx G cs = (A c kind idx cs).run G)
    (hfresh : ∀ c kind idx cs G q B, (A c kind idx cs).run G = some (q, B) → q ∉ OC.queries G (A c kind idx cs)) :
    JDeployedSqueezeFresh Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
      (fun _ _ _ _ _ => False) := by
  refine ⟨fun c kind idx cs => ?_⟩
  have h := reprogInvariant_of_oc (A c kind idx cs) (hfresh c kind idx cs)
  intro G q B d hn hc
  dsimp only at hc ⊢
  rw [hrun] at hc ⊢
  exact h G q B d hn hc

/-- **The producer's deterministic success facts** at every oracle and coin: the oracle-free half of
`InstalledCover28Sealed.JDeployedSealedAligned` (its `hSampleDet`). OPEN: `HonestSampleDetOk` still contains
producer-success facts (encoders, `tower`, `auditClaims`, `openingGroupsAt`, `attachVerified = some`) that must be
proved by totality lemmas rather than assumed. -/
def JDeployedSampleDet : Prop :=
  ∀ (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
    InstalledSampleOk (cfg.runDataAt (liftH G) (dStmt Lq hL20 cfg tok v G cs)) (dT0 cfg G)
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) ∧
      ShieldInstanceOk (dInst Lq hL20 cfg tok v G cs) ∧
      HonestSampleDetOk (dInst Lq hL20 cfg tok v G cs) (dT0 cfg G)
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)

/-- The collision total: the sum over the 28 cursors' sites of `Pr[Coll site]`. -/
noncomputable def collTotal
    (Coll : (c : Cursor) → (kind : Fin 7) → Fin (cursorSiteCounts c kind) →
      (QB Lq → Dig) → JFullSaltedCoins rJ tJ rB tB → Prop) : ℝ≥0∞ :=
  ∑ c ∈ orderedCursors.toFinset, ∑ kind : Fin 7, ∑ idx : Fin (cursorSiteCounts c kind),
    prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) => Coll c kind idx G cs)

theorem collTotal_false :
    collTotal Lq rJ tJ rB tB (fun _ _ _ _ _ => False) = 0 := by
  unfold collTotal
  simp only [prHC_false, Finset.sum_const_zero]

/-- The deployed prover's receipt is the release of the deployed sample. -/
theorem prove_isOk_eq (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () tok cs).2.isOk =
      (WireVerify.shieldReceipt (dInst Lq hL20 cfg tok v G cs) (cfg.runDataAt (liftH G) (dStmt Lq hL20 cfg tok v G cs))
        (cfg.localReadyAt (liftH G) (dStmt Lq hL20 cfg tok v G cs))
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)).isOk := by
  dsimp only [jDeployedShieldProtocol]
  split
  · rename_i hnone
    rw [hv] at hnone
    cases hnone
  · rename_i v' hv'
    have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
    subst hvv
    dsimp only [ShieldSample.receiptFromAdmissible, dSample, dInst, dStmt]

end Struct

/-! ## 3. Non-refusal and completeness -/

section Main

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)

/-- A refusal of the deployed prover hits one of the 28 cursors' sites. -/
theorem refusal_hits_site (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (hDet : JDeployedSampleDet Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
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
      WireVerify.shieldReceipt P Rr (installedLocalReady P t0 (sealedCover28Spec P t0).toLocalCover) s :=
    shieldReceipt_irrel_ready _ _ _ _ _
  rw [hirrel] at hp
  have hrcErr : WireVerify.shieldReceipt P Rr (installedLocalReady P t0 (sealedCover28Spec P t0).toLocalCover) s =
      .error () := by
    cases hsr : WireVerify.shieldReceipt P Rr (installedLocalReady P t0 (sealedCover28Spec P t0).toLocalCover) s with
    | ok _ => rw [hsr] at hp; exact absurd rfl hp
    | error e => cases e; rfl
  obtain ⟨hsok, hPok, hDok⟩ := hDet G cs
  obtain ⟨e, heMem, heFires⟩ :=
    installed_shieldReceipt_refusal_cover P Rr t0 (sealedCover28Spec P t0).toLocalCover s hsok hrcErr
  rw [List.mem_flatMap] at heMem
  obtain ⟨seg, hsegMem, heSeg⟩ := heMem
  unfold ReleaseRefusal.releaseParts ScheduledTrace.scheduledParts at hsegMem
  rw [List.mem_map] at hsegMem
  obtain ⟨c, hcMem, rfl⟩ := hsegMem
  change e ∈ InstalledCover28.cursorEventsOf c (sealedSiteFires P t0 c) at heSeg
  unfold InstalledCover28.cursorEventsOf at heSeg
  rw [List.mem_flatMap] at heSeg
  obtain ⟨kind, _, heKind⟩ := heSeg
  rw [List.mem_map] at heKind
  obtain ⟨idx, _, rfl⟩ := heKind
  have hF : sealedSiteFires P t0 c kind idx s := heFires
  refine ⟨c, hcMem, kind, idx, ?_⟩
  rcases hF with ⟨_, _, _, hnot⟩ | hfire
  · exact absurd ⟨hPok, hDok⟩ hnot
  · exact siteCtxOf_hit Lq (by omega) G P rfl t0 c kind idx s hfire

/-- The per-kind site budget against `εcTarget` (as in `InstalledCover28Sealed`). -/
theorem site_budget_le :
    ∑ c ∈ orderedCursors.toFinset, ∑ kind : Fin 7, ∑ _idx : Fin (cursorSiteCounts c kind), j8SiteBound kind ≤
      εcTarget := by
  have hnodup : orderedCursors.Nodup := by decide
  have hswap : (∑ c ∈ orderedCursors.toFinset, ∑ kind : Fin 7,
      ∑ _idx : Fin (cursorSiteCounts c kind), j8SiteBound kind) =
      ∑ kind : Fin 7, (((orderedCursors.map (fun c => cursorSiteCounts c kind)).sum : ℕ) : ℝ≥0∞) *
        j8SiteBound kind := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kind _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
    congr 1
    rw [← Nat.cast_sum, List.sum_toFinset _ hnodup]
  rw [hswap]
  have hle1 : ∑ kind : Fin 7,
      (((orderedCursors.map (fun c => cursorSiteCounts c kind)).sum : ℕ) : ℝ≥0∞) * j8SiteBound kind ≤
      ∑ kind : Fin 7, (j8SiteCounts kind : ℝ≥0∞) * j8SiteBound kind :=
    Finset.sum_le_sum fun kind _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (InstalledCover28.cursorSiteCounts_sum_le kind)) zero_le
  have hsig : ∑ kind : Fin 7, (j8SiteCounts kind : ℝ≥0∞) * j8SiteBound kind =
      ∑ i : SiteIdx j8SiteCounts,
        (((kPer gP (2 ^ 17) (2 ^ 20) i.1 * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig + 0) := by
    simp only [SiteIdx, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_zero]
    rfl
  exact hle1.trans (hsig ▸ InstalledRefusalBound.j8_site_budget_le_epsCTarget)

/-- **Non-refusal of the deployed producer**: refusal probability at most `εcTarget + collTotal`. Premises:
`hDet` (deterministic success facts, OPEN for item 2) and `hFresh` (the corrected squeeze freshness). -/
theorem jDeployed_nonrefusal_le_fresh (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (Coll : (c : Cursor) → (kind : Fin 7) → Fin (cursorSiteCounts c kind) →
      (QB Lq → Dig) → JFullSaltedCoins rJ tJ rB tB → Prop)
    (hDet : JDeployedSampleDet Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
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
      refusal_hits_site Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv hDet G cs hp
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
theorem jDeployed_nonrefusal_le_epsCTarget_fresh (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v)
    (hDet : JDeployedSampleDet Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (hFresh : JDeployedSqueezeFresh Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
      (fun _ _ _ _ _ => False)) :
    prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
      ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        G () tok cs).2.isOk ≠ true) ≤ εcTarget := by
  have h := jDeployed_nonrefusal_le_fresh Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv _ hDet hFresh
  rwa [collTotal_false, add_zero] at h

private theorem prHC_compl_le' {Q D Coins : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    [Fintype Coins] [Nonempty Coins] (E : (Q → D) → Coins → Prop) :
    1 - prHC (fun G c => ¬ E G c) ≤ prHC E := by
  unfold prHC
  let m := (PMF.uniformOfFintype ((Q → D) × Coins)).toOuterMeasure
  have huniv : m Set.univ = 1 := by
    simp only [m, PMF.toOuterMeasure_apply, Set.mem_univ, Set.indicator_of_mem,
      PMF.uniformOfFintype_apply, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero ((Q → D) × Coins) _ _))
      (ENNReal.natCast_ne_top _)
  have hsub : Set.univ ⊆ {p : (Q → D) × Coins | E p.1 p.2} ∪ {p : (Q → D) × Coins | ¬ E p.1 p.2} := by
    intro p _
    exact Classical.em (E p.1 p.2)
  have hu := (MeasureTheory.OuterMeasure.mono m hsub).trans
    (MeasureTheory.measure_union_le (μ := m) {p : (Q → D) × Coins | E p.1 p.2} {p : (Q → D) × Coins | ¬ E p.1 p.2})
  change m Set.univ ≤ _ at hu
  rw [huniv] at hu
  dsimp only [m] at hu
  exact tsub_le_iff_right.mpr hu

/-- **Completeness `Complete ... εcTarget`** of the deployed protocol, under the deterministic success facts and the
corrected squeeze freshness at every admissible input. -/
theorem jDeployed_complete_fresh (hRValid : R.Valid)
    (hDet : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSampleDet Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (hFresh : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSqueezeFresh Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
        (fun _ _ _ _ _ => False)) :
    Complete (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget := by
  refine jDeployed_complete_of_nonrefusal Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid εcTarget ?_
  intro tok hadm
  obtain ⟨v, hv⟩ := hadm
  have hRef := jDeployed_nonrefusal_le_epsCTarget_fresh Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    tok v hv (hDet tok v hv) (hFresh tok v hv)
  have hCompl := prHC_compl_le' (fun G cs =>
    ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () tok cs).2.isOk = true)
  exact (tsub_le_tsub_left hRef 1).trans hCompl

end Main

/-! ## 4. Non-vacuity -/

/-- Non-vacuity: with no exception event the collision total is `0` and the evaluated bound `εcTarget + 0` is
strictly below `1` (the generic site bound's witness and failure fixture are in `InstalledCover28Fresh`). -/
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

end ZK60.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal
