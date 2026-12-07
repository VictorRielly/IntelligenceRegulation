/-
The deployed completeness assembly at the deployed run's real start transcript (FINDING 5 of the J8 lane record), and
the final `jDeployed_complete_S` with its premises reduced to public facts, the witness relation, the open cursor
clauses, the tower input and squeeze freshness.

FINDING 5: `InstalledCover28FreshSeal.dT0 cfg G = Tr.newKeyed (liftH G) cfg.domain cfg.key`, but the deployed run's
entry transcript is `WireVerifyH.entryAt`'s `clsStart cfg.domain cfg.key cfg.hw (liftH G) stmt` (the keyed transcript
after the eight statement-header absorbs). `InstalledSampleOk R t0 s` contains `R.entry.transcript = some t0`, so
`SealedFreshB.JDeployedSampleDetB` (and the session-2 `JDeployedSampleDet`) asks, at EVERY oracle `G`, that the two
transcripts agree: false at any `G` separating the last header absorb's query from the start query. Restated here at
`dT0S cfg G stmt := clsStart ...` (`runDataAt_transcript`: the entry's transcript, by `rfl`); every use of `t0` in
the covers is through `t0.key` or the trace start, and `dT0S_key` keeps the key.

* `deployedCtxS`, `JDeployedSqueezeFreshS`, `JDeployedSampleDetS`: `SealedFreshB`'s, at `dT0S`.
* `refusal_hits_siteS`, `jDeployed_nonrefusal_le_freshS`, `jDeployed_nonrefusal_le_epsCTarget_freshS`,
  `jDeployed_complete_freshS`: `SealedFreshB`'s proofs, unchanged but for `t0`.
* `JConfigPins cfg`: the public configuration facts the deployed `cfg` must carry (the config export pins them):
  entry flags of `cfg.baseEntry`, `cfg.key.isSome`, the layout / load flags of `cfg.R₀`, `R.inp.V = 131072`, the row
  and IO-lane numbers of `cfg.P₀` and its embedding fold.
* `installedSampleOk_S` (data fields + pins), `shieldInstanceOk_S` (pins + the run's shape).
* **`jDeployed_complete_S`**: `Complete (classifyModelP R) (jDeployedShieldProtocol ...) εcTarget` from `hRValid`, the
  run shape (`hR`, `hWeights`, `hIn`, `hOut`), `JConfigPins cfg`, `BasePadsOk dBase`, `HonestCursorJ` (OPEN: item 3),
  `TowerOkJK` (the temporary tower input), `TowerFactsJ` (OPEN: item 2) and `JDeployedSqueezeFreshS` (OPEN: item 4).

Non-vacuity: the row / IO-lane pins are satisfiable (`pins_shape_inst`); failure fixture: an IO-lane pair of equal
widths is refused.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SealedFreshB
import ZK60Formal.Lib.SegmentRun.JHonest.CursorJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2048

namespace ZK60.Lib.SegmentRun.JHonest.SealedFreshS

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
open ZK60.Lib.SegmentRun.JHonest.HonestDetOkB
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK
open ZK60.Lib.SegmentRun.JHonest.HonestTowerFacts
open ZK60.Lib.SegmentRun.JHonest.HonestSampleData
open ZK60.Lib.SegmentRun.JHonest.CursorJ
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace (EntryFlags)
open private prHC_compl_le' from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal

/-! ## 1. The start transcript of the deployed run -/

/-- **The deployed run's start transcript**: the entry's, the keyed transcript after the statement header. -/
noncomputable def dT0S {Hdr PB Θ : Type} {Lq : ℕ} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfig Hdr PB Θ R)
    (G : QB Lq → Dig) (stmt : ClsStmt Hdr) : Tr :=
  clsStart cfg.domain cfg.key cfg.hw (liftH G) stmt

theorem runDataAt_transcript {Hdr PB Θ : Type} {Lq : ℕ} {R : ClassifyRunPublicP shieldS0}
    (cfg : JDeployedConfig Hdr PB Θ R) (G : QB Lq → Dig) (stmt : ClsStmt Hdr) :
    (cfg.runDataAt (liftH G) stmt).entry.transcript = some (dT0S cfg G stmt) := rfl

theorem dT0S_key {Hdr PB Θ : Type} {Lq : ℕ} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfig Hdr PB Θ R)
    (G : QB Lq → Dig) (stmt : ClsStmt Hdr) : (dT0S cfg G stmt).key = cfg.key :=
  CommitTotal.runOps_key _ _ _

section Struct

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- Site `(c, kind, idx)`'s context in the deployed run at `(G, cs)`, from the real start transcript. -/
noncomputable def deployedCtxS (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) : Option (QB Lq × Finset Dig) :=
  siteCtxOf Lq (dInst Lq hL20 cfg tok v G cs) (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs)) c kind idx
    (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)

/-- **Squeeze freshness at every site** of the deployed run (from the real start transcript). -/
structure JDeployedSqueezeFreshS
    (Coll : (c : Cursor) → (kind : Fin 7) → Fin (cursorSiteCounts c kind) →
      (QB Lq → Dig) → JFullSaltedCoins rJ tJ rB tB → Prop) : Prop where
  hFresh : ∀ (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) (cs : JFullSaltedCoins rJ tJ rB tB),
    ReprogInvariant (fun G => deployedCtxS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv c kind idx G cs)
      (fun G => Coll c kind idx G cs)

/-- **The producer's deterministic facts** at every oracle and coin, at the real start transcript. -/
def JDeployedSampleDetS : Prop :=
  ∀ (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
    InstalledSampleOk (cfg.runDataAt (liftH G) (dStmt Lq hL20 cfg tok v G cs))
        (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs))
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) ∧
      SealedPremisesB (dInst Lq hL20 cfg tok v G cs) (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs))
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
theorem refusal_hits_siteS (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (hDet : JDeployedSampleDetS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (hp : ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
      G () tok cs).2.isOk ≠ true) :
    ∃ c ∈ orderedCursors, ∃ (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)),
      SiteHit (fun G' => deployedCtxS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv c kind idx G' cs) G := by
  let P := dInst Lq hL20 cfg tok v G cs
  let t0 := dT0S cfg G (dStmt Lq hL20 cfg tok v G cs)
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
theorem jDeployed_nonrefusal_le_freshS (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (Coll : (c : Cursor) → (kind : Fin 7) → Fin (cursorSiteCounts c kind) →
      (QB Lq → Dig) → JFullSaltedCoins rJ tJ rB tB → Prop)
    (hDet : JDeployedSampleDetS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (hFresh : JDeployedSqueezeFreshS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv Coll) :
    prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
      ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        G () tok cs).2.isOk ≠ true) ≤ εcTarget + collTotal Lq rJ tJ rB tB Coll := by
  let m := (PMF.uniformOfFintype ((QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB)).toOuterMeasure
  let siteEv : (c : Cursor) → (kind : Fin 7) → (idx : Fin (cursorSiteCounts c kind)) →
      Set ((QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB) := fun c kind idx =>
    {p | SiteHit (fun G' => deployedCtxS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv c kind idx G' p.2) p.1}
  have hCover : {p : (QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB |
      ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        p.1 () tok p.2).2.isOk ≠ true} ⊆
      ⋃ c ∈ orderedCursors.toFinset, ⋃ kind ∈ (Finset.univ : Finset (Fin 7)),
        ⋃ idx ∈ (Finset.univ : Finset (Fin (cursorSiteCounts c kind))), siteEv c kind idx := by
    rintro ⟨G, cs⟩ hp
    obtain ⟨c, hc, kind, idx, hhit⟩ :=
      refusal_hits_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv hDet G cs hp
    exact Set.mem_iUnion₂.mpr ⟨c, List.mem_toFinset.mpr hc,
      Set.mem_iUnion₂.mpr ⟨kind, Finset.mem_univ _, Set.mem_iUnion₂.mpr ⟨idx, Finset.mem_univ _, hhit⟩⟩⟩
  have hSite : ∀ c kind idx, m (siteEv c kind idx) ≤
      j8SiteBound kind + prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) => Coll c kind idx G cs) :=
    fun c kind idx =>
      prHC_site_le (fun G cs => deployedCtxS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv c kind idx G cs)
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
theorem jDeployed_nonrefusal_le_epsCTarget_freshS (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v)
    (hDet : JDeployedSampleDetS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (hFresh : JDeployedSqueezeFreshS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
      (fun _ _ _ _ _ => False)) :
    prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
      ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        G () tok cs).2.isOk ≠ true) ≤ εcTarget := by
  have h := jDeployed_nonrefusal_le_freshS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv _ hDet hFresh
  rwa [collTotal_false, add_zero] at h

/-- **Completeness `Complete ... εcTarget`** of the deployed protocol, under the deterministic success facts and the
corrected squeeze freshness at every admissible input. -/
theorem jDeployed_complete_freshS (hRValid : R.Valid)
    (hDet : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSampleDetS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (hFresh : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSqueezeFreshS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
        (fun _ _ _ _ _ => False)) :
    Complete (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget := by
  refine jDeployed_complete_of_nonrefusal Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid εcTarget ?_
  intro tok hadm
  obtain ⟨v, hv⟩ := hadm
  have hRef := jDeployed_nonrefusal_le_epsCTarget_freshS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    tok v hv (hDet tok v hv) (hFresh tok v hv)
  have hCompl := prHC_compl_le' (fun G cs =>
    ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () tok cs).2.isOk = true)
  exact (tsub_le_tsub_left hRef 1).trans hCompl

end Main

/-! ## 4. Public configuration pins and the final assembly -/

/-- **The public configuration facts** the deployed `cfg` must carry (pinned by the configuration export). -/
structure JConfigPins {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfig Hdr PB Θ R) : Prop where
  entryFlags : EntryFlags cfg.baseEntry
  keySome : cfg.key.isSome = true
  inLayout : cfg.R₀.inputLayoutOk = true
  outLayout : cfg.R₀.outputLayoutOk = true
  load : ∀ k < blocks, ∃ pub, cfg.R₀.load k = some pub ∧ cfg.R₀.stageOk k pub = true
  layout : ∀ k < blocks, cfg.R₀.layoutOk k = true
  hV : R.inp.V = 131072
  hInRow : cfg.P₀.inRow = 32 ∧ cfg.P₀.ioIn = 34 ∨ cfg.P₀.inRow = 34 ∧ cfg.P₀.ioIn = 32
  hIoOut : cfg.P₀.ioOut = 32 ∧ cfg.P₀.ioIn = 34 ∨ cfg.P₀.ioOut = 34 ∧ cfg.P₀.ioIn = 32
  hOutRow : cfg.P₀.ioOut = 32 ∧ cfg.P₀.outRow = 34 ∨ cfg.P₀.ioOut = 34 ∧ cfg.P₀.outRow = 32
  hEmbFold : cfg.P₀.embeddingFold = embFoldL R.inp

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)

include hR hWeights hIn hOut in
/-- **`ShieldInstanceOk` of the deployed instance** from the pins and the run's shape. -/
theorem shieldInstanceOk_S (hPins : JConfigPins cfg) (tok : shieldS0.Tok → ℕ) (v : ℕ) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) : ShieldInstanceOk (dInst Lq hL20 cfg tok v G cs) := by
  have hS : (dInst Lq hL20 cfg tok v G cs).statement = R := cfg.hStmt₀
  refine ⟨by rw [hS]; exact hR, by rw [hS]; exact hWeights, by rw [hS]; exact hIn, by rw [hS]; exact hOut,
    by rw [hS]; exact hPins.hV, hPins.hInRow, hPins.hIoOut,
    hPins.hOutRow, by rw [hS]; exact hPins.hEmbFold⟩

/-- **`InstalledSampleOk` at the real start transcript** from the data fields and the pins. -/
theorem installedSampleOk_S (hPins : JConfigPins cfg) (hPads : BasePadsOk dBase) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    InstalledSampleOk (cfg.runDataAt (liftH G) (dStmt Lq hL20 cfg tok v G cs))
      (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs)) (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  have hD := dSample_data Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hPads G cs
  refine ⟨hD.hCoins, hD.hInA, hD.hInH, hD.hTok, hD.hOutA, hD.hOutH, hPins.entryFlags,
    runDataAt_transcript cfg G _, ?_, hPins.inLayout, hPins.outLayout, hPins.load, hPins.layout⟩
  rw [dT0S_key]
  exact hPins.keySome

/-- **Completeness of the deployed protocol** (`Complete ... εcTarget`, refusal `≤ 2^-40`) from public facts
(`hRValid`, `JConfigPins cfg`, `BasePadsOk dBase`), the witness relation's run shape (`hR`, `hWeights`, `hIn`,
`hOut`), and the four remaining inputs at every admissible input, oracle and coin: the cursor clauses `HonestCursorJ`,
the temporary tower input `TowerOkJK`, the tower witness facts `TowerFactsJ` and squeeze freshness. -/
theorem jDeployed_complete_S (hRValid : R.Valid) (hPins : JConfigPins cfg) (hPads : BasePadsOk dBase)
    (hCur : ∀ tok v (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
      HonestCursorJ (dInst Lq hL20 cfg tok v G cs) (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs))
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs))
    (hTow : ∀ tok v (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
      TowerOkJK (dInst Lq hL20 cfg tok v G cs) (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs))
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs))
    (hTF : ∀ tok v (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
      TowerFactsJ (dInst Lq hL20 cfg tok v G cs) (dT0S cfg G (dStmt Lq hL20 cfg tok v G cs))
        (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs))
    (hFresh : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSqueezeFreshS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
        (fun _ _ _ _ _ => False)) :
    Complete (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget := by
  refine jDeployed_complete_freshS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid ?_ hFresh
  intro tok v hv G cs
  refine ⟨installedSampleOk_S Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hPins hPads tok v hv G cs, ?_⟩
  have hSI := shieldInstanceOk_S Lq hL20 R hR hWeights hIn hOut cfg rJ tJ rB tB hPins tok v G cs
  unfold SealedPremisesB
  exact ⟨hSI, detOkB_of _ _ _ hSI.hR (dSample_data Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hPads G cs)
    (hCur tok v hv G cs), hTow tok v hv G cs, hTF tok v hv G cs⟩

end Final

/-- FINDING 5, machine-checked half: `InstalledSampleOk` at the old start transcript `dT0` forces the deployed entry's
transcript (`clsStart`, after the header absorbs) to equal the bare keyed start. -/
theorem oldT0_forces_eq {Hdr PB Θ : Type} {Lq : ℕ} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfig Hdr PB Θ R)
    (G : QB Lq → Dig) (stmt : ClsStmt Hdr) (s : NativeWiring.NativeSample)
    (h : InstalledSampleOk (cfg.runDataAt (liftH G) stmt) (dT0 cfg G) s) : dT0S cfg G stmt = dT0 cfg G := by
  unfold InstalledSampleOk at h
  exact Option.some.inj ((runDataAt_transcript cfg G stmt).symm.trans h.2.2.2.2.2.2.2.1)

/-! ## Non-vacuity -/

/-- The row / IO-lane pins are satisfiable together. -/
theorem pins_shape_inst : ∃ inRow ioIn ioOut outRow : ℕ,
    (inRow = 32 ∧ ioIn = 34 ∨ inRow = 34 ∧ ioIn = 32) ∧ (ioOut = 32 ∧ ioIn = 34 ∨ ioOut = 34 ∧ ioIn = 32) ∧
      (ioOut = 32 ∧ outRow = 34 ∨ ioOut = 34 ∧ outRow = 32) :=
  ⟨32, 34, 32, 34, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- Failure fixture: equal IO-lane widths are refused by the pins. -/
theorem pins_shape_refuses : ¬ ((32 : ℕ) = 32 ∧ (32 : ℕ) = 34 ∨ (32 : ℕ) = 34 ∧ (32 : ℕ) = 32) := by decide

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ × ℕ × ℕ
  premises f := f = (32, 34, 32, 34)
  honestAccepts f := (f.1 = 32 ∧ f.2.1 = 34 ∨ f.1 = 34 ∧ f.2.1 = 32) ∧
    (f.2.2.1 = 32 ∧ f.2.1 = 34 ∨ f.2.2.1 = 34 ∧ f.2.1 = 32) ∧
    (f.2.2.1 = 32 ∧ f.2.2.2 = 34 ∨ f.2.2.1 = 34 ∧ f.2.2.2 = 32)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(32, 34, 32, 34), rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

end ZK60.Lib.SegmentRun.JHonest.SealedFreshS
