/-
Item 5 (assembly), part 1 of the J8 lane record (FINDING 12 ruling (a)): **the 28-cursor refusal cover of the
corrected plan at any leaf rule** (twin of `SealedCoverGC.sealedCover28SpecG`).

* `siteCR lr P t0 c kind idx`: the rule-`lr` site family, cursor by cursor: IN-C `InCollRJ.inSiteCR`, block `k`
  `BlkSitesRJ.blkSiteAR`, OUT-C `OutCollRJ.outSiteCR`; `siteCR_bound_le`: every site's `boundK` is v1's per-kind
  bound `kPer gP (2^17) (2^20) kind` (same counts `cursorSiteCounts`, so the total `≤ εcTarget = 2^-40` is unchanged);
* `SealedPremisesRC lr P t0 s`: the premise bundle of the three covers; `sealedSiteFiresRC`: the reserved site
  `(c, 2, 0)` outside the bundle (as v1), or the site's extractor fires;
* **`sealedCoverRC`**: an `InstalledLocalCoverRC lr Unit P t0` on `StateReady` (the invariant `StepInv` carries:
  `StepReadyRJ.stepInv_stateReadyRC`). The census truth the OUT-C cover reads at its state comes from reachability
  (`CensusReadyRJ.censusTrue_reachableRC`, from the keyed start and `JointCoinsOk`), not from a premise;
* **`sealedPremisesRC_S`**: the bundle HOLDS at S's instance and sample (`dInstS` / `dSampleS`, at `lrV2`) at the start
  transcript `dT0R`, from the public pins `JConfigPinsS` and the run shape only.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the reserved site fires on a sample outside the bundle; failure control:
the `.done` cursor has no site of any kind.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OutCoverGCRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InCoverGCRJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkCoverRJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkFactsSJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkDetSJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SealedCoverRJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open JRunInterface (Cursor)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (StateReady)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (JointCoinsOk)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (TowerCoinsOk jointCfgJ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (planStepR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC)
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (TraceReachableRC InstalledLocalCoverRC)
open ZK60.Lib.SegmentRun.JHonest.InOpenRJ (HonestInDataR)
open ZK60.Lib.SegmentRun.JHonest.InDetSJ (HonestInDetR)
open ZK60.Lib.SegmentRun.JHonest.BlkDetSJ (HonestBlkDetR)
open ZK60.Lib.SegmentRun.JHonest.BlkOkRJ (BlkFactsR)
open ZK60.Lib.SegmentRun.JHonest.OutOpenRJ (HonestOutDataR)
open ZK60.Lib.SegmentRun.JHonest.OutDetSJ (HonestOutDetR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

variable (lr : LeafRule)

/-! ## 1. The rule-`lr` site family -/

/-- **The rule-`lr` site family**, cursor by cursor (`.done` has no site). -/
noncomputable def siteCR (P : NativeWiring.ShieldInstance) (t0 : Tr) (c : Cursor) (kind : Fin 7)
    (idx : Fin (cursorSiteCounts c kind)) : SiteExtractor :=
  match c, idx with
  | .inC, idx => InCollRJ.inSiteCR lr P t0 kind idx
  | .block k, idx => BlkSitesRJ.blkSiteAR lr P t0 k kind idx
  | .outC, idx => OutCollRJ.outSiteCR lr P t0 kind idx
  | .done, idx => absurd idx.isLt (by simp [cursorSiteCounts])

/-- **Same per-kind bounds as v1's family.** -/
theorem siteCR_bound_le (P : NativeWiring.ShieldInstance) (t0 : Tr) (c : Cursor) (kind : Fin 7)
    (idx : Fin (cursorSiteCounts c kind)) :
    (siteCR lr P t0 c kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  cases c with
  | inC => exact InCollRJ.inSiteCR_bound_le lr P t0 kind idx
  | block k => exact BlkSitesRJ.blkSiteAR_bound_le lr P t0 k kind idx
  | outC => exact OutCollRJ.outSiteCR_bound_le lr P t0 kind idx
  | done => exact absurd idx.isLt (by simp [cursorSiteCounts])

/-! ## 2. The premise bundle and the cover -/

/-- **The premise bundle of the three rule-`lr` covers** at `(P, t0, s)`. -/
def SealedPremisesRC (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop :=
  ShieldInstanceOk P ∧ t0.key.isSome = true ∧ HonestInDataR lr P s ∧ HonestInDetR lr P t0 s ∧
    HonestBlkDetR lr P t0 s ∧ BlkFactsR lr P t0 s ∧ HonestOutDataR lr P s ∧ HonestOutDetR lr P t0 s ∧
    JointCoinsOk s ∧ TowerCoinsOk (jointCfgJ P).geo.src (jointCfgJ P).geo.later s.joint.switch

/-- Site firing predicate: the reserved site `(c, 2, 0)` outside the bundle, or the site's extractor fires. -/
noncomputable def sealedSiteFiresRC (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample) : Prop :=
  (c ≠ .done ∧ kind.val = 2 ∧ idx.val = 0 ∧ ¬ SealedPremisesRC lr P t0 s) ∨
    extractorFires P (siteCR lr P t0 c kind idx) s

/-- **A refusing step of the corrected plan at a ready, reachable state fires a site.** -/
theorem sealedRC_fires (P : NativeWiring.ShieldInstance) (t0 : Tr) (c : Cursor) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (hc : c ≠ .done)
    (hr : StateReady s.prepared s.unusedJoint t0 c st) (htr : TraceReachableRC lr P s t0 c st)
    (hstep : planStepR lr (shieldPlanRC lr P) c s st = .error ()) :
    ∃ kind idx, sealedSiteFiresRC lr P t0 c kind idx s := by
  by_cases hOk : SealedPremisesRC lr P t0 s
  · obtain ⟨hPOk, hKey, hInD, hInDet, hBlkDet, hBlkF, hOutD, hOutDet, hJC, hCoins⟩ := hOk
    cases c with
    | done => exact absurd rfl hc
    | inC =>
      obtain ⟨kind, idx, hfire⟩ := InCoverGCRJ.inc_cover_of_detOkR lr P t0 s st hr htr hPOk hInD hInDet hstep
      exact ⟨kind, idx, Or.inr hfire⟩
    | block k =>
      obtain ⟨kind, idx, hfire⟩ :=
        BlkCoverRJ.blk_cover_of_detOkR lr P hPOk.hR t0 k s st hr htr hBlkDet hBlkF hstep
      exact ⟨kind, idx, Or.inr hfire⟩
    | outC =>
      obtain ⟨kind, idx, hfire⟩ := OutCoverGCRJ.outc_cover_of_detOkR lr P t0 s st hr htr hOutD hOutDet hJC
        (CensusReadyRJ.censusTrue_reachableRC lr P s t0 hKey hJC .outC st htr) hCoins hstep
      exact ⟨kind, idx, Or.inr hfire⟩
  · refine ⟨⟨2, by decide⟩, ⟨0, ?_⟩, Or.inl ⟨hc, rfl, rfl, hOk⟩⟩
    cases c with
    | done => exact absurd rfl hc
    | inC => decide
    | block k => simp [cursorSiteCounts]
    | outC => decide

/-- **The 28-cursor cover of the corrected plan** on `StateReady`. -/
noncomputable def sealedCoverRC (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    InstalledLocalCoverRC lr Unit P t0 (fun s c st => StateReady s.prepared s.unusedJoint t0 c st) where
  eventsOf c := cursorEventsOf c (sealedSiteFiresRC lr P t0 c)
  coverOf c s st hne hr htr hstep := by
    obtain ⟨kind, idx, hf⟩ := sealedRC_fires lr P t0 c s st hne hr htr hstep
    refine ⟨⟨sealedSiteFiresRC lr P t0 c kind idx, j8SiteTerm kind⟩, ?_, hf⟩
    unfold cursorEventsOf
    rw [List.mem_flatMap]
    refine ⟨kind, List.mem_finRange kind, ?_⟩
    rw [List.mem_map]
    exact ⟨idx, List.mem_finRange idx, rfl⟩

/-! ## 3. The bundle holds at S -/

section S

open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib.SegmentRun.JHonest.SampleSJ

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **The premise bundle HOLDS at S's instance, start transcript and sample** (at `lrV2`), from the public pins and
the run shape only. -/
theorem sealedPremisesRC_S (hPins : JConfigPinsS R cfg) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    SealedPremisesRC lrV2 (dInstS Lq hL20 R cfg tok v G cs) (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs))
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) :=
  ⟨shieldInstanceOk_SS Lq hL20 R hR hWeights hIn hOut cfg hPins tok v G cs,
    by rw [dT0R_key]; exact hPins.keySome,
    InOpenRJ.honestInDataR_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs,
    InDetSJ.honestInDetR_S Lq hL20 R hR hWeights hIn hOut cfg dBase hPins tok v hv G cs _,
    BlkDetSJ.honestBlkDetR_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs _,
    BlkFactsSJ.blkFactsR_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs _,
    OutOpenRJ.honestOutDataR_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs,
    OutDetSJ.honestOutDetR_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs _,
    dSampleS_jointCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs,
    OutAttachRJ.dSampleS_jointTowerCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs⟩

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a cursor; premise: it is OUT-C; conclusion: at every rule, instance, start and sample outside
the bundle the reserved site `(c, 2, 0)` fires, and (failure control) the `.done` cursor has no site of any kind. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Cursor
  premises c := c = .outC
  honestAccepts c := (∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
      (h2 : 0 < cursorSiteCounts c ⟨2, by decide⟩), ¬ SealedPremisesRC lr P t0 s →
      c ≠ .done → sealedSiteFiresRC lr P t0 c ⟨2, by decide⟩ ⟨0, h2⟩ s) ∧
    ∀ kind : Fin 7, cursorSiteCounts .done kind = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨.outC, rfl, fun _ _ _ _ _ hn hc => Or.inl ⟨hc, rfl, rfl, hn⟩, fun _ => rfl⟩

end ZK60.Lib.SegmentRun.JHonest.SealedCoverRJ
