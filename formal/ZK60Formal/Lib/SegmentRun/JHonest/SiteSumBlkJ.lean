/-
J8 completeness, the squeeze-freshness premise, part 32 (item 2 of the session-48 brief, the blocks): **the block
kind-3 sites (sumcheck round points), at every block**.

A block kind-3 site `idx < 138` is slot `i = idx / 6`, round `m + idx % 6`. It reads the block's prover cursor at slot
`i` (`SiteBlkCurJ.blkCurAt`), then the generic tail `SiteSumJ.scSiteAt` with the block's slot data (`blkSD`, the
native slot data `SiteBlkCurJ.blkD`, owned on the selected slot) and the history at the block's `(β, γ, α)`
(`BlkSitesRJ.blkBgaR`).
* **`pairE_blkC3`**: the extractor's pair is a map of the state-level body `blkC3At` (the extractor's block
  parameters and slot data are normalized by `dsimp` through `QLBlock.bvR_P`; no `rfl` across two hashes);
* the anchor `blkC3F` (the cursor, then `SiteSumJ.scSiteOC`); **`blkC3SiteOk`**: every block kind-3 site has a model
  meeting `SiteOkS` (padding indices `≥ 138` through `SiteNoneJ`); the anchor's budget fits the cursor budget at the
  next slot (`blkCurB_step3`); bad set `{0, 1}` (no oracle).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): every block kind-3 index below `138` names a slot `< 23` and a round
offset `< 6`; failure control: index `138` names slot `23` (no slot).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteSumIOJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteBlkCurJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SiteSumBlkJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run obind_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (bvR_P)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (loopB jStPB)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR algorithmsR)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (dSampleS_eq)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh (badDigs)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc oC disc_obind)
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE)
open ZK60.Lib.SegmentRun.JHonest.SiteAtJ
open ZK60.Lib.SegmentRun.JHonest.SiteInSlotJ (loopB_snoc)
open ZK60.Lib.SegmentRun.JHonest.SiteHeadsJ (block_mem)
open ZK60.Lib.SegmentRun.JHonest.SiteBlkCurJ (blkD blkCurAt blkSlotCurR_eq blkCurS blkCurS_run blkCurS_key
  disc_blkCurS blkCurB blkCurOC_bounded blkCurB_le)
open ZK60.Lib.SegmentRun.JHonest.SiteSumJ (scSiteAt scSiteOC scSiteOC_run scSiteOC_bounded disc_scSiteOC
  scSiteOC_key pairE_unitDeg)
open ZK60.Lib.SegmentRun.JHonest.SiteSumIOJ (map_deg)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The slot data and the state-level body -/

/-- Block `k`'s slot data the kind-3 extractor uses at slot `i` after the cursor `cur` (owned on the selected
slot). -/
noncomputable def blkSD (C : NativeConfig) (s : NativeSample) (k : Fin blocks) (i : ℕ) (cur : SlotCursor) :
    SlotData (atLog (C.middle k) (C.middle k).endpointLogN) :=
  match selected k.val i with
  | none => blkD C s k i Fp2.zero
  | some lane => OwnedSlot.ownSlotData _ (blkD C s k i) lane (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
      { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
        c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 }

/-- **Block `k`'s kind-3 site at slot `i`, round offset `j`, at the state.** -/
noncomputable def blkC3At (P : ShieldInstance) (s : NativeSample) (k : Fin blocks) (st : WireRun.RunState Committed)
    (i j : ℕ) : Option Tr :=
  (blkCurAt P s k st i).bind fun cur =>
    scSiteAt P.H (atLog ((shieldConfigR lrV2 P).middle k) ((shieldConfigR lrV2 P).middle k).endpointLogN)
      (blkSD (shieldConfigR lrV2 P) s k i cur) i
      (histOf (BlkSitesRJ.blkBgaR lrV2 P s k st).1 (BlkSitesRJ.blkBgaR lrV2 P s k st).2.1
        (BlkSitesRJ.blkBgaR lrV2 P s k st).2.2 cur.recs) cur.acc cur.tr
      ((slotShape (atLog ((shieldConfigR lrV2 P).middle k) ((shieldConfigR lrV2 P).middle k).endpointLogN) i).1 + j)

/-- **The kind-3 block site's pair** is a map of the state-level body. -/
theorem pairE_blkC3 (P : ShieldInstance) (t0 : Tr) (k : Fin blocks) (idx : Fin (cursorSiteCounts (.block k) 3))
    (hi : idx.val / 6 < 23) (s : NativeSample) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 (.block k) 3 idx) s
      = ((traceStateAtRC lrV2 P s t0 (.block k)).bind fun st => blkC3At P s k st (idx.val / 6) (idx.val % 6)).map
        fun tr => (tr, badDigs ({0, 1} : Finset shdP_K)) := by
  have hc : BlkAlphaSiteJ.alphaSlot (.block k) 3 idx.val = none := rfl
  show pairE (BlkSitesRJ.blkSiteAR lrV2 P t0 k 3 idx) s = _
  unfold BlkSitesRJ.blkSiteAR
  rw [hc]
  show pairE (InstalledCover28Base.unitDegExtractor _) s = _
  rw [pairE_unitDeg]
  dsimp only
  rw [dif_pos hi, blkSlotCurR_eq]
  cases traceStateAtRC lrV2 P s t0 (.block k) with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    unfold blkC3At
    cases blkCurAt P s k st (idx.val / 6) with
    | none => rfl
    | some c =>
      simp only [Option.bind_some]
      unfold cfgAlgsRC scSiteAt blkSD blkD
      dsimp only [LeafRuleRun.algorithmsR, bvR_P]
      rfl

/-- **A kind-3 block anchor fits the cursor budget at the next slot.** -/
theorem blkCurB_step3 (C : NativeConfig) (k : Fin blocks) (i : ℕ) :
    blkCurB C k i + jStPB (atLog (C.middle k) (C.middle k).endpointLogN) i ≤ blkCurB C k (i + 1) := by
  have h1 := loopB_snoc (C.middle k) (fun _ => (C.middle k).endpointLogN) i 0
  rw [Nat.zero_add] at h1
  unfold blkCurB
  omega

/-! ## 2. The sites at S -/

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- Block `k`'s kind-3 anchor at slot `i`, round offset `j`: the cursor, then the tail. -/
noncomputable def blkC3F (k : Fin blocks) (i j : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig)
    (st : WireRun.RunState Committed) : OC (QB Lq) Dig (Option (Tr × Unit)) :=
  obind (blkCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv k i cs x st) fun a =>
    scSiteOC (atLog ((shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).middle k)
        ((shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).middle k).endpointLogN)
      (blkSD (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
        (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv (jInstallFullSaltedDrawsS dBase cs))
        k i a.1) i (histOf a.2.1 a.2.2.1 a.2.2.2 a.1.recs) a.1.acc a.1.tr
      ((slotShape (atLog ((shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).middle k)
        ((shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).middle k).endpointLogN) i).1 + j)

theorem blkC3_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks)
    (idx : Fin (cursorSiteCounts (.block k) 3)) (hi : idx.val / 6 < 23) :
    (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
        (blkC3F Lq R hR hWeights hIn hOut cfg dBase tok v hv k (idx.val / 6) (idx.val % 6))
        (fun _ => some 0) (fun _ _ => badDigs ({0, 1} : Finset shdP_K)) cs (.block k)).run G
      = pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) (.block k) 3 idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  rw [siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ _ _ G cs (.block k) (block_mem k),
    pairE_blkC3 _ _ k idx hi]
  unfold blkC3F
  simp only [obind_run, blkCurS_run, scSiteOC_run]
  cases traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) (.block k) with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    unfold blkC3At
    cases blkCurAt (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) k st (idx.val / 6) with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.bind_some]
      rw [map_deg, dSampleS_eq]
      rfl

/-- **Each kind-3 block site has a model meeting `SiteOkS`**, at every block (public pins: the domain pin and
`cfg.key.isSome`). -/
theorem blkC3SiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true) (k : Fin blocks)
    (idx : Fin (cursorSiteCounts (.block k) 3)) :
    ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv
      (.block k) 3 idx M := by
  by_cases h138 : idx.val < 138
  · have hi : idx.val / 6 < 23 := by omega
    refine ⟨_, siteOk_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
      (blkC3F Lq R hR hWeights hIn hOut cfg dBase tok v hv k (idx.val / 6) (idx.val % 6))
      (fun _ => some 0) (fun _ _ => badDigs ({0, 1} : Finset shdP_K)) hd hks (.block k) 3 idx (block_mem k)
      (fun cs G => blkC3_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs k idx hi) (e := 0)
      (fun cs G st _ => ?_) (fun cs G st t y h => ?_) (bF := 9368081) (bS := 0) (fun cs x st => ?_)
      (by norm_num) (fun _ j hj => by cases hj; exact le_rfl) (by norm_num)⟩
    · unfold blkC3F
      exact disc_obind (disc_blkCurS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd G k _ cs _ st)
        fun a _ => disc_scSiteOC G cfg.key (le_trans (by norm_num) hL20) _ _ _ _ _ _ _
    · unfold blkC3F at h
      rw [obind_run] at h
      obtain ⟨a, ha, h2⟩ := Option.bind_eq_some_iff.mp h
      exact (scSiteOC_key G _ _ _ _ _ _ _ t y h2).trans
        (blkCurS_key Lq R hR hWeights hIn hOut cfg dBase tok v hv G k _ cs _ st a ha)
    · have hA : (blkCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv k (idx.val / 6) cs x st).Bounded
          (blkCurB (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))) k (idx.val / 6)) := by
        unfold blkCurS
        exact blkCurOC_bounded _ _ k _ st _
      have h2 := blkCurB_le (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)) k (idx.val / 6 + 1) (by omega)
      unfold blkC3F
      exact OC.Bounded.mono (obind_bounded hA fun a => scSiteOC_bounded _ _ _ _ _ _ _)
        (le_trans (blkCurB_step3 _ k _) h2)
  · exact SiteNoneJ.noneSiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv (.block k) 3 idx
      (Or.inl ⟨rfl, by omega⟩)

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a round-offset stride; premise: it is the block's `6`; conclusion: every block kind-3 index
below `138` names a slot `< 23` and an offset `< 6`; failure control: index `138` names slot `23` (no slot). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 6
  honestAccepts n := (∀ i < 138, i / n < 23 ∧ i % n < 6) ∧ ¬ (138 / n < 23)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(6 : ℕ), rfl, fun i hi => ⟨by omega, by omega⟩, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.SiteSumBlkJ
