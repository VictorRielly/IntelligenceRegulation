/-
The block-source commitment field of `HonestTowerFacts.TowerFactsJ` (`blkCommit`, item 2 of the J8 lane record),
derived from the sampler at the deployed sample.

Both block sources of every block commit at every draw `bga`:
* the A / H source words pack (`IdealFullTowerDrawsBridge.jFullL1_block_packs`: the data are the witness tables'
  words, the mask pairs and unused fillers are sampled, canonical), and a successful pack has the layout's capacity and
  canonical words (`packSource_spec`);
* the first-rung U words are sampled (`idealExtWords`, canonical, of the installed length);
* the source pads are the base draws' (`(dBase.compact k).aPads` / `hPads`): a public fact, `BlockPadsOk dBase`, of the
  same kind as `HonestSampleData.BasePadsOk` (the config export pins it with the joint pads);
* then `CommitTotal.commitA_total` / `commitH_total_of_words` commit.

`dSample_blockCommit` gives both commitments; `blkCommit_of` is the `TowerFactsJ.blkCommit` field at any start
transcript.

Non-vacuity: `BlockPadsOk` is inhabited by zero pads of the installed length (`blockPadsOk_replicate`); failure fixture:
an empty pad list is refused.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SampledCoinsJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlockCommitJ

open ZK60 ZK60.B6b ZK60.Circuit ZK60.Exec ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.ProtocolClassify
open JRunInterface
open ZK60.B6b.TowerExec (canon)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK
open ZK60.Lib.SegmentRun.JHonest.HonestTowerFacts
open ZK60.Lib.SegmentRun.JHonest.SampledCoinsJ
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout SourceWords packedWords packSource shieldA shieldH)
open private commitA commitH from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring
open private idealExtWords_len' from ZK60Formal.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge

/-! ## 1. A successful pack -/

/-- **A successful pack has the layout's capacity and canonical words.** -/
theorem packSource_spec (g : SourceLayout) (v : SourceWords) (data : List Fp) (h : packSource g v = some data) :
    data.length = g.capacity ∧ ∀ w ∈ data, w.v < P64 := by
  unfold packSource at h
  by_cases h1 : 0 < g.legacyLog ∧ g.legacyLog < 64 ∧ 0 < g.packedLog ∧ g.packedLog < 64 ∧
      0 < g.dataRows ∧ v.data.length = g.messageWords ∧ v.pairs.length = g.count ∧
      v.unused.length = g.capacity - g.used
  · simp [h1, guard] at h
    split at h
    · rename_i hc
      have hd : packedWords v = data := by simpa using h
      subst hd
      exact ⟨hc.1, hc.2⟩
    · simp at h
  · simp [h1, guard] at h

/-! ## 2. The public block-pad fact -/

/-- **Public fact on the base draws**: every block's A and H source pads (kept by the deployed installer from `dBase`)
have the installed length and canonical words. -/
structure BlockPadsOk (dBase : ShieldSample.Draws) : Prop where
  aLen : ∀ k : Fin blocks, (dBase.compact k).aPads.length = shpAV2.rows * shpAV2.pads
  aCanon : ∀ k : Fin blocks, ∀ w ∈ (dBase.compact k).aPads, w.v < P64
  hLen : ∀ k : Fin blocks, (dBase.compact k).hPads.length = shpHV2.rows * shpHV2.pads
  hCanon : ∀ k : Fin blocks, ∀ w ∈ (dBase.compact k).hPads, w.v < P64

/-- **Both block sources commit** for any block sample whose A / H words pack, whose pads and first-rung U words have
the installed lengths and canonical words. -/
theorem blockSources_commit (P : NativeWiring.ShieldInstance) (ms : NativeWiring.NativeBlockSample)
    (bga : Fp2 × Fp2 × Fp2)
    (hpa : packSource shieldA ms.a = some (packedWords ms.a))
    (hph : packSource shieldH (ms.h bga) = some (packedWords (ms.h bga)))
    (haLen : ms.aPads.length = shpAV2.rows * shpAV2.pads) (haCanon : ∀ w ∈ ms.aPads, w.v < P64)
    (hhLen : ms.hPads.length = shpHV2.rows * shpHV2.pads) (hhCanon : ∀ w ∈ ms.hPads, w.v < P64)
    (huLen : ms.firstU.length = (TowerBackend.blockFirstGeometry zeroDig 21).uWords + shpHV2.pads)
    (huCanon : ∀ x ∈ ms.firstU, canon x = true) :
    ∃ ca ch, commitA (NativeWiring.shieldConfig P) ms = some ca ∧
      commitH (NativeWiring.shieldConfig P) ms bga = some ch := by
  have hA := packSource_spec _ _ _ hpa
  have hH := packSource_spec _ _ _ hph
  obtain ⟨ca, hca, -, -⟩ := CommitTotal.commitA_total P.H P.towerTags P.blockKey 21 (packedWords ms.a)
    ms.aPads ms.aSalt (hA.1.trans (by decide)) hA.2 haLen haCanon
  obtain ⟨ch, hch, -, -⟩ := CommitTotal.commitH_total_of_words P.H P.towerTags P.blockKey 21
    (packedWords (ms.h bga)) ms.hPads ms.firstU ms.hSalt (hH.1.trans (by decide)) hH.2 hhLen hhCanon
    huLen huCanon
  refine ⟨ca, ch, ?_, ?_⟩
  · unfold commitA
    rw [hpa]
    exact hca
  · unfold commitH
    rw [hph]
    exact hch

/-! ## 3. At the deployed sample -/

section Deployed

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws) {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- **Both block sources commit** at the deployed sample, for every block and every draw. -/
theorem dSample_blockCommit (hPads : BlockPadsOk dBase) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2) :
    ∃ ca ch, blockSourceA (dInst Lq hL20 cfg tok v G cs) (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
        k = some ca ∧
      blockSourceH (dInst Lq hL20 cfg tok v G cs) (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
        k bga = some ch := by
  have hStmt : (dInst Lq hL20 cfg tok v G cs).statement = R := cfg.hStmt₀
  have hpk := jFullL1_block_packs (dInst Lq hL20 cfg tok v G cs) (hStmt.symm ▸ hR) (hStmt.symm ▸ hWeights)
    (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv)
    (jInstallEpAndL2Draws (jInstallTowerSalts dBase cs.2) cs.1.1.1 cs.1.2) cs.1.1 k bga
  have huE : ((dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).middle k).firstU =
      idealExtWords (cs.1.1.2.2 k).2.2.1.1.2.1 ++ idealExtWords (cs.1.1.2.2 k).2.2.1.1.2.2 := rfl
  exact blockSources_commit (dInst Lq hL20 cfg tok v G cs)
    ((dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).middle k) bga hpk.1 hpk.2
    (hPads.aLen k) (hPads.aCanon k) (hPads.hLen k) (hPads.hCanon k)
    (by rw [huE, List.length_append, idealExtWords_len', idealExtWords_len']; decide)
    (huE ▸ allCanon_append (allCanon_ext _) (allCanon_ext _))

/-- **The `blkCommit` field of `TowerFactsJ`** at the deployed sample and any start transcript. -/
theorem blkCommit_of (hPads : BlockPadsOk dBase) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (t0 : Tr) :
    let P := dInst Lq hL20 cfg tok v G cs
    let s := dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
    ∀ (k : Fin blocks) (trIn : Tr), trIn.key = t0.key →
      let vb := (cfgAlgs P).middle k
      let ro := (cfgAlgs P).blockRoots s k
      let skim := InstalledCover28.blockCore ro.a ro.a ro.m
      let trAbs := jStageAbsC P.H P.blockDigest k.val trIn
      let bga := (jBga P.H vb skim trAbs).1
      ∃ ca ch, blockSourceA P s k = some ca ∧ blockSourceH P s k bga = some ch := by
  intro P s k trIn _
  exact dSample_blockCommit Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hPads G cs k _

end Deployed

/-! ## Non-vacuity -/

/-- Zero pads of the installed lengths satisfy `BlockPadsOk`. -/
theorem blockPadsOk_replicate (d : ShieldSample.Draws)
    (ha : ∀ k, (d.compact k).aPads = List.replicate (shpAV2.rows * shpAV2.pads) Fp.zero)
    (hh : ∀ k, (d.compact k).hPads = List.replicate (shpHV2.rows * shpHV2.pads) Fp.zero) : BlockPadsOk d where
  aLen k := by rw [ha k, List.length_replicate]
  aCanon k w hw := by rw [ha k] at hw; rw [List.eq_of_mem_replicate hw]; decide
  hLen k := by rw [hh k, List.length_replicate]
  hCanon k w hw := by rw [hh k] at hw; rw [List.eq_of_mem_replicate hw]; decide

/-- Failure fixture: an empty A pad list is refused (the installed pad count is positive). -/
theorem blockPadsOk_empty (d : ShieldSample.Draws) (k : Fin blocks) (h : (d.compact k).aPads = []) :
    ¬ BlockPadsOk d := fun hp => by
  have hl := hp.aLen k
  rw [h] at hl
  exact absurd hl (by decide)

/-- Non-vacuity: the module's statement, plus the block slot schedule `(m, k, d)` as the concrete fixture
(every scheduled slot has degree `≥ 1`); failure control: past the schedule the degree is `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ × ℕ)
  premises L := L =
    [(19, 1, 4), (19, 1, 4), (7, 1, 3), (14, 1, 4), (19, 1, 3), (12, 1, 2), (12, 1, 2), (12, 1, 2), (10, 2, 3),
    (10, 2, 3), (12, 1, 2), (12, 1, 2), (12, 1, 2), (14, 1, 2), (19, 1, 5), (19, 1, 4), (17, 1, 4), (19, 1, 4),
    (21, 1, 5), (14, 1, 3), (14, 1, 2), (19, 1, 2), (19, 1, 2)]
  honestAccepts L := (0 < shpAV2.rows * shpAV2.pads ∧ 0 < shpHV2.rows * shpHV2.pads) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨⟨(by decide), (by decide)⟩, ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.BlockCommitJ
