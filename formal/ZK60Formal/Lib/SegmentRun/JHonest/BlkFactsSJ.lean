/-
Order b3 of the J8 lane record: **the block witness facts at rule `lr` hold at S** (`BlkOkRJ.BlkFactsR` at S's ACTUAL
objects `dInstS`, `dSampleS`, `lrV2`, every start transcript, no premise beyond the run shape).

* `commitAR_totalR`, `commitHR_total_of_wordsR`: the leaf-rule block A / H commitments are total on words of the
  installed lengths (twins of `CommitTotal.commitA_total` / `commitH_total_of_words`, through
  `CensusReadyRJ.commitRowsWithR_totalJ`; the leaf enters only the column leaves);
* `blockSources_commitR` (twin of `BlockCommitJ.blockSources_commit`): both leaf-rule block sources commit for a block
  sample whose words pack and whose pads / first-rung U words have the installed lengths and canonical words;
* `dSampleS_blockCommitR`, `dSampleS_blkTowerCoins`: at S's sample (pads from `SampleSJ.blockPadsOk_S`, packing by
  `jPack_canonical_block`, the U words and tower coins from the salted coins);
* **`blkFactsR_S`**: `BlkFactsR lrV2` at `dInstS` / `dSampleS`, from the above, `ClaimsRJ.towerClaimsTJR_dSampleS`
  and `HonestSampleData.fromAdmissible_honest`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every instance and empty-word sample of the installed pad lengths the
leaf-rule A commitment exists at every rule; failure control: a pad list one word short fails the length clause.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkOkRJ
import ZK60Formal.Lib.SegmentRun.JHonest.CensusReadyRJ
import ZK60Formal.Lib.SegmentRun.JHonest.SampleSJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.BlkFactsSJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.B6b.TowerExec ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestShield
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockSources (packedWords packSource shieldA shieldH)
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (all_fromBase_canon all_fromBase_c1_zero)
open ZK60.Lib.SegmentRun.JHonest.EndpointWireReadbackI (blockFirstGeometry_eq)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (commitAR commitHR commitRowsWithR commitSourceR commitRowsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (nwCommitAR nwCommitHR shieldConfigR)
open ZK60.Lib.SegmentRun.JHonest.TowerOkR (blockSourceAR blockSourceHR)
open ZK60.Lib.SegmentRun.JHonest.BlkOkRJ (BlkFactsR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

variable (lr : LeafRule)

/-! ## 1. Leaf-rule block commitments are total -/

theorem commitAR_totalR (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (data pads : List Fp) (salts : ℕ → Dig)
    (hdLen : data.length = shpAV2.rows * shpAV2.width) (hdCanon : ∀ w ∈ data, w.v < P64)
    (hpLen : pads.length = shpAV2.rows * shpAV2.pads) (hpCanon : ∀ w ∈ pads, w.v < P64) :
    ∃ c, commitAR lr H tags (TowerBackend.blockFirstGeometry key nttLog) data pads salts = some c := by
  have h3 : (data.map Fp2.fromBase ++ pads.map Fp2.fromBase ++ []).all canon = true := by
    rw [List.append_nil, List.all_append, Bool.and_eq_true]
    exact ⟨all_fromBase_canon _ hdCanon, all_fromBase_canon _ hpCanon⟩
  have h4 : (data.map Fp2.fromBase ++ pads.map Fp2.fromBase).all (fun x => x.c1 == Fp.zero) = true := by
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨all_fromBase_c1_zero _, all_fromBase_c1_zero _⟩
  have hok : ProverCommit.sourceRowsOk shpAV2 ⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, []⟩ = true := by
    unfold ProverCommit.sourceRowsOk ProverCommit.sourceRowsOkWith
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.length_map, hdLen, hpLen,
      h3, h4, or_true, and_true]
    decide
  have hga : (TowerBackend.blockFirstGeometry key nttLog).a = shpAV2 := by
    rw [blockFirstGeometry_eq]
  obtain ⟨o, ho, -, -⟩ := CensusReadyRJ.commitRowsWithR_totalJ lr H tags shpAV2 shpAV2.maskWords
    ⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, []⟩ salts hok (fun h => absurd h (by decide))
  refine ⟨⟨⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, []⟩, o⟩, ?_⟩
  unfold commitAR commitSourceR commitRowsR
  rw [hga, ho]
  rfl

theorem commitHR_total_of_wordsR (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (data pads : List Fp) (u : List Fp2) (salts : ℕ → Dig)
    (hdLen : data.length = shpHV2.rows * shpHV2.width) (hdCanon : ∀ w ∈ data, w.v < P64)
    (hpLen : pads.length = shpHV2.rows * shpHV2.pads) (hpCanon : ∀ w ∈ pads, w.v < P64)
    (huLen : u.length = (TowerBackend.blockFirstGeometry key nttLog).uWords + shpHV2.pads)
    (huCanon : ∀ x ∈ u, canon x = true) :
    ∃ c, commitHR lr H tags (TowerBackend.blockFirstGeometry key nttLog) data pads u salts = some c := by
  have hgh : (TowerBackend.blockFirstGeometry key nttLog).h = shpHV2 := by
    rw [blockFirstGeometry_eq]
  have h3 : (data.map Fp2.fromBase ++ pads.map Fp2.fromBase ++ u).all canon = true := by
    rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨all_fromBase_canon _ hdCanon, all_fromBase_canon _ hpCanon⟩, List.all_eq_true.mpr huCanon⟩
  have h4 : (data.map Fp2.fromBase ++ pads.map Fp2.fromBase).all (fun x => x.c1 == Fp.zero) = true := by
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨all_fromBase_c1_zero _, all_fromBase_c1_zero _⟩
  have hok : ProverCommit.sourceRowsOkWith (TowerBackend.blockFirstGeometry key nttLog).h
      (TowerBackend.blockFirstGeometry key nttLog).uWords
      ⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩ = true := by
    rw [hgh]
    unfold ProverCommit.sourceRowsOkWith
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.length_map, hdLen, hpLen, huLen,
      h3, h4, or_true, and_true]
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, trivial, trivial, rfl⟩,
      by decide⟩
  obtain ⟨o, ho, -, -⟩ := CensusReadyRJ.commitRowsWithR_totalJ lr H tags _ _ _ salts hok
    (EndpointWireReadbackI.blockGeom_huw key nttLog).1
  refine ⟨⟨⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩, o⟩, ?_⟩
  unfold commitHR
  dsimp only
  rw [ho]
  rfl

/-- **Both leaf-rule block sources commit** (twin of `BlockCommitJ.blockSources_commit`). -/
theorem blockSources_commitR (P : NativeWiring.ShieldInstance) (ms : NativeWiring.NativeBlockSample)
    (bga : Fp2 × Fp2 × Fp2)
    (hpa : packSource shieldA ms.a = some (packedWords ms.a))
    (hph : packSource shieldH (ms.h bga) = some (packedWords (ms.h bga)))
    (haLen : ms.aPads.length = shpAV2.rows * shpAV2.pads) (haCanon : ∀ w ∈ ms.aPads, w.v < P64)
    (hhLen : ms.hPads.length = shpHV2.rows * shpHV2.pads) (hhCanon : ∀ w ∈ ms.hPads, w.v < P64)
    (huLen : ms.firstU.length = (TowerBackend.blockFirstGeometry zeroDig 21).uWords + shpHV2.pads)
    (huCanon : ∀ x ∈ ms.firstU, canon x = true) :
    ∃ ca ch, nwCommitAR lr (shieldConfigR lr P) ms = some ca ∧ nwCommitHR lr (shieldConfigR lr P) ms bga = some ch := by
  have hA := BlockCommitJ.packSource_spec _ _ _ hpa
  have hH := BlockCommitJ.packSource_spec _ _ _ hph
  obtain ⟨ca, hca⟩ := commitAR_totalR lr P.H P.towerTags P.blockKey 21 (packedWords ms.a)
    ms.aPads ms.aSalt (hA.1.trans (by decide)) hA.2 haLen haCanon
  obtain ⟨ch, hch⟩ := commitHR_total_of_wordsR lr P.H P.towerTags P.blockKey 21
    (packedWords (ms.h bga)) ms.hPads ms.firstU ms.hSalt (hH.1.trans (by decide)) hH.2 hhLen hhCanon
    huLen huCanon
  refine ⟨ca, ch, ?_, ?_⟩
  · unfold nwCommitAR
    rw [hpa]
    exact hca
  · unfold nwCommitHR
    rw [hph]
    exact hch


/-- The admissible sample's block pads are the draws' compact pads (generic, by definition). -/
theorem fromAdmissible_pads (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
    (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)
    (k : Fin blocks) :
    ((ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d).middle k).aPads = (d.compact k).aPads ∧
      ((ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d).middle k).hPads = (d.compact k).hPads :=
  ⟨rfl, rfl⟩

/-! ## 2. At S's objects -/

section S

open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib.SegmentRun.JHonest.SampleSJ
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (TowerCoinsOk blockGeoJ)
open private idealExtWords_len' from ZK60Formal.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
open private fill_block from ZK60Formal.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- **Both leaf-rule block sources commit at S's sample**, for every rule, block and draw. -/
theorem dSampleS_blockCommitR (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks)
    (bga : Fp2 × Fp2 × Fp2) :
    ∃ ca ch, blockSourceAR lr (dInstS Lq hL20 R cfg tok v G cs)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) k = some ca ∧
      blockSourceHR lr (dInstS Lq hL20 R cfg tok v G cs)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) k bga = some ch := by
  have hStmt : (dInstS Lq hL20 R cfg tok v G cs).statement = R := cfg.hStmt₀
  have hpk := jFullL1_block_packs (dInstS Lq hL20 R cfg tok v G cs) (hStmt.symm ▸ hR) (hStmt.symm ▸ hWeights)
    (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv)
    (jInstallEpAndL2Draws (jInstallTowerSalts dBase cs.2) cs.1.1.1 cs.1.2) cs.1.1 k bga
  have hPads := blockPadsOk_S dBase cs
  have huE : ((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).middle k).firstU =
      idealExtWords (cs.1.1.2.2 k).2.2.1.1.2.1 ++ idealExtWords (cs.1.1.2.2 k).2.2.1.1.2.2 := rfl
  exact blockSources_commitR lr (dInstS Lq hL20 R cfg tok v G cs)
    ((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).middle k) bga hpk.1 hpk.2
    (by unfold dSampleS; rw [(fromAdmissible_pads _ _ _ _ _ _ _ _ k).1]; exact hPads.aLen k)
    (by unfold dSampleS; rw [(fromAdmissible_pads _ _ _ _ _ _ _ _ k).1]; exact hPads.aCanon k)
    (by unfold dSampleS; rw [(fromAdmissible_pads _ _ _ _ _ _ _ _ k).2]; exact hPads.hLen k)
    (by unfold dSampleS; rw [(fromAdmissible_pads _ _ _ _ _ _ _ _ k).2]; exact hPads.hCanon k)
    (by rw [huE, List.length_append, idealExtWords_len', idealExtWords_len']; decide)
    (huE ▸ SampledCoinsJ.allCanon_append (SampledCoinsJ.allCanon_ext _) (SampledCoinsJ.allCanon_ext _))

/-- **Every block's tower coins of S's sample are shaped.** -/
theorem dSampleS_blkTowerCoins (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) :
    TowerCoinsOk (ProverBlockTower.unionShape (blockGeoJ (dInstS Lq hL20 R cfg tok v G cs)))
      (ZK60.J.Blk.jCfgV2 (dInstS Lq hL20 R cfg tok v G cs).blockKey 21).later
      ((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).middle k).tower := by
  have hsw : ((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).middle k).tower =
      idealTowerCoins _ ((cs.1.1.2.2 k).2.2.1.2) (tB k) (cs.1.1.2.2 k).2.2.2 := rfl
  have hg : blockGeoJ (dInstS Lq hL20 R cfg tok v G cs) = TowerBackend.blockFirstGeometry zeroDig 21 := rfl
  have hl : (ZK60.J.Blk.jCfgV2 (dInstS Lq hL20 R cfg tok v G cs).blockKey 21).later =
      (ZK60.J.Blk.jCfgV2 zeroDig 21).later := rfl
  rw [hsw, hg, hl]
  refine SampledCoinsJ.towerCoinsOk_ideal _ _ _ _ _ _ ?_ (by decide) (by decide) ?_ (by decide) (by decide) ?_
    (by decide) (by decide) (by decide)
  · rw [fill_block]; decide
  · rw [block_w2_fl_eq]; decide
  · rw [block_w3_fl_eq]; decide

include hR hWeights hIn hOut in
/-- **The block witness facts at rule `lrV2` HOLD at S's instance and sample**, at every start transcript. -/
theorem blkFactsR_S (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (t0 : Tr) :
    BlkFactsR lrV2 (dInstS Lq hL20 R cfg tok v G cs) t0
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  have hStmt : (dInstS Lq hL20 R cfg tok v G cs).statement = R := cfg.hStmt₀
  obtain ⟨-, -, -, -, -, -, -, mB⟩ := HonestSampleData.fromAdmissible_honest (dInstS Lq hL20 R cfg tok v G cs)
    (hStmt.symm ▸ hR) (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv)
    (jInstallFullSaltedDrawsS dBase cs)
  exact ⟨dSampleS_blkTowerCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs,
    dSampleS_blockCommitR lrV2 Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs,
    (ClaimsRJ.towerClaimsTJR_dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs t0).blkClaims, mB⟩

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a pad word list; premise: it is the installed number of zero A pad words; conclusion: at
every rule, oracle, tags, key and salts the leaf-rule A commitment of zero data of the installed length with these
pads exists, and (failure control) a pad list one word short fails the length clause. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Fp
  premises w := w = List.replicate (shpAV2.rows * shpAV2.pads) Fp.zero
  honestAccepts w := (∀ (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (salts : ℕ → Dig),
      ∃ c, commitAR lr H tags (TowerBackend.blockFirstGeometry key 21)
        (List.replicate (shpAV2.rows * shpAV2.width) Fp.zero) w salts = some c) ∧
    w.length = shpAV2.rows * shpAV2.pads ∧ (w.drop 1).length ≠ shpAV2.rows * shpAV2.pads

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ⟨fun lr H tags key salts => ?_, List.length_replicate, ?_⟩⟩
  · exact commitAR_totalR lr H tags key 21 _ _ salts List.length_replicate
      (fun w hw => by rw [List.eq_of_mem_replicate hw]; decide) List.length_replicate
      (fun w hw => by rw [List.eq_of_mem_replicate hw]; decide)
  · rw [List.length_drop, List.length_replicate]; decide

end ZK60.Lib.SegmentRun.JHonest.BlkFactsSJ
