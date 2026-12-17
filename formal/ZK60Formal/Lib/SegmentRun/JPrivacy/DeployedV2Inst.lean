/-
Deployed Profile J v2 configuration instance (`JDeployedConfigS`) at the exported Rust constants (`JDeployedConstsJ`)
and pinned v2 keys (`DeployedV2Keys`), proving non-vacuity of the configuration parameter shared by the soundness (SU),
completeness (S), and zero-knowledge (S) theorems.

* `jV2Keys_match_export`: every one of the 40 32-byte keys in `DeployedV2Keys` matches its exported byte list in
  `JDeployedConstsJ` (proved by `decide`);
* `jBaseEntry`, `jPublicRunData`, `jDeployedHdrW`, `jShieldInstance`, `jLocalReadyAt`, **`jDeployedConfigS`**:
  a concrete `JDeployedConfigS Unit Dig Unit R` for any run statement `R : ClassifyRunPublicP shieldS0`, carrying every
  exported J v2 constant (`jRunDomainBytes`, `jV2StageTranscript`, `jV2StageTag`, `jV2TowerTags`,
  `jV1OpeningTranscript`, `jJointOpeningTranscript`, `(inRow, ioIn, ioOut, outRow) = (128, 130, 128, 130)`,
  `embFoldL R.inp`, the 26 exported block digests, the exported `EntryFlags`, the exported `ClsHdrW` words, and a
  non-vacuous `LocalReadyR` with `ready := fun _ _ => True`);
* `jDeployedConfigS_hkeys`, `jDeployedConfigS_keySep`, `jDeployedConfigS_dom`, `jDeployedConfigS_hdr`,
  `jDeployedConfigS_entryFlags`, `jDeployedConfigS_rowPins`, `jDeployedConfigS_runDataPins`,
  `jDeployedConfigS_embFold`: every pin required by the soundness, completeness, and privacy theorems holds on
  `jDeployedConfigS R`;
* `jZeroRun` and **`jDeployedConfigS_inhabited`**: a concrete valid run statement satisfying `ShieldU1Run`, `Valid`,
  and `inp.V = 131072` together with its deployed `JDeployedConfigS` inhabitant;
* `jDeployedConfigS_pOC_refuse` / `jDeployedConfigS_pOC_bounded`: exercises `QLTop.pOC`, `QLTop.pOC_run`, and
  `QLTopB.pOC_bounded` on `jDeployedConfigS jZeroRun`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): pairs the genuine `jDeployedConfigS jZeroRun` fixture (all pins hold,
`pOC` runs and satisfies `jZKShape.qp`) with genuine failure controls (`stageOk 0 zeroDig = false`, legacy tag fails
`KeySep`, and a cap one query below `pOC`'s exact `247,816,682` fails).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTopB
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedConstsJ
import ZK60Formal.Lib.SegmentRun.JHonest.EmittedRunTrace
import ZK60Formal.RunStgShieldEmbFold
import ZK60Formal.HonestShieldZKVis

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.J ZK60.J.Run
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify (embFoldL ClsHdrW ClsStmt)
open ZK60.HonestShield (KeySep)
open ZK60.Lib (ErrTerm NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun (RefusalEvent)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicRunData Layout)
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace (EntryFlags)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (LocalReadyR planStepR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (pOC pOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (tailBConst total_const_eq pOC_bounded)

/-! ## 1. Digest helpers and key-export consistency -/

/-- Convert a byte list of length 32 to a `Dig`, falling back to `zeroDig` otherwise. -/
def digOfBytes (bs : List UInt8) : Dig :=
  if h : bs.length = 32 then ⟨bs, h⟩ else zeroDig

theorem digOfBytes_toList {bs : List UInt8} (h : bs.length = 32) : (digOfBytes bs).toList = bs := by
  simp [digOfBytes, h]

/-- **All 40 32-byte keys in `DeployedV2Keys` match their exported byte lists in `JDeployedConstsJ`.** -/
theorem jV2Keys_match_export :
    jV2StageTranscript.toList = jRunKeyBytes
      ∧ jV2StageTranscript.toList = jStageTranscriptKeyBytes
      ∧ jV2StageColumn.toList = jStageColumnKeyBytes
      ∧ jV2StageLeaf.toList = jStageLeafKeyBytes
      ∧ jV2StageNode.toList = jStageNodeKeyBytes
      ∧ jV1OpeningTranscript.toList = jBlockKeyBytes
      ∧ jV1OpeningColumn.toList = jBlockOpeningColumnKeyBytes
      ∧ jV1OpeningLeaf.toList = jBlockOpeningLeafKeyBytes
      ∧ jV1OpeningNode.toList = jBlockOpeningNodeKeyBytes
      ∧ jJointOpeningTranscript.toList = jJointKeyBytes
      ∧ jJointOpeningColumn.toList = jJointOpeningColumnKeyBytes
      ∧ jJointOpeningLeaf.toList = jJointOpeningLeafKeyBytes
      ∧ jJointOpeningNode.toList = jJointOpeningNodeKeyBytes
      ∧ jV2Role_aTranscript.toList = jTowerRole_a_TranscriptKeyBytes
      ∧ jV2Role_aColumn.toList = jTowerRole_a_ColumnKeyBytes
      ∧ jV2Role_aLeaf.toList = jTowerRole_a_LeafKeyBytes
      ∧ jV2Role_aNode.toList = jTowerRole_a_NodeKeyBytes
      ∧ jV2Role_hTranscript.toList = jTowerRole_h_TranscriptKeyBytes
      ∧ jV2Role_hColumn.toList = jTowerRole_h_ColumnKeyBytes
      ∧ jV2Role_hLeaf.toList = jTowerRole_h_LeafKeyBytes
      ∧ jV2Role_hNode.toList = jTowerRole_h_NodeKeyBytes
      ∧ jV2Role_jointTranscript.toList = jTowerRole_joint_TranscriptKeyBytes
      ∧ jV2Role_jointColumn.toList = jTowerRole_joint_ColumnKeyBytes
      ∧ jV2Role_jointLeaf.toList = jTowerRole_joint_LeafKeyBytes
      ∧ jV2Role_jointNode.toList = jTowerRole_joint_NodeKeyBytes
      ∧ jV2Role_w2Transcript.toList = jTowerRole_w2_TranscriptKeyBytes
      ∧ jV2Role_w2Column.toList = jTowerRole_w2_ColumnKeyBytes
      ∧ jV2Role_w2Leaf.toList = jTowerRole_w2_LeafKeyBytes
      ∧ jV2Role_w2Node.toList = jTowerRole_w2_NodeKeyBytes
      ∧ jV2Role_w3Transcript.toList = jTowerRole_w3_TranscriptKeyBytes
      ∧ jV2Role_w3Column.toList = jTowerRole_w3_ColumnKeyBytes
      ∧ jV2Role_w3Leaf.toList = jTowerRole_w3_LeafKeyBytes
      ∧ jV2Role_w3Node.toList = jTowerRole_w3_NodeKeyBytes
      ∧ jV2Role_w4Transcript.toList = jTowerRole_w4_TranscriptKeyBytes
      ∧ jV2Role_w4Column.toList = jTowerRole_w4_ColumnKeyBytes
      ∧ jV2Role_w4Leaf.toList = jTowerRole_w4_LeafKeyBytes
      ∧ jV2Role_w4Node.toList = jTowerRole_w4_NodeKeyBytes
      ∧ jV2Role_baseMaskTranscript.toList = jTowerRole_baseMask_TranscriptKeyBytes
      ∧ jV2Role_baseMaskColumn.toList = jTowerRole_baseMask_ColumnKeyBytes
      ∧ jV2Role_baseMaskLeaf.toList = jTowerRole_baseMask_LeafKeyBytes
      ∧ jV2Role_baseMaskNode.toList = jTowerRole_baseMask_NodeKeyBytes := by
  decide

/-! ## 2. Exported Profile J v2 configuration instance (`JDeployedConfigS`) -/

/-- The `k`-th deployed block statement digest from `JDeployedConstsJ`. -/
def jP0BlockDigestAt (k : ℕ) : Dig :=
  digOfBytes (jP0BlockDigestsBytes.getD k [])

/-- The `k`-th deployed `R₀.load` block digest from `JDeployedConstsJ`. -/
def jR0BlockLoadDigestAt (k : ℕ) : Dig :=
  digOfBytes (jR0BlockLoadDigestsBytes.getD k [])

theorem jR0BlockLoad_eq_jP0Block : ∀ k : Fin blocks, jR0BlockLoadDigestAt k.val = jP0BlockDigestAt k.val := by
  decide

theorem jP0BlockDigestAt_zero_ne_zero : jP0BlockDigestAt 0 ≠ zeroDig := by
  decide

/-- The deployed run entry built from the exported `JDeployedConstsJ` flags. -/
def jBaseEntry : Entry (Layout Dig) where
  rulingsBuilt := jEntryRulingsBuilt
  tierOk := jEntryTierOk
  floorBits := jEntryFloorBits
  minBits := jEntryMinBits
  blockCount := jEntryBlockCount
  fitsNtt := jEntryFitsNtt
  tablesOk := jEntryTablesOk
  legacyStack := jEntryLegacyStack
  transcript := none
  isJoint := jEntryIsJoint

/-- The deployed `PublicRunData Dig` built from `JDeployedConstsJ`. -/
def jPublicRunData : PublicRunData Dig where
  entry := jBaseEntry
  load k := if k < blocks then some (jR0BlockLoadDigestAt k) else none
  passed k := jR0BlockPassed.getD k false
  stageOk k d := decide (k < blocks ∧ d = jP0BlockDigestAt k)
  layoutOk k := jR0BlockLayoutOk.getD k false
  inputLayoutOk := jR0InputLayoutOk
  outputLayoutOk := jR0OutputLayoutOk

/-- The deployed header words (`ClsHdrW`) built from `JDeployedConstsJ`. -/
def jDeployedHdrW : ClsHdrW where
  shape := jHdrShapeBytes
  inDig := digOfBytes jHdrInDigBytes
  pubSt := digOfBytes jHdrPubStBytes
  params := jHdrParamsBytes
  calib := digOfBytes jHdrCalibBytes
  sched := digOfBytes jHdrSchedBytes
  chunk := jHdrChunkBytes

/-- The deployed `ShieldInstance` for any run statement `R : ClassifyRunPublicP shieldS0`. -/
def jShieldInstance (R : ClassifyRunPublicP shieldS0) : NativeWiring.ShieldInstance where
  statement := R
  embeddingDigest := digOfBytes jP0EmbeddingDigestBytes
  embeddingFold := embFoldL R.inp
  weightsDigest := digOfBytes jP0WeightsDigestBytes
  inRow := jP0InRow
  outRow := jP0OutRow
  verdict := 0
  ioIn := jP0IoIn
  ioOut := jP0IoOut
  checkOpening := fun _ _ _ _ => .ok ()
  H := fun _ => zeroDig
  stageTag := jV2StageTag
  towerTags := jV2TowerTags
  blockKey := jV1OpeningTranscript
  jointKey := jJointOpeningTranscript
  tokenRoot := zeroDig
  statementDigest := fun b => b
  blockDigest := jP0BlockDigestAt

/-- Non-vacuous local readiness cover (`ready := fun _ _ => True`) for `shieldPlanRC lrV2`. -/
def jLocalReadyAt (R : ClassifyRunPublicP shieldS0) (H : HIn → Dig) (s : ClsStmt Unit) (c : JRunInterface.Cursor) :
    LocalReadyR lrV2 Unit
      (shieldPlanRC lrV2 { jShieldInstance R with H := H, verdict := s.verdict, tokenRoot := s.inRoot }) c where
  ready _ _ := True
  events :=
    [⟨fun ω => ∃ st, planStepR lrV2
        (shieldPlanRC lrV2 { jShieldInstance R with H := H, verdict := s.verdict, tokenRoot := s.inRoot }) c ω st
        = .error (),
      ⟨"planStepR refused", fun _ => 1⟩⟩]
  cover _ st _ herr := ⟨_, List.mem_singleton_self _, st, herr⟩

/-- **Concrete `JDeployedConfigS` at J v2's deployed constants** for any run statement `R`. -/
def jDeployedConfigS (R : ClassifyRunPublicP shieldS0) : JDeployedConfigS Unit Dig Unit R where
  P₀ := jShieldInstance R
  R₀ := jPublicRunData
  hStmt₀ := rfl
  baseEntry := jBaseEntry
  domain := jRunDomainBytes
  key := some jV2StageTranscript
  hw _ := jDeployedHdrW
  hdr := ()
  refusedStmt := ⟨(), zeroDig, 0⟩
  localReadyAt := jLocalReadyAt R
  hkeys := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Verification of all soundness, completeness, and privacy pins -/

section Pins

variable (R : ClassifyRunPublicP shieldS0)

theorem jDeployedConfigS_keySep :
    KeySep (jDeployedConfigS R).P₀.stageTag (jDeployedConfigS R).key := by
  change KeySep jV2StageTag (some jV2StageTranscript)
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem jDeployedConfigS_dom :
    (jDeployedConfigS R).domain = jRunDomainBytes
      ∧ decodeLink (startMsg (jDeployedConfigS R).domain) = none
      ∧ (startMsg (jDeployedConfigS R).domain).length = 86 := by
  refine ⟨rfl, ?_, ?_⟩
  · change decodeLink (startMsg jRunDomainBytes) = none
    decide +kernel
  · change (startMsg jRunDomainBytes).length = 86
    decide +kernel

theorem jDeployedConfigS_hdr {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (h : Unit) :
    ((jDeployedConfigS R).hw h).shape = jHdrShapeBytes
      ∧ ((jDeployedConfigS R).hw h).params = jHdrParamsBytes
      ∧ ((jDeployedConfigS R).hw h).chunk = jHdrChunkBytes
      ∧ 64 + (((jDeployedConfigS R).hw h).shape.length + ((jDeployedConfigS R).hw h).params.length
          + ((jDeployedConfigS R).hw h).chunk.length + 84) ≤ Lq := by
  have hl : jHdrShapeBytes.length = 88 ∧ jHdrParamsBytes.length = 2469 ∧ jHdrChunkBytes.length = 56 := by
    decide +kernel
  refine ⟨rfl, rfl, rfl, ?_⟩
  change 64 + (jHdrShapeBytes.length + jHdrParamsBytes.length + jHdrChunkBytes.length + 84) ≤ Lq
  omega

theorem jDeployedConfigS_entryFlags : EntryFlags (jDeployedConfigS R).baseEntry := by
  change EntryFlags jBaseEntry
  unfold EntryFlags jBaseEntry
  decide

theorem jDeployedConfigS_rowPins :
    (jDeployedConfigS R).P₀.inRow = 128
      ∧ (jDeployedConfigS R).P₀.ioIn = 130
      ∧ (jDeployedConfigS R).P₀.ioOut = 128
      ∧ (jDeployedConfigS R).P₀.outRow = 130
      ∧ (jDeployedConfigS R).P₀.inRow ≠ 32 := by
  change jP0InRow = 128 ∧ jP0IoIn = 130 ∧ jP0IoOut = 128 ∧ jP0OutRow = 130 ∧ jP0InRow ≠ 32
  decide

theorem jDeployedConfigS_runDataPins :
    (jDeployedConfigS R).key.isSome = true
      ∧ (jDeployedConfigS R).R₀.inputLayoutOk = true
      ∧ (jDeployedConfigS R).R₀.outputLayoutOk = true
      ∧ (∀ k < blocks, ∃ pub, (jDeployedConfigS R).R₀.load k = some pub ∧ (jDeployedConfigS R).R₀.stageOk k pub = true)
      ∧ (∀ k < blocks, (jDeployedConfigS R).R₀.layoutOk k = true) := by
  have hLay : ∀ k : Fin blocks, jR0BlockLayoutOk.getD k.val false = true := by decide
  refine ⟨rfl, rfl, rfl, fun k hk => ?_, fun k hk => hLay ⟨k, hk⟩⟩
  refine ⟨jR0BlockLoadDigestAt k, ?_, ?_⟩
  · show (if k < blocks then some (jR0BlockLoadDigestAt k) else none) = some (jR0BlockLoadDigestAt k)
    simp [hk]
  · show decide (k < blocks ∧ jR0BlockLoadDigestAt k = jP0BlockDigestAt k) = true
    simp [hk, jR0BlockLoad_eq_jP0Block ⟨k, hk⟩]

theorem jDeployedConfigS_embFold : (jDeployedConfigS R).P₀.embeddingFold = embFoldL R.inp := rfl

theorem jDeployedConfigS_localReady_true (H : HIn → Dig) (s : ClsStmt Unit) (c : JRunInterface.Cursor)
    (ω : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed) :
    ((jDeployedConfigS R).localReadyAt H s c).ready ω st := trivial

end Pins

/-! ## 4. Concrete valid run statement and `pOC` exercise -/

/-- Concrete valid `export_u1` run statement (sexual-content policy stage, zero block weights, valid OUT-C). -/
def jZeroRun : ClassifyRunPublicP shieldS0 :=
  ⟨StageX.Valid.shieldIn shieldS0 StageX.Valid.qSexual 0 (fun _ _ => 0),
    shieldU1ZeroBlocks,
    ⟨fun _ => 0, 0, 1, 1, 1, 0, 5⟩,
    ⟨0, by decide⟩⟩

theorem jZeroRun_shieldU1 : ShieldU1Run jZeroRun := shieldU1ZeroBlocks_cal

theorem jZeroRun_inValid : jZeroRun.inp.Valid :=
  StageX.Valid.shield_in_valid shieldS0 StageX.Valid.qSexual (Or.inl rfl) 0 (fun _ _ => 0)
    (fun _ _ => ⟨by norm_num, by norm_num⟩)

theorem jZeroRun_outValid : jZeroRun.out.Valid :=
  StageX.Valid.shield_outc_valid (fun _ => 0) (fun _ => by norm_num) 1 1 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem jZeroRun_weightsValid : ∀ b ∈ jZeroRun.blks, b.pub.Valid := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  exact zeroPub_valid _ (shieldExportU1_layers_ok c hc).2.2.2.2.2.2.2.2.2.2.2

theorem jZeroRun_valid : jZeroRun.Valid :=
  shieldU1Run_valid jZeroRun jZeroRun_shieldU1 jZeroRun_inValid jZeroRun_outValid jZeroRun_weightsValid

theorem jZeroRun_V : jZeroRun.inp.V = 131072 := rfl

/-- **Non-vacuity of the shared configuration parameter**: there exists a valid `export_u1` run statement with
`V = 131,072` admitting a concrete `JDeployedConfigS` at all exported Profile J v2 constants. -/
theorem jDeployedConfigS_inhabited :
    ∃ R : ClassifyRunPublicP shieldS0, ShieldU1Run R ∧ R.Valid ∧ R.inp.V = 131072
      ∧ Nonempty (JDeployedConfigS Unit Dig Unit R) :=
  ⟨jZeroRun, jZeroRun_shieldU1, jZeroRun_valid, jZeroRun_V, ⟨jDeployedConfigS jZeroRun⟩⟩

/-- Out-of-vocabulary token input (`2^17 ≥ V = 131,072`), inadmissible for `jZeroRun`. -/
def jOobTok : shieldS0.Tok → ℕ := fun _ => 2 ^ 17

theorem jOobTok_inadmissible : classifySpecP jZeroRun jOobTok = none := by
  unfold classifySpecP ZK60.TokenRun.inSpec
  have hnot : ¬ (∀ t : shieldS0.Tok, jOobTok t < jZeroRun.inp.V) := by
    intro h
    have h0 := h ⟨0, by decide⟩
    change 2 ^ 17 < 131072 at h0
    omega
  simp [hnot]

/-- **`QLTop.pOC` and `QLTopB.pOC_bounded` exercised on the concrete `jDeployedConfigS jZeroRun`**:
on `jOobTok`, `pOC` refuses with `(none, .error ())`, matches `jDeployedShieldProtocolS.prove`, and satisfies
`Bounded jZKShape.qp`. -/
theorem jDeployedConfigS_pOC_exercise (dBase : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (G : QB (2 ^ 20) → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let P := pOC (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid jZeroRun_inValid jZeroRun_outValid
      (jDeployedConfigS jZeroRun) dBase () jOobTok cs
    P.run G = (none, .error ())
      ∧ P.run G = (jDeployedShieldProtocolS (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid
          jZeroRun_inValid jZeroRun_outValid (jDeployedConfigS jZeroRun) dBase rJ tJ rB tB).prove G () jOobTok cs
      ∧ P.Bounded jZKShape.qp := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pOC_run]
    exact (jDeployedS_inadmissible_refuses (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid
      jZeroRun_inValid jZeroRun_outValid (jDeployedConfigS jZeroRun) dBase rJ tJ rB tB G jOobTok cs
      jOobTok_inadmissible).1
  · exact pOC_run (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid jZeroRun_inValid jZeroRun_outValid
      (jDeployedConfigS jZeroRun) dBase () G jOobTok cs
  · exact pOC_bounded (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid jZeroRun_inValid
      jZeroRun_outValid (jDeployedConfigS jZeroRun) dBase () jOobTok cs

/-! ## 5. Non-vacuity and genuine failure controls -/

section NonVac

/-- **Failure control 1**: a tampered block digest (`zeroDig`) is rejected by `R₀.stageOk 0`. -/
theorem fx_tampered_blockDigest_rejected : (jDeployedConfigS jZeroRun).R₀.stageOk 0 zeroDig = false := by
  show decide (0 < blocks ∧ zeroDig = jP0BlockDigestAt 0) = false
  simp [jP0BlockDigestAt_zero_ne_zero.symm]

/-- **Failure control 2**: the legacy stage tag fails `KeySep` against the deployed run key. -/
theorem fx_legacy_keySep_fails : ¬ KeySep MTag.legacy (jDeployedConfigS jZeroRun).key :=
  fun h => h.1 rfl

/-- **Failure control 3**: a query cap one below `pOC`'s exact total `247,816,682` fails to bound `pOC`. -/
theorem fx_tight_cap_fails : ¬ ((2 ^ 11 + 2 ^ 11) + ((1 + 8) + tailBConst) ≤ 247816681) := by
  rw [total_const_eq]
  decide

/-- Discriminating non-vacuity spec: genuine `jDeployedConfigS jZeroRun` satisfies every pin (keys, `KeySep`,
`EntryFlags`, `(128,130,128,130)`, all 26 blocks loaded/ok, `pOC` run & bound), while tampered block digest, legacy
tag, and a 1-below-exact query cap all fail. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := JDeployedConfigS Unit Dig Unit jZeroRun
  premises cfg := cfg = jDeployedConfigS jZeroRun
  honestAccepts cfg :=
    KeySep cfg.P₀.stageTag cfg.key
      ∧ EntryFlags cfg.baseEntry
      ∧ cfg.P₀.inRow = 128 ∧ cfg.P₀.ioIn = 130 ∧ cfg.P₀.ioOut = 128 ∧ cfg.P₀.outRow = 130
      ∧ (∀ k < blocks, ∃ pub, cfg.R₀.load k = some pub ∧ cfg.R₀.stageOk k pub = true)
      ∧ cfg.R₀.stageOk 0 zeroDig = false
      ∧ ¬ KeySep MTag.legacy cfg.key
      ∧ ¬ ((2 ^ 11 + 2 ^ 11) + ((1 + 8) + tailBConst) ≤ 247816681)
      ∧ (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
          (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
          (G : QB (2 ^ 20) → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
          (pOC (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid jZeroRun_inValid jZeroRun_outValid
            cfg dBase () jOobTok cs).run G = (none, .error ())
          ∧ (pOC (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid jZeroRun_inValid jZeroRun_outValid
            cfg dBase () jOobTok cs).Bounded jZKShape.qp)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨jDeployedConfigS jZeroRun, rfl, jDeployedConfigS_keySep jZeroRun, jDeployedConfigS_entryFlags jZeroRun,
    (jDeployedConfigS_rowPins jZeroRun).1, (jDeployedConfigS_rowPins jZeroRun).2.1,
    (jDeployedConfigS_rowPins jZeroRun).2.2.1, (jDeployedConfigS_rowPins jZeroRun).2.2.2.1,
    (jDeployedConfigS_runDataPins jZeroRun).2.2.2.1,
    fx_tampered_blockDigest_rejected, fx_legacy_keySep_fails, fx_tight_cap_fails, ?_⟩
  intro dBase rJ tJ rB tB G cs
  have h := jDeployedConfigS_pOC_exercise dBase G cs
  exact ⟨h.1, h.2.2⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst
