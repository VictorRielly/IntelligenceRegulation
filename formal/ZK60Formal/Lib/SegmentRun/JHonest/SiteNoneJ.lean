/-
J8 completeness, the squeeze-freshness premise, part 23 (item 1 of the session-47 brief): **the sites whose extractor
names nothing**.

Many indices of the 28-cursor site family are padding: their extractor never names a transcript, at every leaf rule,
instance, start and sample. Each is met by `SiteAtJ.noneS` (`SiteAtJ.siteOk_noneS`). The padding indices:
* IN-C kind 1 indices `≥ 32781` (past the openings and the nine collision sites; `incOpenZeroTrR` is `none`);
* IN-C kind 3 indices `≥ 144` (`4` slots of `36` points), kind 4 indices `≥ 8` (`incNzList` has `8` entries);
* block kind 3 indices `≥ 138` (`23` slots of `6` points), kind 4 indices `≥ 16` (`blkU1NzList`), kind 5 indices
  `1..3` (the reserved `zeroExtractor`; index `0` is the `α` site), kind 6 (reserved);
* OUT-C kind 1 indices `≥ 24132` (past the openings and the 130 collision sites), kind 3 indices `≥ 144` (`8` slots of
  `18` points), kind 4 indices `≥ 23` (`outcNzList`).
`NoneSite c kind v` collects them; **`pairE_none`**: at a padding index the extractor's pair is `none`;
**`noneSiteOk`**: each padding site has a model meeting `SiteOkS`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the padding predicate holds at IN-C kind-1 index `32781` and (failure
control) not at index `32780` (the last collision site).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteAtJ
import ZK60Formal.Lib.SegmentRun.JHonest.InCollRJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutCollRJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkSitesRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SiteNoneJ

open ZK60 ZK60.Exec ZK60.Circuit ZK60.J
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield (incNzList outcNzList)
open ZK60.HonestShieldU1 (blkU1NzList)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (SiteExtractor unitZeroExtractor unitDegExtractor zeroExtractor)
open ZK60.Lib.SegmentRun.JHonest.CollFireJ (collSlot)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE)
open ZK60.Lib.SegmentRun.JHonest.SiteAtJ (SiteOkS siteOk_noneS noneS)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The padding indices -/

/-- **The padding indices** of the 28-cursor family (by cursor, kind value and index value). -/
def NoneSite : Cursor → ℕ → ℕ → Prop
  | .inC, k, v => (k = 1 ∧ 32781 ≤ v) ∨ (k = 3 ∧ 144 ≤ v) ∨ (k = 4 ∧ 8 ≤ v)
  | .block _, k, v => (k = 3 ∧ 138 ≤ v) ∨ (k = 4 ∧ 16 ≤ v) ∨ (k = 5 ∧ v ≠ 0) ∨ k = 6
  | .outC, k, v => (k = 1 ∧ 24132 ≤ v) ∨ (k = 3 ∧ 144 ≤ v) ∨ (k = 4 ∧ 23 ≤ v)
  | .done, _, _ => False

/-- An extractor naming no transcript has no pair. -/
theorem pairE_none_of_trOf (E : SiteExtractor) (s : NativeWiring.NativeSample) (h : E.trOf s = none) :
    pairE E s = none := by
  unfold pairE
  rw [h]

/-! ## 2. Each padding index names nothing -/

section Generic

variable (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)

theorem inC1_none (idx : Fin (cursorSiteCounts .inC 1)) (hv : 32781 ≤ idx.val) :
    pairE (SealedCoverRJ.siteCR lr P t0 .inC 1 idx) s = none := by
  have hc : collSlot .inC 1 idx.val = none := by
    unfold collSlot
    simp only [show ¬ (32772 ≤ idx.val ∧ idx.val < 32781) from fun h => by omega, if_false]
    rfl
  show pairE (InCollRJ.inSiteCR lr P t0 1 idx) s = none
  unfold InCollRJ.inSiteCR
  rw [hc]
  apply pairE_none_of_trOf
  show InSitesRJ.incOpenZeroTrR lr P s t0 idx.val = none
  unfold InSitesRJ.incOpenZeroTrR
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

theorem inC3_none (idx : Fin (cursorSiteCounts .inC 3)) (hv : 144 ≤ idx.val) :
    pairE (SealedCoverRJ.siteCR lr P t0 .inC 3 idx) s = none := by
  have hc : collSlot .inC 3 idx.val = none := rfl
  show pairE (InCollRJ.inSiteCR lr P t0 3 idx) s = none
  unfold InCollRJ.inSiteCR
  rw [hc]
  apply pairE_none_of_trOf
  simp only [InSitesRJ.inCSiteExtractorR, unitDegExtractor]
  rw [dif_neg (by omega)]

theorem inC4_none (idx : Fin (cursorSiteCounts .inC 4)) (hv : 8 ≤ idx.val) :
    pairE (SealedCoverRJ.siteCR lr P t0 .inC 4 idx) s = none := by
  have hc : collSlot .inC 4 idx.val = none := rfl
  have hl : incNzList.length = 8 := by decide
  show pairE (InCollRJ.inSiteCR lr P t0 4 idx) s = none
  unfold InCollRJ.inSiteCR
  rw [hc]
  apply pairE_none_of_trOf
  simp only [InSitesRJ.inCSiteExtractorR]
  rw [dif_neg (by omega)]
  rfl

theorem blk3_none (k : Fin blocks) (idx : Fin (cursorSiteCounts (.block k) 3)) (hv : 138 ≤ idx.val) :
    pairE (SealedCoverRJ.siteCR lr P t0 (.block k) 3 idx) s = none := by
  show pairE (BlkSitesRJ.blkSiteExtractorR lr P t0 k 3 idx) s = none
  apply pairE_none_of_trOf
  simp only [BlkSitesRJ.blkSiteExtractorR, unitDegExtractor]
  rw [dif_neg (by omega)]

theorem blk4_none (k : Fin blocks) (idx : Fin (cursorSiteCounts (.block k) 4)) (hv : 16 ≤ idx.val) :
    pairE (SealedCoverRJ.siteCR lr P t0 (.block k) 4 idx) s = none := by
  have hl : blkU1NzList.length = 16 := by decide
  show pairE (BlkSitesRJ.blkSiteExtractorR lr P t0 k 4 idx) s = none
  apply pairE_none_of_trOf
  simp only [BlkSitesRJ.blkSiteExtractorR]
  rw [dif_neg (by omega)]
  rfl

theorem blk5_none (k : Fin blocks) (idx : Fin (cursorSiteCounts (.block k) 5)) (hv : idx.val ≠ 0) :
    pairE (SealedCoverRJ.siteCR lr P t0 (.block k) 5 idx) s = none := by
  obtain ⟨n, hn⟩ : ∃ n, idx.val = n + 1 := ⟨idx.val - 1, by omega⟩
  have hc : BlkAlphaSiteJ.alphaSlot (.block k) 5 idx.val = none := by rw [hn]; rfl
  show pairE (BlkSitesRJ.blkSiteAR lr P t0 k 5 idx) s = none
  unfold BlkSitesRJ.blkSiteAR
  rw [hc]
  rfl

theorem blk6_none (k : Fin blocks) (idx : Fin (cursorSiteCounts (.block k) 6)) :
    pairE (SealedCoverRJ.siteCR lr P t0 (.block k) 6 idx) s = none := rfl

theorem out1_none (idx : Fin (cursorSiteCounts .outC 1)) (hv : 24132 ≤ idx.val) :
    pairE (SealedCoverRJ.siteCR lr P t0 .outC 1 idx) s = none := by
  have hc : collSlot .outC 1 idx.val = none := by
    unfold collSlot
    simp only [show ¬ (24002 ≤ idx.val ∧ idx.val < 24132) from fun h => by omega, if_false]
    rfl
  show pairE (OutCollRJ.outSiteCR lr P t0 1 idx) s = none
  unfold OutCollRJ.outSiteCR
  rw [hc]
  apply pairE_none_of_trOf
  show OutSitesRJ.outOpenZeroTrR lr P s t0 idx.val = none
  unfold OutSitesRJ.outOpenZeroTrR
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem out3_none (idx : Fin (cursorSiteCounts .outC 3)) (hv : 144 ≤ idx.val) :
    pairE (SealedCoverRJ.siteCR lr P t0 .outC 3 idx) s = none := by
  have hc : collSlot .outC 3 idx.val = none := rfl
  show pairE (OutCollRJ.outSiteCR lr P t0 3 idx) s = none
  unfold OutCollRJ.outSiteCR
  rw [hc]
  apply pairE_none_of_trOf
  simp only [OutSitesRJ.outCSiteExtractorR, unitDegExtractor]
  rw [dif_neg (by omega)]

theorem out4_none (idx : Fin (cursorSiteCounts .outC 4)) (hv : 23 ≤ idx.val) :
    pairE (SealedCoverRJ.siteCR lr P t0 .outC 4 idx) s = none := by
  have hc : collSlot .outC 4 idx.val = none := rfl
  have hl : outcNzList.length = 23 := by decide
  show pairE (OutCollRJ.outSiteCR lr P t0 4 idx) s = none
  unfold OutCollRJ.outSiteCR
  rw [hc]
  apply pairE_none_of_trOf
  simp only [OutSitesRJ.outCSiteExtractorR]
  rw [dif_neg (by omega)]
  rfl

/-- **At a padding index the extractor's pair is `none`**, at every rule, instance, start and sample. -/
theorem pairE_none (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (h : NoneSite c kind.val idx.val) : pairE (SealedCoverRJ.siteCR lr P t0 c kind idx) s = none := by
  obtain ⟨kv, hk⟩ := kind
  cases c with
  | inC =>
    rcases h with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
    · exact inC1_none lr P t0 s idx hv
    · exact inC3_none lr P t0 s idx hv
    · exact inC4_none lr P t0 s idx hv
  | block k =>
    rcases h with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | rfl
    · exact blk3_none lr P t0 s k idx hv
    · exact blk4_none lr P t0 s k idx hv
    · exact blk5_none lr P t0 s k idx hv
    · exact blk6_none lr P t0 s k idx
  | outC =>
    rcases h with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
    · exact out1_none lr P t0 s idx hv
    · exact out3_none lr P t0 s idx hv
    · exact out4_none lr P t0 s idx hv
  | done => exact h.elim

end Generic

/-! ## 3. The padding sites at S -/

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- **Each padding site has a model meeting `SiteOkS`** (no pin: the model asks nothing). -/
theorem noneSiteOk (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (h : NoneSite c kind.val idx.val) :
    ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv
      c kind idx M :=
  ⟨_, siteOk_noneS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx fun _ _ =>
    pairE_none lrV2 _ _ _ c kind idx h⟩

end S

/-! ## Non-vacuity -/

instance (c : Cursor) (k v : ℕ) : Decidable (NoneSite c k v) := by
  cases c <;> unfold NoneSite <;> infer_instance

/-- Non-vacuity. Fixture: an IN-C kind-1 index; premise: it is `32781`; conclusion: it is a padding index (and below
the kind's count `39,321`); failure control: the last collision index `32780` is not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 32781
  honestAccepts n := NoneSite .inC 1 n ∧ n < cursorSiteCounts .inC 1 ∧ ¬ NoneSite .inC 1 (n - 1)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(32781 : ℕ), rfl, by decide, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.SiteNoneJ
