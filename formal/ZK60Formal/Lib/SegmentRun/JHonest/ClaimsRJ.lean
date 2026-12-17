/-
Item 5 of the J8 lane record (FINDING 12 ruling (a), order item 2): **the restated tower claim facts over the
leaf-rule producer `TowerOkR.cfgAlgsR lr P`, and their truth at S's objects**.

`TowerClaimsRestJ.TowerClaimsTJ` (`JointLoopTrueJ.JointClaimsJ`, `BlkBalTrueJ.BlkClaimsJ`) is stated over v1's producer
`cfgAlgs P` and v1's commitments (`TowerBackend.jointCommit`, `blockSourceA` / `blockSourceH`). The audit rule asks for
S's actual objects, so this file restates both fields over `cfgAlgsR lr P` and the leaf-rule commitments
(`jointCommitR lr`, `TowerOkR.blockSourceAR lr` / `blockSourceHR lr`):

* `jPkR_logupJ`: block `k`'s balance claim at any leaf rule is v1's closed claim `logupSumW16 c0`;
* `blk_valReadR`, `blockSourceAR_data`, `blockSourceHR_data`, `blk_claimsTrue_JR`, **`blk_hTrue_JR`**: the twins of
  `BlkTowerTrueJ`'s block claim truth (the leaf rule enters only the column leaves, never the committed words);
* **`BlkClaimsJR`**, `blkClaims_of_balR`; **`JointClaimsJR`**, `jointCommitR_data`, **`jointClaims_ofR`**;
* **`TowerClaimsTJR`**, `towerClaimsTJR_of` (from `JointCoinsOk` and the balance sampler fact);
* **`towerClaimsTJR_dSampleS`**: it HOLDS at S's instance and sample (`SampleSJ.dInstS` / `dSampleS`, at `lrV2`) with NO
  premise (S's sample has good joint coins, `SampleSJ.dSampleS_jointCoins`; the balance is the admissible input's);
* **`censusTrue_dSampleS`**: every state reachable along `shieldPlanRC lrV2 (dInstS ..)` from `dT0R` (keyed by the
  pins) has a true census at `dSampleS`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the OUT-C selector of the joint field selects exactly one of its eight
slots; failure control: the IN-C selector does not select slot `0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerClaimsRestJ
import ZK60Formal.Lib.SegmentRun.JHonest.TowerOkR
import ZK60Formal.Lib.SegmentRun.JHonest.SampleSJ
import ZK60Formal.Lib.SegmentRun.JHonest.CensusReadyRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.ClaimsRJ

open ZK60 ZK60.Exec ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify (shdP_U shdP_hU shdP_hbij)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Exec.Block (SlotProof)
open JRunInterface (Cursor)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor proveLoop)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueStagesJ (jBlkAssign)
open ZK60.Lib.SegmentRun.JHonest.ClaimTrueJ (AllQ allQ_empty)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (TowerClaimsTrue SitesWellFormed BlockClaimsWellFormed jointCfgJ
  blockGeoJ)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JHonest.BlkTowerTrueJ (ValRead balSum openingInput_facts mapShield_facts sites_true
  siteClaims_facts geoJ_dims union_dims sites_wf bal_wf bal_true getD_right getD_map_fromBase)
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (expectedPairs proveLoop_censusInv)
open ZK60.Lib.SegmentRun.JHonest.JointLoopTrueJ (CensusTrueJ loop_trueJ selCount selCount_outC)
open ZK60.Lib.SegmentRun.JHonest.JointSiteTrueJ (census_towerTrue census_sitesWF)
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (JointCoinsOk filled_canon)
open ZK60.Lib.SegmentRun.JHonest.TowerOkR (cfgAlgsR blockSourceAR blockSourceHR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 jPkR shdU1_Pk0R)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (commitAR commitHR commitSourceR commitJointSourceR jointCommitR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (nwCommitAR nwCommitHR shieldConfigR algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC)
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (TraceReachableRC)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private dataPart from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

variable (lr : LeafRule)

/-! ## 1. The balance claim is leaf-independent -/

/-- **Block `k`'s balance claim at rule `lr` is the closed claim `logupSumW16 c0`** (v1's, `BlkBalJ.blk_sum_eq`; the
leaf rule enters only the opening checks). -/
theorem jPkR_logupJ (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    (jPkR lr tag ioIn ioOut checkOpening Rp k).logupSumClaim =
      Block.DefW16.logupSumW16 Block.Join.W16U1.c0 := by
  unfold jPkR shdU1_Pk0R
  split
  · split
    · exact Block.Join.W16U1.logupSumW16_cfgU1 _ _
    · exact Block.Join.W16U1.logupSumW16_cfgU1 _ _
  · exact Block.Join.W16U1.logupSumW16_cfgU1 _ _

/-! ## 2. Block claim truth over the leaf-rule producer -/

/-- The honest block loop's claims are valued at their legacy reads (the twin of `BlkTowerTrueJ.blk_valRead`). -/
theorem blk_valReadR (P : NativeWiring.ShieldInstance) (smp : NativeWiring.NativeSample) (k : Fin blocks)
    (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof) (hc0 : cur0.acc.claims = {})
    (hl : proveLoop P.H ((cfgAlgsR lr P).middle k).P (fun _ => ((cfgAlgsR lr P).middle k).P.endpointLogN)
      (Blk.selected k.val) ((cfgAlgsR lr P).blockSlot smp k) smp.prepared (.block k.val) b g a 23 0 cur0 =
        .ok (slots, cur1)) :
    AllQ (ValRead (smp.middle k) (b, g, a)) cur1.acc.claims := by
  have hD : (cfgAlgsR lr P).blockSlot smp k = ClaimTrueJ.csD ((cfgAlgsR lr P).middle k).P
      (fun _ => ((cfgAlgsR lr P).middle k).P.endpointLogN) (Blk.selected k.val) (jBlkAssign smp k)
      (ConcreteSlots.scheduledPlane smp.prepared (.block k.val)) (smp.middle k).mask := by
    funext ix pair
    rfl
  rw [hD] at hl
  exact ValCanonJ.loop_ofK P.H _ _ _ _ _ _ smp.prepared _ b g a (ValRead (smp.middle k) (b, g, a))
    (fun recs cm ps v hv => ⟨fun hcm => by subst hcm; rw [hv]; rfl, fun hcm => by subst hcm; rw [hv]; rfl⟩)
    23 0 cur0 cur1 slots (by rw [hc0]; exact allQ_empty _) hl

/-- The leaf-rule A commitment holds the packed A words. -/
theorem blockSourceAR_data (P : NativeWiring.ShieldInstance) (smp : NativeWiring.NativeSample) (k : Fin blocks)
    (ca : ProverTower.Committed) (h : blockSourceAR lr P smp k = some ca) :
    ∃ pa, packSource shieldA (smp.middle k).a = some pa ∧ ca.source.data = pa.map Fp2.fromBase := by
  unfold blockSourceAR nwCommitAR at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, commitAR, commitSourceR, Option.map_eq_some_iff] at h
  obtain ⟨pa, hpa, o, -, rfl⟩ := h
  exact ⟨pa, hpa, rfl⟩

/-- The leaf-rule H commitment at the draws holds the packed H words. -/
theorem blockSourceHR_data (P : NativeWiring.ShieldInstance) (smp : NativeWiring.NativeSample) (k : Fin blocks)
    (bga : Fp2 × Fp2 × Fp2) (ch : ProverTower.Committed) (h : blockSourceHR lr P smp k bga = some ch) :
    ∃ ph, packSource shieldH ((smp.middle k).h bga) = some ph ∧ ch.source.data = ph.map Fp2.fromBase := by
  unfold blockSourceHR nwCommitHR at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, commitHR, Option.map_eq_some_iff] at h
  obtain ⟨ph, hph, o, -, rfl⟩ := h
  exact ⟨ph, hph, rfl⟩

/-- The honest block source claims over the leaf-rule producer (the twin of `BlkTowerTrueJ.blk_claimsTrue_J`). -/
theorem blk_claimsTrue_JR (P : NativeWiring.ShieldInstance) (smp : NativeWiring.NativeSample)
    (k : Fin blocks) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hc0 : cur0.acc.claims = {})
    (hl : proveLoop P.H ((cfgAlgsR lr P).middle k).P (fun _ => ((cfgAlgsR lr P).middle k).P.endpointLogN)
      (Blk.selected k.val) ((cfgAlgsR lr P).blockSlot smp k) smp.prepared (.block k.val) b g a 23 0 cur0 =
        .ok (slots, cur1))
    (src : BlockSrc) (va vh : List Fp2)
    (hop : OwnedBlock.openingInput ((cfgAlgsR lr P).middle k).srcEval cur1.acc.claims.a
      (cur1.acc.claims.h ++ [((cfgAlgsR lr P).middle k).P.logupSumClaim]) = .ok (src, va, vh))
    (ca ch : ProverTower.Committed) (hA : blockSourceAR lr P smp k = some ca)
    (hH : blockSourceHR lr P smp k (b, g, a) = some ch) :
    TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data) 0 src.a ∧
      (∃ sh terms, src.h = sh ++ [(terms.flatten, Fp2.zero)] ∧
        TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data)
          (blockGeoJ P).a.rows sh ∧
        ((cfgAlgsR lr P).middle k).P.logupSumClaim.parts.mapM (fun p => dataPart shieldH p false) = some terms) ∧
      BlockClaimsWellFormed (blockGeoJ P) src va vh := by
  have hv := blk_valReadR lr P smp k b g a cur0 cur1 slots hc0 hl
  obtain ⟨hev, rfl, rfl⟩ := openingInput_facts _ _ _ _ _ _ _ hop
  have hev' : mapShieldClaims cur1.acc.claims.a cur1.acc.claims.h ((cfgAlgsR lr P).middle k).P.logupSumClaim =
      some src := hev
  obtain ⟨sa, sh, terms, hsa, hsh, -, ht, rfl⟩ := mapShield_facts hev'
  obtain ⟨pa, hpa, hca⟩ := blockSourceAR_data lr P smp k ca hA
  obtain ⟨ph, hph, hch⟩ := blockSourceHR_data lr P smp k (b, g, a) ch hH
  obtain ⟨hGa, hGh, hGw⟩ := geoJ_dims P
  obtain ⟨hTa, hTh⟩ := sites_true (smp.middle k) (b, g, a) (blockGeoJ P) hGa hGh hGw ca ch pa ph hpa hph hca hch
    cur1.acc.claims.a cur1.acc.claims.h hv.1 hv.2.1 sa sh hsa hsh
  obtain ⟨hlA, -, hvA⟩ := siteClaims_facts hsa
  obtain ⟨-, -, hvH⟩ := siteClaims_facts hsh
  have hrA : 0 + shieldA.rows ≤ (ProverBlockTower.unionShape (blockGeoJ P)).rows := by
    rw [(union_dims _).2, hGa]
    omega
  have hrH : (blockGeoJ P).a.rows + shieldH.rows ≤ (ProverBlockTower.unionShape (blockGeoJ P)).rows := by
    rw [(union_dims _).2, hGh]
  have hwA : shieldA.width = (ProverBlockTower.unionShape (blockGeoJ P)).width := by rw [(union_dims _).1, hGw]
  have hwH : shieldH.width = (ProverBlockTower.unionShape (blockGeoJ P)).width := by
    rw [(union_dims _).1, hGw]
    rfl
  refine ⟨hTa, ⟨sh, terms, rfl, hTh, ht⟩, ?_, ?_, rfl, hvA, ?_, sites_wf _ shieldA 0 hrA hwA hsa, ?_⟩
  · apply List.ne_nil_of_length_pos
    rw [hlA]
    decide
  · simp
  · show (sh ++ [(terms.flatten, Fp2.zero)]).map Prod.snd = _
    rw [List.map_append, hvH]
    rfl
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact sites_wf _ shieldH _ hrH hwH hsh c hc
    · exact bal_wf _ shieldH _ hrH hwH ht c hc

/-- **The block claims over the leaf-rule producer are true and well formed**, given the balance sampler fact (the
twin of `BlkTowerTrueJ.blk_hTrue_J`). -/
theorem blk_hTrue_JR (P : NativeWiring.ShieldInstance) (smp : NativeWiring.NativeSample)
    (k : Fin blocks) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hc0 : cur0.acc.claims = {})
    (hl : proveLoop P.H ((cfgAlgsR lr P).middle k).P (fun _ => ((cfgAlgsR lr P).middle k).P.endpointLogN)
      (Blk.selected k.val) ((cfgAlgsR lr P).blockSlot smp k) smp.prepared (.block k.val) b g a 23 0 cur0 =
        .ok (slots, cur1))
    (src : BlockSrc) (va vh : List Fp2)
    (hop : OwnedBlock.openingInput ((cfgAlgsR lr P).middle k).srcEval cur1.acc.claims.a
      (cur1.acc.claims.h ++ [((cfgAlgsR lr P).middle k).P.logupSumClaim]) = .ok (src, va, vh))
    (ca ch : ProverTower.Committed) (hA : blockSourceAR lr P smp k = some ca)
    (hH : blockSourceHR lr P smp k (b, g, a) = some ch)
    (hBal : balSum shdP_U shieldH ((smp.middle k).h (b, g, a)) ((cfgAlgsR lr P).middle k).P.logupSumClaim.parts = 0) :
    TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data) 0 src.a ∧
      TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data)
        (blockGeoJ P).a.rows src.h ∧
      BlockClaimsWellFormed (blockGeoJ P) src va vh := by
  obtain ⟨hTa, ⟨sh, terms, hsrc, hTh, ht⟩, hwf⟩ :=
    blk_claimsTrue_JR lr P smp k b g a cur0 cur1 slots hc0 hl src va vh hop ca ch hA hH
  refine ⟨hTa, ?_, hwf⟩
  obtain ⟨pa, hpa, hca⟩ := blockSourceAR_data lr P smp k ca hA
  obtain ⟨ph, hph, hch⟩ := blockSourceHR_data lr P smp k (b, g, a) ch hH
  obtain ⟨hGa, hGh, hGw⟩ := geoJ_dims P
  obtain ⟨-, -, -, hpaL, -⟩ := BlkDotJ.packSource_ok hpa
  obtain ⟨-, -, -, hphL, -⟩ := BlkDotJ.packSource_ok hph
  have hcaL : ca.source.data.length = shieldA.rows * shieldA.width := by
    rw [hca, List.length_map, hpaL]
    rfl
  have hchL : ch.source.data.length = shieldH.rows * shieldA.width := by
    rw [hch, List.length_map, hphL]
    rfl
  have hD : (ca.source.data ++ ch.source.data).length =
      (ProverBlockTower.unionShape (blockGeoJ P)).rows * (ProverBlockTower.unionShape (blockGeoJ P)).width := by
    rw [List.length_append, hcaL, hchL, (union_dims _).1, (union_dims _).2, hGa, hGh, hGw, Nat.add_mul]
  have hbt := bal_true shdP_U shdP_hU (ProverBlockTower.unionShape (blockGeoJ P)) shieldH ((smp.middle k).h (b, g, a))
    ph hph (blockGeoJ P).a.rows _ hD (by rw [(union_dims _).1, hGw]; rfl) (by rw [(union_dims _).2, hGh])
    (fun φ hφ => by
      have e : (blockGeoJ P).a.rows * shieldH.width + φ = ca.source.data.length + φ := by rw [hcaL, hGa]; rfl
      rw [e, getD_right, hch, getD_map_fromBase _ _ (by rw [hphL]; exact hφ)]) ht hBal
  rw [hsrc]
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hTh c hc
  · exact hbt c hc

/-- **The block field over the leaf-rule producer** (`BlkBalTrueJ.BlkClaimsJ` with `cfgAlgsR lr P` and the leaf-rule
block sources). -/
def BlkClaimsJR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop :=
  ∀ (k : Fin blocks) (trIn : Tr) (pairs : LivePairs) (census : Census),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs (.block k) →
    pairs.next = census.length → CensusInv census →
    let v := (cfgAlgsR lr P).middle k
    let ro := (cfgAlgsR lr P).blockRoots s k
    let skim := InstalledCover28.blockCore ro.a ro.a ro.m
    let trAbs := jStageAbsC P.H P.blockDigest k.val trIn
    let bga := (Blk.jBga P.H v skim trAbs).1
    let core := InstalledCover28.blockCore ro.a (ro.h bga) ro.m
    let cur0 : SlotCursor :=
      { recs := [], acc := {}, emitted := [], tr := Blk.jHdr P.H v core trAbs, pairs := pairs, census := census }
    ∀ slots cur1,
      proveLoop P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) ((cfgAlgsR lr P).blockSlot s k)
        s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 23 0 cur0 = .ok (slots, cur1) →
      let csA := cur1.acc.claims.a
      let csH := cur1.acc.claims.h ++ [v.P.logupSumClaim]
      ∀ src va vh, OwnedBlock.openingInput v.srcEval csA csH = .ok (src, va, vh) →
      ∀ (ca ch : ProverTower.Committed), blockSourceAR lr P s k = some ca → blockSourceHR lr P s k bga = some ch →
      TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data) 0 src.a ∧
        TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data)
          (blockGeoJ P).a.rows src.h ∧
        BlockClaimsWellFormed (blockGeoJ P) src va vh

/-- `BlkClaimsJR` at any sample where the balance sampler fact holds. -/
theorem blkClaims_of_balR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (hBal : ∀ (k : Fin blocks) (b g a : Fp2),
      balSum shdP_U shieldH ((s.middle k).h (b, g, a)) ((cfgAlgsR lr P).middle k).P.logupSumClaim.parts = 0) :
    BlkClaimsJR lr P t0 s := by
  intro k trIn pairs census _ _ _ _ _ v ro skim trAbs bga core cur0 slots cur1 hl csA csH src va vh hop ca ch hA hH
  exact blk_hTrue_JR lr P s k bga.1 bga.2.1 bga.2.2 cur0 cur1 slots rfl hl src va vh hop ca ch hA hH
    (hBal k bga.1 bga.2.1 bga.2.2)

/-! ## 3. The joint field over the leaf-rule producer -/

/-- The leaf-rule joint commitment holds the filled words. -/
theorem jointCommitR_data (H : HIn → Dig) (tags : ZK60.B6b.TowerExec.Role → MTag) (key : Dig) (nttLog : ℕ)
    (coin : TowerBackend.JointSample) (filled : List Fp) (src : ProverTower.Committed)
    (h : jointCommitR lr H tags key nttLog coin filled = some src) :
    src.source.data = filled.map Fp2.fromBase := by
  unfold jointCommitR commitJointSourceR commitSourceR at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨o, -, rfl⟩ := h
  rfl

/-- **The joint field over the leaf-rule producer** (`JointLoopTrueJ.JointClaimsJ` with `cfgAlgsR lr P` and
`jointCommitR lr`). -/
structure JointClaimsJR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop where
  jointClaims : ∀ (trIn : Tr) (pairs : LivePairs) (census : Census),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs .outC →
    pairs.next = census.length → CensusInv census → CensusTrueJ s census →
    let vo := (cfgAlgsR lr P).output
    let head := jOutcSlotHead P.H vo ((cfgAlgsR lr P).outRoots s) trIn
    let bga := OutcV.bga head.draws
    let cur0 := OwnedSchedule.slotStart head pairs census
    ∀ slots cur1,
      proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgsR lr P).outSlot s)
        s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, cur1) →
      ∀ (src : ProverTower.Committed),
        jointCommitR lr P.H P.towerTags P.jointKey 21 s.joint (s.prepared.filled s.unusedJoint) = some src →
      let sites := List.map WideExec.projectSite cur1.census
      SitesWellFormed (jointCfgJ P) sites ∧
        TowerClaimsTrue (jointCfgJ P).geo.src src.source.data 0 (sites.map fun c => (c.terms, c.value))

/-- **The joint field over the leaf-rule producer holds** at every sample with good joint coins (the twin of
`JointLoopTrueJ.jointClaims_of`). -/
theorem jointClaims_ofR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (hJC : JointCoinsOk s) : JointClaimsJR lr P t0 s := by
  refine ⟨fun trIn pairs census _ ha hnext hlen hinv hT => ?_⟩
  intro vo head bga cur0 slots cur1 hloop src hsrc sts
  have hFC := filled_canon s hJC
  obtain ⟨-, hT1, hl1⟩ := loop_trueJ P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgsR lr P).outSlot s)
    s.prepared .outC bga.1 bga.2.1 bga.2.2 s.unusedJoint hFC 8 0 cur0 slots cur1 hloop ha hT
  have hinv1 := proveLoop_censusInv P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgsR lr P).outSlot s)
    s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 slots cur1 hinv hloop
  have hlen1 : cur1.census.length = ZK60.J.sites := by
    rw [hl1, selCount_outC]
    show census.length + 1 = ZK60.J.sites
    rw [← hlen, hnext]
    rfl
  refine ⟨census_sitesWF P cur1.census hlen1 hinv1, ?_⟩
  rw [jointCommitR_data lr P.H P.towerTags P.jointKey 21 s.joint _ src hsrc]
  exact census_towerTrue cur1.census hlen1 hinv1 s.prepared s.unusedJoint hT1

/-! ## 4. The restated tower claim facts over the leaf-rule producer, and at S -/

/-- **The restated tower claim facts over `cfgAlgsR lr P`.** -/
structure TowerClaimsTJR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop where
  jointClaims : JointClaimsJR lr P t0 s
  blkClaims : BlkClaimsJR lr P t0 s

/-- `TowerClaimsTJR` from good joint coins and the balance sampler fact. -/
theorem towerClaimsTJR_of (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (hJC : JointCoinsOk s)
    (hBal : ∀ (k : Fin blocks) (b g a : Fp2),
      balSum shdP_U shieldH ((s.middle k).h (b, g, a)) ((cfgAlgsR lr P).middle k).P.logupSumClaim.parts = 0) :
    TowerClaimsTJR lr P t0 s :=
  ⟨jointClaims_ofR lr P t0 s hJC, blkClaims_of_balR lr P t0 s hBal⟩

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

/-- **The balance sampler fact at S's instance and sample**, over the leaf-rule producer. -/
theorem hBal_dSampleS (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) (b g a : Fp2) :
    balSum shdP_U shieldH (((dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).middle k).h (b, g, a))
      ((cfgAlgsR lrV2 (dInstS Lq hL20 R cfg tok v G cs)).middle k).P.logupSumClaim.parts = 0 := by
  have hc : ((cfgAlgsR lrV2 (dInstS Lq hL20 R cfg tok v G cs)).middle k).P.logupSumClaim =
      Block.DefW16.logupSumW16 Block.Join.W16U1.c0 :=
    jPkR_logupJ lrV2 _ _ _ _ _ k.val
  rw [hc]
  unfold dSampleS
  exact BlkBalTrueJ.bal_zero_ghost _ _ _ (b, g, a)

/-- **The restated tower claim facts over S's producer HOLD at S's instance and sample**, with no premise. -/
theorem towerClaimsTJR_dSampleS (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (t0 : Tr) :
    TowerClaimsTJR lrV2 (dInstS Lq hL20 R cfg tok v G cs) t0
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) :=
  towerClaimsTJR_of lrV2 _ t0 _ (dSampleS_jointCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
    (hBal_dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)

/-- **Every state reachable along S's corrected plan from S's start transcript has a true census** at S's sample
(the start transcript is keyed by the pins). -/
theorem censusTrue_dSampleS (hPins : JConfigPinsS R cfg) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor)
    (st : WireRun.RunState ProverTower.Committed)
    (htr : TraceReachableRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c st) :
    CensusTrueJ (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st.joint.census :=
  CensusReadyRJ.censusTrue_reachableRC lrV2 _ _ _
    (by rw [dT0R_key]; exact hPins.keySome)
    (dSampleS_jointCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) c st htr

end S

/-! ## Non-vacuity -/

/-- Witness: the OUT-C selector the joint field runs selects exactly one of its eight slots; failure control: the
IN-C selector does not select slot `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 8
  honestAccepts n := selCount jOutcSel 0 n = 1 ∧ selCount jIncSel 0 1 = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(8 : ℕ), rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.ClaimsRJ
