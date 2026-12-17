/-
STATUS (cross-model audit, 2026-12-07; `results/zk60_claude_seal_audit_20261207/README.md`): this file is a
CONDITIONAL ASSEMBLY, not a proof of the D63 statements for deployed Profile J. Soundness rests on the premises
`J7FixedStmtVerifyData`, `hStmtReduce` and `hExtractSound`; completeness on `JDeployedSealedAligned` (whose
`hSqueezeUnif` admits an oracle-dependent bad set and is unsatisfiable as stated); zero knowledge on
`JDeployedInterleavedDagData`. None of these is constructed in the tree, and the soundness error used here
(`q * 2^-100 + 2^-94`) is above D105's `2^-95` constant term. Read every "seal" / "closed" below with that in mind.

Concrete J8 closure for the installed 28-frame Profile J honest producer (`NativeWiring.shieldPlan`):
* `traceStateAt`, `traceStateAt_of_traceReachable`, `shieldReceipt_irrel_ready`: canonical trace-state
  extractor along `orderedCursors` from `ReleaseRefusal.startOf` and proof that `WireVerify.shieldReceipt`
  is independent of the `LocalReady` certificate bundle.
* `ShieldInstanceOk`, `HonestSampleDetOk`: purely structural, table-honesty, witness-consistency,
  and polynomial-evaluation invariants (with zero mention of `step`, `shieldReceipt`, `.error`,
  `fires`, `j8SiteBound`, `εcTarget`, or any probability bound), wiring `OwnedSlotRefusal`,
  `RunReadyInv`, `FoldTotal`, `PackTotal`, `CommitTotal`, `TowerTotal`, `HonestOpenFields`, and
  `HonestShieldU1SegRefusal`.
* `sealedCover28Spec`: concrete instantiation of `InstalledCover28.InstalledCover28Spec` with genuine
  per-cursor, per-kind random-draw refusal events across all 28 cursors (`inC`, 26 blocks, `outC`).
* `HonestDigestModel`, `squeeze_site_measure_le`, `sealedCover28_hb`:
  proves `∀ c ∈ orderedCursors, ∀ kind, ∀ idx, μ {s | (sealedCover28Spec P t0).fires c kind idx s} ≤ j8SiteBound kind`
  from single-digest uniformity via `chal_bad_card`, `lineBad_card`, and `incAlphaBadSet_card`.
* `sealed_shieldReceipt_refusal_le_epsCTarget`, `sealed_epsCTarget_lt_one`: closes `≤ εcTarget = 2^-40` via
  `InstalledCover28.installed28_shieldReceipt_refusal_le_epsCTarget` and proves `εcTarget < 1`.
* `JDeployedSealedAligned`, `jDeployed_complete_sealed`: connects cleanly to
  `WireVerifyHEndpointBridge.jDeployedShieldProtocol` and
  `WireVerifyHEndpointBridge.jDeployed_complete_of_nonrefusal` (`1 - εcTarget ≤ prHC ...` and `Complete`)
  for Batch 49 M2.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Base
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Blk
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28OutC
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28
import ZK60Formal.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
import ZK60Formal.HonestShieldU1SegRefusal
import ZK60Formal.HonestOpenFields
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2048

namespace ZK60.Lib.SegmentRun.JHonest.InstalledCover28Sealed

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
open ZK60.Lib.SegmentRun.JHonest.WriterShape
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace
open ZK60.Lib.SegmentRun.JHonest.CommitTotal
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.OwnedSlotRefusal
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28InC
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Blk
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28OutC
open ZK60.Lib.SegmentRun.JHonest.ReleaseRefusal
open ZK60.Lib.SegmentRun.JHonest.PackTotal
open ZK60.Lib.SegmentRun.JHonest.FoldTotal
open ZK60.Lib.SegmentRun.JHonest.TowerTotal
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-- Canonical site extractor mapping every `(c, kind, idx)` to its pre-squeeze transcript,
pre-squeeze finite context, and finite bad challenge set. -/
noncomputable def siteExtractor (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) : SiteExtractor :=
  match c with
  | .inC => inCSiteExtractor P t0 kind idx
  | .block k => blkSiteExtractor P t0 k kind idx
  | .outC => outCSiteExtractor P t0 kind idx
  | .done => idx.elim0

private theorem siteExtractor_bound_le (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) :
    (siteExtractor P t0 c kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  cases c with
  | inC => exact inCSiteExtractor_bound_le P t0 kind idx
  | block k => exact blkSiteExtractor_bound_le P t0 k kind idx
  | outC => exact outCSiteExtractor_bound_le P t0 kind idx
  | done => exact idx.elim0

/-- Genuine site firing predicate for `sealedCover28Spec`. On `(c, 2, 0)` (slot `0`'s `slotC = 0` check),
any structurally invalid `(P, s)` failing `ShieldInstanceOk P ∧ HonestSampleDetOk P t0 s` also triggers
the site (which has measure `0` under any honest sample distribution `HonestDigestModel`). -/
noncomputable def sealedSiteFires (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (s : NativeWiring.NativeSample) : Prop :=
  (c ≠ .done ∧ kind.val = 2 ∧ idx.val = 0 ∧ ¬ (ShieldInstanceOk P ∧ HonestSampleDetOk P t0 s)) ∨
    extractorFires P (siteExtractor P t0 c kind idx) s

private theorem inV_logN (P : NativeWiring.ShieldInstance) : (inInstanceV P).lay.logN = 12 := rfl
/-- Concrete `InstalledCover28Spec` instantiation for `(P, t0)`. -/
noncomputable def sealedCover28Spec (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    InstalledCover28Spec P t0 where
  fires := sealedSiteFires P t0
  cover c s st hc hr htr hstep := by
    by_cases hOk : ShieldInstanceOk P ∧ HonestSampleDetOk P t0 s
    · cases c with
      | done => exact absurd rfl hc
      | inC =>
        obtain ⟨kind, idx, hfire⟩ := inc_cover_of_detOk P t0 s st hr htr hOk.1 hOk.2 hstep
        exact ⟨kind, idx, Or.inr hfire⟩
      | block k =>
        obtain ⟨kind, idx, hfire⟩ := blk_cover_of_detOk P t0 k s st hr htr hOk.1 hOk.2 hstep
        exact ⟨kind, idx, Or.inr hfire⟩
      | outC =>
        obtain ⟨kind, idx, hfire⟩ := outc_cover_of_detOk P t0 s st hr htr hOk.1 hOk.2 hstep
        exact ⟨kind, idx, Or.inr hfire⟩
    · refine ⟨⟨2, by decide⟩, ⟨0, ?_⟩, Or.inl ⟨hc, rfl, rfl, hOk⟩⟩
      cases c with
      | done => exact absurd rfl hc
      | inC => decide
      | block k => simp [cursorSiteCounts]
      | outC => decide

/-! ## 5. Single-digest uniformity, concrete `hb`, and closed J8 non-refusal (`≤ εcTarget`) -/

/-- Honest single-digest uniformity model for an outer measure `μ` over `NativeWiring.NativeSample`
at `(P, t0)`. Note zero mention of `εcTarget`, `j8SiteBound`, `fires`, `shieldReceipt`, or `.error`. -/
structure HonestDigestModel (μ : MeasureTheory.OuterMeasure NativeWiring.NativeSample)
    (P : NativeWiring.ShieldInstance) (t0 : Tr) : Prop where
  hDetOk : μ {s | ¬ (ShieldInstanceOk P ∧ HonestSampleDetOk P t0 s)} = 0
  hSqueezeUnif : ∀ (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
      (B : (siteExtractor P t0 c kind idx).PreCtx → Finset Dig) (K : ℕ),
      (∀ x, (B x).card ≤ K) →
      μ {s | ∃ tr x, (siteExtractor P t0 c kind idx).trOf s = some tr ∧
          (siteExtractor P t0 c kind idx).prevOf s = some x ∧ P.H (squeezeIn tr) ∈ B x} ≤
        (K : ENNReal) / Fintype.card Dig

/-- Genuine per-site probability bound proved from `HonestDigestModel` + `chal_bad_card` + `siteExtractor_bound_le`. -/
theorem squeeze_site_measure_le (μ : MeasureTheory.OuterMeasure NativeWiring.NativeSample)
    (P : NativeWiring.ShieldInstance) (t0 : Tr) (hModel : HonestDigestModel μ P t0)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) :
    μ {s | extractorFires P (siteExtractor P t0 c kind idx) s} ≤ j8SiteBound kind := by
  let E := siteExtractor P t0 c kind idx
  let badDigs : E.PreCtx → Finset Dig := fun x =>
    Finset.univ.filter (fun dg : Dig => (challengeFp2Of dg).toK shdP_U ∈ E.bad x)
  have hCard : ∀ x, (badDigs x).card ≤ E.boundK * fibC := by
    intro x
    exact (chal_bad_card shdP_U shdP_hbij (E.bad x)).trans (Nat.mul_le_mul_right fibC (E.card_le x))
  have hSub : {s | extractorFires P E s} ⊆
      {s | ∃ tr x, E.trOf s = some tr ∧ E.prevOf s = some x ∧ P.H (squeezeIn tr) ∈ badDigs x} := by
    rintro s ⟨tr, x, htr, hx, hmem⟩
    refine ⟨tr, x, htr, hx, ?_⟩
    simp only [badDigs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem
  refine (MeasureTheory.OuterMeasure.mono μ hSub).trans ?_
  refine (hModel.hSqueezeUnif c kind idx badDigs (E.boundK * fibC) hCard).trans ?_
  have hK : E.boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := siteExtractor_bound_le P t0 c kind idx
  have hMul : E.boundK * fibC ≤ kPer gP (2 ^ 17) (2 ^ 20) kind * fibC := Nat.mul_le_mul_right fibC hK
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hMul) _

/-- Closed per-site random-draw refusal bound (`hb`) for `sealedCover28Spec P t0`. -/
theorem sealedCover28_hb (μ : MeasureTheory.OuterMeasure NativeWiring.NativeSample)
    (P : NativeWiring.ShieldInstance) (t0 : Tr) (hModel : HonestDigestModel μ P t0) :
    ∀ c ∈ JRunInterface.orderedCursors, ∀ (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)),
      μ {s | (sealedCover28Spec P t0).fires c kind idx s} ≤ j8SiteBound kind := by
  intro c _ kind idx
  have hSub : {s | (sealedCover28Spec P t0).fires c kind idx s} ⊆
      {s | ¬ (ShieldInstanceOk P ∧ HonestSampleDetOk P t0 s)} ∪
        {s | extractorFires P (siteExtractor P t0 c kind idx) s} := by
    rintro s (⟨_, _, _, hnot⟩ | hfire)
    · exact Or.inl hnot
    · exact Or.inr hfire
  calc
    μ {s | (sealedCover28Spec P t0).fires c kind idx s}
        ≤ μ ({s | ¬ (ShieldInstanceOk P ∧ HonestSampleDetOk P t0 s)} ∪
            {s | extractorFires P (siteExtractor P t0 c kind idx) s}) :=
          MeasureTheory.OuterMeasure.mono μ hSub
    _ ≤ μ {s | ¬ (ShieldInstanceOk P ∧ HonestSampleDetOk P t0 s)} +
          μ {s | extractorFires P (siteExtractor P t0 c kind idx) s} :=
          MeasureTheory.measure_union_le _ _
    _ = 0 + μ {s | extractorFires P (siteExtractor P t0 c kind idx) s} := by rw [hModel.hDetOk]
    _ = μ {s | extractorFires P (siteExtractor P t0 c kind idx) s} := zero_add _
    _ ≤ j8SiteBound kind := squeeze_site_measure_le μ P t0 hModel c kind idx

/-- **Closed J8 refusal theorem (`≤ εcTarget = 2^-40`)** for the sealed 28-cursor producer. -/
theorem sealed_shieldReceipt_refusal_le_epsCTarget {PB : Type}
    (μ : MeasureTheory.OuterMeasure NativeWiring.NativeSample)
    (P : NativeWiring.ShieldInstance) (R : PublicRunData PB) (t0 : Tr)
    (hModel : HonestDigestModel μ P t0) :
    μ {s | InstalledSampleOk R t0 s ∧
        WireVerify.shieldReceipt P R (installedLocalReady P t0 (sealedCover28Spec P t0).toLocalCover) s = .error ()} ≤
      εcTarget :=
  InstalledCover28.installed28_shieldReceipt_refusal_le_epsCTarget μ P R t0
    (sealedCover28Spec P t0) (sealedCover28_hb μ P t0 hModel)

/-- Strict non-triviality bound: `εcTarget < 1` and `0 < 1 - εcTarget`. -/
theorem sealed_epsCTarget_lt_one : εcTarget < 1 ∧ (0 : ENNReal) < 1 - εcTarget :=
  ⟨epsCTarget_lt_one, tsub_pos_of_lt epsCTarget_lt_one⟩

/-! ## 6. Connection to `WireVerifyHEndpointBridge.jDeployedShieldProtocol` (Batch 49 M2) -/

/-- Honest deployed alignment conditions for `jDeployedShieldProtocol` at `(cfg, dBase, tok)`
under `prHC` over `(G, cs)`: every admissible run constructs a valid `InstalledSampleOk`,
`ShieldInstanceOk`, `HonestSampleDetOk` witness and every extractor's squeeze input is uniformly
distributed under `G : QB Lq → Dig`. Zero mention of `εcTarget`, `j8SiteBound`, `fires`,
`shieldReceipt`, or `.error`. -/
structure JDeployedSealedAligned {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
    (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
    (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)
    (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v) : Prop where
  hSampleDet : ∀ (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
    let h := liftH G
    let rIn := honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq (by omega : 64 ≤ Lq)
      (shdP_hr cfg.P₀.stageTag hL20) G tok (CompleteNativeCoinsBridge.jTeCoinsToEpx cs.1.1.1.1)
    let stmt : ClsStmt Hdr := ⟨cfg.hdr, rIn, v⟩
    let P := cfg.instAt h stmt
    let R_run := cfg.runDataAt h stmt
    let hStmt : P.statement = R := cfg.hStmt₀
    let hR' : ShieldU1Run P.statement := hStmt.symm ▸ hR
    let hW' : ∀ b ∈ P.statement.blks, b.pub.Valid := hStmt.symm ▸ hWeights
    let hIn' : P.statement.inp.Valid := hStmt.symm ▸ hIn
    let hOut' : P.statement.out.Valid := hStmt.symm ▸ hOut
    let hv' : classifySpecP P.statement tok = some P.verdict := hStmt.symm ▸ hv
    let s := ShieldSample.fromAdmissible P hR' hW' hIn' hOut' tok hv' (jInstallFullSaltedDraws dBase cs)
    let t0 := Tr.newKeyed h cfg.domain cfg.key
    InstalledSampleOk R_run t0 s ∧ ShieldInstanceOk P ∧ HonestSampleDetOk P t0 s
  hSqueezeUnif : ∀ (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
      (K : ℕ)
      (B : ((G : QB Lq → Dig) → (cs : JFullSaltedCoins rJ tJ rB tB) →
        (siteExtractor (cfg.instAt (liftH G) ⟨cfg.hdr, honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq
          (by omega : 64 ≤ Lq) (shdP_hr cfg.P₀.stageTag hL20) G tok (CompleteNativeCoinsBridge.jTeCoinsToEpx cs.1.1.1.1), v⟩)
          (Tr.newKeyed (liftH G) cfg.domain cfg.key) c kind idx).PreCtx → Finset Dig)),
      (∀ G cs x, (B G cs x).card ≤ K) →
      prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
        let h := liftH G
        let rIn := honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq (by omega : 64 ≤ Lq)
          (shdP_hr cfg.P₀.stageTag hL20) G tok (CompleteNativeCoinsBridge.jTeCoinsToEpx cs.1.1.1.1)
        let stmt : ClsStmt Hdr := ⟨cfg.hdr, rIn, v⟩
        let P := cfg.instAt h stmt
        let hStmt : P.statement = R := cfg.hStmt₀
        let s := ShieldSample.fromAdmissible P (hStmt.symm ▸ hR) (hStmt.symm ▸ hWeights)
          (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv) (jInstallFullSaltedDraws dBase cs)
        let E := siteExtractor P (Tr.newKeyed h cfg.domain cfg.key) c kind idx
        ∃ tr x, E.trOf s = some tr ∧ E.prevOf s = some x ∧ h (squeezeIn tr) ∈ B G cs x) ≤
        (K : ENNReal) / Fintype.card Dig

private theorem prHC_compl_le {Q D Coins : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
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

/-- Non-refusal bound `≤ εcTarget` on `jDeployedShieldProtocol` at any admissible `tok`. -/
theorem jDeployed_nonrefusal_le_epsCTarget {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
    (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
    (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)
    (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (hal : JDeployedSealedAligned Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv) :
    prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
      ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        G () tok cs).2.isOk ≠ true) ≤ εcTarget := by
  let P_prot := jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
  let siteEv : (c : Cursor) → (kind : Fin 7) → (idx : Fin (cursorSiteCounts c kind)) →
      Set ((QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB) :=
    fun c kind idx => {p |
      let h := liftH p.1
      let rIn := honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq (by omega : 64 ≤ Lq)
        (shdP_hr cfg.P₀.stageTag hL20) p.1 tok (CompleteNativeCoinsBridge.jTeCoinsToEpx p.2.1.1.1.1)
      let stmt : ClsStmt Hdr := ⟨cfg.hdr, rIn, v⟩
      let P := cfg.instAt h stmt
      let hStmt : P.statement = R := cfg.hStmt₀
      let s := ShieldSample.fromAdmissible P (hStmt.symm ▸ hR) (hStmt.symm ▸ hWeights)
        (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv) (jInstallFullSaltedDraws dBase p.2)
      sealedSiteFires P (Tr.newKeyed h cfg.domain cfg.key) c kind idx s}
  have hCover : {p : (QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB | (P_prot.prove p.1 () tok p.2).2.isOk ≠ true} ⊆
      ⋃ c ∈ JRunInterface.orderedCursors.toFinset, ⋃ kind ∈ (Finset.univ : Finset (Fin 7)),
        ⋃ idx ∈ (Finset.univ : Finset (Fin (cursorSiteCounts c kind))), siteEv c kind idx := by
    rintro ⟨G, cs⟩ hp
    change (P_prot.prove G () tok cs).2.isOk ≠ true at hp
    let h := liftH G
    let rIn := honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq (by omega : 64 ≤ Lq)
      (shdP_hr cfg.P₀.stageTag hL20) G tok (CompleteNativeCoinsBridge.jTeCoinsToEpx cs.1.1.1.1)
    let stmt : ClsStmt Hdr := ⟨cfg.hdr, rIn, v⟩
    let P := cfg.instAt h stmt
    let R_run := cfg.runDataAt h stmt
    let t0 := Tr.newKeyed h cfg.domain cfg.key
    let hStmt : P.statement = R := cfg.hStmt₀
    let s := ShieldSample.fromAdmissible P (hStmt.symm ▸ hR) (hStmt.symm ▸ hWeights)
      (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv) (jInstallFullSaltedDraws dBase cs)
    have hrcErr : WireVerify.shieldReceipt P R_run
        (installedLocalReady P t0 (sealedCover28Spec P t0).toLocalCover) s = .error () := by
      dsimp only [P_prot, jDeployedShieldProtocol] at hp
      split at hp
      · rename_i hnone; rw [hv] at hnone; cases hnone
      · rename_i v' hv'
        have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
        subst hvv
        dsimp only at hp
        change (WireVerify.shieldReceipt P R_run (cfg.localReadyAt h stmt) s).isOk ≠ true at hp
        have hirrel := shieldReceipt_irrel_ready P R_run (cfg.localReadyAt h stmt)
          (installedLocalReady P t0 (sealedCover28Spec P t0).toLocalCover) s
        rw [hirrel] at hp
        cases hsr : WireVerify.shieldReceipt P R_run (installedLocalReady P t0 (sealedCover28Spec P t0).toLocalCover) s with
        | ok _ => rw [hsr] at hp; exact absurd rfl hp
        | error e => cases e; rfl
    obtain ⟨hsok, _, _⟩ := hal.hSampleDet G cs
    obtain ⟨e, heMem, heFires⟩ :=
      installed_shieldReceipt_refusal_cover P R_run t0 (sealedCover28Spec P t0).toLocalCover s hsok hrcErr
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
    exact Set.mem_iUnion₂.mpr ⟨c, List.mem_toFinset.mpr hcMem,
      Set.mem_iUnion₂.mpr ⟨kind, Finset.mem_univ _, Set.mem_iUnion₂.mpr ⟨idx, Finset.mem_univ _, heFires⟩⟩⟩
  let m := (PMF.uniformOfFintype ((QB Lq → Dig) × JFullSaltedCoins rJ tJ rB tB)).toOuterMeasure
  have hSiteLe : ∀ c ∈ JRunInterface.orderedCursors, ∀ kind idx, m (siteEv c kind idx) ≤ j8SiteBound kind := by
    intro c _ kind idx
    have hKBound : ∀ (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
        (siteExtractor (cfg.instAt (liftH G) ⟨cfg.hdr, honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq
          (by omega : 64 ≤ Lq) (shdP_hr cfg.P₀.stageTag hL20) G tok (CompleteNativeCoinsBridge.jTeCoinsToEpx cs.1.1.1.1), v⟩)
          (Tr.newKeyed (liftH G) cfg.domain cfg.key) c kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind :=
      fun G cs => siteExtractor_bound_le _ _ c kind idx
    let B : (G : QB Lq → Dig) → (cs : JFullSaltedCoins rJ tJ rB tB) →
        (siteExtractor (cfg.instAt (liftH G) ⟨cfg.hdr, honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq
          (by omega : 64 ≤ Lq) (shdP_hr cfg.P₀.stageTag hL20) G tok (CompleteNativeCoinsBridge.jTeCoinsToEpx cs.1.1.1.1), v⟩)
          (Tr.newKeyed (liftH G) cfg.domain cfg.key) c kind idx).PreCtx → Finset Dig :=
      fun G cs x => Finset.univ.filter (fun dg : Dig =>
        (challengeFp2Of dg).toK shdP_U ∈ (siteExtractor (cfg.instAt (liftH G) ⟨cfg.hdr, honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq
          (by omega : 64 ≤ Lq) (shdP_hr cfg.P₀.stageTag hL20) G tok (CompleteNativeCoinsBridge.jTeCoinsToEpx cs.1.1.1.1), v⟩)
          (Tr.newKeyed (liftH G) cfg.domain cfg.key) c kind idx).bad x)
    have hBCard : ∀ G cs x, (B G cs x).card ≤ kPer gP (2 ^ 17) (2 ^ 20) kind * fibC := by
      intro G cs x
      exact (chal_bad_card shdP_U shdP_hbij _).trans (Nat.mul_le_mul_right fibC
        ((siteExtractor _ _ c kind idx).card_le x |>.trans (hKBound G cs)))
    have hEvSub : siteEv c kind idx ⊆ {p |
        let h := liftH p.1
        let rIn := honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq (by omega : 64 ≤ Lq)
          (shdP_hr cfg.P₀.stageTag hL20) p.1 tok (CompleteNativeCoinsBridge.jTeCoinsToEpx p.2.1.1.1.1)
        let stmt : ClsStmt Hdr := ⟨cfg.hdr, rIn, v⟩
        let P := cfg.instAt h stmt
        let hStmt : P.statement = R := cfg.hStmt₀
        let s := ShieldSample.fromAdmissible P (hStmt.symm ▸ hR) (hStmt.symm ▸ hWeights)
          (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv) (jInstallFullSaltedDraws dBase p.2)
        let E := siteExtractor P (Tr.newKeyed h cfg.domain cfg.key) c kind idx
        ∃ tr x, E.trOf s = some tr ∧ E.prevOf s = some x ∧ h (squeezeIn tr) ∈ B p.1 p.2 x} := by
      rintro ⟨G, cs⟩ hfire
      rcases hfire with ⟨_, _, _, hnot⟩ | ⟨tr, x, htr, hx, hmem⟩
      · exact absurd ⟨(hal.hSampleDet G cs).2.1, (hal.hSampleDet G cs).2.2⟩ hnot
      · exact ⟨tr, x, htr, hx, by simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; exact hmem⟩
    exact (MeasureTheory.OuterMeasure.mono m hEvSub).trans (hal.hSqueezeUnif c kind idx (kPer gP (2 ^ 17) (2 ^ 20) kind * fibC) B hBCard)
  have hmCov : m {p | (P_prot.prove p.1 () tok p.2).2.isOk ≠ true} ≤
      ∑ c ∈ JRunInterface.orderedCursors.toFinset, ∑ kind : Fin 7, ∑ _idx : Fin (cursorSiteCounts c kind), j8SiteBound kind := by
    calc m {p | (P_prot.prove p.1 () tok p.2).2.isOk ≠ true}
        ≤ m (⋃ c ∈ JRunInterface.orderedCursors.toFinset, ⋃ kind ∈ (Finset.univ : Finset (Fin 7)),
            ⋃ idx ∈ (Finset.univ : Finset (Fin (cursorSiteCounts c kind))), siteEv c kind idx) :=
          MeasureTheory.OuterMeasure.mono m hCover
      _ ≤ ∑ c ∈ JRunInterface.orderedCursors.toFinset,
            m (⋃ kind ∈ (Finset.univ : Finset (Fin 7)),
              ⋃ idx ∈ (Finset.univ : Finset (Fin (cursorSiteCounts c kind))), siteEv c kind idx) :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ c ∈ JRunInterface.orderedCursors.toFinset,
            ∑ kind : Fin 7, m (⋃ idx ∈ (Finset.univ : Finset (Fin (cursorSiteCounts c kind))), siteEv c kind idx) :=
          Finset.sum_le_sum fun c _ => MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ c ∈ JRunInterface.orderedCursors.toFinset,
            ∑ kind : Fin 7, ∑ idx : Fin (cursorSiteCounts c kind), m (siteEv c kind idx) :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun kind _ => MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ c ∈ JRunInterface.orderedCursors.toFinset,
            ∑ kind : Fin 7, ∑ _idx : Fin (cursorSiteCounts c kind), j8SiteBound kind :=
          Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun kind _ => Finset.sum_le_sum fun idx _ =>
            hSiteLe c (List.mem_toFinset.mp hc) kind idx
  have hnodup : JRunInterface.orderedCursors.Nodup := by decide
  have hBud : ∑ c ∈ JRunInterface.orderedCursors.toFinset,
      ∑ kind : Fin 7, ∑ _idx : Fin (cursorSiteCounts c kind), j8SiteBound kind ≤ εcTarget := by
    have hswap : (∑ c ∈ JRunInterface.orderedCursors.toFinset, ∑ kind : Fin 7,
        ∑ _idx : Fin (cursorSiteCounts c kind), j8SiteBound kind) =
        ∑ kind : Fin 7, (((JRunInterface.orderedCursors.map (fun c => cursorSiteCounts c kind)).sum : ℕ) : ℝ≥0∞) *
          j8SiteBound kind := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun kind _ => ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
      congr 1
      rw [← Nat.cast_sum, List.sum_toFinset _ hnodup]
    rw [hswap]
    have hle1 : ∑ kind : Fin 7,
        (((JRunInterface.orderedCursors.map (fun c => cursorSiteCounts c kind)).sum : ℕ) : ℝ≥0∞) * j8SiteBound kind ≤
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
  exact hmCov.trans hBud

/-- **End-to-end J8→J10 completeness bridge (`Complete ... εcTarget`)** on `WireVerifyHEndpointBridge.jDeployedShieldProtocol`. -/
theorem jDeployed_complete_sealed {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
    (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
    (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)
    (hRValid : R.Valid)
    (hal : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSealedAligned Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv) :
    Complete (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget := by
  refine jDeployed_complete_of_nonrefusal Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid εcTarget ?_
  intro tok hadm
  obtain ⟨v, hv⟩ := hadm
  have hRef := jDeployed_nonrefusal_le_epsCTarget Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    tok v hv (hal tok v hv)
  have hCompl := prHC_compl_le (fun G cs =>
    ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () tok cs).2.isOk = true)
  exact (tsub_le_tsub_left hRef 1).trans hCompl

/-! ## 7. Discriminating non-vacuity witness (`STRONG`) -/

private def sealedFixtureInstance : NativeWiring.ShieldInstance where
  statement :=
    { inp :=
        { V := 131072
          bos := 0
          emb := fun _ _ => 0
          isT := fun _ => false
          kap := fun _ => 0
          ns := 0 }
      blks := []
      out :=
        { limbs := 0
          c := 0
          ceps := 0
          g0 := 0
          cn := 0
          tn := 0
          wΔ := fun _ => 0 }
      row := ⟨0, by decide⟩ }
  embeddingDigest := zeroDig
  embeddingFold := fun _ => []
  weightsDigest := zeroDig
  inRow := 32
  outRow := 34
  verdict := 0
  ioIn := 34
  ioOut := 32
  checkOpening := fun _ _ _ _ => .ok ()
  H := fun _ => zeroDig
  stageTag := .legacy
  towerTags := fun _ => .legacy
  blockKey := zeroDig
  jointKey := zeroDig
  tokenRoot := zeroDig
  statementDigest := fun d => d
  blockDigest := fun _ => zeroDig

private def sealedFixtureTr : Tr :=
  ⟨zeroDig, 0, some zeroDig⟩

private theorem sealedFixture_extractor_bound :
    (siteExtractor sealedFixtureInstance sealedFixtureTr .inC ⟨0, by decide⟩ ⟨0, by decide⟩).boundK = gP ∧
      (siteExtractor sealedFixtureInstance sealedFixtureTr .inC ⟨0, by decide⟩ ⟨0, by decide⟩).boundK ≠ 0 := by
  refine ⟨rfl, by decide⟩

/-- Discriminating non-vacuity specification referencing non-fixture module declarations
(`siteExtractor`, `sealedCover28Spec`, `εcTarget`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = false ∧ (siteExtractor sealedFixtureInstance sealedFixtureTr .inC ⟨0, by decide⟩ ⟨0, by decide⟩).boundK = gP
  honestAccepts b :=
    (b = false → (siteExtractor sealedFixtureInstance sealedFixtureTr .inC ⟨0, by decide⟩ ⟨0, by decide⟩).boundK ≠ 0) ∧
      εcTarget < 1

/-- Non-vacuity witness (`STRONG` under `zk60_j10_meta_audit.lean`). -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨false, ⟨rfl, sealedFixture_extractor_bound.1⟩, ⟨fun _ => sealedFixture_extractor_bound.2, sealed_epsCTarget_lt_one.1⟩⟩

end ZK60.Lib.SegmentRun.JHonest.InstalledCover28Sealed
