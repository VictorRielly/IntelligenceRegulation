/-
Option (B') integrated at Level 1: the native shared-source Level-1 view with the deployed first-rung pads.

The deployed prover installs each first-rung row pad as the base coordinate of its coin (`DeployedV2.jInstallSourcePads`,
`basePad`), and its first-rung data are base-field words: the joint source is the plane message, every site's mask pair
as TWO base cells (`ShieldSample.prepare`: `((pair i).c0, (pair i).c1)`, flattened by `packOwned`) and the unused fill,
all mapped by `Fp2.fromBase` (`CommitTotal.jointSourceRowsOk` checks `c1 = 0` on data and pads); the block A/H sources
are base messages (`Vec<Fp>` in the deployed code, the site masks drawn as `[Fp; 2]` and flattened by `pack_owned`).
So the Level-1 data of this module produce base matrices, and the view reads the first-rung pads through `basePad`.

**What is proved**:
* `base_of_coset`, `baseDom_of_cosetRung`: a coset domain `h·⟨ω⟩` with a base shift `h` and order `2^k`, `k ≤ 32`, is
  base-valued (the base field already holds a primitive `2^k`-th root, so `ω` is a power of its image).
* `padsCoinsVia`; **`basePadTower_with_first_fill`**: the twin of `TerminalBridge.tower_with_first_fill` for the
  deployed tower view (first-rung pads through `π`, base data): the law of `(W2 fill, tower view)` depends on the base
  data only through the claimed value.
* `jExec54_boundaryTowerB_law_eq`, `jBlockTowerV2B_law_eq`: twins of the joint and block tower laws of
  `NativeSourceAndTrace`, with base `buildJ`/`buildB` and the deployed view.
* `JNativeL1DataB` (twin of `JNativeL1Data`: the coset shift is a base element, `buildJ`/`buildB` return base
  matrices), its view `JNativeL1DataB.view` (same view type `JNativeL1View`), **`jNativeL1B_law_eq`**.
* The two-level restatement `jNativeTwoLevelB_law_eq` (Level 2 takes the Level-1 view as a parameter) and the salted
  `hHV` form `jNativeTwoLevelSaltB_hHV`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1BasePad
import ZK60Formal.Lib.SegmentRun.JPrivacy.SaltAwareHiding

set_option autoImplicit false
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1L1Base

open scoped BigOperators ENNReal
open ZK60 ZK60.B6b ZK60.Hiding ZK60.Lib ZK60.Circuit ZK60.Exec
open ZK60.J (blocks sites segments)
open ZK60.HonestShield
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hU)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.Schedule
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (OneBlkSourceFill JNativeL1Coins JNativeL1View)
open ZK60.Lib.SegmentRun.JPrivacy.SaltAwareHiding (saltPublish_hHV)
open ZK60.Lib.SegmentRun.JPrivacy.B1Shear (basePad tPub tRung tBaseAt tChain tChain_ok)
open ZK60.Lib.SegmentRun.JPrivacy.B1BasePad (padsVia padsVia_add laterView_shift_base basePad_add_lift
  bRow0 bRow1 bRow_claim bRow_ne)

/-! ## 1. Base coset domains -/

/-- **A coset domain with a base shift is base-valued** when the base field holds a primitive `N`-th root. -/
theorem base_of_coset {F K : Type} [Field F] [Field K] [Algebra F K] {N : ℕ} [NeZero N] {ζ : F}
    (hζ : IsPrimitiveRoot ζ N) (h0 : F) {X : Fin N → K} {ω : K} (hω : IsPrimitiveRoot ω N)
    (hX : X = fun j : Fin N => algebraMap F K h0 * ω ^ (j : ℕ)) :
    ∃ Xb : Fin N → F, ∀ j, X j = algebraMap F K (Xb j) := by
  obtain ⟨i, -, hi⟩ :=
    (hζ.map_of_injective (algebraMap F K).injective).eq_pow_of_pow_eq_one hω.pow_eq_one
  refine ⟨fun j => h0 * (ζ ^ i) ^ (j : ℕ), fun j => ?_⟩
  rw [hX, ← hi]
  simp only [map_mul, map_pow]

/-- **The head rung of a coset chain has a base domain** (shift `ι h0`, order `2^k`, `k ≤ 32`). -/
theorem baseDom_of_cosetRung {a : FoldShape} {l : List FoldShape} {c : BaseShape}
    (r : RungAt shdP_K a (NextIdx l c)) (rest : ChainAt shdP_K l c) (h0 : GF) (k : ℕ) (hk : k ≤ 32)
    (hN : a.N = 2 ^ k) (hcos : (ChainAt.cons r rest).Coset (algebraMap GF shdP_K h0)) :
    ∃ Xb : Fin a.N → GF, ∀ j, r.P.X j = algebraMap GF shdP_K (Xb j) := by
  obtain ⟨⟨_, ω, hω, hX⟩, _⟩ := hcos
  have : NeZero a.N := ⟨by rw [hN]; exact pow_ne_zero _ two_ne_zero⟩
  have hζ : IsPrimitiveRoot (rootFp k).toGF a.N := hN ▸ rootFp_isPrimitiveRoot hk
  obtain ⟨Xb, hXb⟩ := base_of_coset hζ h0 hω hX
  exact ⟨Xb, hXb⟩

/-! ## 2. The deployed tower view with the shared first-switch fill -/

section Generic

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- A tower's coins with the head rung's row pads read through `π` (the deployed run installs `π` of each pad coin). -/
def padsCoinsVia (π : K → K) {a : FoldShape} {l : List FoldShape} {c : BaseShape}
    (r : RungAt K a (NextIdx l c)) (rest : ChainAt K l c) (z : (ChainAt.cons r rest).Coins) :
    (ChainAt.cons r rest).Coins :=
  ((padsVia π z.1.1, z.1.2), z.2)

/-- **The deployed first transition with its fill exposed is a stage shift** on base data. -/
theorem basePadStage_shift_fill (π : K → K) (hπ : ∀ z d, π (z + algebraMap F K d) = π z + algebraMap F K d)
    {r n q N Q k fl : ℕ} (P : LaterPub K r n q N) (G : (Fin r → Fin n → K) → ℕ → K × K × K)
    (hq : q ≤ Q) (hX : Function.Injective P.X) (hz : ∀ j, P.X j ^ n - 1 ≠ 0) (hmn : 2 * k + 1 ≤ n)
    (h2 : (2 : K) ≠ 0) (hk : 1 ≤ k)
    (hG : ∀ D, FoldChain k P.rho (G D) (rowClaim P.w D) (∑ j, P.cf j * rowFold P.L D j))
    (Xb : Fin N → F) (hXb : ∀ j, P.X j = algebraMap F K (Xb j)) :
    StageShift
      (fun (Db : Fin r → Fin n → F) (a : LaterCoins K r Q k × (Fin fl → K)) =>
        (a.2, laterView P G (fun j i => algebraMap F K (Db j i)) (padsVia π a.1)))
      (fun Db => rowClaim P.w (fun j i => algebraMap F K (Db j i)))
      (fun Db a => carryCells P (fun j i => algebraMap F K (Db j i)) (padsVia π a.1) a.2)
      (fun x => ∑ y, batWeight P y * x y) where
  shift Db Db' hD := by
    obtain ⟨g, Δ, hΔ⟩ := laterView_shift_base (fl := fl) P G hq hX hz hmn h2 hk hG Xb hXb Db Db' hD
    refine ⟨(((fun j l => algebraMap F K (g j l)), Δ), 0), fun a => ?_⟩
    have e : padsVia π (a + (((fun j l => algebraMap F K (g j l)), Δ), (0 : Fin fl → K))).1
        = padsVia π a.1 + ((fun j l => algebraMap F K (g j l)), Δ) := by
      rw [Prod.fst_add]
      exact padsVia_add π hπ a.1 g Δ
    simp only [e, Prod.snd_add, add_zero]
    exact ⟨by rw [← (hΔ _).1], (hΔ _).2 a.2⟩

/-- **Twin of `tower_with_first_fill` for the deployed view**: on one tower coin sample, `(W2 fill, tower view)` with
the head rung's pads read through `π` depends on the base data only through the claimed value. -/
theorem basePadTower_with_first_fill [Fintype K] (π : K → K)
    (hπ : ∀ z d, π (z + algebraMap F K d) = π z + algebraMap F K d) (h2 : (2 : K) ≠ 0)
    {a : FoldShape} {l : List FoldShape} {c : BaseShape} (r : RungAt K a (NextIdx l c)) (rest : ChainAt K l c)
    (hok : (ChainAt.cons r rest).Ok) (Xb : Fin a.N → F) (hXb : ∀ j, r.P.X j = algebraMap F K (Xb j)) :
    LawHides
      (fun (Db : Fin a.r → Fin a.n → F) (z : (ChainAt.cons r rest).Coins) =>
        (z.1.2, (ChainAt.cons r rest).view (fun j i => algebraMap F K (Db j i)) (padsCoinsVia π r rest z)))
      (fun Db => (ChainAt.cons r rest).claim (fun j i => algebraMap F K (Db j i))) := by
  obtain ⟨hq, hX, hz, hmn, hk, hG, hn, ht⟩ := hok
  have tail := (rest.lawHides h2 ht).comap
    (fun x : Cells a.n a.Q a.k r.fl → K => toHead l c (fun i => x (r.e i)))
  have joint := (basePadStage_shift_fill (fl := r.fl) π hπ r.P r.G hq hX hz hmn h2 hk hG Xb hXb).cons
    (tail.congr (fun x => claim_toHead_layout rest r.P r.e hn x))
  exact joint.comp_view (fun v => (v.1.1, (v.1.2, v.2)))

end Generic

/-! ## 3. The joint and block tower laws at base data -/

/-- The joint first rung's base data (rows × width of the source rung). -/
abbrev JJointBaseData : Type := Fin ZK60.J.sourceRung.foldShape.r → Fin ZK60.J.sourceRung.foldShape.n → GF

/-- One `/2` block first rung's base data. -/
abbrev JBlkBaseData : Type := Fin firstRungV2.foldShape.r → Fin firstRungV2.foldShape.n → GF

/-- Base data mapped into `shdP_K`. -/
noncomputable abbrev liftB {r n : ℕ} (Db : Fin r → Fin n → GF) : Fin r → Fin n → shdP_K :=
  fun j i => algebraMap GF shdP_K (Db j i)

private theorem b1_cond_fill {Fill Inner V : Type}
    [Fintype Fill] [Nonempty Fill] [Fintype Inner] [Nonempty Inner]
    (view1 view2 : Fill → Inner → V)
    (h : ∀ f : Fill, (PMF.uniformOfFintype Inner).map (view1 f) = (PMF.uniformOfFintype Inner).map (view2 f)) :
    (PMF.uniformOfFintype (Fill × Inner)).map (fun z => (z.1, view1 z.1 z.2))
      = (PMF.uniformOfFintype (Fill × Inner)).map (fun z => (z.1, view2 z.1 z.2)) :=
  Privacy.twoLevel_joint_law_eq id id view1 view2 rfl h

private theorem b1_prod_law {A B V₁ V₂ : Type}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f f' : A → V₁) (g g' : B → V₂)
    (hf : (PMF.uniformOfFintype A).map f = (PMF.uniformOfFintype A).map f')
    (hg : (PMF.uniformOfFintype B).map g = (PMF.uniformOfFintype B).map g') :
    (PMF.uniformOfFintype (A × B)).map (fun z => (f z.1, g z.2))
      = (PMF.uniformOfFintype (A × B)).map (fun z => (f' z.1, g' z.2)) :=
  Privacy.twoLevel_joint_law_eq f f' (fun _ => g) (fun _ => g') hf (fun _ => hg)

/-- **Twin of `jExec54_boundaryTower_sharedSourceFill_law_eq` at base data, deployed view.** -/
theorem jExec54_boundaryTowerB_law_eq {Dt : Type}
    (h0 : GF) (hh : h0 ≠ 0)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (hcosJ : (ChainAt.cons rJ restJ).Coset (algebraMap GF shdP_K h0)) (hhonJ : (ChainAt.cons rJ restJ).Honest)
    (ts : Dt → Fin sites → SelectedTerminal)
    (heval : ∀ d i, (ts d i).eval.Canon)
    (hok : ∀ d i, ChallengesOk (ts d i))
    (hpub : ∀ d d', SameChallenges (ts d) (ts d'))
    (buildJ : Dt → (Fin sites → GF × GF) → (Fin pairFillerCount → GF) → JJointBaseData)
    (batWJ : Fin sites → shdP_K)
    (hclaimJ : ∀ (fJ : Fin pairFillerCount → GF) d m,
      (ChainAt.cons rJ restJ).claim (liftB (buildJ d m fJ)) =
        ∑ i : Fin sites, batWJ i * execTerminals shdP_U (ts d) m i)
    (d d' : Dt) :
    (PMF.uniformOfFintype ((Fin pairFillerCount → GF) ×
        ((Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins))).map
        (fun z => (z.1,
          (execTerminals shdP_U (ts d) z.2.1,
            (z.2.2.1.2, (ChainAt.cons rJ restJ).view (liftB (buildJ d z.2.1 z.1))
              (padsCoinsVia basePad rJ restJ z.2.2)))))
      = (PMF.uniformOfFintype ((Fin pairFillerCount → GF) ×
        ((Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins))).map
        (fun z => (z.1,
          (execTerminals shdP_U (ts d') z.2.1,
            (z.2.2.1.2, (ChainAt.cons rJ restJ).view (liftB (buildJ d' z.2.1 z.1))
              (padsCoinsVia basePad rJ restJ z.2.2))))) := by
  have hok' := jointTower_ok_of_coset ((map_ne_zero (algebraMap GF shdP_K)).mpr hh) rJ restJ hcosJ hhonJ
  obtain ⟨Xb, hXb⟩ := baseDom_of_cosetRung rJ restJ h0 ZK60.J.sourceRung.codeLog (by decide) rfl hcosJ
  have hDown := basePadTower_with_first_fill (F := GF) basePad basePad_add_lift shdP_two_ne_zero rJ restJ hok' Xb hXb
  exact b1_cond_fill
    (Fill := Fin pairFillerCount → GF)
    (Inner := (Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins)
    (fun fJ p => (execTerminals shdP_U (ts d) p.1,
      (p.2.1.2, (ChainAt.cons rJ restJ).view (liftB (buildJ d p.1 fJ)) (padsCoinsVia basePad rJ restJ p.2))))
    (fun fJ p => (execTerminals shdP_U (ts d') p.1,
      (p.2.1.2, (ChainAt.cons rJ restJ).view (liftB (buildJ d' p.1 fJ)) (padsCoinsVia basePad rJ restJ p.2))))
    (fun fJ => by
      have hStage := execTerminals_stageShift shdP_finrank shdP_U shdP_hU ts heval hok hpub
        (fun y m => buildJ y m fJ) (fun Db => (ChainAt.cons rJ restJ).claim (liftB Db))
        (fun y => ∑ i : Fin sites, batWJ i * y i) (hclaimJ fJ)
      exact (hStage.cons hDown) d d' rfl)

/-- **Twin of `jBlockTowerV2_sharedSourceFill_law_eq` at base data, deployed view.** -/
theorem jBlockTowerV2B_law_eq {Dt : Type}
    (h0 : GF) (hh : h0 ≠ 0)
    (rB : JBlkFirstRung) (restB : JBlkTailChain)
    (hcosB : (ChainAt.cons rB restB).Coset (algebraMap GF shdP_K h0)) (hhonB : (ChainAt.cons rB restB).Honest)
    (cd : Fin blkTowerSites → shdP_K) {cm : Fin blkTowerSites → shdP_K} (hcm : ∀ i, cm i ≠ 0)
    (evalOf : Dt → Fin blkTowerSites → shdP_K)
    (buildB : Dt → (Fin blkTowerSites → GF × GF) → OneBlkSourceFill → JBlkBaseData)
    (batW : Fin blkTowerSites → shdP_K)
    (hclaim : ∀ (fB : OneBlkSourceFill) d m,
      (ChainAt.cons rB restB).claim (liftB (buildB d m fB)) =
        ∑ i : Fin blkTowerSites, batW i * compactTerminals shdP_U cd cm (evalOf d) m i)
    (d d' : Dt) :
    (PMF.uniformOfFintype (OneBlkSourceFill ×
        ((Fin blkTowerSites → GF × GF) × (ChainAt.cons rB restB).Coins))).map
        (fun z => (z.1,
          (compactTerminals shdP_U cd cm (evalOf d) z.2.1,
            (z.2.2.1.2, (ChainAt.cons rB restB).view (liftB (buildB d z.2.1 z.1))
              (padsCoinsVia basePad rB restB z.2.2)))))
      = (PMF.uniformOfFintype (OneBlkSourceFill ×
        ((Fin blkTowerSites → GF × GF) × (ChainAt.cons rB restB).Coins))).map
        (fun z => (z.1,
          (compactTerminals shdP_U cd cm (evalOf d') z.2.1,
            (z.2.2.1.2, (ChainAt.cons rB restB).view (liftB (buildB d' z.2.1 z.1))
              (padsCoinsVia basePad rB restB z.2.2))))) := by
  have hok' := blockTowerV2_ok_of_coset ((map_ne_zero (algebraMap GF shdP_K)).mpr hh) rB restB hcosB hhonB
  obtain ⟨Xb, hXb⟩ := baseDom_of_cosetRung rB restB h0 firstRungV2.codeLog (by decide) rfl hcosB
  have hDown := basePadTower_with_first_fill (F := GF) basePad basePad_add_lift shdP_two_ne_zero rB restB hok' Xb hXb
  exact b1_cond_fill
    (Fill := OneBlkSourceFill)
    (Inner := (Fin blkTowerSites → GF × GF) × (ChainAt.cons rB restB).Coins)
    (fun fB p => (compactTerminals shdP_U cd cm (evalOf d) p.1,
      (p.2.1.2, (ChainAt.cons rB restB).view (liftB (buildB d p.1 fB)) (padsCoinsVia basePad rB restB p.2))))
    (fun fB p => (compactTerminals shdP_U cd cm (evalOf d') p.1,
      (p.2.1.2, (ChainAt.cons rB restB).view (liftB (buildB d' p.1 fB)) (padsCoinsVia basePad rB restB p.2))))
    (fun fB => by
      have hStage := compactTerminals_stageShift shdP_finrank shdP_hU seven_not_square cd hcm evalOf
        (fun y m => buildB y m fB) (fun Db => (ChainAt.cons rB restB).claim (liftB Db))
        (fun y => ∑ i : Fin blkTowerSites, batW i * y i) (hclaim fB)
      exact (hStage.cons hDown) d d' rfl)

/-! ## 4. The Level-1 data at base, its deployed view and law -/

/-- **Twin of `JNativeL1Data` for the deployed first rungs**: the coset shift is a base element and `buildJ`/`buildB`
return base matrices (the deployed source words); everything else as `JNativeL1Data`. -/
structure JNativeL1DataB (Dt : Type) (E : JEndpointPcsSpec) (ks : JEndpointPcsOpenK)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain) where
  endpoints : JEndpointPcsData Dt E ks
  cosetHb : GF
  hCosetHb : cosetHb ≠ 0
  hcosJ : (ChainAt.cons rJ restJ).Coset (algebraMap GF shdP_K cosetHb)
  hhonJ : (ChainAt.cons rJ restJ).Honest
  tsJ : Dt → Fin sites → SelectedTerminal
  hevalJ : ∀ d i, (tsJ d i).eval.Canon
  hokJ : ∀ d i, ChallengesOk (tsJ d i)
  hpubJ : ∀ d d', SameChallenges (tsJ d) (tsJ d')
  buildJ : Dt → (Fin sites → GF × GF) → (Fin pairFillerCount → GF) → JJointBaseData
  batWJ : Fin sites → shdP_K
  hclaimJ : ∀ fJ d m,
    (ChainAt.cons rJ restJ).claim (liftB (buildJ d m fJ)) =
      ∑ i : Fin sites, batWJ i * execTerminals shdP_U (tsJ d) m i
  hcosB : ∀ k, (ChainAt.cons (rB k) (restB k)).Coset (algebraMap GF shdP_K cosetHb)
  hhonB : ∀ k, (ChainAt.cons (rB k) (restB k)).Honest
  cdB : Fin blocks → Fin blkTowerSites → shdP_K
  cmB : Fin blocks → Fin blkTowerSites → shdP_K
  hcmB : ∀ k i, cmB k i ≠ 0
  evalB : Fin blocks → Dt → Fin blkTowerSites → shdP_K
  buildB : (k : Fin blocks) → Dt → (Fin blkTowerSites → GF × GF) → OneBlkSourceFill → JBlkBaseData
  batWB : Fin blocks → Fin blkTowerSites → shdP_K
  hclaimB : ∀ k fB d m,
    (ChainAt.cons (rB k) (restB k)).claim (liftB (buildB k d m fB)) =
      ∑ i : Fin blkTowerSites, batWB k i * compactTerminals shdP_U (cdB k) (cmB k) (evalB k d) m i

/-- **The deployed Level-1 view**: `JNativeL1Data.view` with base data and every first rung's pads through `basePad`. -/
noncomputable def JNativeL1DataB.view {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {restJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {restB : Fin blocks → JBlkTailChain}
    (D : JNativeL1DataB Dt E ks rJ restJ rB restB) (d : Dt) (ω₁ : JNativeL1Coins E rJ restJ rB restB) :
    JNativeL1View E ks rJ rB :=
  (D.endpoints.view d ω₁.1,
    ((ω₁.2.1.1,
      (execTerminals shdP_U (D.tsJ d) ω₁.2.1.2.1,
        (ω₁.2.1.2.2.1.2, (ChainAt.cons rJ restJ).view (liftB (D.buildJ d ω₁.2.1.2.1 ω₁.2.1.1))
          (padsCoinsVia basePad rJ restJ ω₁.2.1.2.2)))),
     fun k =>
      ((ω₁.2.2 k).1,
        (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d) (ω₁.2.2 k).2.1,
          ((ω₁.2.2 k).2.2.1.2,
            (ChainAt.cons (rB k) (restB k)).view (liftB (D.buildB k d (ω₁.2.2 k).2.1 (ω₁.2.2 k).1))
              (padsCoinsVia basePad (rB k) (restB k) (ω₁.2.2 k).2.2))))))

/-- **The deployed Level-1 view hides** (twin of `jNativeL1_law_eq`). -/
theorem jNativeL1B_law_eq {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {restJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {restB : Fin blocks → JBlkTailChain}
    (D : JNativeL1DataB Dt E ks rJ restJ rB restB) (d d' : Dt) :
    (PMF.uniformOfFintype (JNativeL1Coins E rJ restJ rB restB)).map (D.view d)
      = (PMF.uniformOfFintype (JNativeL1Coins E rJ restJ rB restB)).map (D.view d') := by
  have hEnd := jEndpointPcs_law_eq D.endpoints d d'
  have hJoint := jExec54_boundaryTowerB_law_eq D.cosetHb D.hCosetHb
    rJ restJ D.hcosJ D.hhonJ D.tsJ D.hevalJ D.hokJ D.hpubJ D.buildJ D.batWJ D.hclaimJ d d'
  have hBlks := Privacy.pi_joint_law_eq blocks
    (SegC := fun k => OneBlkSourceFill ×
      ((Fin blkTowerSites → GF × GF) × (ChainAt.cons (rB k) (restB k)).Coins))
    (fun k z => (z.1, (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d) z.2.1,
      (z.2.2.1.2, (ChainAt.cons (rB k) (restB k)).view (liftB (D.buildB k d z.2.1 z.1))
        (padsCoinsVia basePad (rB k) (restB k) z.2.2)))))
    (fun k z => (z.1, (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d') z.2.1,
      (z.2.2.1.2, (ChainAt.cons (rB k) (restB k)).view (liftB (D.buildB k d' z.2.1 z.1))
        (padsCoinsVia basePad (rB k) (restB k) z.2.2)))))
    (fun k => jBlockTowerV2B_law_eq D.cosetHb D.hCosetHb
      (rB k) (restB k) (D.hcosB k) (D.hhonB k)
      (D.cdB k) (D.hcmB k) (D.evalB k) (D.buildB k) (D.batWB k) (D.hclaimB k) d d')
  have hTowers := b1_prod_law
    (A := (Fin pairFillerCount → GF) × ((Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins))
    (B := (k : Fin blocks) → OneBlkSourceFill ×
      ((Fin blkTowerSites → GF × GF) × (ChainAt.cons (rB k) (restB k)).Coins))
    (fun z => (z.1, (execTerminals shdP_U (D.tsJ d) z.2.1,
      (z.2.2.1.2, (ChainAt.cons rJ restJ).view (liftB (D.buildJ d z.2.1 z.1))
        (padsCoinsVia basePad rJ restJ z.2.2)))))
    (fun z => (z.1, (execTerminals shdP_U (D.tsJ d') z.2.1,
      (z.2.2.1.2, (ChainAt.cons rJ restJ).view (liftB (D.buildJ d' z.2.1 z.1))
        (padsCoinsVia basePad rJ restJ z.2.2)))))
    (fun c k => ((c k).1, (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d) (c k).2.1,
      ((c k).2.2.1.2, (ChainAt.cons (rB k) (restB k)).view (liftB (D.buildB k d (c k).2.1 (c k).1))
        (padsCoinsVia basePad (rB k) (restB k) (c k).2.2)))))
    (fun c k => ((c k).1, (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d') (c k).2.1,
      ((c k).2.2.1.2, (ChainAt.cons (rB k) (restB k)).view (liftB (D.buildB k d' (c k).2.1 (c k).1))
        (padsCoinsVia basePad (rB k) (restB k) (c k).2.2)))))
    hJoint hBlks
  exact b1_prod_law
    (A := JEndpointPcsCoins E)
    (B := ((Fin pairFillerCount → GF) × ((Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins)) ×
      ((k : Fin blocks) → OneBlkSourceFill ×
        ((Fin blkTowerSites → GF × GF) × (ChainAt.cons (rB k) (restB k)).Coins)))
    (D.endpoints.view d) (D.endpoints.view d')
    (fun z => ((z.1.1, (execTerminals shdP_U (D.tsJ d) z.1.2.1,
        (z.1.2.2.1.2, (ChainAt.cons rJ restJ).view (liftB (D.buildJ d z.1.2.1 z.1.1))
          (padsCoinsVia basePad rJ restJ z.1.2.2)))),
      fun k => ((z.2 k).1, (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d) (z.2 k).2.1,
        ((z.2 k).2.2.1.2, (ChainAt.cons (rB k) (restB k)).view (liftB (D.buildB k d (z.2 k).2.1 (z.2 k).1))
          (padsCoinsVia basePad (rB k) (restB k) (z.2 k).2.2))))))
    (fun z => ((z.1.1, (execTerminals shdP_U (D.tsJ d') z.1.2.1,
        (z.1.2.2.1.2, (ChainAt.cons rJ restJ).view (liftB (D.buildJ d' z.1.2.1 z.1.1))
          (padsCoinsVia basePad rJ restJ z.1.2.2)))),
      fun k => ((z.2 k).1, (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d') (z.2 k).2.1,
        ((z.2 k).2.2.1.2, (ChainAt.cons (rB k) (restB k)).view (liftB (D.buildB k d' (z.2 k).2.1 (z.2 k).1))
          (padsCoinsVia basePad (rB k) (restB k) (z.2 k).2.2))))))
    hEnd hTowers

/-! ## 5. The two-level restatement and the salted `hHV` -/

/-- **The deployed two-level view hides** (twin of `jNativeTwoLevel_law_eq`; Level 2 is generic in the Level-1 view). -/
theorem jNativeTwoLevelB_law_eq {Dt : Type} {E : JEndpointPcsSpec} {L2 : ShdL2Spec}
    {ks : JEndpointPcsOpenK} {qs : Fin 28 → ℕ}
    {rJ : JJointFirstRung} {restJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {restB : Fin blocks → JBlkTailChain}
    (hc : ShdHostCoeffs shdP_K)
    (D1 : JNativeL1DataB Dt E ks rJ restJ rB restB)
    (D2 : (s : Fin 28) → ShdSegL2Data GF shdP_K Dt
      (JNativeL1Coins E rJ restJ rB restB) (JNativeL1View E ks rJ rB)
      D1.view (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (L2 s) (qs s))
    (d d' : Dt) :
    (PMF.uniformOfFintype (JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2)).map
        (fun z => (D1.view d z.1, fun s => (D2 s).view d z.1 (z.2 s)))
      = (PMF.uniformOfFintype (JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2)).map
        (fun z => (D1.view d' z.1, fun s => (D2 s).view d' z.1 (z.2 s))) :=
  twoLevel_law_eq_of_cond
    (Ω₁ := JNativeL1Coins E rJ restJ rB restB)
    (Ω₂ := ShdL2Coins GF shdP_K L2)
    D1.view (fun d ω₁ ω₂ s => (D2 s).view d ω₁ (ω₂ s)) d d'
    (jNativeL1B_law_eq D1 d d')
    (fun d₁ d₂ ω₁ ω₁' hX =>
      shdL2_cond_law_eq shdP_two_ne_zero shdP_U_not_mem_range shdP_hU hc D2 d₁ d₂ ω₁ ω₁' hX)

/-- **The salted two-level `hHV` at the deployed Level-1 view** (twin of `jNativeTwoLevelSalt_hHV`). -/
theorem jNativeTwoLevelSaltB_hHV {X Coins Out Salt : Type} [Fintype Coins] [Nonempty Coins]
    [Fintype Salt] [Nonempty Salt]
    (E : JEndpointPcsSpec) (L2 : ShdL2Spec)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain)
    (π : Coins → (JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2) × Salt)
    (hπ : (PMF.uniformOfFintype Coins).map π =
      PMF.uniformOfFintype ((JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2) × Salt))
    (ks : JEndpointPcsOpenK) (qs : Fin 28 → ℕ)
    (hc : ShdHostCoeffs shdP_K)
    (D1 : JNativeL1DataB X E ks rJ restJ rB restB)
    (D2 : (s : Fin 28) → ShdSegL2Data GF shdP_K X
      (JNativeL1Coins E rJ restJ rB restB) (JNativeL1View E ks rJ rB)
      D1.view (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (L2 s) (qs s))
    (build : (JNativeL1View E ks rJ rB × ((s : Fin 28) → SegL2View GF shdP_K (L2 s) (qs s))) × Salt → Out)
    (outOf : X → Coins → Out)
    (hdecomp : ∀ x c, outOf x c =
      build ((D1.view x (π c).1.1, fun s => (D2 s).view x (π c).1.1 ((π c).1.2 s)), (π c).2))
    (x x' : X) :
    (PMF.uniformOfFintype Coins).map (outOf x) = (PMF.uniformOfFintype Coins).map (outOf x') :=
  saltPublish_hHV π hπ
    (fun y (z : JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2) =>
      (D1.view y z.1, fun s => (D2 s).view y z.1 (z.2 s)))
    (fun y y' => jNativeTwoLevelB_law_eq hc D1 D2 y y') build outOf hdecomp x x'

/-! ## 6. Non-vacuity -/

/-- The toy chain's head domain is base (it is `0`). -/
theorem toy_baseDom : ∀ j, tRung.P.X j = algebraMap GF shdP_K ((fun _ => (0 : GF)) j) :=
  fun _ => by simp [tRung, tPub]

/-- **The passing fixture**: at the two-row toy chain (over `shdP_K`, meeting `ChainAt.Ok`), `(fill, deployed view)` has
the same law at two different base rows with the same claimed value. -/
theorem toy_tower_fill_law_eq :
    (PMF.uniformOfFintype (ChainAt.cons tRung (ChainAt.base tBaseAt)).Coins).map
        (fun z => (z.1.2, (ChainAt.cons tRung (ChainAt.base tBaseAt)).view (liftB bRow0)
          (padsCoinsVia basePad tRung (ChainAt.base tBaseAt) z)))
      = (PMF.uniformOfFintype (ChainAt.cons tRung (ChainAt.base tBaseAt)).Coins).map
        (fun z => (z.1.2, (ChainAt.cons tRung (ChainAt.base tBaseAt)).view (liftB bRow1)
          (padsCoinsVia basePad tRung (ChainAt.base tBaseAt) z))) :=
  basePadTower_with_first_fill (F := GF) basePad basePad_add_lift shdP_two_ne_zero tRung (ChainAt.base tBaseAt)
    tChain_ok (fun _ => 0) toy_baseDom bRow0 bRow1 bRow_claim

/-- **The failure control for the base-domain step**: a domain shifted by `U` (not a base element) is not base-valued,
so the coset shift must be base (`JNativeL1DataB.cosetHb : GF`). -/
theorem toy_UDom_not_base :
    ¬ ∃ Xb : Fin 1 → GF, ∀ j : Fin 1, shdP_U * (1 : shdP_K) ^ (j : ℕ) = algebraMap GF shdP_K (Xb j) := by
  rintro ⟨Xb, hXb⟩
  have h := hXb 0
  simp only [Fin.val_zero, pow_zero, mul_one] at h
  exact shdP_U_not_mem_range ⟨Xb 0, h.symm⟩

/-- **Non-vacuity**: the toy chain meets `ChainAt.Ok` with a base domain, the two base rows differ with equal claims,
and the deployed `(fill, view)` laws agree at them; the failure control: a `U`-shifted domain is not base. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := tChain.Ok ∧ (∀ j, tRung.P.X j = algebraMap GF shdP_K ((fun _ => (0 : GF)) j)) ∧
    bRow0 ≠ bRow1 ∧
    rowClaim tPub.w (fun j i => algebraMap GF shdP_K (bRow0 j i))
      = rowClaim tPub.w (fun j i => algebraMap GF shdP_K (bRow1 j i))
  honestAccepts _ :=
    ((PMF.uniformOfFintype (ChainAt.cons tRung (ChainAt.base tBaseAt)).Coins).map
        (fun z => (z.1.2, (ChainAt.cons tRung (ChainAt.base tBaseAt)).view (liftB bRow0)
          (padsCoinsVia basePad tRung (ChainAt.base tBaseAt) z)))
      = (PMF.uniformOfFintype (ChainAt.cons tRung (ChainAt.base tBaseAt)).Coins).map
        (fun z => (z.1.2, (ChainAt.cons tRung (ChainAt.base tBaseAt)).view (liftB bRow1)
          (padsCoinsVia basePad tRung (ChainAt.base tBaseAt) z)))) ∧
      ¬ ∃ Xb : Fin 1 → GF, ∀ j : Fin 1, shdP_U * (1 : shdP_K) ^ (j : ℕ) = algebraMap GF shdP_K (Xb j)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨tChain_ok, toy_baseDom, bRow_ne, bRow_claim⟩, toy_tower_fill_law_eq, toy_UDom_not_base⟩

end ZK60.Lib.SegmentRun.JPrivacy.B1L1Base
